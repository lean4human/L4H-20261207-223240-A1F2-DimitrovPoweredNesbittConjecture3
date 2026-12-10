import Target

/-! Proof of the powered Nesbitt bound. Put X = (n - 1)^k and Y = (n + 1)^k, so the right
side equals (4Y^2 + XY + X^2) / (2(Y^2 + XY)). Expanding the prime-power products gives
0 < φ(n)^k ≤ X ≤ Y ≤ ψ(n)^k and Y ≤ σ(n)^k. Three elementary estimates bound the Nesbitt sum
x/(y+z) + y/(x+z) + z/(x+y) from below by that value whenever 0 < x ≤ X ≤ Y ≤ y and Y ≤ z. -/

/-- If `0 ≤ v i ≤ u i`, then `∏ (u - v) + ∏ (u + v) ≥ 2 ∏ u`. -/
theorem nesbitt_prod_key {ι : Type*} (S : Finset ι) (u v : ι → ℝ) (hv : ∀ i ∈ S, 0 ≤ v i)
    (huv : ∀ i ∈ S, v i ≤ u i) :
    2 * ∏ i ∈ S, u i ≤ ∏ i ∈ S, (u i - v i) + ∏ i ∈ S, (u i + v i) ∧
    ∏ i ∈ S, (u i - v i) ≤ ∏ i ∈ S, (u i + v i) ∧ 0 ≤ ∏ i ∈ S, (u i - v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num
  | insert j S hj ih =>
    have hv' : ∀ i ∈ S, 0 ≤ v i := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have huv' : ∀ i ∈ S, v i ≤ u i := fun i hi => huv i (Finset.mem_insert_of_mem hi)
    obtain ⟨h1, h2, h3⟩ := ih hv' huv'
    have hvj := hv j (Finset.mem_insert_self j S)
    have huvj := huv j (Finset.mem_insert_self j S)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u j)
        (by linarith : 0 ≤ ∏ i ∈ S, (u i - v i) + ∏ i ∈ S, (u i + v i) - 2 * ∏ i ∈ S, u i),
        mul_nonneg hvj (by linarith : 0 ≤ ∏ i ∈ S, (u i + v i) - ∏ i ∈ S, (u i - v i))]
    · exact mul_le_mul (by linarith) h2 h3 (by linarith)
    · exact mul_nonneg (by linarith) h3

/-- The real inequality: Nesbitt's sum at `(x, y, z)` is at least its value at `(X, Y, Y)`
when `0 < x ≤ X ≤ Y ≤ y, z`. -/
theorem nesbitt_core (x X Y y z : ℝ) (hx : 0 < x) (hxX : x ≤ X) (hXY : X ≤ Y)
    (hy : Y ≤ y) (hz : Y ≤ z) :
    x / (y + z) + y / (x + z) + z / (x + y) ≥
      (4 * Y ^ 2 + X * Y + X ^ 2) / (2 * (Y ^ 2 + X * Y)) := by
  have hY : 0 < Y := by linarith
  have hX : 0 < X := by linarith
  have hxz : (0 : ℝ) < x + z := by linarith
  have hxy : (0 : ℝ) < x + y := by linarith
  have hs : (0 : ℝ) < y + z := by linarith
  have h2xs : (0 : ℝ) < 2 * x + (y + z) := by linarith
  have hxY : (0 : ℝ) < x + Y := by linarith
  have hXY' : (0 : ℝ) < X + Y := by linarith
  have h2Y : (0 : ℝ) < 2 * Y := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hz0 : (0 : ℝ) < z := by linarith
  have n1 := hxz.ne'
  have n2 := hxy.ne'
  have n3 := hs.ne'
  have n4 := h2xs.ne'
  have n5 := hxY.ne'
  have n6 := hXY'.ne'
  have n7 := hY.ne'
  have n8 := h2Y.ne'
  -- Step 1: for fixed `x` and `y + z`, the two outer terms are smallest when `y = z`.
  have h1 : 2 * (y + z) / (2 * x + (y + z)) ≤ y / (x + z) + z / (x + y) := by
    rw [div_add_div _ _ hxz.ne' hxy.ne', div_le_div_iff₀ h2xs (mul_pos hxz hxy)]
    nlinarith [mul_nonneg (sq_nonneg (y - z)) (by linarith : (0 : ℝ) ≤ x + y + z)]
  -- Step 2: `x / s + 2 s / (2 x + s)` grows with `s = y + z ≥ 2 Y`.
  have h2 : x / (2 * Y) + 2 * Y / (x + Y) ≤ x / (y + z) + 2 * (y + z) / (2 * x + (y + z)) := by
    have key : x / (y + z) + 2 * (y + z) / (2 * x + (y + z)) - (x / (2 * Y) + 2 * Y / (x + Y)) =
        x * ((y + z) - 2 * Y) * (4 * (y + z) * Y - (2 * x + (y + z)) * (x + Y)) /
          (2 * (y + z) * Y * (2 * x + (y + z)) * (x + Y)) := by
      field_simp
      ring
    have hnum : 0 ≤ x * ((y + z) - 2 * Y) * (4 * (y + z) * Y - (2 * x + (y + z)) * (x + Y)) := by
      apply mul_nonneg (mul_nonneg hx.le (by linarith))
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (y + z) - 2 * x) hxY.le,
        mul_nonneg hs.le (by linarith : (0 : ℝ) ≤ Y - x)]
    have hden : (0 : ℝ) < 2 * (y + z) * Y * (2 * x + (y + z)) * (x + Y) :=
      mul_pos (mul_pos (mul_pos (mul_pos two_pos hs) hY) h2xs) hxY
    have := div_nonneg hnum hden.le
    linarith
  -- Step 3: `x / (2 Y) + 2 Y / (x + Y)` decreases in `x ≤ Y`.
  have h3 : (4 * Y ^ 2 + X * Y + X ^ 2) / (2 * (Y ^ 2 + X * Y)) ≤
      x / (2 * Y) + 2 * Y / (x + Y) := by
    have e : (4 * Y ^ 2 + X * Y + X ^ 2) / (2 * (Y ^ 2 + X * Y)) =
        X / (2 * Y) + 2 * Y / (X + Y) := by
      have : Y ^ 2 + X * Y ≠ 0 := (add_pos (pow_pos hY 2) (mul_pos hX hY)).ne'
      field_simp
      ring
    have key : x / (2 * Y) + 2 * Y / (x + Y) - (X / (2 * Y) + 2 * Y / (X + Y)) =
        (X - x) * (4 * Y ^ 2 - (x + Y) * (X + Y)) / (2 * Y * (x + Y) * (X + Y)) := by
      field_simp
      ring
    have hnum : 0 ≤ (X - x) * (4 * Y ^ 2 - (x + Y) * (X + Y)) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Y - x) hXY'.le,
        mul_nonneg hY.le (by linarith : (0 : ℝ) ≤ Y - X)]
    have hden : (0 : ℝ) < 2 * Y * (x + Y) * (X + Y) :=
      mul_pos (mul_pos (mul_pos two_pos hY) hxY) hXY'
    have := div_nonneg hnum hden.le
    rw [e]
    linarith
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn k hk
  dsimp only
  have hn0 : n ≠ 0 := by omega
  have hprime : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hfac_pos : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := by
    intro p hp
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  have hphi : (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors,
      ((p : ℝ) ^ (n.factorization p - 1) * p - (p : ℝ) ^ (n.factorization p - 1)) := by
    rw [Nat.totient_eq_prod_factorization hn0, Finsupp.prod, Nat.support_factorization,
      Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 : 1 ≤ p := (hprime p hp).one_le
    simp only [Nat.cast_mul, Nat.cast_pow]
    rw [Nat.cast_sub h1, Nat.cast_one]
    ring
  have hN : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p - 1) * p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [Nat.cast_pow]
    rw [pow_sub_one_mul (hfac_pos p hp)]
  have hpsi : (((n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) : ℕ)) : ℝ) =
      ∏ p ∈ n.primeFactors,
        ((p : ℝ) ^ (n.factorization p - 1) * p + (p : ℝ) ^ (n.factorization p - 1)) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p _
    push_cast
    ring
  have key := nesbitt_prod_key n.primeFactors (fun p => (p : ℝ) ^ (n.factorization p - 1) * p)
    (fun p => (p : ℝ) ^ (n.factorization p - 1)) (fun p _ => by positivity)
    (fun p hp => by
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).one_le
      have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (n.factorization p - 1) := by positivity
      nlinarith)
  have hsum : 2 * (n : ℝ) ≤ (Nat.totient n : ℝ) +
      ((n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) : ℕ) : ℝ) := by
    rw [hphi, hpsi, hN]
    exact key.1
  have hsig : (n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1))) ≤
      ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      ArithmeticFunction.isMultiplicative_sigma hn0, Finsupp.prod, Nat.support_factorization]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p hp
    show p ^ (n.factorization p - 1) * (p + 1) ≤ ArithmeticFunction.sigma 1 (p ^ n.factorization p)
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (hprime p hp)]
    obtain ⟨e, he⟩ : ∃ e, n.factorization p = e + 1 := ⟨n.factorization p - 1, by
      have := hfac_pos p hp
      omega⟩
    rw [he, Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_sub_cancel]
    have h1 : p ^ e * (p + 1) = p ^ e + p ^ (e + 1) := by ring
    rw [h1]
    exact Nat.add_le_add_right (Nat.le_add_left _ _) _
  have hphi_lt : (Nat.totient n : ℝ) ≤ n - 1 := by
    have h1 := Nat.totient_lt n (by omega)
    have h2 : Nat.totient n + 1 ≤ n := h1
    have h3 : ((Nat.totient n + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hsig' : (((n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) : ℕ)) : ℝ)
      ≤ ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) := by exact_mod_cast hsig
  have hphi_pos : (1 : ℝ) ≤ (Nat.totient n : ℝ) := by
    have : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
    exact_mod_cast this
  have hNge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : (n : ℝ) + 1 ≤ (((n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1))
      : ℕ)) : ℝ) := by linarith
  have hc : (n : ℝ) + 1 ≤ ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) := by linarith
  have e1 : ((n : ℝ) + 1) ^ (2 * k) = (((n : ℝ) + 1) ^ k) ^ 2 := by rw [pow_mul']
  have e2 : ((n : ℝ) - 1) ^ (2 * k) = (((n : ℝ) - 1) ^ k) ^ 2 := by rw [pow_mul']
  have e3 : ((n : ℝ) ^ 2 - 1) ^ k = ((n : ℝ) - 1) ^ k * ((n : ℝ) + 1) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [e1, e2, e3]
  exact nesbitt_core _ _ _ _ _ (pow_pos (by linarith) k)
    (pow_le_pow_left₀ (by linarith) hphi_lt k)
    (pow_le_pow_left₀ (by linarith) (by linarith) k)
    (pow_le_pow_left₀ (by linarith) hb k)
    (pow_le_pow_left₀ (by linarith) hc k)
