/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Derivative
public import TauCeti.NumberTheory.ModularForms.QExpansion.ShiftedLaurent
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.QExpansion

/-!
# Shifted Laurent coefficients of the Serre derivative

We differentiate a shifted Laurent tail under a uniform summable majorant and regroup its
pointwise absolutely convergent product with the native `E₂` expansion. The resulting
coefficient rule preserves a lower integer bound on the input support. With that bound,
only finitely many output exponents of negative real part have nonzero coefficients.
The constant-coefficient formula concerns actual exponent zero.

For the Serre derivative normalization, see Terry Gannon, *The theory of vector-valued
modular forms for the modular group*, arXiv:1310.4458v1, §2.4, p. 7, equation (15).
-/

public noncomputable section

open Complex Filter Finset UpperHalfPlane PowerSeries
open scoped ArithmeticFunction.sigma BigOperators Manifold Topology

namespace TauCeti

/-- A positive Fourier mode of `E₂`, multiplied by the shifted input mode at `n - hm`,
contributes exactly `2k σ₁(m) a(n-hm)` to the actual shifted exponential at output index `n`.
This is the termwise analytic reindexing behind the finite coefficient convolution. -/
private theorem neg_weight_mul_formalE2_mul_shiftedLaurentMode (h : ℕ+) (k r : ℂ)
    (a : ℤ → ℂ) (n : ℤ) (m : ℕ) (hm : m ≠ 0) (τ : ℍ) :
    -k / 12 * (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
        shiftedLaurentMode (h : ℝ) r a (n - (h : ℕ) * m) τ =
      2 * k * (ArithmeticFunction.sigma 1 m : ℂ) *
        a (n - (h : ℕ) * m) *
          exp (2 * Real.pi * I * (((n : ℂ) + r) / ((h : ℝ) : ℂ)) * τ) := by
  have hq : cexp (2 * Real.pi * I * τ) ^ m = exp (2 * Real.pi * I * (m : ℂ) * τ) := by
    rw [← Complex.exp_natCast_mul]
    ring_nf
  have hc : coeff m formalE2 = -24 * (ArithmeticFunction.sigma 1 m : ℂ) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    exact coeff_succ_formalE2 m'
  have hexp :
      exp (2 * Real.pi * I * (m : ℂ) * τ) *
        exp (2 * Real.pi * I * ((((n - (h : ℕ) * m : ℤ) : ℂ) + r) / ((h : ℝ) : ℂ)) * τ) =
      exp (2 * Real.pi * I * (((n : ℂ) + r) / ((h : ℝ) : ℂ)) * τ) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp [show ((h : ℝ) : ℂ) ≠ 0 by positivity]
    push_cast
    ring
  rw [hc, smul_eq_mul, hq, shiftedLaurentMode_apply, ← hexp]
  ring

/-- After regrouping by output index `t`, a positive `E₂` mode in the finite fiber is exactly
the corresponding positive-mode summand of the shifted Serre coefficient at `n₀ + t`. -/
private theorem neg_weight_mul_formalE2_mul_shiftedLaurentTerm_of_mem_fiber
    (h : ℕ+) (k r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (t m : ℕ)
    (hm : m ≤ t / (h : ℕ)) (hm0 : m ≠ 0) (τ : ℍ) :
    -k / 12 * (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
        shiftedLaurentTerm (h : ℝ) r n₀ a (t - (h : ℕ) * m) τ =
      2 * k * (ArithmeticFunction.sigma 1 m : ℂ) *
        a (n₀ + (t : ℤ) - ((h : ℕ) * m : ℕ)) *
          exp (2 * Real.pi * I *
            (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / ((h : ℝ) : ℂ)) * τ) := by
  have hmul : (h : ℕ) * m ≤ t := by
    have := (Nat.le_div_iff_mul_le (show 0 < (h : ℕ) by positivity)).1 hm
    simpa [Nat.mul_comm] using this
  have hindex : n₀ + ((t - (h : ℕ) * m : ℕ) : ℤ) =
      n₀ + (t : ℤ) - ((h : ℕ) * m : ℕ) := by
    omega
  rw [shiftedLaurentTerm_def, hindex]
  exact neg_weight_mul_formalE2_mul_shiftedLaurentMode h k r a (n₀ + t) m hm0 τ

/-- The coefficient produced by the Serre derivative at width `h`, weight `k`, and shift `r`.
The finite interval is exactly `m ≥ 1` and `n - h m ≥ n₀`. -/
def serreLaurentCoeff (h : ℕ+) (k r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  ((((n : ℂ) + r) / ((h : ℝ) : ℂ)) - k / 12) * a n +
    2 * k * ∑ m ∈ Icc 1 ((n - n₀).toNat / (h : ℕ)),
      (ArithmeticFunction.sigma 1 m : ℂ) * a (n - (h : ℕ) * m)

/-- The explicit shifted Laurent coefficient rule. -/
theorem serreLaurentCoeff_def (h : ℕ+) (k r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (n : ℤ) :
    serreLaurentCoeff h k r n₀ a n =
      ((((n : ℂ) + r) / ((h : ℝ) : ℂ)) - k / 12) * a n +
        2 * k * ∑ m ∈ Icc 1 ((n - n₀).toNat / (h : ℕ)),
          (ArithmeticFunction.sigma 1 m : ℂ) * a (n - (h : ℕ) * m) := (rfl)

/-- A Serre derivative creates no coefficient below the supplied Laurent lower bound. -/
theorem serreLaurentCoeff_eq_zero_of_lt (h : ℕ+) (k r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (ha : ∀ n, n < n₀ → a n = 0) {n : ℤ} (hn : n < n₀) :
    serreLaurentCoeff h k r n₀ a n = 0 := by
  rw [serreLaurentCoeff_def, ha n hn]
  simp [Int.toNat_of_nonpos (sub_nonpos.mpr hn.le)]

/-- If the input coefficients vanish at shifts of negative real part, the `E₂` convolution
vanishes at every output shift of nonpositive real part. -/
private theorem sum_sigma_mul_eq_zero_of_intCast_add_re_nonpos (h : ℕ+) (r : ℝ) (n₀ : ℤ) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, (n : ℝ) + r < 0 → a n = 0) {n : ℤ} (hn : (n : ℝ) + r ≤ 0) :
    ∑ m ∈ Icc 1 ((n - n₀).toNat / (h : ℕ)),
      (ArithmeticFunction.sigma 1 m : ℂ) * a (n - (h : ℕ) * m) = 0 := by
  refine sum_eq_zero fun m hm ↦ ?_
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
  have hhpos : 0 < (h : ℝ) := by positivity
  rw [ha (n - (h : ℕ) * m) (by push_cast; nlinarith [mul_pos hhpos hmpos]), mul_zero]

/-- The output has no exponents of negative real part if the input has none. -/
theorem serreLaurentCoeff_eq_zero_of_intCast_add_re_neg (h : ℕ+) (k r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r.re < 0 → a n = 0) {n : ℤ}
    (hn : (n : ℝ) + r.re < 0) : serreLaurentCoeff h k r n₀ a n = 0 := by
  rw [serreLaurentCoeff_def, ha n hn,
    sum_sigma_mul_eq_zero_of_intCast_add_re_nonpos h r.re n₀ a ha hn.le]
  ring

/-- The output has no exponents of nonpositive real part if the input has none. -/
theorem serreLaurentCoeff_eq_zero_of_intCast_add_re_nonpos (h : ℕ+) (k r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r.re ≤ 0 → a n = 0) {n : ℤ}
    (hn : (n : ℝ) + r.re ≤ 0) : serreLaurentCoeff h k r n₀ a n = 0 := by
  rw [serreLaurentCoeff_def, ha n hn,
    sum_sigma_mul_eq_zero_of_intCast_add_re_nonpos h r.re n₀ a (fun m hm ↦ ha m hm.le) hn]
  ring

/-- At complex exponent zero, if the input has no exponents of negative real part, the output
coefficient is exactly the constant `E₂` contribution. -/
theorem serreLaurentCoeff_of_intCast_add_eq_zero (h : ℕ+) (k r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n : ℤ, (n : ℝ) + r.re < 0 → a n = 0) {n : ℤ}
    (hn : (n : ℂ) + r = 0) :
    serreLaurentCoeff h k r n₀ a n = -k / 12 * a n := by
  have hre : (n : ℝ) + r.re = 0 := by
    simpa only [Complex.add_re, Complex.intCast_re, Complex.zero_re] using congrArg Complex.re hn
  rw [serreLaurentCoeff_def, sum_sigma_mul_eq_zero_of_intCast_add_re_nonpos h r.re n₀ a ha hre.le,
    hn]
  ring

/-- If the input coefficients vanish below `n₀`, only finitely many output exponents
of negative real part have nonzero coefficients. -/
theorem finite_setOf_serreLaurentCoeff_ne_zero_and_add_re_neg (h : ℕ+) (k r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (ha : ∀ n, n < n₀ → a n = 0) :
    Set.Finite {n : ℤ | serreLaurentCoeff h k r n₀ a n ≠ 0 ∧ (n : ℝ) + r.re < 0} := by
  refine (Set.finite_Ico n₀ ⌈-r.re⌉).subset ?_
  intro n hn
  rw [Set.mem_Ico]
  constructor
  · by_contra hlow
    exact hn.1 (serreLaurentCoeff_eq_zero_of_lt h k r n₀ a ha (lt_of_not_ge hlow))
  · rw [Int.lt_ceil]
    linarith [hn.2]

/-- The reindexed finite `E₂` fiber is exactly the constant and positive-mode part of the
shifted Serre coefficient at output index `n₀ + t`. -/
private theorem neg_weight_mul_e2Fiber_eq_serreLaurentConvolution (h : ℕ+) (k r : ℂ)
    (n₀ : ℤ) (a : ℤ → ℂ) (t : ℕ) (τ : ℍ) :
    -k / 12 * (∑ m : Fin (t / (h : ℕ) + 1),
        (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
          shiftedLaurentTerm (h : ℝ) r n₀ a (t - (h : ℕ) * m) τ) =
      -k / 12 * a (n₀ + t) *
          exp (2 * Real.pi * I *
            (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / ((h : ℝ) : ℂ)) * τ) +
        2 * k *
          (∑ m ∈ Icc 1 (t / (h : ℕ)),
            (ArithmeticFunction.sigma 1 m : ℂ) *
              a (n₀ + (t : ℤ) - ((h : ℕ) * m : ℕ))) *
          exp (2 * Real.pi * I *
            (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / ((h : ℝ) : ℂ)) * τ) := by
  let f : ℕ → ℂ := fun m =>
    (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
      shiftedLaurentTerm (h : ℝ) r n₀ a (t - (h : ℕ) * m) τ
  rw [Fin.sum_univ_eq_sum_range f]
  dsimp only [f]
  have hrange : range (t / (h : ℕ) + 1) = insert 0 (Icc 1 (t / (h : ℕ))) := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
      zero_add]
  rw [hrange, sum_insert (by simp), mul_add]
  have hzero : -k / 12 *
      ((coeff 0 formalE2 • cexp (2 * Real.pi * I * τ) ^ 0) *
        shiftedLaurentTerm (h : ℝ) r n₀ a (t - (h : ℕ) * 0) τ) =
    -k / 12 * a (n₀ + t) *
      exp (2 * Real.pi * I *
        (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / ((h : ℝ) : ℂ)) * τ) := by
    simp only [shiftedLaurentTerm_def, shiftedLaurentMode_apply, pow_zero, mul_zero, Nat.sub_zero,
      coeff_zero_formalE2, smul_eq_mul, one_mul]
    ring
  rw [hzero]
  congr 1
  calc
    -k / 12 *
        (∑ m ∈ Icc 1 (t / (h : ℕ)),
          (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
            shiftedLaurentTerm (h : ℝ) r n₀ a (t - (h : ℕ) * m) τ) =
      ∑ m ∈ Icc 1 (t / (h : ℕ)),
        -k / 12 *
          ((coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
            shiftedLaurentTerm (h : ℝ) r n₀ a (t - (h : ℕ) * m) τ) := by
        rw [Finset.mul_sum]
    _ = ∑ m ∈ Icc 1 (t / (h : ℕ)),
        (2 * k * (ArithmeticFunction.sigma 1 m : ℂ) *
          a (n₀ + (t : ℤ) - ((h : ℕ) * m : ℕ))) *
            exp (2 * Real.pi * I *
              (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / ((h : ℝ) : ℂ)) * τ) := by
      apply sum_congr rfl
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      simpa only [mul_assoc] using
        neg_weight_mul_formalE2_mul_shiftedLaurentTerm_of_mem_fiber h k r n₀ a t m hm'.2
          (Nat.ne_of_gt hm'.1) τ
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      simp only [mul_assoc]

/-- At each reindexed output mode, the differentiated term plus its complete finite `E₂` fiber
is exactly the exponential carrying the explicit shifted Serre coefficient. -/
private theorem shiftedLaurentTerm_serreLaurentCoeff_eq_normalizedTerm_add_e2Fiber
    (h : ℕ+) (k r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (t : ℕ) (τ : ℍ) :
    shiftedLaurentTerm (h : ℝ) r n₀ (serreLaurentCoeff h k r n₀ a) t τ =
      (((((n₀ + (t : ℤ)) : ℤ) : ℂ) + r) / ((h : ℝ) : ℂ)) *
          shiftedLaurentTerm (h : ℝ) r n₀ a t τ +
        -k / 12 * (∑ m : Fin (t / (h : ℕ) + 1),
          (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) *
            shiftedLaurentTerm (h : ℝ) r n₀ a (t - (h : ℕ) * m) τ) := by
  rw [neg_weight_mul_e2Fiber_eq_serreLaurentConvolution]
  simp only [shiftedLaurentTerm_def, shiftedLaurentMode_apply]
  rw [serreLaurentCoeff_def]
  have hindex : (n₀ + (t : ℤ) - n₀).toNat = t := by omega
  rw [hindex]
  push_cast
  ring

/-- A uniform summable majorant for the input tail on a neighborhood of `τ` gives the
shifted Laurent expansion of the native Serre derivative at `τ`. -/
theorem hasSum_shiftedLaurentTerm_serreLaurentCoeff (h : ℕ+) (k r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hFmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm (h : ℝ) r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    HasSum (fun t ↦ shiftedLaurentTerm (h : ℝ) r n₀ (serreLaurentCoeff h k r n₀ a) t τ)
      (Derivative.serreDerivative k (shiftedLaurentFunction (h : ℝ) r n₀ a) τ) := by
  have hF : Summable fun j ↦ ‖shiftedLaurentTerm (h : ℝ) r n₀ a j τ‖ :=
    hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ hFmaj j τ hτ
  have hder := hasSum_normalizedDerivOfComplex_shiftedLaurentFunction
    (h : ℝ) r n₀ a hu hU hFmaj τ hτ
  have hprod := hasSum_formalE2_mul_sequence_fiberwise h τ hF
  have hsum := hder.add (hprod.mul_left (-k / 12))
  have hout := HasSum.congr_fun hsum fun t ↦
    shiftedLaurentTerm_serreLaurentCoeff_eq_normalizedTerm_add_e2Fiber h k r n₀ a t τ
  convert hout using 1
  rw [Derivative.serreDerivative_apply]
  simp only [shiftedLaurentFunction_apply, shiftedLaurentSum_apply]
  ring

/-- At a point of an open set with a summable uniform majorant for the input tail, the Serre
derivative evaluates to the shifted Laurent sum of the output coefficients. -/
theorem serreDerivative_shiftedLaurentFunction (h : ℕ+) (k r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm (h : ℝ) r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    Derivative.serreDerivative k (shiftedLaurentFunction (h : ℝ) r n₀ a) τ =
      shiftedLaurentSum (h : ℝ) r n₀ (serreLaurentCoeff h k r n₀ a) τ := by
  rw [shiftedLaurentSum_apply]
  exact (hasSum_shiftedLaurentTerm_serreLaurentCoeff h k r n₀ a hu hU hmaj τ hτ).tsum_eq.symm

end TauCeti
