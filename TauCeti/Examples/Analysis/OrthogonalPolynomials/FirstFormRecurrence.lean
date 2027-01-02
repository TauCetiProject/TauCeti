/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.FirstFormRecurrence
public import TauCeti.Analysis.OrthogonalPolynomials.Gaussian
public import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
public import TauCeti.Analysis.OrthogonalPolynomials.Laguerre
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Analysis.OrthogonalPolynomials.Parity
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality

/-!
# Examples of the first-form recurrence

These examples derive the Legendre, Hermite and Laguerre coefficients from the respective
orthogonality measures. Further examples exhibit the effects of finite support, divergent
moments and zero polynomials.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

/-- Legendre coefficients for the Jacobi system with both parameters zero. Evaluate the
recurrence at `1` and use the squared norms `2 / (2n + 1)` to determine the scale. -/
theorem firstForm_jacobi_zero_zero (n : ℕ) :
    let p := jacobi (0 : ℝ) 0
    let μ := jacobiMeasure 0 0
    firstFormA p n = (2 * n + 1 : ℝ) / (n + 1) ∧
      firstFormB μ p n = 0 ∧ firstFormC μ p (n + 1) = (n + 1 : ℝ) / (n + 2) := by
  intro p μ
  have hp : IsOrthogonal μ p := isOrthogonal_jacobi (by norm_num) (by norm_num)
  have hμ : IsOrthogonalityMeasure μ := isOrthogonalityMeasure_jacobiMeasure
    (by norm_num) (by norm_num)
  have heven : μ.map (fun x ↦ -x) = μ := by
    rw [show μ = _ from jacobiMeasure_zero_zero]
    have h := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg
      (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))
    rw [Measure.map_neg_eq_self, Set.neg_preimage, Set.neg_Ioo, neg_neg] at h
    exact h.symm
  have hB (m : ℕ) : firstFormB μ p m = 0 := by
    rw [firstFormB_eq_neg_firstFormA_mul_recB, hp.recB_eq_zero hμ.integrable_pow heven]
    simp
  have hN (m : ℕ) : normSq μ p m = 2 / (2 * m + 1 : ℝ) := by
    rw [normSq_def, pairing_jacobiMeasure_zero_zero, integral_jacobi_zero_zero_mul_jacobi_zero_zero,
      ite_eq_left rfl]
  have hev (m : ℕ) : (p m).eval 1 = 1 := by
    rw [eval_one_jacobi, zero_add, ← eval_eq_smeval, ascPochhammer_eval_one, Algebra.smul_def]
    simp [m.factorial_ne_zero]
  have hrec (m : ℕ) : 1 = firstFormA p m - firstFormC μ p m := by
    simpa only [hev, hB, mul_one, add_zero] using
      hp.eval_succ_eq_of_lt_encard hμ.integrable_pow (n := m) (by simp [hμ.encard_support]) 1
  have hA (m : ℕ) : firstFormA p m = (2 * m + 1 : ℝ) / (m + 1) := by
    induction m with
    | zero => simpa using (hrec 0).symm
    | succ m ih =>
      have h := hrec (m + 1)
      rw [firstFormC_succ, ih, hN, hN] at h
      push_cast at h ⊢
      field_simp at h ⊢
      linarith
  refine ⟨hA n, hB n, ?_⟩
  have h := hrec (n + 1)
  rw [hA] at h
  push_cast at h
  field_simp at h ⊢
  linarith

/-- The probabilists' Hermite polynomials for the standard Gaussian measure. -/
theorem firstForm_hermite (n : ℕ) :
    let He : ℕ → ℝ[X] := fun k ↦ (hermite k).map (Int.castRingHom ℝ)
    let μ := ProbabilityTheory.gaussianReal 0 1
    firstFormA He n = 1 ∧ firstFormB μ He n = 0 ∧ firstFormC μ He n = n := by
  intro He μ
  have heq : He = monic μ := funext fun m ↦ (monic_gaussianReal m).symm
  rw [heq, firstFormA_monic, firstFormB_monic, firstFormC_monic, alpha_gaussianReal,
    beta_gaussianReal]
  simp

/-- The next-to-leading coefficient, divided by the leading coefficient, of a generalized
Laguerre polynomial. -/
private theorem nextCoeff_div_leadingCoeff_laguerre (α : ℝ) (n : ℕ) :
    (laguerre α n).nextCoeff / (laguerre α n).leadingCoeff = -(n * (n + α)) := by
  cases n with
  | zero => simp [nextCoeff]
  | succ n =>
    rw [nextCoeff_of_natDegree_pos (by rw [natDegree_laguerre]; exact n.succ_pos),
      natDegree_laguerre, Nat.succ_sub_one, coeff_laguerre_of_le_eq_algebraMap_mul_eval α n.le_succ,
      show n.succ - n = 1 by omega, ascPochhammer_one, eval_X, leadingCoeff_laguerre,
      Nat.factorial_succ n, Nat.factorial_one]
    simp only [map_div₀, map_neg, map_pow, map_one, map_natCast, map_add, map_mul, Nat.cast_mul,
      pow_succ, Nat.cast_succ]
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    field_simp
    ring

/-- The ratio of successive Laguerre norms follows from the Gamma recurrence. -/
private theorem normSq_laguerre_succ_div {α : ℝ} (hα : -1 < α) (n : ℕ) :
    normSq (laguerreMeasure α) (laguerre α) (n + 1) /
      normSq (laguerreMeasure α) (laguerre α) n = (n + 1 + α) / (n + 1) := by
  have hx : 0 < (n : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg := (Real.Gamma_pos_of_pos hx).ne'
  have hf := Nat.cast_ne_zero (R := ℝ) |>.mpr n.factorial_ne_zero
  rw [normSq_laguerre hα, normSq_laguerre hα, Nat.cast_add, Nat.cast_one, add_right_comm _ 1 α,
    Real.Gamma_add_one hx.ne', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

/-- DLMF Table 18.9.1 for the actual Laguerre system with weight `x^α exp(-x)`. -/
theorem firstForm_laguerre {α : ℝ} (hα : -1 < α) (n : ℕ) :
    firstFormA (laguerre α) n = -(1 : ℝ) / (n + 1) ∧
      firstFormB (laguerreMeasure α) (laguerre α) n = (2 * n + α + 1) / (n + 1) ∧
      firstFormC (laguerreMeasure α) (laguerre α) (n + 1) = (n + 1 + α) / (n + 2) := by
  have hA (m : ℕ) : firstFormA (laguerre α) m = -(1 : ℝ) / (m + 1) := by
    rw [firstFormA_eq_div, leadingCoeff_laguerre, leadingCoeff_laguerre, pow_succ,
      Nat.factorial_succ]
    simp only [map_div₀, map_neg, map_pow, map_one, map_natCast, map_add, map_mul,
      Nat.cast_mul, Nat.cast_succ]
    have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    field_simp
  have hμ := isOrthogonalityMeasure_laguerreMeasure hα
  refine ⟨hA n, ?_, ?_⟩
  · rw [firstFormB_eq_neg_firstFormA_mul_recB, hA, recB_eq_coeff hμ.integrable_pow
      (isOrthogonal_laguerre hα) (by simp [hμ.encard_support]),
      nextCoeff_div_leadingCoeff_laguerre, nextCoeff_div_leadingCoeff_laguerre]
    push_cast
    ring
  · rw [firstFormC_succ, hA, hA, normSq_laguerre_succ_div hα]
    push_cast
    field_simp
    ring

/-- At `α = 1/2`, the values `A_1, B_1, C_1` are `-1/2, 7/4, 3/4`. -/
example :
    firstFormA (laguerre (1 / 2 : ℝ)) 1 = -(1 / 2) ∧
      firstFormB (laguerreMeasure (1 / 2)) (laguerre (1 / 2)) 1 = 7 / 4 ∧
      firstFormC (laguerreMeasure (1 / 2)) (laguerre (1 / 2)) 1 = 3 / 4 ∧
      firstFormB (laguerreMeasure (1 / 2)) (laguerre (1 / 2)) 1 ≠ -(7 / 4) := by
  have h := firstForm_laguerre (α := 1 / 2) (by norm_num)
  rw [(h 1).1, (h 1).2.1, (h 0).2.2]
  norm_num

/-- Helper for the two-point check `μ = δ_0 + δ_1`: `h_0 = 2`, `α_0 = 1/2`, `β_1 = 1/4`. -/
private theorem dirac_zero_add_one_constants :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    normSq μ (monic μ) 0 = 2 ∧ alpha μ 0 = 1 / 2 ∧ beta μ 1 = 1 / 4 := by
  intro μ
  have hint (f : ℝ → ℝ) : ∫ x, f x ∂μ = f 0 + f 1 := by
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
  have h0 : normSq μ (monic μ) 0 = 2 := by
    rw [normSq_def, pairing_def, hint]; simp; norm_num
  have hα0 : alpha μ 0 = 1 / 2 := by
    rw [alpha_def, normSqX_def, h0, hint]; simp
  have h1 : normSq μ (monic μ) 1 = 1 / 2 := by
    rw [normSq_def, monic_one_eq_X_sub_C_alpha, hα0, pairing_def, hint]; simp; norm_num
  exact ⟨h0, hα0, by rw [beta_succ, h1, h0]; norm_num⟩

/-- Two-point measure `μ = δ_0 + δ_1`: checks for the monic system (`k_n = 1`), the orthonormal
system (`h_n = 1`), and sign-flip invariance of `A_0 A_1 C_1` when `p_2` is negated (making
`C_1 < 0` while `A_0 A_1 C_1 > 0`). -/
example :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let q : ℕ → ℝ[X] := fun n ↦ C (if n = 2 then (-1 : ℝ) else 1) * monic μ n
    firstFormA (monic μ) 0 = 1 ∧ firstFormB μ (monic μ) 0 = -(1 / 2) ∧
      firstFormC μ (monic μ) 1 = 1 / 4 ∧
      firstFormA (orthonormal μ) 0 = 2 ∧ firstFormB μ (orthonormal μ) 0 = -1 ∧
      firstFormC μ q 1 = -(1 / 4) ∧
      0 < firstFormA q 0 * firstFormA q 1 * firstFormC μ q 1 := by
  intro μ q
  obtain ⟨_, hα0, hβ1⟩ := dirac_zero_add_one_constants
  have hsq : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAq0 : firstFormA q 0 = 1 := by simp [q, firstFormA_C_mul]
  have hAq1 : firstFormA q 1 = -1 := by simp [q, firstFormA_C_mul]
  have hCq1 : firstFormC μ q 1 = -(1 / 4) := by
    rw [firstFormC_C_mul_succ (d := fun n ↦ if n = 2 then (-1 : ℝ) else 1) (n := 0) (by norm_num),
      firstFormC_monic, hβ1]
    norm_num
  refine ⟨firstFormA_monic μ 0, by rw [firstFormB_monic, hα0],
    by rw [firstFormC_monic, hβ1], by rw [firstFormA_orthonormal, hβ1, hsq]; norm_num,
    by rw [firstFormB_orthonormal, hα0, hβ1, hsq]; norm_num, hCq1,
    by rw [hAq0, hAq1, hCq1]; norm_num⟩

/-- Sharpness of `p (n + 1) ≠ 0` in `recC_eq_firstFormC_div_firstFormA`, `p (n + 2) ≠ 0` in
`firstFormA_mul_firstFormA_mul_firstFormC_pos`, and `d (n + 1) ≠ 0` in `firstFormC_C_mul_succ`
on `μ = δ_0 + δ_1`. -/
example :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let d : ℕ → ℝ := fun n ↦ if n = 1 then 0 else 1
    let p : ℕ → ℝ[X] := fun n ↦ if n < 2 then monic μ n else 0
    recC μ p 1 ≠ firstFormC μ p 1 / firstFormA p 1 ∧
      ¬(0 < firstFormA p 0 * firstFormA p 1 * firstFormC μ p 1) ∧
      firstFormC μ (fun k ↦ C (d k) * monic μ k) 1 ≠
        d 2 / d 0 * firstFormC μ (monic μ) 1 := by
  intro μ d p
  obtain ⟨_, _, hβ1⟩ := dirac_zero_add_one_constants
  have hA1 : firstFormA p 1 = 0 := by rw [firstFormA_eq_zero_iff]; right; simp [p]
  have hC1 : firstFormC μ p 1 = 0 := by rw [firstFormC_def, ← firstFormA_def, hA1, zero_mul]
  have hc1 : recC μ p 1 = 1 / 4 := by
    have hp0 : p 0 = monic μ 0 := by simp [p]
    have hp1 : p 1 = monic μ 1 := by simp [p]
    have hrecA0 : recA p 0 = 1 := by rw [recA_def, hp0, hp1, ← recA_def, recA_monic]
    rw [recC_succ, hrecA0, one_mul, normSq_def, normSq_def, hp0, hp1, ← normSq_def, ← normSq_def,
      ← beta_succ, hβ1]
  refine ⟨by rw [hc1, hC1, hA1]; norm_num, by rw [hA1, hC1]; norm_num, ?_⟩
  have hCd : firstFormC μ (fun k ↦ C (d k) * monic μ k) 1 = 0 := by
    rw [firstFormC_succ, firstFormA_C_mul]
    simp [d]
  rw [hCd, firstFormC_monic, hβ1]
  simp [d]

/-- Helper for the `δ_0` sharpness check: `p_0 = 1`, `p_1 = X`, `p_{k+2} = X^{k+2} + X` is a monic
orthogonal system for `δ_0`. -/
private theorem isOrthogonal_dirac_zero_perturbed :
    let p : ℕ → ℝ[X] := fun n ↦ match n with | 0 => 1 | 1 => X | k + 2 => X ^ (k + 2) + X
    (∀ n, (p n).Monic) ∧ IsOrthogonal (Measure.dirac (0 : ℝ)) p := by
  intro p
  have hmon (n : ℕ) : (p n).Monic ∧ (p n).natDegree = n := by
    match n with
    | 0 => exact ⟨Polynomial.monic_one, natDegree_one⟩
    | 1 => exact ⟨monic_X, natDegree_X⟩
    | k + 2 =>
      have hlt : (X : ℝ[X]).natDegree < k + 2 := by rw [natDegree_X]; omega
      have h := (isMonicOfDegree_X_pow ℝ (k + 2)).add_right hlt
      exact ⟨h.monic, h.natDegree_eq⟩
  have hev (n : ℕ) (hn : n ≠ 0) : (p n).eval 0 = 0 := by
    cases n with
    | zero => exact (hn rfl).elim
    | succ k => cases k <;> simp [p]
  refine ⟨fun n ↦ (hmon n).left, fun n ↦ (hmon n).right, fun n ↦ (hmon n).left.ne_zero,
    fun m n hmn ↦ ?_⟩
  rw [pairing_def, integral_dirac]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hev n hmn.symm]
  · simp [hev m hm]

/-- Sharpness of `(n : ℕ∞) < μ.support.encard` in `IsOrthogonal.succ_eq_of_lt_encard`,
`firstFormB_eq_coeff`, and `firstFormA_mul_firstFormA_mul_firstFormC_pos`, and of
`(n : ℕ∞) ≤ μ.support.encard` in `IsOrthogonal.eq_C_leadingCoeff_mul_monicThreeTerm_firstForm`:
for `μ = δ_0` (support of cardinality `1`) and `p_0 = 1`, `p_1 = X`, `p_{n+2} = X^{n+2} + X`,
all four conclusions fail past the support cardinality. -/
example :
    let μ : Measure ℝ := Measure.dirac 0
    let p : ℕ → ℝ[X] := fun n ↦ match n with | 0 => 1 | 1 => X | k + 2 => X ^ (k + 2) + X
    IsOrthogonal μ p ∧
      p 2 ≠ (C (firstFormA p 1) * X + C (firstFormB μ p 1)) * p 1 -
        C (firstFormC μ p 1) * p 0 ∧
      firstFormB μ p 1 ≠
        ((p 2).nextCoeff / (p 2).leadingCoeff - (p 1).nextCoeff / (p 1).leadingCoeff) *
          firstFormA p 1 ∧
      ¬(0 < firstFormA p 0 * firstFormA p 1 * firstFormC μ p 1) ∧
      p 2 ≠ C (p 2).leadingCoeff *
        monicThreeTerm (fun k ↦ -(firstFormB μ p k / firstFormA p k))
          (fun k ↦ firstFormC μ p k / (firstFormA p (k - 1) * firstFormA p k)) 2 := by
  intro μ p
  obtain ⟨hmon, hp⟩ := isOrthogonal_dirac_zero_perturbed
  have hA (n : ℕ) : firstFormA p n = 1 := (forall_monic_iff_firstForm.1 hmon).right n
  have hN1 : normSq μ p 1 = 0 := by simp [μ, p, normSq_def, pairing_def]
  have hB0 : firstFormB μ p 0 = 0 := by simp [μ, p, firstFormB_eq_neg_normSqX_div, normSqX_def]
  have hB1 : firstFormB μ p 1 = 0 := by simp [firstFormB_eq_neg_normSqX_div, hN1]
  have hC1 : firstFormC μ p 1 = 0 := by simp [firstFormC_succ, hN1]
  refine ⟨hp, ?_, ?_, by rw [hA 0, hA 1, hC1]; norm_num, ?_⟩
  · intro h; have hc := congrArg (fun q : ℝ[X] ↦ q.coeff 1) h; rw [hA 1, hB1, hC1] at hc
    simp [p] at hc
  · rw [hB1, hp.nextCoeff_succ 1, hp.nextCoeff_succ 0, (hmon 2).leadingCoeff, (hmon 1).leadingCoeff,
      hA 1]
    simp [coeff_X]
  · intro h; have hc := congrArg (fun q : ℝ[X] ↦ q.coeff 1) h
    rw [monicThreeTerm_two, (hmon 2).leadingCoeff, hA 0, hA 1, hB0, hB1, hC1] at hc
    simp [p] at hc

/-- Integration against `⊤ • δ_0 + δ_1`: functions nonzero at `0` have Bochner integral `0`,
while functions vanishing at `0` integrate to `f 1`. -/
private theorem integral_top_dirac_zero_add_one (f : ℝ → ℝ) :
    ∫ x, f x ∂((⊤ : ENNReal) • Measure.dirac 0 + Measure.dirac 1) =
      if f 0 = 0 then f 1 else 0 := by
  set μ : Measure ℝ := (⊤ : ENNReal) • Measure.dirac 0 + Measure.dirac 1
  split_ifs with hf0
  · have hae : f =ᵐ[(⊤ : ENNReal) • Measure.dirac (0 : ℝ)] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      simp [hf0]
    have h0 : Integrable f ((⊤ : ENNReal) • Measure.dirac (0 : ℝ)) :=
      (integrable_zero _ _ _).congr hae.symm
    rw [integral_add_measure h0 (integrable_dirac (by simp)), integral_congr_ae hae]
    simp only [Pi.zero_apply, integral_zero, zero_add, integral_dirac]
  · refine integral_undef fun hint ↦ ?_
    have hfin := hint.hasFiniteIntegral
    dsimp only [HasFiniteIntegral] at hfin
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      ENNReal.top_mul (by simp [hf0]), top_add] at hfin
    exact hfin.ne rfl

/-- Sharpness of the finite-moment hypothesis in
`IsOrthogonal.alpha_eq_neg_firstFormB_div_firstFormA` and
`IsOrthogonal.firstFormB_eq_neg_firstFormA_mul_alpha`: for `μ = ⊤ • δ_0 + δ_1` and the
orthogonal system `p_0 = 1`, `p_1 = X - 1`, `p_{k+2} = X^{k+2} - X`, we have `α_1 = 1` while
`-B_1 / A_1 = 0`. -/
example :
    let μ : Measure ℝ := (⊤ : ENNReal) • Measure.dirac 0 + Measure.dirac 1
    let p : ℕ → ℝ[X] := fun n ↦ match n with | 0 => 1 | 1 => X - 1 | k + 2 => X ^ (k + 2) - X
    IsOrthogonal μ p ∧ alpha μ 1 = 1 ∧ firstFormB μ p 1 = 0 ∧
      alpha μ 1 ≠ -(firstFormB μ p 1 / firstFormA p 1) := by
  intro μ p
  have hdeg (n : ℕ) : (p n).Monic ∧ (p n).natDegree = n := by
    match n with
    | 0 => exact ⟨Polynomial.monic_one, natDegree_one⟩
    | 1 => exact ⟨monic_X_sub_C 1, natDegree_X_sub_C 1⟩
    | k + 2 =>
      have hlt : (X : ℝ[X]).natDegree < k + 2 := by rw [natDegree_X]; omega
      have h := (isMonicOfDegree_X_pow ℝ (k + 2)).sub hlt
      exact ⟨h.monic, h.natDegree_eq⟩
  have hp : IsOrthogonal μ p := ⟨fun n ↦ (hdeg n).right, fun n ↦ (hdeg n).left.ne_zero,
    fun m n hmn ↦ by
      rw [pairing_def, integral_top_dirac_zero_add_one]
      match m, n with
      | 0, 1 | 1, 0 | 0, k + 2 | k + 2, 0 | 1, k + 2 | k + 2, 1 | j + 2, k + 2 => simp [p]⟩
  have hm1 : monic μ 1 = X := by
    rw [monic_one, show μ.real Set.univ = 0 by simp [μ, Measure.real], div_zero, C_0, sub_zero]
  have hα1 : alpha μ 1 = 1 := by
    rw [alpha_def, normSqX_def, normSq_def, pairing_def, hm1, integral_top_dirac_zero_add_one,
      integral_top_dirac_zero_add_one]
    simp
  have hB1 : firstFormB μ p 1 = 0 := by
    rw [firstFormB_eq_neg_normSqX_div, normSq_def, pairing_def, integral_top_dirac_zero_add_one]
    simp [p]
  exact ⟨hp, hα1, hB1, by rw [hα1, hB1]; simp⟩

/-- Necessity of `p (n + 1) ≠ 0` in `recB_eq_neg_firstFormB_div_firstFormA` and of
nonvanishing in `forall_normSq_eq_one_iff_firstForm`. For `μ = δ_1`, `p_0 = 1`, `p_{n+1} = 0`,
`b_0 = 1 ≠ 0 = -B_0 / A_0`, and `h_0 = 1` with `C_{n+1} = A_{n+1} / A_n` for all `n`, yet
`h_1 = 0 ≠ 1`. -/
example :
    let μ : Measure ℝ := Measure.dirac 1
    let p : ℕ → ℝ[X] := fun n ↦ if n = 0 then 1 else 0
    recB μ p 0 ≠ -(firstFormB μ p 0 / firstFormA p 0) ∧
      normSq μ p 0 = 1 ∧
      (∀ n, firstFormC μ p (n + 1) = firstFormA p (n + 1) / firstFormA p n) ∧
      normSq μ p 1 ≠ 1 := by
  intro μ p
  have hA (n : ℕ) : firstFormA p n = 0 := by
    rw [firstFormA_eq_zero_iff]; right; simp [p]
  refine ⟨?_, by simp [μ, p, normSq_def, pairing_def],
    fun n ↦ by simp [firstFormC_succ, hA], by simp [μ, p, normSq_def, pairing_def]⟩
  simp [μ, p, recB_def, normSqX_def, normSq_def, pairing_def, hA]

end TauCeti.OrthogonalPolynomials
