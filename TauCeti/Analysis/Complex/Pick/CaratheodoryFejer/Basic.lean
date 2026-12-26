/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Complex.Pick.InverseStep
public import TauCeti.LinearAlgebra.Matrix.PosDef.MoebiusCongruence
public import TauCeti.RingTheory.PowerSeries.Matrix.Toeplitz
import TauCeti.Analysis.RCLike.UnitBall

/-!
# The Carathéodory–Fejér problem for Schur functions

Which beginnings `c₀ + c₁ z + ⋯ + cₙ zⁿ` of a Taylor series at the origin belong to a Schur
function? Schur's answer: exactly those whose lower triangular Toeplitz matrix
`T = coeffToeplitz c n` is a contraction, that is, `1 - Tᴴ * T` is positive semidefinite
(`TauCeti.exists_isSchurFunction_taylorCoeff_iff`).

The proof runs the Schur algorithm on Taylor series. If `f = schurUnstep γ g`, then
`f * (1 + conj γ z g) = γ + z g`, so the Taylor series satisfy the same identity
(`TauCeti.taylorSeries_schurUnstep_mul`), and so do their Toeplitz matrices, which multiply as
truncated power series. For `T (1 + conj γ X) = γ + X` with `‖γ‖ < 1`, the Möbius identity
`(1 + conj γ X)ᴴ (1 - Tᴴ T) (1 + conj γ X) = (1 - ‖γ‖²) (1 - Xᴴ X)` shows that `1 - Tᴴ * T` and
`1 - Xᴴ * X` are positive semidefinite together
(`TauCeti.posSemidef_one_sub_conjTranspose_mul_self_iff_of_mul_eq`), and positive definite
together. For `X` the matrix of `z g`, the latter reduces to the criterion for `g` one order lower
(`TauCeti.posSemidef_one_sub_coeffToeplitzRingHom_iff_of_mul_eq`,
`TauCeti.posDef_one_sub_coeffToeplitzRingHom_iff_of_mul_eq`). When `‖c₀‖ = 1`, the first
diagonal entry `1 - ‖c₀‖² - ⋯ - ‖cₙ‖²` of `1 - Tᴴ * T` forces `c₁ = ⋯ = cₙ = 0`, the data of the
constant `c₀`, and a Schur function of modulus one at the origin is constant.

The same induction decides when the problem has at most one solution
(`TauCeti.taylorCoeff_interpolant_unique_iff_not_posDef`): exactly when `1 - Tᴴ * T` is not
positive definite. This includes data with no solution at all, where `1 - Tᴴ * T` is not even
positive semidefinite (`TauCeti.exists_isSchurFunction_taylorCoeff_iff`). When `‖c₀‖ < 1`, the
identity `F * (1 + conj γ X G) = γ + X G` determines the coefficients of `G` up to order `n - 1`
from those of `F` up to order `n`
(`TauCeti.coeffToeplitzRingHom_X_mul_eq_of_mul_eq`), so the Schur step and the inverse Schur step,
which is injective on the disc, match the solutions for `c` with those for the coefficients of
`G`. At `n = 0` every Schur function may serve as the Schur step, giving two different solutions.
When `‖c₀‖ ≥ 1`, any solution is the constant `c₀`, so there is at most one; the top left entry
`1 - ‖c₀‖² - ⋯ - ‖cₙ‖²` of `1 - Tᴴ * T` is then not positive, and if `1 - Tᴴ * T` is positive
semidefinite it is `0`.

## Main results

* `TauCeti.taylorSeries_schurUnstep_mul`: the Taylor series identity of the inverse Schur step.
* `TauCeti.exists_mul_eq_of_norm_constantCoeff_lt_one`: the Schur step of a power series.
* `TauCeti.posSemidef_one_sub_coeffToeplitzRingHom_iff_of_mul_eq`,
  `TauCeti.posDef_one_sub_coeffToeplitzRingHom_iff_of_mul_eq`: the Schur step preserves the
  criterion, and its strict form.
* `TauCeti.coeffToeplitzRingHom_taylorSeries_schurUnstep`: the inverse Schur step carries
  approximate solutions to approximate solutions.
* `TauCeti.sum_norm_sq_le_one_of_posSemidef_one_sub_coeffToeplitz`: if `1 - Tᴴ * T` is positive
  semidefinite, then `‖c₀‖² + ⋯ + ‖cₙ‖² ≤ 1`.
* `TauCeti.norm_constantCoeff_lt_one_or_of_posSemidef`: the case split of the Schur algorithm. If
  `1 - Tᴴ * T` is positive semidefinite for the Toeplitz matrix `T` of `F`, then either
  `‖F₀‖ < 1`, or `‖F₀‖ = 1` and `F` agrees with the constant `F₀` up to order `n`.
* `TauCeti.exists_isSchurFunction_coeff_taylorSeries_iff`: the criterion for the coefficients of
  a power series.
* `TauCeti.exists_isSchurFunction_taylorCoeff_iff`: the criterion for prescribed Taylor
  coefficients `iteratedDeriv k f 0 / k! = c k`, `k ≤ n`.
* `TauCeti.coeff_taylorSeries_interpolant_unique_iff_not_posDef`,
  `TauCeti.taylorCoeff_interpolant_unique_iff_not_posDef`: any two solutions agree on the open
  unit disc if and only if `1 - Tᴴ * T` is not positive definite.

## References

* D. Sarason, *Generalized interpolation in H∞*, Trans. Amer. Math. Soc. 127 (1967), 179–203,
  §3, p. 186: the problem, due to Carathéodory and Fejér (1911) and to Schur (1917–1918), and
  its solution for bounded functions in operator form; §5, Corollary, p. 189: uniqueness of the
  solution when the matrix is singular.
* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), the Schur algorithm (3.1), p. 7.
-/

public section

open Filter Matrix Metric PowerSeries Set Topology
open scoped ComplexOrder Nat

namespace TauCeti

/-! ### The Taylor series of the inverse Schur step -/

/-- **Taylor series of the inverse Schur step.** For `g` analytic at `0`, the inverse Schur step
`f = schurUnstep γ g` satisfies `f * (1 + conj γ z g) = γ + z g` near `0`, and so its Taylor
series `F` and the Taylor series `G` of `g` satisfy `F * (1 + conj γ X G) = γ + X G`. -/
theorem taylorSeries_schurUnstep_mul (γ : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    taylorSeries (schurUnstep γ g) 0 * (1 + C (starRingEnd ℂ γ) * X * taylorSeries g 0) =
      C γ + X * taylorSeries g 0 := by
  have hD : AnalyticAt ℂ (fun z ↦ 1 + starRingEnd ℂ γ * z * g z) 0 := by fun_prop
  have hN : AnalyticAt ℂ (fun z ↦ γ + z * g z) 0 := by fun_prop
  have hD₀ : (fun z ↦ 1 + starRingEnd ℂ γ * z * g z) 0 ≠ 0 := by simp
  have hf : AnalyticAt ℂ (schurUnstep γ g) 0 :=
    (hN.div hD hD₀).congr (.of_forall fun z ↦ (schurUnstep_apply γ g z).symm)
  have hev : schurUnstep γ g * (fun z ↦ 1 + starRingEnd ℂ γ * z * g z) =ᶠ[𝓝 0]
      fun z ↦ γ + z * g z := by
    filter_upwards [hD.continuousAt.eventually_ne hD₀] with z hz
    rw [Pi.mul_apply, schurUnstep_apply, div_mul_cancel₀ _ hz]
  have hDs : taylorSeries (fun z ↦ 1 + starRingEnd ℂ γ * z * g z) 0 =
      1 + C (starRingEnd ℂ γ) * X * taylorSeries g 0 := by
    -- `taylorSeries_add` and `taylorSeries_mul` take pointwise sums and products of functions,
    -- so first write the denominator as one.
    rw [show (fun z ↦ 1 + starRingEnd ℂ γ * z * g z) =
        (fun _ ↦ (1 : ℂ)) + ((fun _ ↦ starRingEnd ℂ γ) * fun z ↦ z) * g by
          ext; simp only [Pi.add_apply, Pi.mul_apply],
      taylorSeries_add analyticAt_const (by fun_prop),
      taylorSeries_mul (by fun_prop) hg, taylorSeries_mul analyticAt_const (by fun_prop),
      taylorSeries_const, taylorSeries_const, taylorSeries_id, map_one]
  have hNs : taylorSeries (fun z ↦ γ + z * g z) 0 = C γ + X * taylorSeries g 0 := by
    -- As for `hDs`, write the numerator as a pointwise sum and product of functions.
    rw [show (fun z ↦ γ + z * g z) = (fun _ ↦ γ) + (fun z ↦ z) * g by
          ext; simp only [Pi.add_apply, Pi.mul_apply],
      taylorSeries_add analyticAt_const (by fun_prop), taylorSeries_mul (by fun_prop) hg,
      taylorSeries_const, taylorSeries_id]
  rw [← hDs, ← hNs, ← taylorSeries_mul hf hD, taylorSeries_congr hev]

/-- A Schur function `f` with `‖f 0‖ < 1` and its Schur step `g` have Taylor series `F` and `G`
with `F * (1 + conj (f 0) X G) = f 0 + X G`. -/
theorem IsSchurFunction.taylorSeries_mul_eq_of_norm_apply_zero_lt_one {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (h₀ : ‖f 0‖ < 1) :
    taylorSeries f 0 * (1 + C (starRingEnd ℂ (f 0)) * X * taylorSeries (TauCeti.schurStep f) 0) =
      C (f 0) + X * taylorSeries (TauCeti.schurStep f) 0 := by
  have hev : TauCeti.schurUnstep (f 0) (TauCeti.schurStep f) =ᶠ[𝓝 0] f :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) (eqOn_schurUnstep_schurStep hf.mapsTo h₀)
  rw [← taylorSeries_congr hev]
  exact taylorSeries_schurUnstep_mul _ (hf.schurStep.analyticAt (mem_ball_self one_pos))

/-! ### The coefficient criterion -/

/-- The first diagonal entry of `1 - Tᴴ * T` for the Toeplitz matrix `T` of `c 0, …, c n` is
`1 - ‖c 0‖² - ⋯ - ‖c n‖²`; so if `1 - Tᴴ * T` is positive semidefinite, then
`‖c 0‖² + ⋯ + ‖c n‖² ≤ 1`. -/
theorem sum_norm_sq_le_one_of_posSemidef_one_sub_coeffToeplitz {c : ℕ → ℂ} {n : ℕ}
    (h : (1 - (coeffToeplitz c n)ᴴ * coeffToeplitz c n).PosSemidef) :
    ∑ k ∈ Finset.range (n + 1), ‖c k‖ ^ 2 ≤ 1 := by
  have hd := h.diag_nonneg (i := 0)
  have hentry : (1 - (coeffToeplitz c n)ᴴ * coeffToeplitz c n) 0 0 =
      ((1 - ∑ k ∈ Finset.range (n + 1), ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.conjTranspose_apply, coeffToeplitz_apply_zero, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((‖c k‖ : ℂ) ^ 2)) (n + 1)]
  rw [hentry, Complex.zero_le_real] at hd
  linarith

/-- If `1 - Tᴴ * T` is positive semidefinite for the Toeplitz matrix `T` of `F`, then either
`‖F₀‖ < 1`, or `‖F₀‖ = 1` and `F` agrees with the constant `F₀` up to order `n`. -/
theorem norm_constantCoeff_lt_one_or_of_posSemidef {F : ℂ⟦X⟧} {n : ℕ}
    (h : (1 - (coeffToeplitzRingHom ℂ n F)ᴴ * coeffToeplitzRingHom ℂ n F).PosSemidef) :
    ‖constantCoeff F‖ < 1 ∨
      ‖constantCoeff F‖ = 1 ∧ ∀ k ≤ n, coeff k F = coeff k (C (constantCoeff F)) := by
  have hsum := sum_norm_sq_le_one_of_posSemidef_one_sub_coeffToeplitz
    (by rwa [← coeffToeplitzRingHom_apply])
  rw [Finset.sum_range_succ', coeff_zero_eq_constantCoeff_apply] at hsum
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, ‖coeff (k + 1) F‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hγ : ‖constantCoeff F‖ ≤ 1 := by nlinarith [norm_nonneg (constantCoeff F)]
  refine hγ.lt_or_eq.imp_right fun hγ ↦ ⟨hγ, fun k hk ↦ ?_⟩
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
    (by nlinarith : ∑ k ∈ Finset.range n, ‖coeff (k + 1) F‖ ^ 2 = 0)
  rcases k with _ | k
  · simp
  · simpa [coeff_C] using hzero k (Finset.mem_range.mpr (by omega))

/-- Positive semidefiniteness of `1 - Tᴴ * T` survives the Schur step: if
`F * (1 + conj γ X G) = γ + X G` with `‖γ‖ < 1`, the criterion for `F` at order `n` is the
criterion for `X * G` at order `n`. -/
theorem posSemidef_one_sub_coeffToeplitzRingHom_iff_of_mul_eq {F G : ℂ⟦X⟧} {γ : ℂ}
    (hγ : ‖γ‖ < 1) (h : F * (1 + C (starRingEnd ℂ γ) * X * G) = C γ + X * G) (n : ℕ) :
    (1 - (coeffToeplitzRingHom ℂ n F)ᴴ * coeffToeplitzRingHom ℂ n F).PosSemidef ↔
      (1 - (coeffToeplitzRingHom ℂ n (X * G))ᴴ * coeffToeplitzRingHom ℂ n (X * G)).PosSemidef :=
  posSemidef_one_sub_conjTranspose_mul_self_iff_of_mul_eq hγ
    (coeffToeplitzRingHom_mul_one_add_smul_of_mul_eq n h)

/-- Positive definiteness of `1 - Tᴴ * T` survives the Schur step: if
`F * (1 + conj γ X G) = γ + X G` with `‖γ‖ < 1`, the strict criterion for `F` at order `n` is the
strict criterion for `X * G` at order `n`. -/
theorem posDef_one_sub_coeffToeplitzRingHom_iff_of_mul_eq {F G : ℂ⟦X⟧} {γ : ℂ}
    (hγ : ‖γ‖ < 1) (h : F * (1 + C (starRingEnd ℂ γ) * X * G) = C γ + X * G) (n : ℕ) :
    (1 - (coeffToeplitzRingHom ℂ n F)ᴴ * coeffToeplitzRingHom ℂ n F).PosDef ↔
      (1 - (coeffToeplitzRingHom ℂ n (X * G))ᴴ * coeffToeplitzRingHom ℂ n (X * G)).PosDef :=
  posDef_one_sub_conjTranspose_mul_self_iff_of_mul_eq hγ
    (coeffToeplitzRingHom_mul_one_add_smul_of_mul_eq n h)

/-- The power series `G` of the Schur step: for `‖constantCoeff F‖ < 1`, the series `G` with
`X * G = (F - γ) / (1 - conj γ F)` satisfies `F * (1 + conj γ X G) = γ + X G`. -/
theorem exists_mul_eq_of_norm_constantCoeff_lt_one {F : ℂ⟦X⟧}
    (hF : ‖constantCoeff F‖ < 1) :
    ∃ G : ℂ⟦X⟧, F * (1 + C (starRingEnd ℂ (constantCoeff F)) * X * G) =
      C (constantCoeff F) + X * G := by
  set γ := constantCoeff F
  have hD : constantCoeff (1 - C (starRingEnd ℂ γ) * F) ≠ 0 := by
    rw [map_sub, map_one, map_mul, constantCoeff_C]
    exact RCLike.one_sub_conj_mul_self_ne_zero_of_norm_lt_one hF
  set H := (F - C γ) * (1 - C (starRingEnd ℂ γ) * F)⁻¹
  have hH : constantCoeff H = 0 := by simp [H, γ]
  refine ⟨mk fun k ↦ coeff (k + 1) H, ?_⟩
  have hXG : X * mk (fun k ↦ coeff (k + 1) H) = H := by
    conv_rhs => rw [eq_X_mul_shift_add_const H, hH, map_zero, add_zero]
  have hHD : H * (1 - C (starRingEnd ℂ γ) * F) = F - C γ := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]
  rw [mul_assoc (C _), hXG]
  linear_combination -hHD

/-- The Taylor coefficients of a Schur function satisfy the Carathéodory–Fejér criterion. -/
private theorem IsSchurFunction.posSemidef_one_sub_coeffToeplitz {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (n : ℕ) :
    (1 - (coeffToeplitzRingHom ℂ n (taylorSeries f 0))ᴴ *
      coeffToeplitzRingHom ℂ n (taylorSeries f 0)).PosSemidef := by
  induction n generalizing f with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    rcases (hf.norm_apply_le_one (mem_ball_self one_pos)).lt_or_eq with h₀ | h₀
    swap
    · -- A Schur function of modulus one at the origin is a constant of modulus one.
      have hev : f =ᶠ[𝓝 0] fun _ ↦ f 0 := Filter.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)
        (hf.eqOn_const_of_norm_apply_zero_eq_one h₀)
      have h₁ : star (f 0) * f 0 = 1 := by
        rw [Complex.star_def, Complex.conj_mul', h₀]
        simp
      rw [taylorSeries_congr hev, taylorSeries_const,
        one_sub_conjTranspose_mul_self_coeffToeplitzRingHom_C_eq_zero h₁]
      exact PosSemidef.zero
    rw [posSemidef_one_sub_coeffToeplitzRingHom_iff_of_mul_eq h₀
      (hf.taylorSeries_mul_eq_of_norm_apply_zero_lt_one h₀)]
  · simpa using PosSemidef.one
  · rw [posSemidef_one_sub_coeffToeplitzRingHom_X_mul_iff]
    exact ih hf.schurStep

/-- The inverse Schur step carries approximate solutions to approximate solutions: if
`F * (1 + conj γ X G) = γ + X G` and the Taylor series of `g` agrees with `G` up to order `m`,
then the Taylor series of `schurUnstep γ g` agrees with `F` up to order `m + 1`. -/
theorem coeffToeplitzRingHom_taylorSeries_schurUnstep {F G : ℂ⟦X⟧} {γ : ℂ}
    (hG : F * (1 + C (starRingEnd ℂ γ) * X * G) = C γ + X * G) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) {m : ℕ}
    (hgG : coeffToeplitzRingHom ℂ m (taylorSeries g 0) = coeffToeplitzRingHom ℂ m G) :
    coeffToeplitzRingHom ℂ (m + 1) (taylorSeries (schurUnstep γ g) 0) =
      coeffToeplitzRingHom ℂ (m + 1) F := by
  -- Both Toeplitz matrices `T` satisfy `T * (1 + conj γ M) = γ + M`, with `M` the matrix of
  -- `X * G`, and the factor `1 + conj γ M` is invertible.
  have hXG : coeffToeplitzRingHom ℂ (m + 1) (X * taylorSeries g 0) =
      coeffToeplitzRingHom ℂ (m + 1) (X * G) := coeffToeplitzRingHom_X_mul_inj.mpr hgG
  have h := coeffToeplitzRingHom_mul_one_add_smul_of_mul_eq (m + 1)
    (taylorSeries_schurUnstep_mul γ hg)
  rw [hXG, ← coeffToeplitzRingHom_mul_one_add_smul_of_mul_eq (m + 1) hG] at h
  have hunit : IsUnit (1 + starRingEnd ℂ γ • coeffToeplitzRingHom ℂ (m + 1) (X * G)) := by
    rw [← coeffToeplitzRingHom_C_mul, ← map_one (coeffToeplitzRingHom ℂ (m + 1)), ← map_add]
    refine IsUnit.map _ (isUnit_iff_constantCoeff.mpr ?_)
    simp
  exact hunit.mul_left_inj.mp h

/-- Every finite section of a power series satisfying the Carathéodory–Fejér criterion is that
of a Schur function. -/
private theorem exists_isSchurFunction_of_posSemidef_one_sub_coeffToeplitz {F : ℂ⟦X⟧} {n : ℕ}
    (h : (1 - (coeffToeplitzRingHom ℂ n F)ᴴ * coeffToeplitzRingHom ℂ n F).PosSemidef) :
    ∃ f, IsSchurFunction f ∧ ∀ k ≤ n, coeff k (taylorSeries f 0) = coeff k F := by
  -- The constant `F₀` is a solution when it has modulus at most one and `F` agrees with it.
  have hconst : ∀ {F : ℂ⟦X⟧} {n : ℕ}, ‖constantCoeff F‖ ≤ 1 →
      (∀ k ≤ n, coeff k F = coeff k (C (constantCoeff F))) →
      ∃ f, IsSchurFunction f ∧ ∀ k ≤ n, coeff k (taylorSeries f 0) = coeff k F :=
    fun {F} {_} h₁ h₂ ↦ ⟨fun _ ↦ constantCoeff F, IsSchurFunction.const h₁, fun k hk ↦ by
      rw [taylorSeries_const, h₂ k hk]⟩
  induction n generalizing F with
  | zero =>
    refine hconst ((norm_constantCoeff_lt_one_or_of_posSemidef h).elim le_of_lt fun h ↦ h.1.le)
      fun k hk ↦ ?_
    rw [Nat.le_zero.mp hk]
    simp
  | succ m ih =>
    rcases norm_constantCoeff_lt_one_or_of_posSemidef h with hγ | ⟨hγ, hk⟩
    · obtain ⟨G, hG⟩ := exists_mul_eq_of_norm_constantCoeff_lt_one hγ
      rw [posSemidef_one_sub_coeffToeplitzRingHom_iff_of_mul_eq hγ hG,
        posSemidef_one_sub_coeffToeplitzRingHom_X_mul_iff] at h
      obtain ⟨g, hg, hgG⟩ := ih h
      refine ⟨schurUnstep _ g, hg.schurUnstep hγ, coeffToeplitzRingHom_eq_iff.mp ?_⟩
      exact coeffToeplitzRingHom_taylorSeries_schurUnstep hG
        (hg.analyticAt (mem_ball_self one_pos)) (coeffToeplitzRingHom_eq_iff.mpr hgG)
    · exact hconst hγ.le hk

/-- **The Carathéodory–Fejér criterion, power series form.** Some Schur function has Taylor
coefficients at `0` agreeing with those of `F` up to order `n` if and only if `1 - Tᴴ * T` is
positive semidefinite, where `T` is the lower triangular Toeplitz matrix of the coefficients of
`F` of order at most `n`. -/
theorem exists_isSchurFunction_coeff_taylorSeries_iff (F : ℂ⟦X⟧) (n : ℕ) :
    (∃ f, IsSchurFunction f ∧ ∀ k ≤ n, coeff k (taylorSeries f 0) = coeff k F) ↔
      (1 - (coeffToeplitzRingHom ℂ n F)ᴴ * coeffToeplitzRingHom ℂ n F).PosSemidef := by
  refine ⟨fun ⟨f, hf, hk⟩ ↦ ?_, exists_isSchurFunction_of_posSemidef_one_sub_coeffToeplitz⟩
  rw [← coeffToeplitzRingHom_eq_iff.mpr hk]
  exact hf.posSemidef_one_sub_coeffToeplitz n

/-- **The Carathéodory–Fejér problem for Schur functions** (Schur's form). Some Schur function has
Taylor coefficients `iteratedDeriv k f 0 / k! = c k` at `0` for every `k ≤ n` if and only if
`1 - Tᴴ * T` is positive semidefinite for the lower triangular Toeplitz matrix
`T = coeffToeplitz c n`, that is, if and only if `T` has operator norm at most `1`. -/
theorem exists_isSchurFunction_taylorCoeff_iff (c : ℕ → ℂ) (n : ℕ) :
    (∃ f, IsSchurFunction f ∧ ∀ k ≤ n, iteratedDeriv k f 0 / k ! = c k) ↔
      (1 - (coeffToeplitz c n)ᴴ * coeffToeplitz c n).PosSemidef := by
  rw [← coeffToeplitzRingHom_mk, ← exists_isSchurFunction_coeff_taylorSeries_iff]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ forall₂_congr fun k _ ↦ ?_
  rw [(hf.analyticAt (mem_ball_self one_pos)).coeff_taylorSeries_eq_iteratedDeriv_div, coeff_mk]

/-! ### Uniqueness of the solution -/

/-- Any two Schur functions whose Taylor coefficients at `0` agree with those of `F` up to order
`n` agree on the open unit disc. -/
private def CoeffUnique (F : ℂ⟦X⟧) (n : ℕ) : Prop :=
  ∀ f g, IsSchurFunction f → IsSchurFunction g →
    coeffToeplitzRingHom ℂ n (taylorSeries f 0) = coeffToeplitzRingHom ℂ n F →
    coeffToeplitzRingHom ℂ n (taylorSeries g 0) = coeffToeplitzRingHom ℂ n F →
    EqOn f g (ball 0 1)

/-- If `‖F₀‖ ≥ 1`, there is at most one solution, and `1 - Tᴴ * T` is not positive definite. -/
private theorem coeffUnique_and_not_posDef_of_one_le_norm {F : ℂ⟦X⟧} {n : ℕ}
    (hγ : ¬‖constantCoeff F‖ < 1) :
    CoeffUnique F n ∧
      ¬(1 - (coeffToeplitzRingHom ℂ n F)ᴴ * coeffToeplitzRingHom ℂ n F).PosDef := by
  refine ⟨fun f g hf hg hfF hgF ξ hξ ↦ ?_, fun hP ↦ ?_⟩
  · -- Every solution has modulus one at the origin, so it is the constant `F₀` on the disc.
    have hconst {f : ℂ → ℂ} (hf : IsSchurFunction f)
        (hfF : coeffToeplitzRingHom ℂ n (taylorSeries f 0) = coeffToeplitzRingHom ℂ n F) :
        f ξ = constantCoeff F := by
      have h₀ : f 0 = constantCoeff F := by
        simpa [constantCoeff_taylorSeries] using
          coeffToeplitzRingHom_eq_iff.mp hfF 0 (Nat.zero_le _)
      have hn : ‖f 0‖ = 1 :=
        (hf.norm_apply_le_one (mem_ball_self one_pos)).antisymm (by rw [h₀]; exact not_lt.mp hγ)
      rw [hf.eqOn_const_of_norm_apply_zero_eq_one hn hξ, Function.const_apply, h₀]
    rw [hconst hf hfF, hconst hg hgF]
  · -- A positive semidefinite `1 - Tᴴ * T` with `‖F₀‖ ≥ 1` vanishes.
    obtain ⟨hn, hk⟩ := (norm_constantCoeff_lt_one_or_of_posSemidef hP.posSemidef).resolve_left hγ
    have h₁ : star (constantCoeff F) * constantCoeff F = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hn]
      simp
    rw [coeffToeplitzRingHom_eq_iff.mpr hk,
      one_sub_conjTranspose_mul_self_coeffToeplitzRingHom_C_eq_zero h₁] at hP
    simpa using hP.diag_pos (i := 0)

/-- At order `0` with `‖F₀‖ < 1` the solution is not unique: `schurUnstep F₀ 0` and
`schurUnstep F₀ (1 / 2)` are two solutions that differ on the open unit disc. -/
private theorem not_coeffUnique_zero {F : ℂ⟦X⟧} (hγ : ‖constantCoeff F‖ < 1) :
    ¬CoeffUnique F 0 := by
  intro hU
  have hsol (c : ℂ) :
      coeffToeplitzRingHom ℂ 0 (taylorSeries (schurUnstep (constantCoeff F) fun _ ↦ c) 0) =
        coeffToeplitzRingHom ℂ 0 F := by
    refine coeffToeplitzRingHom_eq_iff.mpr fun k hk ↦ ?_
    rw [Nat.le_zero.mp hk, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_taylorSeries, schurUnstep_apply_zero]
  have h₀ : IsSchurFunction fun _ ↦ (0 : ℂ) := .const (by simp)
  have h₁ : IsSchurFunction fun _ ↦ (1 / 2 : ℂ) := .const (by norm_num)
  have h := (eqOn_schurUnstep_iff hγ h₀.mapsTo continuousAt_const h₁.mapsTo continuousAt_const).mp
    (hU _ _ (h₀.schurUnstep hγ) (h₁.schurUnstep hγ) (hsol 0) (hsol (1 / 2)))
    (mem_ball_self one_pos)
  norm_num at h

/-- The inductive step of the uniqueness criterion: if `F * (1 + conj γ X G) = γ + X G` with
`‖γ‖ < 1`, the solution for `F` at order `m + 1` is unique exactly when the solution for `G` at
order `m` is. -/
private theorem coeffUnique_succ_iff_of_mul_eq {F G : ℂ⟦X⟧} {γ : ℂ} (hγ : ‖γ‖ < 1)
    (hG : F * (1 + C (starRingEnd ℂ γ) * X * G) = C γ + X * G) (m : ℕ) :
    CoeffUnique F (m + 1) ↔ CoeffUnique G m := by
  have hFγ : constantCoeff F = γ := by simpa using congrArg constantCoeff hG
  refine ⟨fun hU f g hf hg hfG hgG ↦ ?_, fun hU f g hf hg hfF hgF ↦ ?_⟩
  · -- Lift both solutions by the inverse Schur step, which is injective on the disc.
    have hmem : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
    refine (eqOn_schurUnstep_iff hγ hf.mapsTo (hf.differentiableOn.continuousOn.continuousAt hmem)
      hg.mapsTo (hg.differentiableOn.continuousOn.continuousAt hmem)).mp
      (hU _ _ (hf.schurUnstep hγ) (hg.schurUnstep hγ)
      (coeffToeplitzRingHom_taylorSeries_schurUnstep hG (hf.analyticAt (mem_ball_self one_pos))
        hfG)
      (coeffToeplitzRingHom_taylorSeries_schurUnstep hG (hg.analyticAt (mem_ball_self one_pos))
        hgG))
  · -- The Schur steps of both solutions solve the problem for `G`, and determine them.
    have hab : IsUnit (1 - starRingEnd ℂ γ * γ) :=
      (RCLike.one_sub_conj_mul_self_ne_zero_of_norm_lt_one hγ).isUnit
    have hstep {f : ℂ → ℂ} (hf : IsSchurFunction f)
        (hfF : coeffToeplitzRingHom ℂ (m + 1) (taylorSeries f 0) =
          coeffToeplitzRingHom ℂ (m + 1) F) :
        f 0 = γ ∧ coeffToeplitzRingHom ℂ m (taylorSeries (schurStep f) 0) =
          coeffToeplitzRingHom ℂ m G := by
      have h₀ : f 0 = γ := by
        simpa [constantCoeff_taylorSeries, hFγ] using
          coeffToeplitzRingHom_eq_iff.mp hfF 0 (Nat.zero_le _)
      have hf₀ : ‖f 0‖ < 1 := h₀ ▸ hγ
      have hfs := hf.taylorSeries_mul_eq_of_norm_apply_zero_lt_one hf₀
      rw [h₀] at hfs
      exact ⟨h₀, coeffToeplitzRingHom_X_mul_inj.mp
        (coeffToeplitzRingHom_X_mul_eq_of_mul_eq hab hfs hG hfF)⟩
    obtain ⟨hf₀, hfG⟩ := hstep hf hfF
    obtain ⟨hg₀, hgG⟩ := hstep hg hgF
    have hfg := hU _ _ hf.schurStep hg.schurStep hfG hgG
    intro ξ hξ
    rw [← eqOn_schurUnstep_schurStep hf.mapsTo (hf₀ ▸ hγ) hξ,
      ← eqOn_schurUnstep_schurStep hg.mapsTo (hg₀ ▸ hγ) hξ, hf₀, hg₀, schurUnstep_apply,
      schurUnstep_apply, hfg hξ]

/-- The uniqueness criterion in terms of Toeplitz matrices. -/
private theorem coeffUnique_iff_not_posDef (F : ℂ⟦X⟧) (n : ℕ) :
    CoeffUnique F n ↔
      ¬(1 - (coeffToeplitzRingHom ℂ n F)ᴴ * coeffToeplitzRingHom ℂ n F).PosDef := by
  induction n generalizing F with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    by_cases hγ : ‖constantCoeff F‖ < 1
    swap
    · obtain ⟨hU, hP⟩ := coeffUnique_and_not_posDef_of_one_le_norm (n := _) hγ
      exact iff_of_true hU hP
    obtain ⟨G, hG⟩ := exists_mul_eq_of_norm_constantCoeff_lt_one hγ
    rw [posDef_one_sub_coeffToeplitzRingHom_iff_of_mul_eq hγ hG]
  · rw [coeffToeplitzRingHom_zero_X_mul, conjTranspose_zero, zero_mul, sub_zero]
    exact iff_of_false (not_coeffUnique_zero hγ) (not_not_intro PosDef.one)
  · rw [coeffUnique_succ_iff_of_mul_eq hγ hG, posDef_one_sub_coeffToeplitzRingHom_X_mul_iff]
    exact ih G

/-- **Uniqueness in the Carathéodory–Fejér problem, power series form.** Any two Schur functions
whose Taylor coefficients at `0` agree with those of `F` up to order `n` agree on the open unit
disc if and only if `1 - Tᴴ * T` is not positive definite, where `T` is the lower triangular
Toeplitz matrix of the coefficients of `F` of order at most `n`. -/
theorem coeff_taylorSeries_interpolant_unique_iff_not_posDef (F : ℂ⟦X⟧) (n : ℕ) :
    (∀ f g, IsSchurFunction f → IsSchurFunction g →
        (∀ k ≤ n, coeff k (taylorSeries f 0) = coeff k F) →
        (∀ k ≤ n, coeff k (taylorSeries g 0) = coeff k F) → EqOn f g (ball 0 1)) ↔
      ¬(1 - (coeffToeplitzRingHom ℂ n F)ᴴ * coeffToeplitzRingHom ℂ n F).PosDef := by
  simp only [← coeffToeplitzRingHom_eq_iff]
  exact coeffUnique_iff_not_posDef F n

/-- **Uniqueness in the Carathéodory–Fejér problem for Schur functions.** Any two Schur functions
with Taylor coefficients `iteratedDeriv k f 0 / k! = c k` at `0` for every `k ≤ n` agree on the
open unit disc if and only if `1 - Tᴴ * T` is not positive definite for the lower triangular
Toeplitz matrix `T = coeffToeplitz c n`. When it is positive definite there are two solutions that
differ on the disc; when it is not positive semidefinite there is no solution at all, by
`exists_isSchurFunction_taylorCoeff_iff`. -/
theorem taylorCoeff_interpolant_unique_iff_not_posDef (c : ℕ → ℂ) (n : ℕ) :
    (∀ f g, IsSchurFunction f → IsSchurFunction g →
        (∀ k ≤ n, iteratedDeriv k f 0 / k ! = c k) →
        (∀ k ≤ n, iteratedDeriv k g 0 / k ! = c k) → EqOn f g (ball 0 1)) ↔
      ¬(1 - (coeffToeplitz c n)ᴴ * coeffToeplitz c n).PosDef := by
  rw [← coeffToeplitzRingHom_mk, ← coeff_taylorSeries_interpolant_unique_iff_not_posDef]
  have hcoeff {f : ℂ → ℂ} (hf : IsSchurFunction f) :
      (∀ k ≤ n, iteratedDeriv k f 0 / k ! = c k) ↔
        ∀ k ≤ n, coeff k (taylorSeries f 0) = coeff k (mk c) :=
    forall₂_congr fun k _ ↦ by
      rw [(hf.analyticAt (mem_ball_self one_pos)).coeff_taylorSeries_eq_iteratedDeriv_div,
        coeff_mk]
  exact forall₂_congr fun f g ↦ forall_congr' fun hf ↦ forall_congr' fun hg ↦
    imp_congr (hcoeff hf) (imp_congr (hcoeff hg) Iff.rfl)

end TauCeti
