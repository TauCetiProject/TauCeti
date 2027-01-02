/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial
public import TauCeti.Analysis.ODE.RungeKutta.Solvability
public import TauCeti.Examples.Analysis.ODE.RungeKutta.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Checks for the solvability of the stage equations

These examples test the constants of `TauCeti.ButcherTableau.existsUnique_isStage` and
`TauCeti.ButcherTableau.norm_increment_sub_le` on the one-stage tableau
`TauCeti.implicitEuler`, `A = (1)`, `b = (1)`, `c = (1)`, whose absolute row sum is `α = 1`.

* On `f t u = L u` over `ℝ`, with `0 ≤ h` and `h L < 1`, the increments at `y` and `y'` differ by
  exactly `L / (1 - h L) |y - y'|`, so the Lipschitz constant `L (∑ i, |b i|) / (1 - |h| L α)` is
  attained. The smallness condition is sharp for this tableau: at `h L = 1` there is no stage
  vector for `y ≠ 0` (`TauCeti.Examples.ButcherTableau.implicitEuler_not_isStage_linear`).
* On the nonlinear field `f t u = sin u`, which is `1`-Lipschitz, the stage equation
  `k = sin (y + h k)` has exactly one solution for every `|h| < 1`. For `h > 1` and `y = 0` it does
  not have exactly one solution.
* Completeness is needed. On the polynomial functions of `x ∈ [0, 1]` with the supremum norm the
  field `f t u = 1 + x u` is `1`-Lipschitz, but for `y = 0` there is no stage vector for any step
  `h ≠ 0`: the stage equation `k = 1 + h x k` says that `(1 - h x) k = 1`, and `1 - h x` has no
  inverse among the polynomials.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open Polynomial Set TauCeti TauCeti.ButcherTableau
open scoped NNReal

/-- On `f t u = L u` with `0 ≤ h` and `h L < 1`, the Lipschitz bound
`TauCeti.ButcherTableau.norm_increment_sub_le` for `implicitEuler` with `α = 1` is an equality. -/
theorem implicitEuler_norm_increment_sub_linear_eq (L : ℝ≥0) {h : ℝ} (hh : 0 ≤ h)
    (hhL : h * L < 1) (t y y' : ℝ) :
    ‖implicitEuler.increment (fun _ u ↦ (L : ℝ) * u) t y h -
        implicitEuler.increment (fun _ u ↦ (L : ℝ) * u) t y' h‖ =
      L * (∑ i, |implicitEuler.b i|) / (1 - |h| * L * 1) * ‖y - y'‖ := by
  have hpos : 0 < 1 - h * L := sub_pos.mpr hhL
  simp only [increment_def, implicitEuler_stages_linear _ t _ h hhL.ne, Fin.sum_univ_one,
    implicitEuler_b, Matrix.cons_val_fin_one, one_smul, abs_one, mul_one, abs_of_nonneg hh,
    Real.norm_eq_abs]
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hpos, NNReal.abs_eq]
  ring

/-- The hypotheses of `TauCeti.ButcherTableau.norm_increment_sub_le` hold for `implicitEuler` on
`f t u = L u` with `|h| L < 1`, so the bound applies. -/
example (L : ℝ≥0) {h : ℝ} (hhL : |h| * L < 1) (t y y' : ℝ) :
    ‖implicitEuler.increment (fun _ u ↦ (L : ℝ) * u) t y h -
        implicitEuler.increment (fun _ u ↦ (L : ℝ) * u) t y' h‖ ≤
      L * (∑ i, |implicitEuler.b i|) / (1 - |h| * L * 1) * ‖y - y'‖ :=
  norm_increment_sub_le implicitEuler_sum_abs_A_le
    (fun _ ↦ by simpa using lipschitzWith_smul (β := ℝ) (L : ℝ)) (by simpa using hhL) t y y'

/-- On the nonlinear field `f t u = sin u` the stage equation `k = sin (y + h k)` of
`implicitEuler` has exactly one solution for `|h| < 1`. -/
theorem existsUnique_isStage_implicitEuler_sin {h : ℝ} (hh : |h| < 1) (t y : ℝ) :
    ∃! k, implicitEuler.IsStage (fun _ u ↦ Real.sin u) t y h k :=
  existsUnique_isStage implicitEuler_sum_abs_A_le (fun _ ↦ Real.lipschitzWith_sin)
    (by simpa using hh) t y

/-! ### Several stage vectors -/

/-- **The step-size condition is needed for the uniqueness of the stage vector.** For `h > 1` the
stage equation `k = sin (h k)` of the implicit Euler method, for the `1`-Lipschitz field
`f t u = sin u` and the state `0`, does not have exactly one solution. The reason is that it has the
solution `0` and, by the intermediate value theorem, another one in `(0, 1]`. -/
theorem not_existsUnique_isStage_implicitEuler_sin {h : ℝ} (hh : 1 < h) (t : ℝ) :
    ¬∃! k, implicitEuler.IsStage (fun _ u ↦ Real.sin u) t 0 h k := by
  intro hu
  have hh0 : 0 < h := by linarith
  have hstage {k : ℝ} (hk : Real.sin (h * k) = k) :
      implicitEuler.IsStage (fun _ u ↦ Real.sin u) t 0 h fun _ ↦ k :=
    implicitEuler_isStage_iff.2 (by simp [hk])
  -- `k ≤ sin (h k)` at `k = (h - 1) / h ^ 2`, by the cubic lower bound of the sine.
  set k₀ := (h - 1) / h ^ 2 with hk₀
  have hpos : 0 < k₀ := div_pos (by linarith) (by positivity)
  have hk₀1 : k₀ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have hleft : 0 ≤ Real.sin (h * k₀) - k₀ := by
    have hsin := Real.sin_ge_sub_cube (mul_nonneg hh0.le hpos.le)
    have : h * k₀ - (h * k₀) ^ 3 / 6 - k₀ = (h - 1) ^ 2 * (5 * h + 1) / (6 * h ^ 3) := by
      rw [hk₀]
      field_simp
      ring
    have : 0 ≤ (h - 1) ^ 2 * (5 * h + 1) / (6 * h ^ 3) := by positivity
    linarith
  obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc' (f := fun k ↦ Real.sin (h * k) - k) hk₀1
    (by fun_prop) ⟨by simpa using Real.sin_le_one h, hleft⟩
  have := congrFun (hu.unique (hstage (sub_eq_zero.1 hk0)) (hstage (k := 0) (by simp))) 0
  exact (hpos.trans_le hk.1).ne' this

/-! ### Completeness -/

/-- The field `u ↦ 1 + x u` on the real polynomial functions of `x ∈ [0, 1]`, with the supremum
norm. -/
noncomputable def polynomialField (u : polynomialFunctions (Icc (0 : ℝ) 1)) :
    polynomialFunctions (Icc (0 : ℝ) 1) :=
  1 + ⟨toContinuousMapOnAlgHom _ X, X, by simp⟩ * u

@[simp]
theorem coe_polynomialField_apply (u : polynomialFunctions (Icc (0 : ℝ) 1)) (x : Icc (0 : ℝ) 1) :
    (polynomialField u : C(Icc (0 : ℝ) 1, ℝ)) x = 1 + x * (u : C(Icc (0 : ℝ) 1, ℝ)) x := by
  simp [polynomialField]

/-- The field `u ↦ 1 + x u` is `1`-Lipschitz for the supremum norm on `[0, 1]`. -/
theorem lipschitzWith_polynomialField : LipschitzWith 1 polynomialField := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [polynomialField, polynomialField, dist_add_left, dist_eq_norm, ← mul_sub, dist_eq_norm]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [AddSubgroupClass.coe_norm, ContinuousMap.norm_le _ (by simp)]
  intro x
  simpa [abs_of_nonneg x.property.1] using x.property.2

/-- **Completeness is needed for the solvability of the stage equations.** On the polynomial
functions on `[0, 1]` with the supremum norm, the stage equation `k = 1 + h x k` of `implicitEuler`
for the `1`-Lipschitz field `f t u = 1 + x u` and the state `0` has no solution for any step
`h ≠ 0`, however small: it says that `(1 - h x) k = 1`, and `1 - h x` has no inverse among the
polynomials. -/
theorem implicitEuler_not_isStage_polynomialField {h : ℝ} (hh : h ≠ 0) (t : ℝ)
    (k : Fin 1 → polynomialFunctions (Icc (0 : ℝ) 1)) :
    ¬implicitEuler.IsStage (fun _ ↦ polynomialField) t 0 h k := by
  intro hk
  rw [implicitEuler_isStage_iff, zero_add] at hk
  obtain ⟨p, -, hp⟩ := (k 0).property
  -- The stage equation says `(1 - h X) p = 1` on `[0, 1]`, hence as polynomials.
  have heq : (1 - C h * X) * p = 1 := by
    refine eq_of_infinite_eval_eq _ _ ((Icc_infinite one_pos).mono fun x hx ↦ ?_)
    have hx' := congrArg (fun u : polynomialFunctions (Icc (0 : ℝ) 1) ↦
      (u : C(Icc (0 : ℝ) 1, ℝ)) ⟨x, hx⟩) hk
    simp only [coe_polynomialField_apply] at hx'
    simp [← hp] at hx' ⊢
    linear_combination hx'
  -- But `1 - h X` is not a unit, since its degree is not `0`.
  have hdeg := natDegree_eq_zero_of_isUnit (.of_mul_eq_one _ heq)
  have : (1 - C h * X : ℝ[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  exact hh (by simpa [coeff_one] using this)

end TauCeti.Examples.ButcherTableau
