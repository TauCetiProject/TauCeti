/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Algebra.Order.Floor.GridInterpolation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import TauCeti.Topology.ContinuousOn.GridInterpolation

/-!
# Derivatives of uniform-grid interpolation

For `τ > 0`, this file characterizes when `TauCeti.gridPiecewise τ g` has right-hand derivative
`f'` at `t ≥ 0` (namely, if and only if the active piece `g ⌊t / τ⌋₊` has right-hand derivative
`f'` at `t`), and provides the derivative of `TauCeti.stepWeight` together with right-hand
derivatives of `TauCeti.stepWeightDiffPrimitive`, `TauCeti.gridLinearInterpolant`, and the diagonal
of `TauCeti.gridBilinearInterpolant`.

## Main results
* `TauCeti.hasDerivWithinAt_gridPiecewise_iff`, `TauCeti.hasDerivAt_stepWeight`.
* `TauCeti.hasDerivWithinAt_stepWeightDiffPrimitive`.
* `TauCeti.hasDerivWithinAt_gridLinearInterpolant`.
* `TauCeti.hasDerivWithinAt_gridBilinearInterpolant_diag`.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

/-- For `τ > 0` and `t ≥ 0`, `gridPiecewise τ g` has right-hand derivative `f'` at `t` if and
only if the active piece `g ⌊t / τ⌋₊` has right-hand derivative `f'` at `t` (without any matching
condition at grid points). -/
theorem hasDerivWithinAt_gridPiecewise_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {τ : ℝ} (hτ : 0 < τ) {g : ℕ → ℝ → E}
    {t : ℝ} (ht : 0 ≤ t) {f' : E} :
    HasDerivWithinAt (gridPiecewise τ g) f' (Ici t) t ↔
      HasDerivWithinAt (g ⌊t / τ⌋₊) f' (Ici t) t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact (gridPiecewise_eventuallyEq_nhdsWithin_Ici hτ g ht).hasFDerivWithinAt_iff
    (gridPiecewise_def τ g t)

/-- The derivative of `stepWeight τ n` at every `t : ℝ` is `-τ⁻¹`. -/
theorem hasDerivAt_stepWeight (τ : ℝ) (n : ℕ) (t : ℝ) : HasDerivAt (stepWeight τ n) (-τ⁻¹) t := by
  rw [funext (stepWeight_def τ n)]
  exact (((hasDerivAt_id' t).const_sub (((n : ℝ) + 1) * τ)).div_const τ).congr_deriv
    (by simp [neg_div, one_div])

/-- For `τ > 0` and `t ≥ 0`, `stepWeightDiffPrimitive τ c` has right-hand derivative
`stepWeight τ ⌊t / τ⌋₊ t • (c ⌊t / τ⌋₊ - c (⌊t / τ⌋₊ + 1))` at `t`. -/
theorem hasDerivWithinAt_stepWeightDiffPrimitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ : ℝ} (hτ : 0 < τ) (c : ℕ → E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (stepWeightDiffPrimitive τ c)
      (stepWeight τ ⌊t / τ⌋₊ t • (c ⌊t / τ⌋₊ - c (⌊t / τ⌋₊ + 1))) (Ici t) t := by
  rw [stepWeightDiffPrimitive_eq_gridPiecewise, hasDerivWithinAt_gridPiecewise_iff hτ ht]
  have hd := (((((hasDerivAt_stepWeight τ ⌊t / τ⌋₊ t).pow 2).smul_const
    (c (⌊t / τ⌋₊ + 1) - c ⌊t / τ⌋₊)).const_add (c 0 - c (⌊t / τ⌋₊ + 1))).const_smul (τ / 2))
  refine (hd.congr_deriv ?_).hasDerivWithinAt; have : τ ≠ 0 := hτ.ne'
  rw [← neg_sub (c ⌊t / τ⌋₊), smul_neg, ← neg_smul, smul_smul]; congr 1
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp

/-! ### Derivatives of linear and bilinear grid interpolants -/

/-- For `τ > 0` and `t ≥ 0`, `gridLinearInterpolant τ c` has right-hand derivative
`τ⁻¹ • (c (⌊t / τ⌋₊ + 1) - c ⌊t / τ⌋₊)` at `t`. -/
theorem hasDerivWithinAt_gridLinearInterpolant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 < τ) (c : ℕ → E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (gridLinearInterpolant τ c)
      (τ⁻¹ • (c (⌊t / τ⌋₊ + 1) - c ⌊t / τ⌋₊)) (Ici t) t := by
  rw [gridLinearInterpolant_eq_gridPiecewise, hasDerivWithinAt_gridPiecewise_iff hτ ht]
  have hd := ((hasDerivAt_stepWeight τ ⌊t / τ⌋₊ t).smul_const (c ⌊t / τ⌋₊)).add
    (((hasDerivAt_stepWeight τ ⌊t / τ⌋₊ t).const_sub 1).smul_const (c (⌊t / τ⌋₊ + 1)))
  exact (hd.congr_deriv (by simp only [neg_neg]; module)).hasDerivWithinAt

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-hand derivative of the diagonal `u ↦ gridBilinearInterpolant τ η a u u` at `t ≥ 0`. -/
theorem hasDerivWithinAt_gridBilinearInterpolant_diag {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (a : ℕ → ℕ → E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ gridBilinearInterpolant τ η a u u)
      ((stepWeight η ⌊t / η⌋₊ t / τ) • (a (⌊t / τ⌋₊ + 1) ⌊t / η⌋₊ - a ⌊t / τ⌋₊ ⌊t / η⌋₊) +
        ((1 - stepWeight η ⌊t / η⌋₊ t) / τ) •
          (a (⌊t / τ⌋₊ + 1) (⌊t / η⌋₊ + 1) - a ⌊t / τ⌋₊ (⌊t / η⌋₊ + 1)) +
        (stepWeight τ ⌊t / τ⌋₊ t / η) • (a ⌊t / τ⌋₊ (⌊t / η⌋₊ + 1) - a ⌊t / τ⌋₊ ⌊t / η⌋₊) +
        ((1 - stepWeight τ ⌊t / τ⌋₊ t) / η) •
          (a (⌊t / τ⌋₊ + 1) (⌊t / η⌋₊ + 1) - a (⌊t / τ⌋₊ + 1) ⌊t / η⌋₊))
      (Ici t) t := by
  have hdiag : (fun u ↦ gridBilinearInterpolant τ η a u u) =
      gridPiecewise η fun k u ↦ stepWeight η k u • gridLinearInterpolant τ (a · k) u +
        (1 - stepWeight η k u) • gridLinearInterpolant τ (a · (k + 1)) u :=
    funext fun u ↦ by
      simp only [gridBilinearInterpolant_def, gridLinearInterpolant_eq_gridPiecewise,
        gridPiecewise_def]
  rw [hdiag, hasDerivWithinAt_gridPiecewise_iff hη ht]
  have hd1 := ((hasDerivAt_stepWeight η ⌊t / η⌋₊ t).hasDerivWithinAt).smul
    (hasDerivWithinAt_gridLinearInterpolant hτ (a · ⌊t / η⌋₊) ht)
  have hd2 := (((hasDerivAt_stepWeight η ⌊t / η⌋₊ t).const_sub 1).hasDerivWithinAt).smul
    (hasDerivWithinAt_gridLinearInterpolant hτ (a · (⌊t / η⌋₊ + 1)) ht)
  refine (hd1.add hd2).congr_deriv ?_
  simp only [gridLinearInterpolant_def, neg_neg, div_eq_mul_inv, smul_add, smul_sub,
    smul_smul, neg_smul, sub_smul, one_smul]; module

end Normed

end TauCeti
