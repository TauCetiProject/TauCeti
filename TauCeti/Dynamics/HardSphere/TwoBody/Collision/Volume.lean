/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Map
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# The collision map preserves volume

Let `C(a, u) = (a + τ (u − R_q u), R_q u)` be the collision map
(`TauCeti.HardSphere.collisionMap`), with `τ` the collision time, `q = a + τ u` the contact point
and `R_q` the reflection in the hyperplane orthogonal to `q`. Where the reduced discriminant `D` is
positive, `C` is injective (`TauCeti.HardSphere.injOn_collisionMap`) and its derivative has
determinant `1` (`TauCeti.HardSphere.det_fderiv_collisionMap`), so the change of variables formula
shows that `C` preserves every additive Haar measure on subsets of `{D > 0}`
(`TauCeti.HardSphere.addHaar_image_collisionMap`). This is the collision-map part of the measure
preservation of the two-body map, `B_s = S_s ∘ C` on the states colliding before time `s`.
The collision time and the collision map are measurable on all of phase space
(`TauCeti.HardSphere.measurable_collisionTime`, `TauCeti.HardSphere.measurable_collisionMap`).

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  p. 28 (the measure preservation of the two-body map).
* Y. Deng, Z. Hani, X. Ma, *Long time derivation of the Boltzmann equation from hard sphere
  dynamics*, 2024, Proposition 1.2(3).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The collision time is a measurable function of the relative state. -/
@[fun_prop]
theorem measurable_collisionTime (ε : ℝ) :
    Measurable fun p : E × E ↦ collisionTime ε p.1 p.2 := by
  simp only [collisionTime_def, collisionDiscriminant_def]
  fun_prop

/-- The collision map is measurable. -/
@[fun_prop]
theorem measurable_collisionMap (ε : ℝ) : Measurable (collisionMap (E := E) ε) := by
  rw [funext (collisionMap_def ε)]
  -- The reflection in the hyperplane orthogonal to `q` is `x ↦ x - (2 ⟪q, x⟫ / ‖q‖²) q`.
  simp only [reflection_orthogonal_singleton_apply_div_norm_sq, collisionPoint_def]
  fun_prop

/-- **The collision map preserves volume**: for every additive Haar measure `μ` on `E × E` and
every null-measurable set `s` on which the reduced discriminant is positive,
`μ (C '' s) = μ s`. -/
theorem addHaar_image_collisionMap (μ : Measure (E × E)) [μ.IsAddHaarMeasure] {ε : ℝ}
    {s : Set (E × E)} (hs : NullMeasurableSet s μ)
    (hsD : s ⊆ {p : E × E | 0 < collisionDiscriminant ε p.1 p.2}) :
    μ (collisionMap ε '' s) = μ s := by
  have hdiff (p : E × E) (hp : 0 < collisionDiscriminant ε p.1 p.2) :
      HasFDerivAt (collisionMap ε) (fderiv ℝ (collisionMap ε) p) p :=
    (((contDiffOn_collisionMap (n := 1) ε).contDiffAt
      (eventually_collisionDiscriminant_pos hp)).differentiableAt one_ne_zero).hasFDerivAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image₀ μ hs
    (fun p hp ↦ (hdiff p (hsD hp)).hasFDerivWithinAt) ((injOn_collisionMap ε).mono hsD)]
  rw [setLIntegral_congr_fun₀ hs (g := fun _ ↦ 1) fun p hp ↦ by
    rw [ContinuousLinearMap.det, det_fderiv_collisionMap (hsD hp), abs_one, ENNReal.ofReal_one]]
  rw [lintegral_one, Measure.restrict_apply_univ]

end TauCeti.HardSphere
