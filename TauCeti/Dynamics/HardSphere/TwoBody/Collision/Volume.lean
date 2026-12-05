/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Map
public import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# The collision map is injective and preserves volume

Let `C(a, u) = (a + τ (u − R_q u), R_q u)` be the collision map
(`TauCeti.HardSphere.collisionMap`), with `τ` the collision time, `q = a + τ u` the contact point
and `R_q` the reflection in the hyperplane orthogonal to `q`. Where the reduced discriminant `D` is
positive, the data `(Y, U') = C(a, u)` determine `(a, u)`: the line `t ↦ Y + t U'` meets the
collision sphere at the times `τ` and earlier, and `τ` is its *later* root, since
`⟨q, U'⟩ = −⟨q, u⟩ > 0` (`TauCeti.HardSphere.neg_collisionTime_neg_velocity_collisionMap`). From
`τ` one recovers `q = Y + τ U'`, then `u = R_q U'` and `a = q − τ u`. So `C` is injective on
`{D > 0}` (`TauCeti.HardSphere.injOn_collisionMap`), and since its derivative has determinant
`1` there (`TauCeti.HardSphere.det_fderiv_collisionMap`), the change of variables formula shows
that `C` preserves every additive Haar measure on subsets of `{D > 0}`
(`TauCeti.HardSphere.addHaar_image_collisionMap`). This is the collision-map part of the measure
preservation of the two-body map, `B_s = S_s ∘ C` on the states colliding before time `s`.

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
open scoped InnerProductSpace Topology

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The collision time is the later root after the collision map.** Where the reduced
discriminant is positive, the later root `-collisionTime ε Y (-U')` of the contact equation of
`(Y, U') = C(a, u)` is the collision time of `(a, u)`. -/
theorem neg_collisionTime_neg_velocity_collisionMap {ε : ℝ} {a u : E}
    (hD : 0 < collisionDiscriminant ε a u) :
    -collisionTime ε (collisionMap ε (a, u)).1 (-(collisionMap ε (a, u)).2) =
      collisionTime ε a u := by
  have hu := ne_zero_of_collisionDiscriminant_pos hD
  have hqu : ⟪collisionPoint ε a u, u⟫_ℝ < 0 := (inner_collisionPoint_velocity_lt_zero_iff hu).2 hD
  have hn : ‖collisionPoint ε a u‖ ^ 2 = ε ^ 2 := norm_sq_collisionPoint hu hD.le
  have hRn : ‖(ℝ ∙ collisionPoint ε a u)ᗮ.reflection u‖ = ‖u‖ :=
    LinearIsometryEquiv.norm_map _ u
  rw [collisionMap_fst, collisionMap_snd, collisionTime_neg_velocity,
    collisionDiscriminant_add_smul, collisionDiscriminant_def, hn]
  simp only [sub_self, mul_zero, sub_zero, Real.sqrt_sq_eq_abs,
    inner_reflection_orthogonal_singleton, abs_of_pos (neg_pos.2 hqu), inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hRn]
  field_simp [norm_ne_zero_iff.2 hu]
  ring

/-- **The collision map is injective** where the reduced discriminant is positive. -/
theorem injOn_collisionMap (ε : ℝ) :
    Set.InjOn (collisionMap ε) {p : E × E | 0 < collisionDiscriminant ε p.1 p.2} := by
  rintro ⟨a, u⟩ hp ⟨b, v⟩ hp' h
  have hτ : collisionTime ε a u = collisionTime ε b v := by
    rw [← neg_collisionTime_neg_velocity_collisionMap hp,
      ← neg_collisionTime_neg_velocity_collisionMap hp', h]
  have hq (a u : E) : collisionPoint ε a u =
      (collisionMap ε (a, u)).1 + collisionTime ε a u • (collisionMap ε (a, u)).2 := by
    rw [collisionMap_fst ε, collisionMap_snd ε]
    module
  have hq' : collisionPoint ε a u = collisionPoint ε b v := by rw [hq, hq b v, h, hτ]
  have hu (a u : E) : u = (ℝ ∙ collisionPoint ε a u)ᗮ.reflection (collisionMap ε (a, u)).2 := by
    rw [collisionMap_snd ε, Submodule.reflection_reflection]
  have huv : u = v := by rw [hu a u, hu b v, h, hq']
  have ha (a u : E) : a = collisionPoint ε a u - collisionTime ε a u • u := by
    rw [collisionPoint_def]
    module
  rw [ha a u, ha b v, hq', hτ, huv]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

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
