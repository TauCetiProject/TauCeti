/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Map
public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Differential
public import TauCeti.LinearAlgebra.Prod
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# The collision map and its Jacobian

For a relative position `a` and velocity `u` of two hard spheres of diameter `ε`, let `τ` be the
collision time, `q = a + τ u` the contact point and `R_q` the reflection in the hyperplane
orthogonal to `q`. The **collision map** is

`C(a, u) = (a + τ (u − R_q u), R_q u)` (`TauCeti.HardSphere.collisionMap`):

the state that, moved freely for time `s`, gives the two-body map after a collision by time `s`,
`B_s = S_s ∘ C` with `S_s(a, u) = (a + s u, u)` (`TauCeti.HardSphere.twoBodyMap_eq_collisionMap`).

Where the reduced discriminant `D` is positive, `C` is smooth
(`TauCeti.HardSphere.contDiffOn_collisionMap`) and its derivative has determinant `1`
(`TauCeti.HardSphere.det_fderiv_collisionMap`). With `w = da + τ du`, the combination
`dY + τ dU'` of the differentials of `(Y, U') = C(a, u)` is `R_q w`, and `dU'` is `R_q du` plus a
term depending only on `w`; so, after the shears `(da, du) ↦ (w, du)` and
`(dY, dU') ↦ (dY + τ dU', dU')` of determinant `1`, the derivative is block triangular with
diagonal blocks `R_q`, `R_q`, of determinant `(det R_q)² = 1`
(`TauCeti.HardSphere.det_eq_one_of_add_smul_eq_reflection`).

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  p. 28 (the unit Jacobian of the two-body map, as cited by the HardSphereDynamicsAndKineticLimits
  roadmap, §4.3).
-/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace TauCeti.HardSphere

/-! ### Determinants of maps conjugate to a block triangular map by shears -/

section Determinant

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

/-- **The shear determinant argument.** Let `R` be a linear involution, `τ` a scalar, and `L` a
linear endomorphism of `V × V` such that, with `w = v₁ + τ v₂`, `(L v)₁ + τ (L v)₂ = R w` and
`(L v)₂ = R v₂ + K w` for a linear map `K`. Then `det L = 1`. -/
theorem det_eq_one_of_add_smul_eq_reflection (R : V ≃ₗ[ℝ] V) (hR : ∀ x, R (R x) = x) (τ : ℝ)
    (K : V →ₗ[ℝ] V) (L : (V × V) →ₗ[ℝ] (V × V))
    (h₁ : ∀ v, (L v).1 + τ • (L v).2 = R (v.1 + τ • v.2))
    (h₂ : ∀ v, (L v).2 = R v.2 + K (v.1 + τ • v.2)) :
    LinearMap.det L = 1 := by
  set S := (τ • LinearMap.id : V →ₗ[ℝ] V).shear
  have hcomm : (S : (V × V) →ₗ[ℝ] (V × V)) ∘ₗ L =
      (R.skewProd R K : (V × V) →ₗ[ℝ] (V × V)) ∘ₗ (S : (V × V) →ₗ[ℝ] (V × V)) := by
    refine LinearMap.ext fun v ↦ Prod.ext ?_ ?_
    · simp [S, LinearEquiv.skewProd_apply, h₁]
    · simp [S, LinearEquiv.skewProd_apply, h₂]
  have hdet := congrArg LinearMap.det hcomm
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_coe_shear, one_mul, mul_one,
    ← LinearEquiv.coe_det, LinearEquiv.det_skewProd] at hdet
  rw [hdet, ← LinearEquiv.det_trans,
    show R.trans R = LinearEquiv.refl ℝ V from LinearEquiv.ext hR, LinearEquiv.det_refl,
    Units.val_one]

end Determinant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **collision map** `C(a, u) = (a + τ (u − R_q u), R_q u)`, with `τ` the collision time,
`q = a + τ u` the contact point and `R_q` the reflection in the hyperplane orthogonal to `q`. -/
def collisionMap (ε : ℝ) (p : E × E) : E × E :=
  (p.1 + collisionTime ε p.1 p.2 •
      (p.2 - (ℝ ∙ collisionPoint ε p.1 p.2)ᗮ.reflection p.2),
    (ℝ ∙ collisionPoint ε p.1 p.2)ᗮ.reflection p.2)

theorem collisionMap_def (ε : ℝ) (p : E × E) :
    collisionMap ε p =
      (p.1 + collisionTime ε p.1 p.2 •
          (p.2 - (ℝ ∙ collisionPoint ε p.1 p.2)ᗮ.reflection p.2),
        (ℝ ∙ collisionPoint ε p.1 p.2)ᗮ.reflection p.2) :=
  (rfl)

/-- **The two-body map after a collision is free transport after the collision map**:
`B_s = S_s ∘ C` when the collision happens by time `s`. -/
theorem twoBodyMap_eq_collisionMap {ε s : ℝ} {a u : E} (h : HasCollisionBy ε s a u) :
    twoBodyMap ε s a u =
      ((collisionMap ε (a, u)).1 + s • (collisionMap ε (a, u)).2, (collisionMap ε (a, u)).2) := by
  rw [twoBodyMap_of_hasCollisionBy h, collisionMap_def, collisionPoint_def]
  simp only [Prod.mk.injEq, and_true]
  module

/-- Near a point of positive reduced discriminant, the collision map is given by the explicit
reflection formula with `‖q‖² = ε²`. -/
private theorem collisionMap_eventuallyEq {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.1 p.2) :
    collisionMap ε =ᶠ[𝓝 p] fun z : E × E ↦
      (collisionPoint ε z.1 z.2 - collisionTime ε z.1 z.2 •
          (z.2 - (2 / ε ^ 2 * ⟪collisionPoint ε z.1 z.2, z.2⟫_ℝ) • collisionPoint ε z.1 z.2),
        z.2 - (2 / ε ^ 2 * ⟪collisionPoint ε z.1 z.2, z.2⟫_ℝ) • collisionPoint ε z.1 z.2) := by
  filter_upwards [eventually_collisionDiscriminant_pos hD] with z hz
  have hn := norm_sq_collisionPoint (ne_zero_of_collisionDiscriminant_pos hz) hz.le
  rw [collisionMap_def, reflection_orthogonal_singleton_apply_div_norm_sq, hn, collisionPoint_def]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

/-- **The collision map is smooth** where the reduced discriminant is positive. -/
theorem contDiffOn_collisionMap {n : WithTop ℕ∞} (ε : ℝ) :
    ContDiffOn ℝ n (collisionMap ε) {p : E × E | 0 < collisionDiscriminant ε p.1 p.2} := by
  intro p hp
  refine (ContDiffAt.congr_of_eventuallyEq ?_ (collisionMap_eventuallyEq hp)).contDiffWithinAt
  have hq := (contDiffOn_collisionPoint (n := n) ε).contDiffAt
    ((isOpen_lt continuous_const (contDiff_collisionDiscriminant (n := 0) ε).continuous).mem_nhds
      hp)
  have hτ := (contDiffOn_collisionTime (n := n) ε).contDiffAt
    ((isOpen_lt continuous_const (contDiff_collisionDiscriminant (n := 0) ε).continuous).mem_nhds
      hp)
  have hU : ContDiffAt ℝ n (fun z : E × E ↦ z.2 - (2 / ε ^ 2 * ⟪collisionPoint ε z.1 z.2, z.2⟫_ℝ)
      • collisionPoint ε z.1 z.2) p :=
    contDiffAt_snd.sub ((contDiffAt_const.mul (hq.inner ℝ contDiffAt_snd)).smul hq)
  exact (hq.sub (hτ.smul hU)).prodMk hU

/-- **The collision map has unit Jacobian**: where the reduced discriminant is positive, the
derivative of `C` has determinant `1`. -/
theorem det_fderiv_collisionMap [FiniteDimensional ℝ E] {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.1 p.2) :
    LinearMap.det (fderiv ℝ (collisionMap ε) p : (E × E) →ₗ[ℝ] (E × E)) = 1 := by
  have hu : p.2 ≠ 0 := ne_zero_of_collisionDiscriminant_pos hD
  have hqu : ⟪collisionPoint ε p.1 p.2, p.2⟫_ℝ ≠ 0 :=
    ((inner_collisionPoint_velocity_lt_zero_iff hu).2 hD).ne
  have hn : ‖collisionPoint ε p.1 p.2‖ ^ 2 = ε ^ 2 := norm_sq_collisionPoint hu hD.le
  have hQ := hasFDerivAt_collisionPoint hD
  have hT := hasFDerivAt_collisionTime hD
  have hc := HasFDerivAt.const_mul (HasFDerivAt.inner ℝ hQ hasFDerivAt_snd) (2 / ε ^ 2)
  have hU := hasFDerivAt_snd.sub (hc.smul hQ)
  have hC := ((hQ.sub (hT.smul hU)).prodMk hU).congr_of_eventuallyEq (collisionMap_eventuallyEq hD)
  rw [hC.fderiv]
  let G : E →ₗ[ℝ] E := LinearMap.id +
    ((-(⟪collisionPoint ε p.1 p.2, p.2⟫_ℝ)⁻¹) • innerₛₗ ℝ (collisionPoint ε p.1 p.2)).smulRight p.2
  let K : E →ₗ[ℝ] E :=
    -(((2 / ε ^ 2) • (innerₛₗ ℝ p.2 ∘ₗ G)).smulRight (collisionPoint ε p.1 p.2) +
      (2 / ε ^ 2 * ⟪collisionPoint ε p.1 p.2, p.2⟫_ℝ) • G)
  refine det_eq_one_of_add_smul_eq_reflection
    (ℝ ∙ collisionPoint ε p.1 p.2)ᗮ.reflection.toLinearEquiv
    (fun x ↦ Submodule.reflection_reflection _ x) (collisionTime ε p.1 p.2) K _
    (fun v ↦ ?_) (fun v ↦ ?_)
  · simp only [comp_add, comp_smulₛₗ, RingHom.id_apply, smul_add, neg_smul, Pi.sub_apply,
      Pi.smul_apply', coe_prod, toLinearMap_sub, toLinearMap_add, coe_fst, toLinearMap_smul,
      coe_snd, coe_smulRight, toLinearMap_neg, toLinearMap_comp, toLinearMap_innerSL_apply,
      LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, LinearMap.coe_smulRight,
      LinearMap.neg_apply, LinearMap.coe_comp, coe_innerₛₗ_apply, LinearMap.coe_fst,
      Function.comp_apply, smul_eq_mul, LinearMap.coe_snd, coe_coe, LinearMap.coe_add,
      LinearMap.coe_smul, Pi.add_apply, Pi.smul_apply, fderivInnerCLM_apply,
      LinearIsometryEquiv.coe_toLinearEquiv, reflection_orthogonal_singleton_apply_div_norm_sq,
      inner_add_right, inner_smul_right, hn]
    match_scalars <;> field_simp <;> ring
  · simp only [comp_add, comp_smulₛₗ, RingHom.id_apply, smul_add, neg_smul, Pi.sub_apply,
      Pi.smul_apply', coe_prod, toLinearMap_sub, toLinearMap_add, coe_fst, toLinearMap_smul,
      coe_snd, coe_smulRight, toLinearMap_neg, toLinearMap_comp, toLinearMap_innerSL_apply,
      LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, LinearMap.coe_smulRight,
      LinearMap.neg_apply, LinearMap.coe_comp, coe_innerₛₗ_apply, LinearMap.coe_fst,
      Function.comp_apply, smul_eq_mul, LinearMap.coe_snd, coe_coe, LinearMap.coe_add,
      LinearMap.coe_smul, Pi.add_apply, Pi.smul_apply, fderivInnerCLM_apply, inner_add_left,
      inner_smul_left, conj_trivial, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq,
      LinearIsometryEquiv.coe_toLinearEquiv, reflection_orthogonal_singleton_apply_div_norm_sq, hn,
      neg_add_rev, innerₛₗ_apply_apply, inner_add_right, inner_smul_right, smul_neg, neg_neg,
      LinearMap.id_coe, inner_neg_right, K, G]
    match_scalars <;> (try simp only [real_inner_comm p.2 v.1, real_inner_comm p.2 v.2]) <;>
      field_simp <;> ring

end TauCeti.HardSphere
