/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Map
public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Differential
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# The collision map and its Jacobian

For a relative position `a` and velocity `u` of two hard spheres of diameter `ε`, let `τ` be the
collision time, `q = a + τ u` the contact point, `R_q` the reflection in the hyperplane
orthogonal to `q` and `D` the reduced discriminant. The **collision map** is

`C(a, u) = (a + τ (u − R_q u), R_q u)` (`TauCeti.HardSphere.collisionMap`):

the state that, moved freely for time `s`, gives the two-body map after a collision by time `s`,
`B_s = S_s ∘ C` with `S_s(a, u) = (a + s u, u)` (`TauCeti.HardSphere.twoBodyMap_eq_collisionMap`).

Where `D` is positive, the data `(Y, U') = C(a, u)` determine `(a, u)`: the line `t ↦ Y + t U'`
meets the collision sphere at the times `τ` and earlier, and `τ` is its *later* root, since
`⟨q, U'⟩ = −⟨q, u⟩ > 0` (`TauCeti.HardSphere.neg_collisionTime_neg_velocity_collisionMap`). From
`τ` one recovers `q = Y + τ U'`, then `u = R_q U'` and `a = q − τ u`. So `C` is injective on
`{D > 0}` (`TauCeti.HardSphere.injOn_collisionMap`).

Where `D` is positive, `C` is also smooth
(`TauCeti.HardSphere.contDiffOn_collisionMap`) and its derivative has determinant `1`
(`TauCeti.HardSphere.det_fderiv_collisionMap`). With `w = da + τ du`, the combination
`dY + τ dU'` of the differentials of `(Y, U') = C(a, u)` is `R_q w`, and `dU'` is `R_q du` plus a
term depending only on `w`; so, after the shears `(da, du) ↦ (w, du)` and
`(dY, dU') ↦ (dY + τ dU', dU')` of determinant `1`, the derivative is block triangular with
diagonal blocks `R_q`, `R_q`, of determinant `(det R_q)² = 1`
(`LinearMap.det_eq_one_of_add_smul_eq_of_involutive`). The derivative itself, in terms of those of
`q` and `τ`, is `TauCeti.HardSphere.fderiv_collisionMap_apply`.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  p. 28 (the unit Jacobian and injectivity of the two-body map).
* Y. Deng, Z. Hani, X. Ma, *Long time derivation of the Boltzmann equation from hard sphere
  dynamics*, 2024, Proposition 1.2(3).
-/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace TauCeti.HardSphere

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

/-- The position coordinate of the collision map is `q + (−τ) R_q u`: the free motion from the
contact point `q` with velocity `R_q u`, run back for time `τ`. -/
@[simp] theorem collisionMap_fst (ε : ℝ) (p : E × E) :
    (collisionMap ε p).1 = collisionPoint ε p.1 p.2 +
      (-collisionTime ε p.1 p.2) • (ℝ ∙ collisionPoint ε p.1 p.2)ᗮ.reflection p.2 := by
  rw [collisionMap_def, collisionPoint_def]
  module

/-- The velocity coordinate of the collision map is `R_q u`. -/
@[simp] theorem collisionMap_snd (ε : ℝ) (p : E × E) :
    (collisionMap ε p).2 = (ℝ ∙ collisionPoint ε p.1 p.2)ᗮ.reflection p.2 :=
  (rfl)

/-- **The two-body map after a collision is free transport after the collision map**:
`B_s = S_s ∘ C` when the collision happens by time `s`. -/
theorem twoBodyMap_eq_collisionMap {ε s : ℝ} {a u : E} (h : HasCollisionBy ε s a u) :
    twoBodyMap ε s a u =
      ((collisionMap ε (a, u)).1 + s • (collisionMap ε (a, u)).2, (collisionMap ε (a, u)).2) := by
  rw [twoBodyMap_of_hasCollisionBy h, collisionMap_def, collisionPoint_def]
  simp only [Prod.mk.injEq, and_true]
  module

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
  have hmem :=
    (isOpen_lt continuous_const (contDiff_collisionDiscriminant (n := 0) ε).continuous).mem_nhds hp
  have hq := (contDiffOn_collisionPoint (n := n) ε).contDiffAt hmem
  have hτ := (contDiffOn_collisionTime (n := n) ε).contDiffAt hmem
  have hU : ContDiffAt ℝ n (fun z : E × E ↦ z.2 - (2 / ε ^ 2 * ⟪collisionPoint ε z.1 z.2, z.2⟫_ℝ)
      • collisionPoint ε z.1 z.2) p :=
    contDiffAt_snd.sub ((contDiffAt_const.mul (hq.inner ℝ contDiffAt_snd)).smul hq)
  exact (hq.sub (hτ.smul hU)).prodMk hU

/-- **The derivative of the collision map**, where the reduced discriminant is positive, in terms
of the derivatives `dq` of the contact point and `dτ` of the collision time: with
`U = R_q u = u - (2 / ε²) ⟪q, u⟫ q`, it is `(dq - dτ U - τ dU, dU)` where `dU` is the derivative of
`U`. -/
theorem fderiv_collisionMap_apply {ε : ℝ} {p : E × E} (hD : 0 < collisionDiscriminant ε p.1 p.2)
    (v : E × E) :
    let τ := collisionTime ε p.1 p.2
    let q := collisionPoint ε p.1 p.2
    let dq := fderiv ℝ (fun z : E × E ↦ collisionPoint ε z.1 z.2) p v
    let dτ := fderiv ℝ (fun z : E × E ↦ collisionTime ε z.1 z.2) p v
    let dU := v.2 - (2 / ε ^ 2) • ((⟪dq, p.2⟫_ℝ + ⟪q, v.2⟫_ℝ) • q + ⟪q, p.2⟫_ℝ • dq)
    fderiv ℝ (collisionMap ε) p v = (dq - dτ • (collisionMap ε p).2 - τ • dU, dU) := by
  have hQ := (hasFDerivAt_collisionPoint hD).differentiableAt.hasFDerivAt
  have hT := (hasFDerivAt_collisionTime hD).differentiableAt.hasFDerivAt
  have hc := HasFDerivAt.const_mul (HasFDerivAt.inner ℝ hQ hasFDerivAt_snd) (2 / ε ^ 2)
  have hU := hasFDerivAt_snd.sub (hc.smul hQ)
  have hC := ((hQ.sub (hT.smul hU)).prodMk hU).congr_of_eventuallyEq (collisionMap_eventuallyEq hD)
  rw [hC.fderiv, (collisionMap_eventuallyEq hD).self_of_nhds]
  ext <;> simp only [Pi.sub_apply, Pi.smul_apply', ContinuousLinearMap.prod_apply, sub_apply,
    add_apply, smul_apply, coe_snd', smulRight_apply, comp_apply, fderivInnerCLM_apply, smul_eq_mul,
    smul_add, sub_right_inj] <;> module

/-- **The collision map has unit Jacobian**: where the reduced discriminant is positive, the
derivative of `C` has determinant `1`. -/
theorem det_fderiv_collisionMap {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.1 p.2) :
    LinearMap.det (fderiv ℝ (collisionMap ε) p : (E × E) →ₗ[ℝ] (E × E)) = 1 := by
  have hu : p.2 ≠ 0 := ne_zero_of_collisionDiscriminant_pos hD
  have hqu : ⟪collisionPoint ε p.1 p.2, p.2⟫_ℝ ≠ 0 :=
    ((inner_collisionPoint_velocity_lt_zero_iff hu).2 hD).ne
  have hn : ‖collisionPoint ε p.1 p.2‖ ^ 2 = ε ^ 2 := norm_sq_collisionPoint hu hD.le
  -- `G w` is the derivative `dq` of the contact point along `v`, as a function of
  -- `w = v₁ + τ v₂` alone (`fderiv_collisionPoint_apply`).
  let G : E →ₗ[ℝ] E := LinearMap.id +
    ((-(⟪collisionPoint ε p.1 p.2, p.2⟫_ℝ)⁻¹) • innerₛₗ ℝ (collisionPoint ε p.1 p.2)).smulRight p.2
  have hG (v : E × E) : fderiv ℝ (fun z : E × E ↦ collisionPoint ε z.1 z.2) p v =
      G (v.1 + collisionTime ε p.1 p.2 • v.2) := by
    rw [fderiv_collisionPoint_apply hD]
    simp only [G, LinearMap.add_apply, LinearMap.id_coe, id_eq, LinearMap.coe_smulRight,
      LinearMap.smul_apply, LinearMap.neg_apply, innerₛₗ_apply_apply, smul_eq_mul, div_eq_inv_mul,
      mul_neg, neg_smul]
  -- `K w` is the part of `dU` depending on `w`: `dU = R_q v₂ + K w`, using `‖q‖ = ε`.
  let K : E →ₗ[ℝ] E :=
    -(((2 / ε ^ 2) • (innerₛₗ ℝ p.2 ∘ₗ G)).smulRight (collisionPoint ε p.1 p.2) +
      (2 / ε ^ 2 * ⟪collisionPoint ε p.1 p.2, p.2⟫_ℝ) • G)
  refine LinearMap.det_eq_one_of_add_smul_eq_of_involutive
    (ℝ ∙ collisionPoint ε p.1 p.2)ᗮ.reflection.toLinearEquiv
    (fun x ↦ Submodule.reflection_reflection _ x) (collisionTime ε p.1 p.2) K _
    (fun v ↦ ?_) (fun v ↦ ?_) <;>
  simp only [coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, fderiv_collisionMap_apply hD, hG,
    reflection_orthogonal_singleton_apply_div_norm_sq, hn]
  · -- `dq - dτ R_q u = R_q w`, with `dq = w + dτ u`
    rw [sub_add_cancel, fderiv_collisionTime_apply hD, collisionMap_def,
      reflection_orthogonal_singleton_apply_div_norm_sq, hn]
    generalize v.1 + collisionTime ε p.1 p.2 • v.2 = w
    simp only [G, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul]
    match_scalars
    · rfl
    · ring
    · field_simp
  · -- `dU = R_q v₂ + K w`
    generalize v.1 + collisionTime ε p.1 p.2 • v.2 = w
    simp only [K, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, real_inner_comm p.2]
    module

end TauCeti.HardSphere
