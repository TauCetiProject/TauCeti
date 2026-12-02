/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.FiniteCore
public import TauCeti.Geometry.Manifold.PontryaginThom.Framing
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# The Pontryagin–Thom collapse of two framed points of the circle

Let `N = {e₀, -e₀}` be two antipodal points of the circle `S¹`, the unit sphere of `ℝ²`, framed in
codimension one. The collapse `S¹ → S¹` of a framed tube around `N` has degree the sum of the
signs of the two framings
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_sum`).

* With framings of the same orientation the collapse has degree twice the sign of the framing at
  `e₀`, read against the orientation of the circle by the chart `ℝ → S¹` of the complement of the
  basepoint (`TauCeti.Examples.PontryaginThomCircle.degree_twoPointTube`): `2` when the framings
  agree with that orientation, `-2` otherwise. The tube is the right half circle
  `u ↦ (1, u) / ‖(1, u)‖` around `e₀` and its image under the antipodal map around `-e₀`. The
  antipodal map of the circle is homotopic to the identity, through the rotations by the angles
  `π t`, since the rotation `(x, y) ↦ (-y, x)` by a right angle is a unit tangent field; so it has
  degree `1` (`TauCeti.HomologicalOrientation.degree_neg_id_of_inner_eq_zero`), and the two
  framings have the same sign.
* Reversing the framing at `-e₀` gives a collapse of degree `0`
  (`TauCeti.Examples.PontryaginThomCircle.degree_twoPointTube'`): the reversed framing has the
  opposite sign (`TauCeti.degree_pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`).
* With no framed point at all, the collapse is the constant map to the basepoint, of degree `0`.

The tubes are open embeddings by invariance of domain
(`Continuous.isOpenEmbedding_of_injective`). The degrees do not depend on the orientation `o` of
the circle, which is used on both source and target. The sign of the degree in the first case is
that of the framing at `e₀` relative to the chart of the sphere
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex`).

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia,
  1965, §7.
-/

public section

noncomputable section

open Function Metric Module Set Topology

namespace TauCeti.Examples.PontryaginThomCircle

/-- The circle `S¹`, the unit sphere of `ℝ²`; it is also the sphere onto which collapses in
codimension one are taken. -/
local notation "𝕊¹" => sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1

/-- The vector `(1, u)` of `ℝ²`. -/
private def liftVec (u : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin (1 + 1)) :=
  EuclideanSpace.single 0 1 + u 0 • EuclideanSpace.single 1 1

private theorem liftVec_apply_zero (u : Fin 1 → ℝ) : liftVec u 0 = 1 := by
  simp [liftVec]

private theorem liftVec_apply_one (u : Fin 1 → ℝ) : liftVec u 1 = u 0 := by
  simp [liftVec]

private theorem norm_liftVec_ne_zero (u : Fin 1 → ℝ) : ‖liftVec u‖ ≠ 0 := by
  refine norm_ne_zero_iff.2 fun h ↦ ?_
  simpa [h] using liftVec_apply_zero u

/-- The point `(1, u) / ‖(1, u)‖` of the right half of the circle. -/
def halfCircle (u : Fin 1 → ℝ) : 𝕊¹ :=
  ⟨‖liftVec u‖⁻¹ • liftVec u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_liftVec_ne_zero u)]⟩

private theorem halfCircle_apply_zero (u : Fin 1 → ℝ) :
    (halfCircle u : EuclideanSpace ℝ (Fin (1 + 1))) 0 = ‖liftVec u‖⁻¹ := by
  simp [halfCircle, liftVec_apply_zero]

private theorem halfCircle_apply_one (u : Fin 1 → ℝ) :
    (halfCircle u : EuclideanSpace ℝ (Fin (1 + 1))) 1 = ‖liftVec u‖⁻¹ * u 0 := by
  simp [halfCircle, liftVec_apply_one]

private theorem pos_halfCircle_apply_zero (u : Fin 1 → ℝ) :
    0 < (halfCircle u : EuclideanSpace ℝ (Fin (1 + 1))) 0 := by
  rw [halfCircle_apply_zero]
  exact inv_pos.2 ((norm_nonneg _).lt_of_ne' (norm_liftVec_ne_zero u))

private theorem isOpenEmbedding_halfCircle : IsOpenEmbedding halfCircle := by
  have hlift : Continuous liftVec := by unfold liftVec; fun_prop
  have hcont : Continuous halfCircle :=
    (((continuous_norm.comp hlift).inv₀ norm_liftVec_ne_zero).smul hlift).subtype_mk _
  refine hcont.isOpenEmbedding_of_injective (E := Fin 1 → ℝ) (F := EuclideanSpace ℝ (Fin 1)) ?_
    (by rw [finrank_fin_fun, finrank_euclideanSpace_fin])
  -- The first coordinate recovers `‖(1, u)‖⁻¹`, and then the second recovers `u`.
  intro u u' h
  have h₀ := congrArg (fun x : 𝕊¹ ↦ (x : EuclideanSpace ℝ (Fin (1 + 1))) 0) h
  have h₁ := congrArg (fun x : 𝕊¹ ↦ (x : EuclideanSpace ℝ (Fin (1 + 1))) 1) h
  simp only [halfCircle_apply_zero, halfCircle_apply_one] at h₀ h₁
  rw [h₀] at h₁
  refine funext (Fin.forall_fin_one.2 ?_)
  exact mul_left_cancel₀ (inv_ne_zero (norm_liftVec_ne_zero u')) h₁

/-- Gluing an open embedding `a` into the right half circle with the antipode of another one `b`
gives an open embedding of `Bool × ℝ`. -/
private theorem isOpenEmbedding_cond {a b : (Fin 1 → ℝ) → 𝕊¹} (ha : IsOpenEmbedding a)
    (hb : IsOpenEmbedding b) (ha₀ : ∀ u, 0 < (a u : EuclideanSpace ℝ (Fin (1 + 1))) 0)
    (hb₀ : ∀ u, 0 < (b u : EuclideanSpace ℝ (Fin (1 + 1))) 0) :
    IsOpenEmbedding fun p : Bool × (Fin 1 → ℝ) ↦ bif p.1 then a p.2 else -b p.2 := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun c ↦ ?_) ?_
    (isOpenMap_prod_of_discrete_left.2 fun c ↦ ?_)
  · cases c
    · exact hb.continuous.neg
    · exact ha.continuous
  · rintro ⟨c, u⟩ ⟨c', u'⟩ h
    -- The first coordinate is negative on the antipodal image and positive on the right half.
    have h₀ := congrArg (fun x : 𝕊¹ ↦ (x : EuclideanSpace ℝ (Fin (1 + 1))) 0) h
    cases c <;> cases c' <;> simp only [Bool.cond_false, Bool.cond_true, coe_neg_sphere,
      PiLp.neg_apply] at h h₀
    · rw [hb.injective (neg_injective h)]
    · linarith [ha₀ u', hb₀ u]
    · linarith [ha₀ u, hb₀ u']
    · rw [ha.injective h]
  · cases c
    · exact (Homeomorph.neg 𝕊¹).isOpenMap.comp hb.isOpenMap
    · exact ha.isOpenMap

/-- A framed tube around the antipodal points `e₀` and `-e₀` of the circle, with framings of the
same orientation: the right half circle around `e₀` and its antipodal image around `-e₀`. -/
def twoPointTube (p : Bool × (Fin 1 → ℝ)) : 𝕊¹ :=
  bif p.1 then halfCircle p.2 else -halfCircle p.2

/-- The tube `twoPointTube` with the framing at `-e₀` reversed. -/
def twoPointTube' (p : Bool × (Fin 1 → ℝ)) : 𝕊¹ :=
  bif p.1 then halfCircle p.2 else -halfCircle (-p.2)

/-- `twoPointTube` is a framed tube around `e₀` and `-e₀`. -/
theorem isFramedTube_twoPointTube :
    IsFramedTube (fun c ↦ twoPointTube (c, 0)) twoPointTube :=
  ⟨isOpenEmbedding_cond isOpenEmbedding_halfCircle isOpenEmbedding_halfCircle
    pos_halfCircle_apply_zero pos_halfCircle_apply_zero, fun _ ↦ rfl⟩

/-- `twoPointTube'` is a framed tube around `e₀` and `-e₀`. -/
theorem isFramedTube_twoPointTube' :
    IsFramedTube (fun c ↦ twoPointTube' (c, 0)) twoPointTube' :=
  ⟨isOpenEmbedding_cond isOpenEmbedding_halfCircle
    (isOpenEmbedding_halfCircle.comp (Homeomorph.neg (Fin 1 → ℝ)).isOpenEmbedding)
    pos_halfCircle_apply_zero fun _ ↦ pos_halfCircle_apply_zero _, fun _ ↦ rfl⟩

variable (o : HomologicalOrientation 𝕊¹ (EuclideanSpace ℝ (Fin 1)) 1)

private theorem connectedSpace_circle : ConnectedSpace 𝕊¹ :=
  connectedSpace_euclideanSphere (by simp)

/-- The rotation `(x, y) ↦ (-y, x)` of `ℝ²` by a right angle. -/
private def rotVec (x : EuclideanSpace ℝ (Fin (1 + 1))) : EuclideanSpace ℝ (Fin (1 + 1)) :=
  -(x 1) • EuclideanSpace.single 0 1 + x 0 • EuclideanSpace.single 1 1

private theorem norm_rotVec (x : EuclideanSpace ℝ (Fin (1 + 1))) : ‖rotVec x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, rotVec, add_comm]

/-- The rotation of the circle by a right angle. -/
private def rotate : C(𝕊¹, 𝕊¹) :=
  ⟨fun x ↦ ⟨rotVec x, by simp [norm_rotVec]⟩, by unfold rotVec; fun_prop⟩

/-- The rotation by a right angle is a unit tangent field of the circle. -/
private theorem inner_rotate (x : 𝕊¹) :
    inner ℝ (x : EuclideanSpace ℝ (Fin (1 + 1)))
      (rotate x : EuclideanSpace ℝ (Fin (1 + 1))) = 0 := by
  simp [rotate, rotVec, PiLp.inner_apply, Fin.sum_univ_two]
  ring

variable (s₀ : 𝕊¹)

/-- Two tubes given by the same function have the same collapse onto the sphere. -/
private theorem pontryaginThomSphereMap_congr {τ₁ τ₂ : Unit × (Fin 1 → ℝ) → 𝕊¹}
    (h₁ : IsOpenEmbedding τ₁) (h₂ : IsOpenEmbedding τ₂) (e : τ₁ = τ₂) :
    pontryaginThomSphereMap h₁ s₀ = pontryaginThomSphereMap h₂ s₀ := by
  subst e
  rfl

/-- The collapse of the tube around `-e₀` has the same degree as the collapse of the tube around
`e₀`: it is the latter precomposed with the antipodal map, of degree `1`. -/
private theorem degree_twoPointTube_false :
    o.degree o finrank_euclideanSpace_fin (pontryaginThomSphereMap
      (isFramedTube_twoPointTube.comp_prodMap_const (isOpen_discrete {false})).isOpenEmbedding s₀) =
    o.degree o finrank_euclideanSpace_fin (pontryaginThomSphereMap
      (isFramedTube_twoPointTube.comp_prodMap_const (isOpen_discrete {true})).isOpenEmbedding
        s₀) := by
  have := connectedSpace_circle
  have ht := (isFramedTube_twoPointTube.comp_prodMap_const (isOpen_discrete {true})).isOpenEmbedding
  rw [pontryaginThomSphereMap_congr s₀
      (isFramedTube_twoPointTube.comp_prodMap_const (isOpen_discrete {false})).isOpenEmbedding
      ((Homeomorph.neg 𝕊¹).isOpenEmbedding.comp ht) (funext fun _ ↦ by simp [twoPointTube]),
    pontryaginThomSphereMap_homeomorph_comp ht,
    o.degree_comp o o finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin (map_continuous _).isProperMap (map_continuous _).isProperMap]
  have hneg : ((Homeomorph.neg 𝕊¹).symm : C(𝕊¹, 𝕊¹)) = -ContinuousMap.id 𝕊¹ :=
    ContinuousMap.ext fun _ ↦ by simp
  rw [hneg, o.degree_neg_id_of_inner_eq_zero _ rotate inner_rotate, mul_one]

/-- **Two framed points of the circle with framings of the same orientation.** The collapse
`S¹ → S¹` of the framed tube around `e₀` and `-e₀` given by the right half circle and its
antipodal image has degree twice the sign of the framing at `e₀`: for an orientation `oV` of `ℝ`,
twice the product of the signs of the chart `ℝ → S¹` of the complement of the basepoint and of the
framing `v ↦ twoPointTube (true, v)`. So it is `2` exactly when this framing agrees with the
orientation of the circle by the chart, and `-2` otherwise. -/
theorem degree_twoPointTube (oV : HomologicalOrientation (Fin 1 → ℝ) (Fin 1 → ℝ) 1) :
    o.degree o finrank_euclideanSpace_fin
        (pontryaginThomSphereMap isFramedTube_twoPointTube.isOpenEmbedding s₀) =
      2 * (oV.localIndex o ((onePointHomeomorphSphere 1 s₀ : C(OnePoint (Fin 1 → ℝ), 𝕊¹)).comp
          ⟨((↑) : (Fin 1 → ℝ) → OnePoint (Fin 1 → ℝ)), OnePoint.continuous_coe⟩) 0 *
        oV.localIndex o ⟨fun v ↦ twoPointTube (true, v),
          isFramedTube_twoPointTube.isOpenEmbedding.continuous.comp (.prodMk_right true)⟩ 0) := by
  rw [isFramedTube_twoPointTube.degree_pontryaginThomSphereMap_eq_sum o o
      finrank_euclideanSpace_fin s₀ le_rfl,
    Fintype.sum_bool, degree_twoPointTube_false, ← two_mul]
  -- Both points contribute the degree of the collapse of the framed point `e₀`, whose framing is
  -- `v ↦ twoPointTube (true, v)` by definition of the composite tube.
  exact congrArg (2 * ·) <| (isFramedTube_twoPointTube.comp_prodMap_const (isOpen_discrete {true}))
    |>.degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex o o
      finrank_euclideanSpace_fin oV s₀ le_rfl

/-- **Two framed points of the circle with framings of opposite orientations.** Reversing the
framing at `-e₀` of `twoPointTube` gives a collapse `S¹ → S¹` of degree `0`: the two framed points
now contribute opposite signs. -/
theorem degree_twoPointTube' :
    o.degree o finrank_euclideanSpace_fin
      (pontryaginThomSphereMap isFramedTube_twoPointTube'.isOpenEmbedding s₀) = 0 := by
  have := connectedSpace_circle
  set A : ((Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))ˣ := -1
  have hf :=
    (isFramedTube_twoPointTube.comp_prodMap_const (isOpen_discrete {false})).isOpenEmbedding
  -- At `-e₀` the reversed tube is the original one reframed by `-1`.
  have hfalse := degree_pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const o o
    finrank_euclideanSpace_fin hf A s₀ (ContinuousMap.id 𝕊¹)
  rw [ContinuousMap.comp_id, ContinuousMap.comp_id, ← pontryaginThomSphereMap_congr s₀
      (isFramedTube_twoPointTube'.comp_prodMap_const (isOpen_discrete {false})).isOpenEmbedding _
      (funext fun _ ↦ by simp [twoPointTube, twoPointTube', A]),
    degree_twoPointTube_false] at hfalse
  rw [isFramedTube_twoPointTube'.degree_pontryaginThomSphereMap_eq_sum o o
      finrank_euclideanSpace_fin s₀ le_rfl,
    Fintype.sum_bool, hfalse,
    pontryaginThomSphereMap_congr s₀ _
      (isFramedTube_twoPointTube.comp_prodMap_const (isOpen_discrete {true})).isOpenEmbedding
      (funext fun _ ↦ by simp [twoPointTube, twoPointTube'])]
  -- The reframing by `-1` reverses the orientation of the line.
  have hdet : (A : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)).det = -1 := by
    have hA : ((A : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) =
        (-1 : ℝ) • LinearMap.id := by
      ext
      simp [A]
    rw [ContinuousLinearMap.det, hA, LinearMap.det_smul, LinearMap.det_id, finrank_fin_fun]
    norm_num
  -- The two summands are the collapses of the same tube, with the signs `1` and `-1`.
  simp [hdet]

/-- **An empty framed submanifold.** With no framed point, the collapse `S¹ → S¹` is the constant
map to the basepoint: the tube is empty, so every point lies outside it. -/
example {τ : Empty × (Fin 1 → ℝ) → 𝕊¹} (h : IsFramedTube Empty.elim τ) :
    pontryaginThomSphereMap h.isOpenEmbedding s₀ = ContinuousMap.const 𝕊¹ s₀ :=
  ContinuousMap.ext fun _ ↦ pontryaginThomSphereMap_of_notMem_range _ _ (by simp)

/-- **An empty framed submanifold.** With no framed point, the collapse `S¹ → S¹` has degree `0`. -/
example {τ : Empty × (Fin 1 → ℝ) → 𝕊¹} (h : IsFramedTube Empty.elim τ) :
    o.degree o finrank_euclideanSpace_fin (pontryaginThomSphereMap h.isOpenEmbedding s₀) = 0 := by
  simp [h.degree_pontryaginThomSphereMap_eq_sum o o finrank_euclideanSpace_fin s₀ le_rfl]

end TauCeti.Examples.PontryaginThomCircle
