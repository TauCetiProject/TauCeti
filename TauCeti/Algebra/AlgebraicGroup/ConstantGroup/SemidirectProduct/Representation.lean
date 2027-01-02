/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Representations of the semidirect product with a finite constant group

Let a finite group `Q` act on an affine group `G = Spec H` by `ρ : Q →* Aut H`, and let `M` be a
representation of the semidirect product `G ⋊ Q`. Restrict `M` to `G`, and let `F` be the action on
`M` of an element `q` of `Q`. Then `F g = q(g) F` for all points `g` of `G`, so `F` is a morphism
from the restriction of `M` to its twist by `q`, and the action of `(g, q)` on `M` is `g F`. So a
question on the points of `G ⋊ Q` over `q` becomes a question on the endomorphisms `g F` of a
representation of `G`.

## Main results

* `TauCeti.ConstantGroup.basePointsRepresentation_semidirectPoint`: the action of `(g, q)` is the
  composite of the actions of `g` and `q`.
* `TauCeti.ConstantGroup.rTensor_coact_corestrict_coordinateInl`: the action of `q` is a morphism to
  the twist by `q`.
* `TauCeti.ConstantGroup.exists_isFaithful_intertwiner`: over a field, if `G` is of finite type,
  then `G` has a faithful representation with such an endomorphism `F`, whose order divides that of
  `q`.

## References

* A. Borel, *Automorphic L-functions*, §2.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.Comodule TauCeti.HopfAlgebra
  WithConv
open scoped TensorProduct

namespace TauCeti.ConstantGroup

universe u

section Ring

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {Q : Type u} [Group Q]
  [Finite Q] (ρ : Q →* Aut H) (M : Type u) [AddCommGroup M] [Module R M]
  [Comodule R (action ρ).coordinateHopfAlgebra M]

/-- On a representation of `G ⋊ Q`, the action of a pair `(g, q)` is the composite of the actions
of `g`, by restriction of the representation to `G`, and of `q`. -/
theorem basePointsRepresentation_semidirectPoint (x : WithConv (H →ₐ[R] R) ⋊[pointsAction ρ R] Q) :
    basePointsRepresentation M (semidirectPoint ρ R x) =
      (letI : Comodule R H M := Corestrict (action ρ).coordinateInl.hom.toCoalgHom
       basePointsRepresentation (H := H) M x.left) *
        basePointsRepresentation M (semidirectPoint ρ R (inr x.right)) := by
  rw [basePointsRepresentation_corestrict, ← semidirectPoint_inl, ← map_mul, ← map_mul,
    inl_left_mul_inr_right]

/-- On a representation of `G ⋊ Q`, the action of an element `q` of `Q` is a morphism from the
restriction of the representation to `G` to its twist by the action of `q` on `G`. -/
theorem rTensor_coact_corestrict_coordinateInl (q : Q) :
    letI : Comodule R H M := Corestrict (action ρ).coordinateInl.hom.toCoalgHom
    (basePointsRepresentation M (semidirectPoint ρ R (inr q))).rTensor H ∘ₗ
        coact (R := R) (C := H) (M := M) =
      corestrictCoact (M := M) ((ρ q)⁻¹).asIso.hom.hom.toCoalgHom ∘ₗ
        basePointsRepresentation M (semidirectPoint ρ R (inr q)) := by
  let c : Comodule R H M := Corestrict (action ρ).coordinateInl.hom.toCoalgHom
  refine (PointRepresentation.map_coact_iff_baseChange_comp_endOfPoint c
    (Corestrict ((ρ q)⁻¹).asIso.hom.hom.toCoalgHom) _).mpr fun A p ↦ ?_
  -- The points of `G` act through the semidirect product.
  have hc (g : WithConv (H →ₐ[R] A)) : endOfPoint (H := H) M g.ofConv =
      endOfPoint M (semidirectPoint ρ A (inl g)).ofConv := by
    rw [semidirectPoint_inl, BialgHom.mapDomain_apply, ofConv_toConv]
    exact endOfPoint_corestrict (action ρ).coordinateInl.hom g.ofConv
  -- In `G ⋊ Q` we have `(1, q) (p, 1) = (q(p), 1) (1, q)`.
  have hq := congrArg (fun x ↦ endOfPoint M (semidirectPoint ρ A x).ofConv) (inr_mul_inl q p)
  simp only [map_mul, endOfPoint_convMul] at hq
  have hp : p.ofConv.comp (((ρ q)⁻¹).asIso.hom.hom : H →ₐ[R] H) =
      (pointsAction ρ A q p).ofConv := by
    rw [pointsAction_apply, BialgHom.mapDomain_apply, ofConv_toConv]
  rw [endOfPoint_corestrict ((ρ q)⁻¹).asIso.hom.hom p.ofConv, hp, hc, hc,
    ← endOfPoint_mapValue_algebraOfId, mapValue_semidirectPoint_inr]
  exact hq

end Ring

/-- Let a finite group `Q` act on an affine group `G` of finite type over a field. For each element
`q` of `Q` there are a faithful representation `V` of `G` and an endomorphism `F` of `V` with
`F g = q(g) F` for all points `g` of `G`, such that the order of `F` divides that of `q`, and such
that `g F` is semisimple if the point `(g, q)` of `G ⋊ Q` is. These are the restriction to `G` of a
faithful representation of `G ⋊ Q` and the action of `q` on it. -/
theorem exists_isFaithful_intertwiner {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] {Q : Type u} [Group Q] [Finite Q] (ρ : Q →* Aut H) (q : Q) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Comodule k H V)
      (F : Module.End k V), IsFaithful (k := k) (H := H) (V := V) ∧
        F.rTensor H ∘ₗ coact (R := k) (C := H) (M := V) =
          corestrictCoact (M := V) ((ρ q)⁻¹).asIso.hom.hom.toCoalgHom ∘ₗ F ∧
        F ^ orderOf q = 1 ∧
        ∀ g : WithConv (H →ₐ[k] k), IsSemisimplePoint (semidirectPoint ρ k ⟨g, q⟩) →
          Module.End.IsSemisimple (basePointsRepresentation V g * F) := by
  obtain ⟨M, hM⟩ := exists_isFaithful (k := k) (H := (action ρ).coordinateHopfAlgebra)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let c : Comodule k H M := Corestrict (action ρ).coordinateInl.hom.toCoalgHom
  refine ⟨M, inferInstance, inferInstance, c,
    basePointsRepresentation M (semidirectPoint ρ k (inr q)),
    isFaithful_corestrict_of_surjective _ (action ρ).coordinateInl_surjective hM,
    rTensor_coact_corestrict_coordinateInl ρ M q, ?_, fun g hg ↦ ?_⟩
  · rw [← map_pow, ← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one, map_one]
  · have h := (isSemisimple_endOfPoint_iff_basePointsRepresentation _).mp
      (hg.isSemisimple_endOfPoint M)
    rwa [basePointsRepresentation_semidirectPoint] at h

end TauCeti.ConstantGroup
