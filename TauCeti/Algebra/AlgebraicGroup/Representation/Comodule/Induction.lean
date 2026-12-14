/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Restrict

import all TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence

/-!
# Restriction and induction of point representations

Let `q : H →ₐc[R] K` be a morphism of commutative Hopf algebras over a commutative ring `R`. It
is the coordinate map of a homomorphism of affine groups from the group `G_K` represented by `K`
to the group `G_H` represented by `H`; when `q` is surjective, `G_K` is a closed subgroup of
`G_H`. This file restricts natural point representations of `G_H` to `G_K`, induces
representations of `G_K` to `G_H` when `H` is flat over `R`, and proves Frobenius reciprocity:
restriction is left adjoint to induction.

Restriction is defined on points: a point `x` of `G_K` acts through its image `x ∘ q` in `G_H`.
Under the dictionary between point representations and comodules it is corestriction of
comodules along `q`. The induced representation of `W` has underlying module the cotensor
equalizer `TauCeti.Comodule.induced q W ⊆ W ⊗[R] H`, the algebraic form of the functions `F` on
`G_H` with values in `W` such that `F((h ∘ q) g) = h • F(g)` for `h` in `G_K`, where `h ∘ q` is
the image of `h` in `G_H`, and `G_H` acts on it through the comodule point action. The
adjunction is the reciprocity adjunction of comodules, transported along the dictionary. Its
counit is evaluation at the identity, by the counit of `H`, and its unit sends a vector to its
coaction, the algebraic form of its orbit map.

No finiteness or flatness is required of the representations, `K` need not be flat, and `q`
need not be surjective. The two Hopf algebras lie in one universe, so that the two groups take
their points in the same category of algebras, and an induced representation lies in a universe
containing that of `H`, because its module is a submodule of `W ⊗[R] H`.

## Main declarations

* `TauCeti.HopfAlgebra.PointRepresentation.restrict`: restriction of a natural point action along
  a morphism of Hopf algebras, and `toComodule_restrict`: its comodule is the corestriction.
* `TauCeti.PointRepresentationCat.restrict`: the restriction functor, and
  `TauCeti.PointRepresentationCat.restrictCompToComoduleIso`: its comparison with
  `TauCeti.ComoduleCat.corestrict`.
* `TauCeti.PointRepresentationCat.inducedFunctor`: the induction functor, and
  `TauCeti.PointRepresentationCat.inducedFunctorCompToComoduleIso`: its comparison with
  `TauCeti.ComoduleCat.inducedFunctor`.
* `TauCeti.PointRepresentationCat.inducedAdjunction`: restriction is left adjoint to induction,
  with its unit, counit and both directions of its bijection on morphisms in
  `coe_inducedAdjunction_unit_app_apply`, `inducedAdjunction_counit_app_apply`,
  `coe_inducedAdjunction_homEquiv_apply` and `inducedAdjunction_homEquiv_symm_apply`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3–I.3.4.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 4(a), Remark 4.1.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti

universe u v w

variable {R : Type u} [CommRing R]
variable {H K : Type v} [CommRing H] [HopfAlgebra R H] [CommRing K] [HopfAlgebra R K]

namespace HopfAlgebra.PointRepresentation

variable {V : Type w} [AddCommMonoid V] [Module R V]

/-- The restriction of a natural point representation along a morphism `q : H →ₐc[R] K` of Hopf
algebras: a point `x` of the group represented by `K` acts as its image `x ∘ q` in the group
represented by `H`. -/
noncomputable def restrict (q : H →ₐc[R] K)
    (Theta : PointRepresentation (R := R) (H := H) (V := V)) :
    PointRepresentation (R := R) (H := K) (V := V) :=
  CommHopfAlgCat.Hom.mapPointsFunctor (CommHopfAlgCat.ofHom q) ≫ Theta

/-- A point acts in the restricted representation as its image under the morphism of groups. -/
@[simp]
theorem restrict_action (q : H →ₐc[R] K)
    (Theta : PointRepresentation (R := R) (H := H) (V := V))
    (A : CommAlgCat.{max u v w} R) (x : points (H := K) A) :
    (Theta.restrict q).action A x = Theta.action A (BialgHom.mapDomain q x) := by
  rw [action_def, action_def]
  -- By definition, `restrict` is the composite `mapPointsFunctor (ofHom q) ≫ Theta` of natural
  -- transformations, and the component of `mapPointsFunctor (ofHom q)` at `A` is
  -- `GrpCat.ofHom (BialgHom.mapDomain q)`. So the left side is the right side, with the
  -- composite of group homomorphisms applied to `x` one factor at a time. This cannot be
  -- rewritten with `ConcreteCategory.comp_apply`: the composite has source `pointsFunctor.obj A`,
  -- while `x` is a point of `points A`.
  rfl

/-- Restricting along the identity morphism does nothing. -/
@[simp]
theorem restrict_id (Theta : PointRepresentation (R := R) (H := H) (V := V)) :
    Theta.restrict (BialgHom.id R H) = Theta := by
  apply PointRepresentation.ext
  intro A x
  rw [restrict_action, BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- Restricting along a composite is restricting in two steps. -/
theorem restrict_comp {L : Type v} [CommRing L] [HopfAlgebra R L] (q : H →ₐc[R] K)
    (r : K →ₐc[R] L) (Theta : PointRepresentation (R := R) (H := H) (V := V)) :
    Theta.restrict (r.comp q) = (Theta.restrict q).restrict r := by
  apply PointRepresentation.ext
  intro A x
  rw [restrict_action, restrict_action, restrict_action, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply]

/-- The restriction of the point representation of a comodule is the point representation of
its corestriction. -/
theorem restrict_ofComodule (q : H →ₐc[R] K) (rho : Comodule R H V) :
    (ofComodule rho).restrict q =
      ofComodule (letI := rho; Comodule.Corestrict (M := V) q.toCoalgHom) := by
  apply PointRepresentation.ext
  intro A x
  apply Units.ext
  rw [restrict_action, ofComodule_action_val_eq_endOfPoint,
    ofComodule_action_val_eq_endOfPoint]
  let := rho
  rw [Comodule.endOfPoint_corestrict, BialgHom.mapDomain_apply, ofConv_toConv]

/-- The comodule of a restricted point representation is the corestriction of the comodule of
the original one. -/
theorem toComodule_restrict (q : H →ₐc[R] K)
    (Theta : PointRepresentation (R := R) (H := H) (V := V)) :
    toComodule (Theta.restrict q) =
      (letI := toComodule Theta; Comodule.Corestrict (M := V) q.toCoalgHom) := by
  conv_lhs => rw [← ofComodule_toComodule Theta]
  rw [restrict_ofComodule, toComodule_ofComodule]

end HopfAlgebra.PointRepresentation

namespace PointRepresentationCat

attribute [local instance] Comodule.cofree

section Restrict

variable (q : H →ₐc[R] K)

/-- Restriction of natural point representations along a morphism `q : H →ₐc[R] K` of Hopf
algebras, that is, along the homomorphism from the group represented by `K` to the group
represented by `H`. It keeps the underlying module and linear maps. -/
-- Exposed so that the underlying module of a restricted representation is the original one.
@[expose]
noncomputable def restrict :
    PointRepresentationCat.{u, v, w} R H ⥤ PointRepresentationCat.{u, v, w} R K where
  obj V := of R K V (V.representation.restrict q)
  map {V W} f :=
    { toLinearMap := f.toLinearMap
      intertwines := fun A x ↦ by
        rw [HopfAlgebra.PointRepresentation.restrict_action,
          HopfAlgebra.PointRepresentation.restrict_action]
        exact f.intertwines A _ }
  map_id V := Hom.ext R K (by rw [toLinearMap_id, toLinearMap_id])
  map_comp f g := Hom.ext R K (by rw [toLinearMap_comp, toLinearMap_comp])

/-- The action on a restricted representation is the restricted action. -/
@[simp]
theorem restrict_obj_representation (V : PointRepresentationCat.{u, v, w} R H) :
    ((restrict q).obj V).representation = V.representation.restrict q :=
  (rfl)

/-- Restriction leaves the underlying linear map of a morphism unchanged. -/
@[simp]
theorem restrict_map_toLinearMap {V W : PointRepresentationCat.{u, v, w} R H} (f : V ⟶ W) :
    ((restrict q).map f).toLinearMap = f.toLinearMap :=
  (rfl)

/-- Under the dictionary between point representations and comodules, restriction along `q` is
corestriction of comodules along `q`. The comparison is the identity on underlying modules. -/
noncomputable def restrictCompToComoduleIso :
    restrict q ⋙ toComodule R K ≅ toComodule R H ⋙ ComoduleCat.corestrict q.toCoalgHom :=
  NatIso.ofComponents
    (fun V ↦ ComoduleCat.isoOfLinearEquiv R K
      (M := (toComodule R K).obj ((restrict q).obj V))
      (N := (ComoduleCat.corestrict q.toCoalgHom).obj ((toComodule R H).obj V))
      (LinearEquiv.refl R V)
      (LinearMap.ext fun v ↦
        (LinearMap.congr_fun (TensorProduct.map_id (R := R) (M := V) (N := K)) _).trans
          (congrArg (fun c : Comodule R K V ↦ c.coact v)
            (HopfAlgebra.PointRepresentation.toComodule_restrict q V.representation))))
    (by
      intro V W f
      apply ComoduleCat.hom_ext
      intro v
      rfl)

/-- The comparison of restriction with corestriction is the identity on underlying modules. -/
-- Stated with `HEq`, as `toComodule_map_toLinearMap` is: `toComodule` is not exposed, so the
-- source and target of the comparison do not reduce to `V` in a statement.
theorem restrictCompToComoduleIso_hom_app_toLinearMap (V : PointRepresentationCat.{u, v, w} R H) :
    HEq ((restrictCompToComoduleIso q).hom.app V).toLinearMap (LinearMap.id : V →ₗ[R] V) :=
  (HEq.rfl)

end Restrict

variable [Module.Flat R H] (q : H →ₐc[R] K)

/-- Induction of natural point representations along a morphism `q : H →ₐc[R] K` of Hopf
algebras with `H` flat, from the group represented by `K` to the group represented by `H`. The
underlying module of the induced representation of `W` is the cotensor equalizer
`TauCeti.Comodule.induced q W` in `W ⊗[R] H`, on which points act through its comodule
structure. -/
-- Exposed so that the underlying module of an induced representation is the cotensor equalizer.
@[expose]
noncomputable def inducedFunctor :
    PointRepresentationCat.{u, v, max v w} R K ⥤ PointRepresentationCat.{u, v, max v w} R H where
  obj W := of R H (Comodule.induced q.toCoalgHom W)
    (HopfAlgebra.PointRepresentation.ofComodule inferInstance)
  map {W W'} f :=
    { toLinearMap := (Comodule.inducedMap q.toCoalgHom (Hom.toComoduleHom f)).toLinearMap
      intertwines :=
        (HopfAlgebra.PointRepresentation.map_coact_iff_baseChange_comp_ofComodule_action
          _ _ _).mp (Comodule.inducedMap q.toCoalgHom (Hom.toComoduleHom f)).map_coact }
  map_id W := Hom.ext R H (by
    simp only [toLinearMap_id, Hom.toComoduleHom_id, Comodule.inducedMap_id,
      Comodule.Hom.id_toLinearMap])
  map_comp f g := Hom.ext R H (by
    simp only [toLinearMap_comp, Hom.toComoduleHom_comp, Comodule.inducedMap_comp,
      Comodule.Hom.comp_toLinearMap])

/-- The action on an induced representation is the point representation of the induced
comodule. -/
@[simp]
theorem inducedFunctor_obj_representation (W : PointRepresentationCat.{u, v, max v w} R K) :
    ((inducedFunctor q).obj W).representation =
      HopfAlgebra.PointRepresentation.ofComodule
        (inferInstance : Comodule R H (Comodule.induced q.toCoalgHom W)) :=
  (rfl)

/-- A point acts on an induced representation by the comodule point action on the cotensor
equalizer. -/
theorem inducedFunctor_obj_action_val (W : PointRepresentationCat.{u, v, max v w} R K)
    (A : CommAlgCat.{max u v w} R) (x : HopfAlgebra.points (H := H) A) :
    (((inducedFunctor q).obj W).representation.action A x).val =
      Comodule.endOfPoint (Comodule.induced q.toCoalgHom W) x.ofConv :=
  HopfAlgebra.PointRepresentation.ofComodule_action_val_eq_endOfPoint _ A x

/-- Induction acts on a morphism `f` by `f ⊗ id` on the ambient tensor products. -/
@[simp]
theorem coe_inducedFunctor_map_apply {W W' : PointRepresentationCat.{u, v, max v w} R K}
    (f : W ⟶ W') (t : Comodule.induced q.toCoalgHom W) :
    (((inducedFunctor q).map f t).val : W' ⊗[R] H) = f.toLinearMap.rTensor H (t : W ⊗[R] H) :=
  Comodule.coe_inducedMap_apply q.toCoalgHom (Hom.toComoduleHom f) t

/-- Under the dictionary between point representations and comodules, induction along `q` is
cotensor induction of comodules along `q`. The comparison is the identity on underlying
modules. -/
noncomputable def inducedFunctorCompToComoduleIso :
    inducedFunctor q ⋙ toComodule R H ≅
      toComodule R K ⋙ ComoduleCat.inducedFunctor.{u, v, v, max v w} q.toCoalgHom :=
  NatIso.ofComponents
    (fun W ↦ ComoduleCat.isoOfLinearEquiv R H
      (M := (toComodule R H).obj ((inducedFunctor q).obj W))
      (N := (ComoduleCat.inducedFunctor q.toCoalgHom).obj ((toComodule R K).obj W))
      (LinearEquiv.refl R (Comodule.induced q.toCoalgHom W))
      (LinearMap.ext fun t ↦
        (LinearMap.congr_fun (TensorProduct.map_id (R := R)
          (M := Comodule.induced q.toCoalgHom W) (N := H)) _).trans
          (congrArg (fun c : Comodule R H (Comodule.induced q.toCoalgHom W) ↦ c.coact t)
            (HopfAlgebra.PointRepresentation.toComodule_ofComodule _))))
    (by
      intro V W f
      apply ComoduleCat.hom_ext
      intro v
      rfl)

/-- The comparison of induction with cotensor induction is the identity on underlying
modules. -/
-- Stated with `HEq`, for the same reason as `restrictCompToComoduleIso_hom_app_toLinearMap`.
theorem inducedFunctorCompToComoduleIso_hom_app_toLinearMap
    (W : PointRepresentationCat.{u, v, max v w} R K) :
    HEq ((inducedFunctorCompToComoduleIso q).hom.app W).toLinearMap
      (LinearMap.id : Comodule.induced q.toCoalgHom W →ₗ[R] Comodule.induced q.toCoalgHom W) :=
  (HEq.rfl)

/-- **Frobenius reciprocity for point representations.** Restriction along a morphism
`q : H →ₐc[R] K` of Hopf algebras with `H` flat is left adjoint to induction. This is the
reciprocity adjunction `TauCeti.ComoduleCat.inducedAdjunction` of comodules, transported along
the dictionary between point representations and comodules. -/
noncomputable def inducedAdjunction :
    restrict.{u, v, max v w} q ⊣ inducedFunctor.{u, v, w} q :=
  (ComoduleCat.inducedAdjunction q.toCoalgHom).restrictFullyFaithful
    (toComoduleFullyFaithful R H) (toComoduleFullyFaithful R K)
    (restrictCompToComoduleIso q).symm (inducedFunctorCompToComoduleIso q).symm

/-- Induction is a right adjoint, so it preserves all limits: it is left exact. -/
instance : (inducedFunctor.{u, v, w} q).IsRightAdjoint :=
  (inducedAdjunction q).isRightAdjoint

/-- Restriction is a left adjoint, so it preserves all colimits. -/
instance : (restrict.{u, v, max v w} q).IsLeftAdjoint :=
  (inducedAdjunction q).isLeftAdjoint

/-- **Evaluation at the identity.** The counit of reciprocity applies the counit of `H` to the
second tensor factor of an element of the cotensor equalizer. -/
-- Not `@[simp]`: the source of the counit component is `(inducedFunctor q ⋙ restrict q).obj W`,
-- which `simp` rewrites by `Functor.comp_obj` before it could match this statement.
theorem inducedAdjunction_counit_app_apply (W : PointRepresentationCat.{u, v, max v w} R K)
    (t : Comodule.induced q.toCoalgHom W) :
    (inducedAdjunction q).counit.app W t = Comodule.cofreeCounit R H W (t : W ⊗[R] H) := by
  have h := (ComoduleCat.inducedAdjunction q.toCoalgHom).map_restrictFullyFaithful_counit_app
    (toComoduleFullyFaithful R H) (toComoduleFullyFaithful R K)
    (restrictCompToComoduleIso q).symm (inducedFunctorCompToComoduleIso q).symm W
  rw [ComoduleCat.inducedAdjunction_counit_app] at h
  -- The comodule functor keeps underlying maps (`toComodule_map_toLinearMap`) and both comparisons
  -- are the identity on underlying modules (`restrictCompToComoduleIso_hom_app_toLinearMap` and
  -- `inducedFunctorCompToComoduleIso_hom_app_toLinearMap`), so `h` at `t` is this evaluation of
  -- the comodule counit.
  exact (DFunLike.congr_fun h t).trans (Comodule.inducedEval_apply (M := W) q.toCoalgHom t)

/-- **The orbit map.** The unit of reciprocity sends a vector to its coaction, the function
`g ↦ g • v` on the group. -/
-- Not `@[simp]`, for the same reason as `inducedAdjunction_counit_app_apply`.
theorem coe_inducedAdjunction_unit_app_apply (V : PointRepresentationCat.{u, v, max v w} R H)
    (v : V) :
    (((inducedAdjunction q).unit.app V v).val : V ⊗[R] H) =
      Comodule.coact (R := R) (C := H) v := by
  have h := (ComoduleCat.inducedAdjunction q.toCoalgHom).map_restrictFullyFaithful_unit_app
    (toComoduleFullyFaithful R H) (toComoduleFullyFaithful R K)
    (restrictCompToComoduleIso q).symm (inducedFunctorCompToComoduleIso q).symm V
  rw [ComoduleCat.inducedAdjunction_unit_app] at h
  -- As for the counit, both comparisons are the identity on underlying modules, so `h` at `v` is
  -- the comodule unit `(id ⊗ id) (ρ v)` followed by the induced map `id ⊗ id` of the first
  -- comparison.
  have hv : (((inducedAdjunction q).unit.app V v).val : V ⊗[R] H) =
      LinearMap.rTensor H LinearMap.id
        (LinearMap.rTensor H LinearMap.id (Comodule.coact (R := R) (C := H) v)) :=
    (congrArg Subtype.val (DFunLike.congr_fun h v)).trans
      ((Comodule.coe_inducedMap_apply q.toCoalgHom _ _).trans
        (congrArg _ (Comodule.coe_inducedLift_apply (N := V) q.toCoalgHom _ v)))
  rw [hv, LinearMap.rTensor_id_apply, LinearMap.rTensor_id_apply]

/-- Reciprocity sends a morphism `g` out of a restricted representation to the morphism
`v ↦ (g ⊗ id) (ρ v)` into the induced representation: the function `x ↦ g (x • v)`. -/
theorem coe_inducedAdjunction_homEquiv_apply (V : PointRepresentationCat.{u, v, max v w} R H)
    (W : PointRepresentationCat.{u, v, max v w} R K) (g : (restrict q).obj V ⟶ W) (v : V) :
    (((inducedAdjunction q).homEquiv V W g v).val : W ⊗[R] H) =
      g.toLinearMap.rTensor H (Comodule.coact (R := R) (C := H) (M := V) v) := by
  have h : (inducedAdjunction q).homEquiv V W g v =
      (inducedFunctor q).map g ((inducedAdjunction q).unit.app V v) := by
    rw [Adjunction.homEquiv_unit, ConcreteCategory.comp_apply]
  rw [h]
  exact (coe_inducedFunctor_map_apply q g ((inducedAdjunction q).unit.app V v)).trans
    (congrArg (g.toLinearMap.rTensor H) (coe_inducedAdjunction_unit_app_apply q V v))

/-- The inverse of reciprocity composes a morphism into an induced representation with
evaluation at the identity. -/
theorem inducedAdjunction_homEquiv_symm_apply (V : PointRepresentationCat.{u, v, max v w} R H)
    (W : PointRepresentationCat.{u, v, max v w} R K) (φ : V ⟶ (inducedFunctor q).obj W) (v : V) :
    ((inducedAdjunction q).homEquiv V W).symm φ v =
      Comodule.cofreeCounit R H W ((φ v).val : W ⊗[R] H) :=
  (congrArg (fun m : (restrict q).obj V ⟶ W ↦ m v)
    ((inducedAdjunction q).homEquiv_counit V W φ)).trans
    ((ConcreteCategory.comp_apply ((restrict q).map φ) ((inducedAdjunction q).counit.app W) v).trans
      (inducedAdjunction_counit_app_apply q W (φ v)))

end PointRepresentationCat

end TauCeti
