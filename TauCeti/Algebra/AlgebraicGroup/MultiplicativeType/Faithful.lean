/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
import TauCeti.Algebra.Bialgebra.GroupLike.Descent

/-!
# Geometric characters determine morphisms to groups of multiplicative type

If an affine group's target is of multiplicative type, a homomorphism to that target is
determined by its pullback on geometric characters. Contravariantly, a coordinate Hopf map
whose source is of multiplicative type is determined by its map on geometric group-like
elements. These elements span after extension to an algebraic closure, and scalar extension
detects equality of the original coordinate maps.

Injectivity is detected in the same way: a coordinate Hopf map whose source is of multiplicative
type is injective if it is injective on geometric characters
(`TauCeti.multiplicativeTypeCommHopfAlgProperty.hom_injective_of_geometricCharacterMap_injective`).

Only the target group must be of multiplicative type; the source group need not be of finite
type. No perfectness or smoothness hypothesis is needed, so this also applies to nonreduced
groups of multiplicative type. The representation-valued formulation retains the Galois action
and supplies uniqueness in the character-group classification.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.multiplicativeTypeCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
variable {K : _root_.CommHopfAlgCat.{u} k}

/-- A coordinate morphism out of a multiplicative-type Hopf algebra is determined by its
action on geometric characters. The target coordinate algebra is arbitrary. -/
theorem geometricCharacterMap_injective (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    Function.Injective (CommHopfAlgCat.geometricCharacterMap (H := H.obj) (K := K)) := by
  intro f g hfg
  simp only [CommHopfAlgCat.geometricCharacterMap_eq_mapGroupLike,
    CommHopfAlgCat.hom_baseChangeMap] at hfg
  exact _root_.CommHopfAlgCat.hom_ext
    (BialgHom.mapGroupLike_tensorProductMap_injective hH.span_groupLike_algebraicClosure_eq_top hfg)

/-- A coordinate morphism out of a multiplicative-type Hopf algebra is injective if it is injective
on geometric characters. The target coordinate algebra is arbitrary. -/
theorem hom_injective_of_geometricCharacterMap_injective
    (hH : multiplicativeTypeCommHopfAlgProperty k H) {f : H.obj ⟶ K}
    (hf : Function.Injective (CommHopfAlgCat.geometricCharacterMap f)) :
    Function.Injective f.hom := by
  let g : AlgebraicClosure k ⊗[k] H →ₐc[AlgebraicClosure k] AlgebraicClosure k ⊗[k] K :=
    Bialgebra.TensorProduct.map (BialgHom.id _ _) f.hom
  have hg : Function.Injective g.mapGroupLike := by
    simpa only [CommHopfAlgCat.geometricCharacterMap_eq_mapGroupLike,
      CommHopfAlgCat.hom_baseChangeMap] using hf
  have hli := (linearIndep_groupLikeVal (R := AlgebraicClosure k)
    (A := AlgebraicClosure k ⊗[k] K)).comp g.mapGroupLike hg
  -- The images of the group-like elements of the source are distinct group-like elements.
  have hcomp : GroupLike.val ∘ g.mapGroupLike =
      (g : AlgebraicClosure k ⊗[k] H →ₗ[AlgebraicClosure k] AlgebraicClosure k ⊗[k] K) ∘
        GroupLike.val :=
    funext g.val_mapGroupLike
  rw [hcomp] at hli
  have hbase : Function.Injective g :=
    LinearMap.injective_of_linearIndependent hH.span_groupLike_algebraicClosure_eq_top hli
  refine fun x y h ↦ Algebra.TensorProduct.includeRight_injective (A := AlgebraicClosure k)
    (FaithfulSMul.algebraMap_injective k _) (hbase ?_)
  simp [g, h]

/-- Equality of the induced Galois-equivariant character maps detects equality of coordinate
morphisms out of a multiplicative-type Hopf algebra. -/
theorem geometricCharacterRepresentationMap_injective
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    Function.Injective
      (CommHopfAlgCat.geometricCharacterRepresentationMap (H := H.obj) (K := K)) := by
  intro f g hfg
  apply hH.geometricCharacterMap_injective
  apply MonoidHom.ext
  intro x
  have hx : CommHopfAlgCat.additiveCharacterMap f (Additive.ofMul x) =
      CommHopfAlgCat.additiveCharacterMap g (Additive.ofMul x) :=
    (CommHopfAlgCat.geometricCharacterRepresentationMap_hom_apply f _).symm.trans
      ((congrArg (fun q ↦ q.hom (Additive.ofMul x)) hfg).trans
        (CommHopfAlgCat.geometricCharacterRepresentationMap_hom_apply g _))
  exact (CommHopfAlgCat.toMul_additiveCharacterMap f (Additive.ofMul x)).symm.trans
    ((congrArg Additive.toMul hx).trans
      (CommHopfAlgCat.toMul_additiveCharacterMap g (Additive.ofMul x)))

end TauCeti.multiplicativeTypeCommHopfAlgProperty
