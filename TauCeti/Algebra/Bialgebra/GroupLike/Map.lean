/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import TauCeti.Algebra.Coalgebra.GroupLike.Map
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Functoriality of group-like elements

A bialgebra morphism sends group-like elements to group-like elements and respects their
multiplication. This file bundles that operation as a monoid homomorphism and records that a
bialgebra equivalence induces a multiplicative equivalence of group-like elements.

## Main declarations

* `BialgHom.mapGroupLike`: the monoid homomorphism of group-like elements induced by a bialgebra
  morphism, compatible with `BialgHom.id` and `BialgHom.comp`, and injective when the morphism
  is (`BialgHom.mapGroupLike_injective`).
* `BialgHom.injective_of_mapGroupLike_injective`: conversely, a morphism injective on group-like
  elements is injective, if these span the source and are linearly independent in the target.
* `BialgEquiv.mapGroupLike`: the multiplicative equivalence of group-like elements induced by a
  bialgebra equivalence, upgrading `CoalgEquiv.mapGroupLike` and compatible with
  `BialgEquiv.refl`, `BialgEquiv.trans` and `BialgEquiv.symm`.
-/

public section

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Bialgebra R A] [Bialgebra R B] [Bialgebra R C]

namespace BialgHom

/-- A bialgebra morphism induces a monoid homomorphism on group-like elements. -/
def mapGroupLike (f : A →ₐc[R] B) : GroupLike R A →* GroupLike R B where
  toFun x := ⟨f x.val, x.isGroupLikeElem_val.map f⟩
  map_one' := GroupLike.val_injective (map_one f)
  map_mul' x y := GroupLike.val_injective (map_mul f x.val y.val)

/-- The underlying value of the image of a group-like element is its image under the bialgebra
morphism. -/
@[simp]
theorem val_mapGroupLike (f : A →ₐc[R] B) (x : GroupLike R A) :
    (f.mapGroupLike x).val = f x.val :=
  (rfl)

/-- An injective bialgebra morphism induces an injective map of group-like elements. -/
theorem mapGroupLike_injective {f : A →ₐc[R] B} (hf : Function.Injective f) :
    Function.Injective f.mapGroupLike := fun _ _ hxy ↦
  GroupLike.val_injective (hf (by simpa only [val_mapGroupLike] using congr(($hxy).val)))

/-- If a bialgebra map is injective on group-like elements, and the group-like elements of the
target are linearly independent, then the images of the group-like elements of the source are
linearly independent. -/
theorem linearIndep_comp_groupLikeVal_of_mapGroupLike_injective (f : A →ₐc[R] B)
    (hf : Function.Injective f.mapGroupLike)
    (hB : LinearIndependent R (GroupLike.val (R := R) (A := B))) :
    LinearIndependent R ((f : A →ₗ[R] B) ∘ GroupLike.val (R := R) (A := A)) := by
  simpa only [Function.comp_def, val_mapGroupLike, BialgHom.coe_toLinearMap] using
    hB.comp f.mapGroupLike hf

/-- A bialgebra map injective on group-like elements reflects their linear independence. -/
theorem linearIndep_groupLikeVal_of_mapGroupLike_injective (f : A →ₐc[R] B)
    (hf : Function.Injective f.mapGroupLike)
    (hB : LinearIndependent R (GroupLike.val (R := R) (A := B))) :
    LinearIndependent R (GroupLike.val (R := R) (A := A)) :=
  .of_comp (f : A →ₗ[R] B) (f.linearIndep_comp_groupLikeVal_of_mapGroupLike_injective hf hB)

/-- **A bialgebra map out of a bialgebra spanned by its group-like elements is injective if it is
injective on group-like elements** and the group-like elements of the target are linearly
independent. -/
theorem injective_of_mapGroupLike_injective {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Bialgebra R A] [Bialgebra R B] (f : A →ₐc[R] B)
    (hA : Submodule.span R (Set.range (GroupLike.val (R := R) (A := A))) = ⊤)
    (hf : Function.Injective f.mapGroupLike)
    (hB : LinearIndependent R (GroupLike.val (R := R) (A := B))) : Function.Injective f :=
  LinearMap.injective_of_linearIndependent hA
    (f.linearIndep_comp_groupLikeVal_of_mapGroupLike_injective hf hB)

/-- Mapping group-like elements respects identity bialgebra morphisms. -/
@[simp]
theorem mapGroupLike_id : (BialgHom.id R A).mapGroupLike = MonoidHom.id _ :=
  (rfl)

/-- Mapping group-like elements respects composition of bialgebra morphisms. -/
@[simp]
theorem mapGroupLike_comp (g : B →ₐc[R] C) (f : A →ₐc[R] B) :
    (g.comp f).mapGroupLike = g.mapGroupLike.comp f.mapGroupLike :=
  (rfl)

end BialgHom

namespace BialgEquiv

/-- A bialgebra equivalence induces a multiplicative equivalence of group-like elements: the
coalgebra transport `CoalgEquiv.mapGroupLike` is multiplicative. -/
def mapGroupLike (e : A ≃ₐc[R] B) : GroupLike R A ≃* GroupLike R B :=
  MulEquiv.mk' e.toCoalgEquiv.mapGroupLike fun x y ↦ GroupLike.val_injective <| by
    simp only [CoalgEquiv.val_mapGroupLike, GroupLike.val_mul]
    exact map_mul e x.val y.val

/-- The underlying value of the image of a group-like element is its image under the bialgebra
equivalence. -/
@[simp]
theorem val_mapGroupLike (e : A ≃ₐc[R] B) (x : GroupLike R A) :
    (e.mapGroupLike x).val = e x.val :=
  e.toCoalgEquiv.val_mapGroupLike x

/-- Mapping group-like elements along the identity equivalence is the identity equivalence. -/
@[simp]
theorem mapGroupLike_refl : (BialgEquiv.refl R A).mapGroupLike = MulEquiv.refl _ :=
  MulEquiv.toEquiv_injective CoalgEquiv.mapGroupLike_refl

/-- Mapping group-like elements along a composite equivalence is the composite of the maps. -/
@[simp]
theorem mapGroupLike_trans (e : A ≃ₐc[R] B) (f : B ≃ₐc[R] C) :
    (e.trans f).mapGroupLike = e.mapGroupLike.trans f.mapGroupLike :=
  MulEquiv.toEquiv_injective (e.toCoalgEquiv.mapGroupLike_trans f.toCoalgEquiv)

/-- The inverse of the induced equivalence is induced by the inverse equivalence. -/
@[simp]
theorem mapGroupLike_symm (e : A ≃ₐc[R] B) : e.mapGroupLike.symm = e.symm.mapGroupLike :=
  MulEquiv.toEquiv_injective e.toCoalgEquiv.mapGroupLike_symm

end BialgEquiv
