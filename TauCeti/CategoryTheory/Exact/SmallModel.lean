/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Equivalence
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Preadditive.SmallModel

/-!
# Small exact models

Constructions such as Quillen's Q-construction live in the universes of the exact category they
start from, so for an exact category that is only essentially small they do not produce small
objects. A **small exact model** of an exact category `(C, E)` in a universe `w`
(`TauCeti.SmallExactModel`) is a `w`-small additive category with an exact structure, together
with an exact equivalence (`TauCeti.ExactEquiv`) from `(C, E)` to it. Every essentially `w`-small
exact category has one (`TauCeti.SmallExactModel.ofEssentiallySmall`): Mathlib's small model
`CategoryTheory.SmallModel C`, with the preadditive structure and biproducts transported along
`CategoryTheory.equivSmallModel` (`CategoryTheory.SmallModel.preadditive`) and the exact structure
transported along it.

Constructions on models are compared through the exact equivalences of the models. For the
Q-construction, this is done for arbitrary exact equivalences in
`TauCeti/CategoryTheory/Exact/QConstruction/Equivalence.lean`, and for the K-groups in
`TauCeti/CategoryTheory/Exact/QConstruction/KGroup/Equivalence.lean`.

## Main definitions

* `TauCeti.SmallExactModel`: a small exact model of an exact category.
* `TauCeti.SmallExactModel.self`: a small exact category as a model of itself.
* `TauCeti.SmallExactModel.ofEssentiallySmall`: the model of an essentially small exact category
  on Mathlib's small model.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §2.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Definition 6.3.1 and the
  surrounding remark, p. IV.55.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A **small exact model** of an exact category `(C, E)` in the universe `w`: a `w`-small
additive category with an exact structure, together with an exact equivalence from `(C, E)` to
it. By `TauCeti.ExactEquiv.conflation_map_inverse_iff`, the conflations of the model are the short
complexes whose images under the inverse equivalence are conflations of `E`. -/
structure SmallExactModel (E : ExactStructure C) where
  /-- The objects of the model. -/
  carrier : Type w
  /-- The model is a `w`-small category. -/
  [category : SmallCategory carrier]
  /-- The preadditive structure of the model. -/
  [preadditive : Preadditive carrier]
  /-- The model has a zero object. -/
  [hasZeroObject : HasZeroObject carrier]
  /-- The model has binary biproducts. -/
  [hasBinaryBiproducts : HasBinaryBiproducts carrier]
  /-- The exact structure of the model. -/
  exactStructure : ExactStructure carrier
  /-- The exact equivalence from `(C, E)` to the model. -/
  exactEquiv : ExactEquiv E exactStructure

namespace SmallExactModel

attribute [instance] category preadditive hasZeroObject hasBinaryBiproducts

/-- A small exact category is a small exact model of itself, through the identity. -/
@[expose, simps carrier exactStructure exactEquiv]
def self {C : Type w} [SmallCategory C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    (E : ExactStructure C) : SmallExactModel.{w} E where
  carrier := C
  exactStructure := E
  exactEquiv := ExactEquiv.refl E

/-- Every object of a small exact model of a zero exact category is zero. -/
theorem isZero_carrier {E : ExactStructure C} (M : SmallExactModel.{w} E)
    (h : ∀ X : C, IsZero X) (Y : M.carrier) : IsZero Y :=
  (M.exactEquiv.equiv.functor.map_isZero (h _)).of_iso (M.exactEquiv.equiv.counitIso.app Y).symm

open scoped CategoryTheory.SmallModel in
/-- **The small exact model of an essentially small exact category**: Mathlib's small model
`CategoryTheory.SmallModel C`, with the preadditive structure and finite biproducts transported
along the equivalence `CategoryTheory.equivSmallModel C` (`CategoryTheory.SmallModel.preadditive`
and `CategoryTheory.SmallModel.hasFiniteBiproducts`) and the exact structure transported along it
(`TauCeti.ExactStructure.transport`). -/
noncomputable def ofEssentiallySmall (E : ExactStructure C) [EssentiallySmall.{w} C] :
    SmallExactModel.{w} E :=
  haveI : HasFiniteBiproducts C := hasFiniteBiproducts_of_hasBinaryBiproducts
  haveI : HasBinaryBiproducts (SmallModel.{w} C) := hasBinaryBiproducts_of_finite_biproducts _
  haveI : (equivSmallModel.{w} C).functor.Additive :=
    inferInstanceAs (equivSmallModel.{w} C).symm.inverse.Additive
  { carrier := SmallModel.{w} C
    exactStructure := E.transport (equivSmallModel.{w} C)
    exactEquiv := E.transportExactEquiv (equivSmallModel.{w} C) }

end SmallExactModel

end TauCeti
