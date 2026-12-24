/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.Equivalence
public import TauCeti.CategoryTheory.Exact.SmallModel

/-!
# The K-groups of an essentially small exact category

Many exact categories, such as the finitely generated projective modules over a ring in `Type w`,
are essentially `w`-small without being small, and their Q-construction lives in too large a
universe. The K-groups `E.SmallKGroup n` of an essentially `w`-small exact category `E` are those of
its small exact model `TauCeti.SmallExactModel.ofEssentiallySmall E`, and lie in `Type w`.
Likewise `E.smallClassifyingSpaceQ` and `E.SmallKTheorySpace` are the classifying space `BQ` and the
K-theory space `Ω BQ` of the model.

These are abbreviations, so the results on K-groups of small exact categories apply to them
directly: for example `TauCeti.ExactStructure.homotopyGroupKTheorySpaceMulEquiv` identifies the
homotopy groups of `E.SmallKTheorySpace` with the groups `E.SmallKGroup n`. The maps between them
are likewise instances of the constructions for exact equivalences in
`TauCeti/CategoryTheory/Exact/QConstruction/KGroup/Equivalence.lean`:

* `SmallKGroup.map hF n` is the map of a conflation-exact functor `F`, between exact categories in
  arbitrary universes. It is functorial and invariant under isomorphisms of functors by
  `TauCeti.ExactEquiv.kGroupMap_id`, `TauCeti.ExactEquiv.kGroupMap_comp` and
  `TauCeti.ExactEquiv.kGroupMap_eq_of_iso`.
* `SmallKGroup.equivOfModel M n` identifies `E.SmallKGroup n` with the K-group of any other small
  exact model `M`. These identifications are natural by
  `TauCeti.ExactEquiv.kGroupMap_kGroupCompare` and compatible with each other by
  `TauCeti.ExactEquiv.kGroupCompare_trans`, so the K-groups do not depend on the model.
* `SmallKGroup.exactK0MulEquiv E` identifies the Grothendieck group `ExactK0 E` with
  `E.SmallKGroup 0`, naturally by `TauCeti.ExactEquiv.kGroupMap_exactK0MulEquivKGroup`.

## Main definitions

* `TauCeti.ExactStructure.smallClassifyingSpaceQ`, `TauCeti.ExactStructure.SmallKTheorySpace`,
  `TauCeti.ExactStructure.SmallKGroup`: the classifying space `BQ(E)`, the K-theory space and the
  K-groups of an essentially small exact category.
* `TauCeti.ExactStructure.SmallKGroup.map`: the map of K-groups of a conflation-exact functor.
* `TauCeti.ExactStructure.SmallKGroup.equivOfModel`: independence of the model.
* `TauCeti.ExactStructure.SmallKGroup.mapEquiv`: the isomorphism of K-groups of an exact
  equivalence between essentially small exact categories in arbitrary universes.
* `TauCeti.ExactStructure.SmallKGroup.exactK0MulEquiv`: `K₀` is the Grothendieck group.

## Main results

* `TauCeti.SmallExactModel.contractibleSpace_classifyingSpaceQ`,
  `TauCeti.SmallExactModel.subsingleton_kGroup`: for a zero exact category, every small exact model
  has contractible `BQ` and vanishing K-groups.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §2.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Definition 6.3.1 and the
  surrounding remark, p. IV.55.
-/

public section

open CategoryTheory Limits

universe w v v' u u'

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]

namespace ExactStructure

variable (E : ExactStructure C) [EssentiallySmall.{w} C] {E' : ExactStructure D}
  [EssentiallySmall.{w} D]

/-- **The classifying space `BQ(E)` of an essentially small exact category**: that of its small
exact model `TauCeti.SmallExactModel.ofEssentiallySmall E`. For any other small exact model `M`, it
is homotopy equivalent to `M.exactStructure.classifyingSpaceQ` by
`TauCeti.ExactEquiv.classifyingSpaceQCompare`. -/
noncomputable abbrev smallClassifyingSpaceQ : TopCat.{w} :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.classifyingSpaceQ

/-- **The K-theory space of an essentially small exact category**: the loop space of
`E.smallClassifyingSpaceQ` at the vertex of the zero object. -/
abbrev SmallKTheorySpace : Type w :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.KTheorySpace

/-- **The K-groups of an essentially small exact category** `E`: those of its small exact model
`TauCeti.SmallExactModel.ofEssentiallySmall E`. By `SmallKGroup.equivOfModel`, every small exact
model has the same K-groups. -/
abbrev SmallKGroup (n : ℕ) : Type w :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.KGroup n

variable {E}

/-- **The map of K-groups of a conflation-exact functor** between essentially small exact
categories. -/
noncomputable abbrev SmallKGroup.map {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (n : ℕ) : E.SmallKGroup n →* E'.SmallKGroup n :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.kGroupMap
    (SmallExactModel.ofEssentiallySmall.{w} E').exactEquiv hF n

/-- **Independence of the model.** The K-groups of an essentially small exact category are those of
any small exact model `M`. -/
noncomputable abbrev SmallKGroup.equivOfModel (M : SmallExactModel.{w} E) (n : ℕ) :
    E.SmallKGroup n ≃* M.exactStructure.KGroup n :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.kGroupCompare M.exactEquiv n

/-- **Exact equivalences induce isomorphisms of K-groups**, for essentially small exact categories
in arbitrary universes. -/
noncomputable def SmallKGroup.mapEquiv (h : ExactEquiv E E') (n : ℕ) :
    E.SmallKGroup n ≃* E'.SmallKGroup n :=
  (SmallKGroup.map h.isConflationExact n).toMulEquiv (SmallKGroup.map h.inverse_isConflationExact n)
    (by rw [← ExactEquiv.kGroupMap_comp, ExactEquiv.kGroupMap_eq_of_iso _ _ _
      IsConflationExact.id h.equiv.unitIso.symm, ExactEquiv.kGroupMap_id])
    (by rw [← ExactEquiv.kGroupMap_comp, ExactEquiv.kGroupMap_eq_of_iso _ _ _
      IsConflationExact.id h.equiv.counitIso, ExactEquiv.kGroupMap_id])

/-- The isomorphism of K-groups of an exact equivalence is the map induced by its functor. -/
@[simp]
theorem SmallKGroup.mapEquiv_apply (h : ExactEquiv E E') (n : ℕ) (x : E.SmallKGroup n) :
    SmallKGroup.mapEquiv h n x = SmallKGroup.map h.isConflationExact n x :=
  (rfl)

/-- The inverse of the isomorphism of K-groups of an exact equivalence is the map induced by its
inverse functor. -/
@[simp]
theorem SmallKGroup.mapEquiv_symm (h : ExactEquiv E E') (n : ℕ) :
    (SmallKGroup.mapEquiv h n).symm = SmallKGroup.mapEquiv.{w} h.symm n :=
  (rfl)

variable (E) in
/-- **`K₀` of an essentially small exact category is its Grothendieck group.** -/
noncomputable abbrev SmallKGroup.exactK0MulEquiv :
    Multiplicative (ExactK0.{w} E) ≃* E.SmallKGroup 0 :=
  (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv.exactK0MulEquivKGroup

end ExactStructure

namespace SmallExactModel

variable {E : ExactStructure C} (M : SmallExactModel.{w} E)

/-- Every small exact model of a zero exact category has contractible classifying space `BQ`. -/
theorem contractibleSpace_classifyingSpaceQ (h : ∀ X : C, IsZero X) :
    ContractibleSpace M.exactStructure.classifyingSpaceQ :=
  M.exactStructure.contractibleSpace_classifyingSpaceQ (M.isZero_carrier h)

/-- The K-groups of every small exact model of a zero exact category vanish. -/
theorem subsingleton_kGroup (h : ∀ X : C, IsZero X) (n : ℕ) :
    Subsingleton (M.exactStructure.KGroup n) :=
  M.exactStructure.subsingleton_kGroup (M.isZero_carrier h) n

end SmallExactModel

end TauCeti
