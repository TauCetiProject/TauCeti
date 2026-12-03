/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyOfFiniteType.OpenImmersion

/-!
# Morphisms of adic spaces locally of finite type: basic definition

A morphism `f : X ⟶ Y` of adic spaces is *locally of finite type* (Huber 1996, Definition
1.2.1(iii); Huber 1994, §3, p. 535; Wedhorn, Definitions 8.42 and 8.48) when `f.hom` is locally of
finite type on `PreAdicSpace`. This module defines `TauCeti.AdicSpace.LocallyOfFiniteType` and
establishes its basic closure properties (identities, isomorphism invariance, open immersions, and
empty sources); chart refinement, composition, cancellation, and affinoid comparisons are
developed in `TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.FiniteType.Chart`.

## Main results

* `TauCeti.AdicSpace.LocallyOfFiniteType`, `locallyOfFiniteType_iff`,
  `locallyOfFiniteType_iff_chartLocally`.
* `LocallyOfFiniteType.containsIdentities`, `.respectsIso`, `.of_isOpenImmersion`, `.of_isEmpty`.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §3, p. 535; *Étale cohomology* (1996), Definition 1.2.1(iii).
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Definitions 8.42 and 8.48.
-/

public section

open CategoryTheory

namespace TauCeti.AdicSpace

open PreAdicSpace

universe u

/-- **Morphisms locally of finite type** (Huber 1996, Definition 1.2.1(iii); Huber 1994, §3,
p. 535; Wedhorn, Definitions 8.42 and 8.48): `f.hom` is locally of finite type on `PreAdicSpace`. -/
def LocallyOfFiniteType : MorphismProperty AdicSpace.{u} := fun _ _ f ↦
  PreAdicSpace.LocallyOfFiniteType f.hom

variable {X Y : AdicSpace.{u}}

/-- Unfolding lemma for `TauCeti.AdicSpace.LocallyOfFiniteType` in terms of
`TauCeti.PreAdicSpace.LocallyOfFiniteType`. -/
theorem locallyOfFiniteType_iff (f : X ⟶ Y) :
    LocallyOfFiniteType f ↔ PreAdicSpace.LocallyOfFiniteType f.hom := Iff.rfl

/-- Unfolding lemma for `TauCeti.AdicSpace.LocallyOfFiniteType` in terms of
`TauCeti.PreAdicSpace.chartLocally`. -/
theorem locallyOfFiniteType_iff_chartLocally (f : X ⟶ Y) :
    LocallyOfFiniteType f ↔ chartLocally (fun φ ↦ φ.IsTopologicallyFiniteType) f.hom :=
  PreAdicSpace.locallyOfFiniteType_iff f.hom

/-- **Identities on adic spaces are locally of finite type.** -/
instance LocallyOfFiniteType.containsIdentities :
    LocallyOfFiniteType.{u}.ContainsIdentities where id_mem X := locallyOfFiniteType_id X.property

/-- **Being locally of finite type is invariant under isomorphisms.** -/
instance LocallyOfFiniteType.respectsIso :
    MorphismProperty.RespectsIso (@LocallyOfFiniteType.{u}) :=
  .inverseImage (@PreAdicSpace.LocallyOfFiniteType.{u}) (ObjectProperty.ι PreAdicSpace.isAdic)

/-- **Open immersions of adic spaces are locally of finite type.** -/
theorem LocallyOfFiniteType.of_isOpenImmersion (f : X ⟶ Y)
    [PreAdicSpace.IsOpenImmersion f.hom] : LocallyOfFiniteType f :=
  locallyOfFiniteType_of_isOpenImmersion f.hom X.property

/-- **Every morphism out of an empty adic space is locally of finite type.** -/
theorem LocallyOfFiniteType.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] : LocallyOfFiniteType f :=
  (locallyOfFiniteType_iff_chartLocally f).mpr <| (chartLocally_iff _).mpr fun x ↦ isEmptyElim x

end TauCeti.AdicSpace
