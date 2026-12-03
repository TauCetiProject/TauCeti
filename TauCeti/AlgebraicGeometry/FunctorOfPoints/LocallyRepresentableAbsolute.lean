/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Sites.Equivalence
public import TauCeti.Algebra.Category.CommAlgCat.Int
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable

/-!
# Absolute FOP schemes

Commutative rings in universe `u` are the same as commutative `ULift ℤ`-algebras
(`TauCeti.CommAlgCat.intEquivalence`). Transporting the algebraic Zariski topology along this
equivalence gives a Grothendieck topology `zariskiTopologyAbsolute` on `CommRingCat.{u}ᵒᵖ`, and
transporting the relative FOP schemes over `ULift ℤ` gives the absolute FOP schemes. No locally
ringed space or terminal scheme is involved.

## Main definitions

* `TauCeti.CommAlgCat.zariskiTopologyAbsolute`: the Zariski topology on `CommRingCat.{u}ᵒᵖ`,
  induced from `zariskiTopology (ULift ℤ)` along `intEquivalence`.
* `TauCeti.CommAlgCat.sheafEquivalenceAbsolute`: Zariski sheaves over `ULift ℤ` are equivalent to
  Zariski sheaves on `CommRingCat.{u}ᵒᵖ`.
* `TauCeti.FunctorOfPoints.IsLocallyRepresentableAbsolute`: a Zariski sheaf on
  `CommRingCat.{u}ᵒᵖ` whose transport to `ULift ℤ`-algebras is a FOP scheme.
* `TauCeti.FunctorOfPoints.LocallyRepresentableAbsolute`: the category of absolute FOP schemes.
* `TauCeti.FunctorOfPoints.locallyRepresentableEquivalenceAbsolute`: FOP schemes over `ULift ℤ`
  are equivalent to absolute FOP schemes.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace TauCeti.CommAlgCat

/-- The algebraic Zariski topology on `CommRingCat.{u}ᵒᵖ`, transported from
`zariskiTopology (ULift ℤ)` along `intEquivalence`. -/
noncomputable def zariskiTopologyAbsolute : GrothendieckTopology CommRingCat.{u}ᵒᵖ :=
  intEquivalence.op.inverse.inducedTopology (zariskiTopology (ULift.{u} ℤ))

/-- A sieve on a commutative ring covers for `zariskiTopologyAbsolute` iff its image in
`ULift ℤ`-algebras covers for `zariskiTopology (ULift ℤ)`. -/
lemma mem_zariskiTopologyAbsolute_iff {X : CommRingCat.{u}ᵒᵖ} (S : Sieve X) :
    S ∈ zariskiTopologyAbsolute X ↔
      S.functorPushforward intEquivalence.op.inverse ∈
        zariskiTopology (ULift.{u} ℤ) (intEquivalence.op.inverse.obj X) :=
  Functor.mem_inducedTopology_iff_of_isCoverDense _ _ S

instance : intEquivalence.{u}.op.inverse.IsDenseSubsite zariskiTopologyAbsolute
    (zariskiTopology (ULift.{u} ℤ)) :=
  inferInstanceAs (intEquivalence.op.inverse.IsDenseSubsite
    (intEquivalence.op.inverse.inducedTopology _) _)

/-- Zariski sheaves on `ULift ℤ`-algebras are equivalent to Zariski sheaves on commutative
rings. -/
noncomputable def sheafEquivalenceAbsolute :
    Sheaf (zariskiTopology (ULift.{u} ℤ)) (Type u) ≌ Sheaf zariskiTopologyAbsolute.{u} (Type u) :=
  intEquivalence.op.sheafCongr _ _ _

end TauCeti.CommAlgCat

namespace TauCeti.FunctorOfPoints

open TauCeti.CommAlgCat

/-- A Zariski sheaf on `CommRingCat.{u}ᵒᵖ` is an absolute FOP scheme when its transport to
`ULift ℤ`-algebras is a FOP scheme. -/
def IsLocallyRepresentableAbsolute : ObjectProperty (Sheaf zariskiTopologyAbsolute.{u} (Type u)) :=
  fun F ↦ IsLocallyRepresentable (sheafEquivalenceAbsolute.inverse.obj F).obj

lemma isLocallyRepresentableAbsolute_iff (F : Sheaf zariskiTopologyAbsolute.{u} (Type u)) :
    IsLocallyRepresentableAbsolute F ↔
      IsLocallyRepresentable (sheafEquivalenceAbsolute.inverse.obj F).obj :=
  Iff.rfl

/-- The category of absolute FOP schemes. -/
abbrev LocallyRepresentableAbsolute :=
  ObjectProperty.FullSubcategory IsLocallyRepresentableAbsolute.{u}

instance : IsLocallyRepresentableAbsolute.{u}.IsClosedUnderIsomorphisms where
  of_iso e h := h.of_iso ((sheafToPresheaf _ _).mapIso (sheafEquivalenceAbsolute.inverse.mapIso e))

/-- FOP schemes over `ULift ℤ` are equivalent to absolute FOP schemes. -/
noncomputable def locallyRepresentableEquivalenceAbsolute :
    LocallyRepresentable (ULift.{u} ℤ) ≌ LocallyRepresentableAbsolute.{u} :=
  sheafEquivalenceAbsolute.congrFullSubcategory <| by
    ext F
    exact ⟨fun h ↦ h.of_iso ((sheafToPresheaf _ _).mapIso
      (sheafEquivalenceAbsolute.unitIso.app F).symm), fun h ↦ h.of_iso
      ((sheafToPresheaf _ _).mapIso (sheafEquivalenceAbsolute.unitIso.app F))⟩

end TauCeti.FunctorOfPoints
