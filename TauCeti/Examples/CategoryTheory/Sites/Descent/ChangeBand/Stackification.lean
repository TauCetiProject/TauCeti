/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Stackification

/-!
# Checks for the change of band of an abelian gerbe

These checks use the site and fibre universes of a big site of schemes, with objects in
`Type (u + 1)`, arrows in `Type u` and fibres in `Cat.{u, u + 1}`: the change of band is stated
there without universe annotations.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Examples.ChangeBandStackification

variable {C : Type (u + 1)} [Category.{u} C] [Limits.HasPullbacks C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{u}} {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  [F.IsGerbe J] [G.IsGerbe J] (b : F.AbelianBanding J A) (bG : G.AbelianBanding J B) (φ : A ⟶ B)
  [∀ U : C, HasWeakSheafify (J.over U) (Type u)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type u)]

example : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1} := b.changeBand φ

example : BandCompatible φ b (b.changeBandBanding φ) (b.toChangeBand φ) := inferInstance

example :
    BandedMorphism.HomCategory (b.changeBandBanding φ) bG ≌
      BandedMorphism.CompatibleHomCategory φ b bG :=
  b.changeBandUniversal φ bG

example (hJ : ∀ ⦃U : C⦄, ∀ R ∈ J U, ∃ (ι : Type u) (X : ι → C) (f : ∀ i, X i ⟶ U),
      Sieve.ofArrows X f ∈ J U ∧ Sieve.ofArrows X f ≤ R) :
    (b.changeBand φ).IsGerbe J :=
  b.isGerbe_changeBand φ hJ

end TauCeti.Examples.ChangeBandStackification
