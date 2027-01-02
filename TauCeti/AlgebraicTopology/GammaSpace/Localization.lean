/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GammaSpace.Adjunction
public import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Maps from connective Γ-spaces to Eilenberg–Mac Lane objects

Localize very special Γ-spaces at objectwise weak equivalences.
The components adjunction descends through this localization. Its counit
is still invertible. In particular the computation applies to maps in
the homotopy category, including those represented by zigzags.

## References

* A. K. Bousfield and E. M. Friedlander, *Homotopy theory of Γ-spaces,
  spectra, and bisimplicial sets*, §5.
* S. Schwede, *Stable homotopical algebra and Γ-spaces*, §1.
-/

@[expose] public section
noncomputable section

open CategoryTheory HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace TauCeti.GammaSpace

/-- Level equivalences of very special Γ-spaces. -/
def levelEquivalences : MorphismProperty VerySpecial.{u} :=
  fun _ _ f ↦ ∀ b, WeakEquivalence (f.hom.app b)

/-- A level equivalence induces an isomorphism of component groups. -/
theorem levelEquivalences_piZero : levelEquivalences.{u}.IsInvertedBy piZero := by
  intro X Y f hf
  have hi : IsIso (components.map f.hom) := isIso_components_map f.hom hf
  have : IsIso (GammaSet.ofGroup.map (piZero.map f)) := by
    rw [ofGroup_map_piZero_map, componentMap]
    exact (X.coordinates.symm ≪≫ asIso (components.map f.hom) ≪≫ Y.coordinates).isIso_hom
  exact isIso_of_reflects_iso _ GammaSet.ofGroup

/-- The homotopy category in the very special Γ-space model. -/
abbrev Ho := levelEquivalences.{u}.Localization

/-- Invert the level equivalences. -/
abbrev quotient : VerySpecial.{u} ⥤ Ho.{u} := levelEquivalences.Q

/-- The zeroth homotopy group on the localization. -/
def homotopyZero : Ho.{u} ⥤ AddCommGrpCat.{u} :=
  Localization.lift piZero levelEquivalences_piZero quotient

/-- The Eilenberg–Mac Lane object in the localization. -/
abbrev eilenbergMacLane : AddCommGrpCat.{u} ⥤ Ho.{u} := em ⋙ quotient

/-- The zeroth homotopy group can be computed before localization. -/
def homotopyZeroIso : quotient.{u} ⋙ homotopyZero ≅ piZero :=
  Localization.fac piZero levelEquivalences_piZero quotient

section

local instance : (𝟭 AddCommGrpCat.{u}).IsLocalization
    (MorphismProperty.isomorphisms AddCommGrpCat.{u}) :=
  Functor.IsLocalization.for_id _ le_rfl

/-- The lifting square for the component group functor. -/
local instance : CatCommSq piZero.{u} quotient (𝟭 _) homotopyZero :=
  ⟨homotopyZeroIso.symm⟩

/-- The Eilenberg–Mac Lane square commutes by definition. -/
local instance : CatCommSq em.{u} (𝟭 _) quotient eilenbergMacLane :=
  ⟨Iso.refl _⟩

/-- Maps into an Eilenberg–Mac Lane object are classified by maps of abelian groups. -/
def homotopyAdjunction : homotopyZero.{u} ⊣ eilenbergMacLane :=
  piZeroAdjunction.localization quotient levelEquivalences (𝟭 _)
    (MorphismProperty.isomorphisms _) _ _

/-- The derived unit is represented by the actual component projection. -/
theorem homotopyAdjunction_unit_app (X : VerySpecial.{u}) :
    homotopyAdjunction.unit.app (quotient.obj X) =
    quotient.map (piZeroAdjunction.unit.app X) ≫
      eilenbergMacLane.map (homotopyZeroIso.inv.app X) := by
  rw [homotopyAdjunction, Adjunction.localization_unit_app]
  change _ ≫ 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

/-- Localization leaves the Eilenberg–Mac Lane counit invertible. -/
instance : IsIso homotopyAdjunction.{u}.counit := by
  suffices ∀ A, IsIso (homotopyAdjunction.{u}.counit.app A) from
    NatIso.isIso_of_isIso_app _
  intro A
  change IsIso (homotopyAdjunction.counit.app ((𝟭 _).obj A))
  rw [homotopyAdjunction, Adjunction.localization_counit_app]
  infer_instance

end

instance : eilenbergMacLane.{u}.Full := homotopyAdjunction.fullyFaithfulROfIsIsoCounit.full
instance : eilenbergMacLane.{u}.Faithful := homotopyAdjunction.fullyFaithfulROfIsIsoCounit.faithful

end TauCeti.GammaSpace
end
end
