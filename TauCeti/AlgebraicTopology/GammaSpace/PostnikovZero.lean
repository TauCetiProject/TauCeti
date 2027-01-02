/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GammaSpace.Localization

/-!
# Zeroth Postnikov reflection for connective spectra in the Γ-space model

The unit is initial among maps to Eilenberg–Mac Lane objects in the localized
category. This includes targets isomorphic to such objects, with no choice of
presentation in the statement. The two maps from the first to the second
truncation agree and are isomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u

namespace TauCeti.GammaSpace

/-- The zeroth Postnikov functor. -/
abbrev postnikovZero : Ho.{u} ⥤ Ho.{u} := homotopyZero ⋙ eilenbergMacLane

/-- The natural map to the zeroth Postnikov section. -/
def toPostnikovZero : 𝟭 Ho.{u} ⟶ postnikovZero := homotopyAdjunction.unit

/-- Truncation preserves zeroth homotopy. -/
instance isIso_homotopyZero_toPostnikovZero (X : Ho.{u}) :
    IsIso (homotopyZero.map (toPostnikovZero.app X)) :=
  inferInstanceAs (IsIso (homotopyZero.map (homotopyAdjunction.unit.app X)))

/-- The objects fixed by the unit are exactly the Eilenberg–Mac Lane objects
up to isomorphism in the localized category. -/
theorem isIso_toPostnikovZero_iff (Y : Ho.{u}) :
    IsIso (toPostnikovZero.app Y) ↔ eilenbergMacLane.essImage Y :=
  homotopyAdjunction.isIso_unit_app_iff_mem_essImage

/-- Precomposing with the Postnikov projection is bijective for every
zero-truncated target, including targets only isomorphic to a discrete model. -/
theorem bijective_precomp_toPostnikovZero (X Y : Ho.{u}) (hY : eilenbergMacLane.essImage Y) :
    Function.Bijective (fun f : postnikovZero.obj X ⟶ Y ↦ toPostnikovZero.app X ≫ f) := by
  obtain ⟨A, ⟨e⟩⟩ := hY
  let k := homotopyAdjunction.fullyFaithfulROfIsIsoCounit
  let d : (postnikovZero.obj X ⟶ Y) ≃ (X ⟶ Y) :=
    ((Iso.refl _).homCongr e.symm).trans
      (k.homEquiv.symm.trans ((homotopyAdjunction.homEquiv X A).trans
        ((Iso.refl _).homCongr e)))
  suffices (fun f : postnikovZero.obj X ⟶ Y ↦ toPostnikovZero.app X ≫ f) = d from
    this.symm ▸ d.bijective
  funext f
  change _ = 𝟙 X ≫ homotopyAdjunction.homEquiv X A
    (k.preimage (𝟙 _ ≫ f ≫ e.inv)) ≫ e.hom
  rw [Category.id_comp, Category.id_comp, Adjunction.homEquiv_unit,
    Functor.FullyFaithful.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- Every map into a zero-truncated target has a unique factorization. -/
theorem existsUnique_desc {X Y : Ho.{u}} (hY : eilenbergMacLane.essImage Y) (f : X ⟶ Y) :
    ∃! g : postnikovZero.obj X ⟶ Y, toPostnikovZero.app X ≫ g = f :=
  (bijective_precomp_toPostnikovZero X Y hY).existsUnique f

/-- The two Postnikov projections at the second step agree. -/
theorem postnikovZero_map_unit (X : Ho.{u}) :
    postnikovZero.map (toPostnikovZero.app X) =
      toPostnikovZero.app (postnikovZero.obj X) := by
  apply (bijective_precomp_toPostnikovZero X _ ⟨_, ⟨Iso.refl _⟩⟩).injective
  exact (toPostnikovZero.naturality (toPostnikovZero.app X)).symm

/-- Idempotence as a natural isomorphism. -/
def postnikovZeroIdempotent : postnikovZero.{u} ⋙ postnikovZero ≅ postnikovZero :=
  have : ∀ X, IsIso (toPostnikovZero.app (postnikovZero.obj X)) :=
    fun X ↦ (isIso_toPostnikovZero_iff (postnikovZero.obj X)).mpr ⟨_, ⟨Iso.refl _⟩⟩
  (NatIso.ofComponents (fun X ↦ asIso (toPostnikovZero.app (postnikovZero.obj X)))
    (fun f ↦ toPostnikovZero.naturality (postnikovZero.map f))).symm

/-- Equality of maps into an Eilenberg–Mac Lane object can be tested on
zeroth homotopy alone. -/
theorem homotopyZero_ext {X Y : Ho.{u}} (hY : eilenbergMacLane.essImage Y)
    {f g : X ⟶ Y} (h : homotopyZero.map f = homotopyZero.map g) : f = g := by
  have := (isIso_toPostnikovZero_iff _).mpr hY
  rw [← cancel_mono (toPostnikovZero.app Y)]
  change (𝟭 _).map f ≫ _ = (𝟭 _).map g ≫ _
  rw [toPostnikovZero.naturality, toPostnikovZero.naturality, Functor.comp_map, h]
  rfl

end TauCeti.GammaSpace
end
end
