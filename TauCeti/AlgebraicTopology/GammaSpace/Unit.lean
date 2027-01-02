/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GammaSpace.MappingSpace

/-!
# The unit on simplices and the derived mapping formula

In every arity the point-set map representing the unit takes a simplex
to its component. The mapping simplicial set into a discrete Γ-space is
constant on the set of morphisms in the localization. If the component
group is trivial, this simplicial set is terminal.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial SSet

universe u

namespace TauCeti.GammaSpace

/-- On each simplicial level the unit is projection to the components,
followed by their coordinates in the given presentation. -/
theorem piZeroAdjunction_unit_app (X : VerySpecial.{u}) (b : FinPointed.{0}) :
    (piZeroAdjunction.unit.app X).hom.app b =
      (X.space.obj b).toπ₀ ≫ (Functor.const _).map (X.coordinates.hom.app b) := by
  rw [← Adjunction.homEquiv_id, piZeroAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
    toEMEquiv_hom]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Adjunction.homEquiv_unit,
    NatTrans.comp_app]
  change π₀Adjunction.unit.app (X.space.obj b) ≫ _ = _
  rw [π₀Adjunction_unit_app]
  rfl

/-- The component group used by the projection is computed at the
pointed singleton. -/
def piZeroEquiv (X : VerySpecial.{u}) :
    (X.space.obj (.mk 1)).π₀ ≃ piZero.obj X :=
  (X.coordinates.app (.mk 1)).toEquiv.trans
    (show (Fin 1 → X.group) ≃ X.group from
      ⟨fun x ↦ x 0, fun y _ ↦ y,
        fun x ↦ funext fun i ↦ congrArg x (Subsingleton.elim 0 i), fun _ ↦ rfl⟩)

/-- The bijection on strict maps into an Eilenberg–Mac Lane object
descends to the same bijection in the homotopy category. -/
theorem quotient_map_toEMEquiv (X : VerySpecial.{u}) (A : AddCommGrpCat.{u})
    (f : piZero.obj X ⟶ A) :
    quotient.map (toEMEquiv X A f) =
    homotopyAdjunction.homEquiv (quotient.obj X) A (homotopyZeroIso.hom.app X ≫ f) := by
  have he : piZeroAdjunction.homEquiv X A f = toEMEquiv X A f := by
    rw [piZeroAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rw [← he, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    homotopyAdjunction_unit_app, Category.assoc, ← eilenbergMacLane.map_comp,
    Iso.inv_hom_id_app_assoc, quotient.map_comp]
  rfl

/-- Localization adds no new maps to an Eilenberg–Mac Lane Γ-space and
identifies no distinct ones. -/
theorem bijective_quotient_map_em (X : VerySpecial.{u}) (A : AddCommGrpCat.{u}) :
    Function.Bijective (fun f : X ⟶ em.obj A ↦ quotient.map f) := by
  let d := (toEMEquiv X A).symm.trans
    (((homotopyZeroIso.app X).symm.homCongr (Iso.refl A)).trans
      (homotopyAdjunction.homEquiv (quotient.obj X) A))
  suffices (fun f : X ⟶ em.obj A ↦ quotient.map f) = d from this.symm ▸ d.bijective
  funext f
  obtain ⟨k, rfl⟩ := (toEMEquiv X A).surjective f
  rw [quotient_map_toEMEquiv]
  change _ = homotopyAdjunction.homEquiv _ _
    (homotopyZeroIso.hom.app X ≫ (toEMEquiv X A).symm (toEMEquiv X A k) ≫ 𝟙 A)
  rw [Equiv.symm_apply_apply, Category.comp_id]

/-- Each degree of the mapping simplicial set is in bijection with the
localized morphisms. The localization can live in a larger universe. -/
def mappingEMHomotopyEquiv (X : VerySpecial.{u}) (A : AddCommGrpCat.{u})
    (n : SimplexCategoryᵒᵖ) :
    (mapping X.space (emDiagram.obj A)).obj n ≃ (quotient.obj X ⟶ eilenbergMacLane.obj A) :=
  ((mappingEMIso X A).app n).toEquiv.trans
    (((homotopyZeroIso.app X).symm.homCongr (Iso.refl A)).trans
      (homotopyAdjunction.homEquiv (quotient.obj X) A))

/-- For a connected input at the pointed singleton, all families of
maps to the Eilenberg–Mac Lane Γ-space are unique. -/
def mappingEMConnectedIso (X : VerySpecial.{u}) [(X.space.obj (.mk 1)).IsConnected]
    (A : AddCommGrpCat.{u}) :
    mapping X.space (emDiagram.obj A) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{u + 1} := by
  have : Subsingleton (piZero.obj X) := (piZeroEquiv X).surjective.subsingleton
  let e : (piZero.obj X ⟶ A) ≃ PUnit.{u + 1} :=
    { toFun := fun _ ↦ .unit
      invFun := fun _ ↦ AddCommGrpCat.ofHom 0
      left_inv := fun f ↦ by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro t
        change 0 = f.hom t
        erw [@Subsingleton.elim (piZero.obj X) this t 0, map_zero]
      right_inv := fun _ ↦ rfl }
  exact mappingEMIso X A ≪≫ (Functor.const _).mapIso e.toIso

end TauCeti.GammaSpace
end
end
