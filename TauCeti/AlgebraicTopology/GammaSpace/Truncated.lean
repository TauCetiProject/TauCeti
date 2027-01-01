/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GammaSpace.PostnikovZero
public import TauCeti.AlgebraicTopology.GammaSpace.Detection

/-!
# Detection of zeroth Postnikov sections by homotopy groups

The realizations of all levels of the section have trivial positive
homotopy groups. Conversely a very special Γ-space whose pointed
singleton value already has this property is sent isomorphically to its section in the localization.
-/

@[expose] public section
noncomputable section

open CategoryTheory HomotopicalAlgebra SSet SSet.modelCategoryQuillen

universe u

namespace SSet

/-- All positive homotopy groups of a realized constant simplicial set vanish. -/
theorem subsingleton_homotopyGroup_toTop_const (A : Type u) (N : Type*) [Nonempty N]
    (x : toTop.obj ((Functor.const SimplexCategoryᵒᵖ).obj A)) :
    Subsingleton (HomotopyGroup N _ x) := by
  let e := TopCat.homeoOfIso (toTopConstIso A)
  have hc (p : GenLoop N _ x) (t : N → unitInterval) : p t = x := by
    have eq : e (p t) = e (p 0) :=
      (e.continuous.comp p.val.continuous).isConst_of_preconnectedSpace t 0
    exact (e.injective eq).trans (GenLoop.boundary p _ ⟨Classical.arbitrary N, Or.inl rfl⟩)
  have : Subsingleton (GenLoop N _ x) :=
    ⟨fun p q ↦ GenLoop.ext p q fun t ↦ (hc p t).trans (hc q t).symm⟩
  exact inferInstanceAs (Subsingleton (Quotient (GenLoop.Homotopic.setoid N x)))

/-- On simplicial sets with zero positive homotopy groups, a bijection on
components suffices for a weak equivalence. -/
theorem weakEquivalence_of_bijective_components {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective (mapπ₀ f))
    (hX : ∀ (n : ℕ) (x : toTop.obj X), Subsingleton (HomotopyGroup.Pi (n + 1) _ x))
    (hY : ∀ (n : ℕ) (y : toTop.obj Y), Subsingleton (HomotopyGroup.Pi (n + 1) _ y)) :
    WeakEquivalence f := by
  let e := X.π₀EquivZerothHomotopy.symm.trans
    ((Equiv.ofBijective _ hf).trans Y.π₀EquivZerothHomotopy)
  have he (x : toTop.obj X) : e (.mk x) = .mk (toTop.map f x) := by
    obtain ⟨v, h⟩ := exists_joined_toTopPoint x
    rw [← ZerothHomotopy.sound h.somePath, ← ZerothHomotopy.sound
      (h.map (toTop.map f).hom.continuous).somePath, ← π₀EquivZerothHomotopy_mk]
    change Y.π₀EquivZerothHomotopy (mapπ₀ f
      (X.π₀EquivZerothHomotopy.symm (X.π₀EquivZerothHomotopy (π₀.mk v)))) = _
    rw [Equiv.symm_apply_apply, mapπ₀_mk, π₀EquivZerothHomotopy_mk, toTop_map_toTopPoint]
  rw [SSet.modelCategoryQuillen.weakEquivalence_iff,
    ContinuousMap.isWeakHomotopyEquivalence_iff_joined]
  refine ⟨fun y ↦ ?_, fun a b h ↦ ?_, fun n x ↦ ?_⟩
  · obtain ⟨z, hz⟩ := e.surjective (.mk y)
    induction z using Quotient.inductionOn with
    | h x => exact ⟨x, Quotient.exact ((he x).symm.trans hz)⟩
  · exact Quotient.exact (e.injective ((he a).trans
      ((ZerothHomotopy.sound h.somePath).trans (he b).symm)))
  · have := hX n x
    have := hY n (toTop.map f x)
    exact Function.bijective_of_subsingleton' _

end SSet

namespace TauCeti.GammaSpace

/-- Zero truncation is tested at the pointed singleton. No connectedness
or choice of a basepoint is required. -/
def IsZeroTruncated (X : Diagram.{u}) : Prop :=
  ∀ (n : ℕ) (x : toTop.obj (X.obj (.mk 1))),
    Subsingleton (HomotopyGroup.Pi (n + 1) _ x)

/-- Every positive homotopy group of every arity vanishes. -/
theorem subsingleton_homotopyGroup_emDiagram (A : AddCommGrpCat.{u}) :
    ∀ (b : FinPointed.{0}) (n : ℕ) (x : toTop.obj ((emDiagram.obj A).obj b)),
      Subsingleton (HomotopyGroup.Pi (n + 1) _ x) :=
  fun b n x ↦ subsingleton_homotopyGroup_toTop_const (Fin b.len → A) (Fin (n + 1)) x

/-- The actual map representing the unit is an isomorphism on component diagrams. -/
instance isIso_components_unit (X : VerySpecial.{u}) :
    IsIso (components.map (piZeroAdjunction.unit.app X).hom) := by
  let f := piZeroAdjunction.unit.app X
  have he : components.map f.hom = X.coordinates.hom ≫
      GammaSet.ofGroup.map (piZero.map f) ≫ (em.obj X.group).coordinates.inv := by
    erw [ofGroup_map_piZero_map, componentMap, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  change IsIso (components.map f.hom)
  rw [he]
  have hi : IsIso (piZero.map f) :=
    inferInstanceAs (IsIso (piZero.map (piZeroAdjunction.unit.app X)))
  let a := asIso (piZero.map f)
  exact (X.coordinates ≪≫ GammaSet.ofGroup.mapIso a ≪≫
    (em.obj X.group).coordinates.symm).isIso_hom

/-- A zero-truncated diagram is level equivalent to the discrete diagram
of its group. -/
theorem levelEquivalences_unit (X : VerySpecial.{u}) (h : IsZeroTruncated X.space) :
    levelEquivalences (piZeroAdjunction.unit.app X) := by
  intro b
  refine weakEquivalence_app_of_one (piZeroAdjunction.unit.app X).hom X.special
    (em.obj X.group).special ?_ b
  apply weakEquivalence_of_bijective_components _ _ h
    (subsingleton_homotopyGroup_emDiagram X.group (.mk 1))
  exact ConcreteCategory.bijective_of_isIso ((components.map
    (piZeroAdjunction.unit.app X).hom).app (.mk 1))

/-- A zero-truncated target need not be presented by discrete levels. -/
theorem mem_essImage_of_isZeroTruncated (Y : VerySpecial.{u}) (h : IsZeroTruncated Y.space) :
    eilenbergMacLane.essImage (quotient.obj Y) := by
  have : IsIso (quotient.map (piZeroAdjunction.unit.app Y)) :=
    Localization.inverts quotient levelEquivalences _ (levelEquivalences_unit Y h)
  exact ⟨Y.group, ⟨(asIso (quotient.map (piZeroAdjunction.unit.app Y))).symm⟩⟩

/-- The universal property with a homotopy-group hypothesis on the target. -/
theorem existsUnique_desc_of_isZeroTruncated (X : Ho.{u}) (Y : VerySpecial.{u})
    (h : IsZeroTruncated Y.space) (f : X ⟶ quotient.obj Y) :
    ∃! g : postnikovZero.obj X ⟶ quotient.obj Y, toPostnikovZero.app X ≫ g = f :=
  existsUnique_desc (mem_essImage_of_isZeroTruncated Y h) f

end TauCeti.GammaSpace
end
end
