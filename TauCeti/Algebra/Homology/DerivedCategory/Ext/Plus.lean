/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Plus.SingleTriangle
public import TauCeti.Algebra.Homology.CochainComplex.Plus.Cocycle
public import TauCeti.Algebra.Homology.DerivedCategory.Plus.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
import TauCeti.Algebra.Homology.DerivedCategory.Plus.Functor

/-!
# Ext classes in the bounded below derived category

The shifted morphism of an Ext class between single objects lifts along the fully faithful
inclusion of the bounded below derived category (`CategoryTheory.Abelian.Ext.plusHom`). The lift
preserves addition and composition. For the Ext class of a short exact sequence it is the third
morphism of the associated bounded below single triangle. For a cocycle `z` in any
injective resolution `I`, postcomposing the lift of `I.extEquivCohomologyClass.symm (.mk z)` with
the augmentation gives the localized cocycle.
-/

public section

open CategoryTheory DerivedCategory

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C]

namespace Abelian.Ext

variable {P A B : C} {n : ℕ}

/-- The shifted morphism attached to an Ext class in the bounded below derived category. -/
noncomputable def plusHom (α : Ext P A n) :
    ShiftedHom ((Plus.singleFunctor C 0).obj P) ((Plus.singleFunctor C 0).obj A) (n : ℤ) :=
  ShiftedHom.preimage (G := Plus.ι) α.hom _root_.DerivedCategory.TStructure.t.plus.fullyFaithfulι

/-- The inclusion carries the bounded below representative of an Ext class to its representative
in the derived category. -/
@[simp]
lemma plusHom_map_ι (α : Ext P A n) : α.plusHom.map Plus.ι = α.hom :=
  -- `Plus.ι.obj ((Plus.singleFunctor C 0).obj P)` is `(singleFunctor C 0).obj P`.
  ShiftedHom.map_preimage _ _

/-- The bounded below representative of a degree-zero class is the single map
of the underlying morphism with shift zero. -/
@[simp]
lemma mk₀_plusHom (g : P ⟶ A) :
    (Ext.mk₀.{w} g).plusHom = ShiftedHom.mk₀ (0 : ℤ) rfl ((Plus.singleFunctor C 0).map g) := by
  apply Functor.shiftedHom_map_injective Plus.ι
  simp only [plusHom_map_ι, Ext.mk₀_hom]
  -- Inclusion takes the bounded below single map to the same single map.
  exact (ShiftedHom.map_mk₀ (0 : ℤ) rfl ((Plus.singleFunctor C 0).map g) Plus.ι).symm

/-- Ext classes identify additively with shifted morphisms between the corresponding
single objects in the bounded below derived category. -/
noncomputable def plusHomAddEquiv :
    Ext.{w} P A n ≃+
      ShiftedHom ((Plus.singleFunctor C 0).obj P) ((Plus.singleFunctor C 0).obj A) (n : ℤ) where
  toFun := plusHom
  invFun f := homAddEquiv.symm (f.map Plus.ι)
  left_inv α := by
    dsimp only
    rw [plusHom_map_ι, ← homAddEquiv_apply, AddEquiv.symm_apply_apply]
  right_inv f := by
    apply Functor.shiftedHom_map_injective Plus.ι
    dsimp only
    rw [plusHom_map_ι, ← homAddEquiv_apply]
    -- `Plus.ι.obj ((Plus.singleFunctor C 0).obj _)` is `(singleFunctor C 0).obj _`.
    exact homAddEquiv.apply_symm_apply _
  map_add' α β := by
    apply Functor.shiftedHom_map_injective Plus.ι
    simp only [plusHom_map_ι, Ext.add_hom, ShiftedHom.map_add]
    -- The inclusion forgets the full-subcategory structure on the two single objects.
    rfl

/-- The bounded below additive equivalence sends a class to its shifted representative. -/
@[simp]
lemma plusHomAddEquiv_apply (α : Ext P A n) : plusHomAddEquiv α = α.plusHom := (rfl)

/-- Recovering the class of its bounded below representative gives the original class. -/
@[simp]
lemma plusHomAddEquiv_symm_apply_plusHom (α : Ext P A n) :
    plusHomAddEquiv.symm α.plusHom = α := by
  rw [← plusHomAddEquiv_apply, AddEquiv.symm_apply_apply]

/-- The class of a shifted morphism between bounded below single objects has that morphism
as its representative. -/
@[simp]
lemma _root_.CategoryTheory.ShiftedHom.plusHom_plusHomAddEquiv_symm_apply
    (f : ShiftedHom ((Plus.singleFunctor C 0).obj P) ((Plus.singleFunctor C 0).obj A) (n : ℤ)) :
    (plusHomAddEquiv.symm f).plusHom = f := by
  rw [← plusHomAddEquiv_apply, AddEquiv.apply_symm_apply]

/-- The zero Ext class corresponds to the zero shifted morphism. -/
@[simp]
lemma zero_plusHom : (0 : Ext P A n).plusHom = 0 := by
  rw [← plusHomAddEquiv_apply, map_zero]

/-- Addition of Ext classes corresponds to addition of shifted morphisms. -/
@[simp]
lemma add_plusHom (α β : Ext P A n) : (α + β).plusHom = α.plusHom + β.plusHom := by
  simp only [← plusHomAddEquiv_apply, map_add]

/-- Composition of Ext classes corresponds to composition of shifted morphisms. -/
@[simp]
lemma comp_plusHom {m k : ℕ} (α : Ext P A n) (β : Ext A B m) (h : n + m = k) :
    (α.comp β h).plusHom = α.plusHom.comp β.plusHom (by lia) := by
  apply Functor.shiftedHom_map_injective Plus.ι
  simp only [ShiftedHom.map_comp, plusHom_map_ι, Ext.comp_hom]
  -- The single objects on the left are `Plus.ι.obj ((Plus.singleFunctor C 0).obj _)`, which are
  -- `(singleFunctor C 0).obj _` by definition.
  rfl

end Abelian.Ext

/-- The bounded below representative of the Ext class of a short exact sequence is the third
morphism of its bounded below single triangle. -/
@[simp]
lemma ShortComplex.ShortExact.extClass_plusHom {S : ShortComplex C} (hS : S.ShortExact) :
    hS.extClass.plusHom = hS.plusSingleTriangle.mor₃ := by
  apply Functor.shiftedHom_map_injective Plus.ι
  dsimp only
  rw [Abelian.Ext.plusHom_map_ι, extClass_hom]
  -- `Plus.ι.obj ((Plus.singleFunctor C 0).obj S.X₁)` is `(singleFunctor C 0).obj S.X₁`.
  have h : Plus.ι.map hS.plusSingleTriangle.mor₃ =
      hS.singleδ ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app ((Plus.singleFunctor C 0).obj S.X₁) :=
    congrArg Plus.ι.map
      (hS.liftSingleTriangle_mor₃ DerivedCategory.TStructure.t.plus fun _ ↦ ⟨0, inferInstance⟩)
  -- `ShiftedHom.map` applies the inclusion and then its commutation with the shift.
  exact (((Plus.ι.commShiftIso (1 : ℤ)).app _).eq_comp_inv.mp h).symm

open CochainComplex.HomComplex Category Abelian

/-- For a cocycle `z` in an injective resolution `I`, postcomposing the bounded below
representative of `I.extEquivCohomologyClass.symm (.mk z)` with the augmentation of `I` gives
the localization of the lifted cocycle. -/
lemma InjectiveResolution.extEquivCohomologyClass_symm_mk_plusHom_comp {P A : C} {n : ℕ}
    (I : InjectiveResolution A)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj P) I.cochainComplex (n : ℤ)) :
    (I.extEquivCohomologyClass.symm (.mk z)).plusHom.comp
      (ShiftedHom.mk₀ 0 rfl I.plusAugmentation) (zero_add _) =
    (CochainComplex.Plus.homOfCocycle (CochainComplex.Plus.single P 0)
      I.cochainComplexPlus z).map Plus.Q := by
  apply Functor.shiftedHom_map_injective Plus.ι
  dsimp only
  -- `Plus.Q.obj (CochainComplex.Plus.single P 0)` is `(Plus.singleFunctor C 0).obj P`.
  refine Eq.trans ?_ (ShiftedHom.map_Q_map_ι (CochainComplex.Plus.homOfCocycle
    (CochainComplex.Plus.single P 0) I.cochainComplexPlus z)).symm
  rw [CochainComplex.Plus.homOfCocycle_map_ι, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ObjectProperty.ι_map, I.plusAugmentation_hom, Ext.plusHom_map_ι,
    I.extEquivCohomologyClass_symm_mk_hom]
  simp only [singleFunctorIsoCompQ_hom_app, singleFunctorIsoCompQ_inv_app,
    ShiftedHom.mk₀_id_comp]
  -- The inverse ends at `Q.obj ((CochainComplex.singleFunctor C 0).obj A)`, which is
  -- `(singleFunctor C 0).obj A` by definition.
  have e : inv (Q.map I.ι') ≫ 𝟙 ((singleFunctor C 0).obj A) = inv (Q.map I.ι') :=
    Category.comp_id _
  rw [e]
  -- Postcomposition by the augmentation cancels postcomposition by its inverse.
  exact (ShiftedHom.postcompIsoEquiv (asIso (Q.map I.ι'))).apply_symm_apply
    (ShiftedHom.map (Cocycle.equivHomShift.symm z) Q)

end CategoryTheory
