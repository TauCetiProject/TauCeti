/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfLocalizedEquivalences

/-!
# Derivability structures for bifibrant objects

The inclusion of bifibrant objects into cofibrant objects is a right derivability
structure, and the inclusion of bifibrant objects into fibrant objects is a left
derivability structure. The second statement is deduced from the first by opposite-category
duality and transport along the resulting equivalences of full subcategories.
-/

public section

open CategoryTheory Limits

universe v u

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

namespace BifibrantObject

private lemma isCofibrant_op_iff (X : Cᵒᵖ) : IsCofibrant X ↔ IsFibrant X.unop := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X.unop).op
    (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]

private lemma isFibrant_op_iff (X : Cᵒᵖ) : IsFibrant X ↔ IsCofibrant X.unop := by
  rw [isFibrant_iff_of_isTerminal (initial.to X.unop).op
    (terminalOpOfInitial initialIsInitial), fibration_op_iff]

/-- An explicit opposite-category equivalence of full subcategories determined by an
objectwise equivalence of their defining properties. -/
private def opEquivalenceOfIff {P : ObjectProperty Cᵒᵖ} {Q : ObjectProperty C}
    (h : ∀ X, P X ↔ Q X.unop) : P.FullSubcategory ≌ Q.FullSubcategoryᵒᵖ where
  functor :=
    { obj := fun X ↦ Opposite.op ⟨X.obj.unop, (h X.obj).1 X.property⟩
      map := fun f ↦ (ObjectProperty.homMk f.hom.unop).op }
  inverse :=
    { obj := fun X ↦ ⟨Opposite.op X.unop.obj, (h _).2 X.unop.property⟩
      map := fun f ↦ ObjectProperty.homMk f.unop.hom.op }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := Quiver.Hom.unop_inj (by cat_disch)

private def bifibrantOpEquivalence : BifibrantObject Cᵒᵖ ≌ (BifibrantObject C)ᵒᵖ :=
  opEquivalenceOfIff (fun X ↦ by
    -- Unfolding bifibrancy in the opposite model category swaps the two conjuncts.
    change (IsCofibrant X ∧ IsFibrant X) ↔ (IsCofibrant X.unop ∧ IsFibrant X.unop)
    rw [isCofibrant_op_iff, isFibrant_op_iff]
    exact and_comm)

private def cofibrantOpEquivalence : CofibrantObject Cᵒᵖ ≌ (FibrantObject C)ᵒᵖ :=
  opEquivalenceOfIff isCofibrant_op_iff

private def bifibrantOpLocalizerMorphism :
    LocalizerMorphism (weakEquivalences (BifibrantObject Cᵒᵖ))
      (weakEquivalences (BifibrantObject C)).op :=
  LocalizerMorphism.ofEq (F := bifibrantOpEquivalence.functor) (by
    ext X Y f
    rfl)

private def cofibrantOpLocalizerMorphism :
    LocalizerMorphism (weakEquivalences (CofibrantObject Cᵒᵖ))
      (weakEquivalences (FibrantObject C)).op :=
  LocalizerMorphism.ofEq (F := cofibrantOpEquivalence.functor) (by
    ext X Y f
    rfl)

private lemma isConnected_rightResolution (X : CofibrantObject C) :
    IsConnected ((ιCofibrantObjectLocalizerMorphism C).RightResolution X) := by
  let R₀ : (ιCofibrantObjectLocalizerMorphism C).RightResolution X :=
    { X₁ := CofibrantObject.bifibrantResolutionObj X
      w := CofibrantObject.iBifibrantResolutionObj X
      hw := by
        simpa [ιCofibrantObjectLocalizerMorphism] using
          mem_weakEquivalences (CofibrantObject.iBifibrantResolutionObj X) }
  have hR₀ (R) : Nonempty (Zigzag R R₀) := by
    have : Cofibration (CofibrantObject.iBifibrantResolutionObj X).hom := inferInstance
    have : WeakEquivalence (CofibrantObject.iBifibrantResolutionObj X).hom := inferInstance
    have : Fibration (terminal.from R.X₁.obj) := by
      rw [← isFibrant_iff]
      exact R.X₁.property.2
    have hip : HasLiftingProperty (CofibrantObject.iBifibrantResolutionObj X).hom
      (terminal.from R.X₁.obj) := inferInstance
    have sq : CommSq R.w.hom (CofibrantObject.iBifibrantResolutionObj X).hom
      (terminal.from R.X₁.obj)
      (terminal.from (CofibrantObject.bifibrantResolutionObj X).obj) :=
        ⟨Subsingleton.elim _ _⟩
    have hsq : sq.HasLift := hip.sq_hasLift sq
    exact ⟨Zigzag.of_inv
      { f := homMk sq.lift
        comm := by
          ext
          exact sq.fac_left }⟩
  have : Nonempty ((ιCofibrantObjectLocalizerMorphism C).RightResolution X) := ⟨R₀⟩
  exact zigzag_isConnected (fun R₁ R₂ ↦ (hR₀ R₁).some.trans (hR₀ R₂).some.symm)

private lemma hasRightResolutions_arrow :
    (ιCofibrantObjectLocalizerMorphism C).arrow.HasRightResolutions :=
  fun f ↦ ⟨{
    X₁ := Arrow.mk (CofibrantObject.bifibrantResolutionMap f.hom)
    w := Arrow.homMk (CofibrantObject.iBifibrantResolutionObj f.left)
      (CofibrantObject.iBifibrantResolutionObj f.right)
      (CofibrantObject.bifibrantResolutionMap_fac f.hom)
    hw := ⟨mem_weakEquivalences (CofibrantObject.iBifibrantResolutionObj f.left),
      mem_weakEquivalences (CofibrantObject.iBifibrantResolutionObj f.right)⟩ }⟩

private lemma rightDerivability :
    (ιCofibrantObjectLocalizerMorphism C).IsRightDerivabilityStructure := by
  let _ := isConnected_rightResolution (C := C)
  let _ := hasRightResolutions_arrow (C := C)
  exact LocalizerMorphism.IsRightDerivabilityStructure.mk' _

/-- The inclusion of bifibrant objects into cofibrant objects is a right derivability
structure. -/
instance isRightDerivabilityStructure_ιCofibrantObjectLocalizerMorphism :
    (ιCofibrantObjectLocalizerMorphism C).IsRightDerivabilityStructure :=
  rightDerivability

/-- The inclusion of bifibrant objects into fibrant objects is a left derivability
structure. -/
instance isLeftDerivabilityStructure_ιFibrantObjectLocalizerMorphism :
    (ιFibrantObjectLocalizerMorphism C).IsLeftDerivabilityStructure := by
  rw [LocalizerMorphism.isLeftDerivabilityStructure_iff_op]
  let _ := rightDerivability (C := Cᵒᵖ)
  let _ : (bifibrantOpLocalizerMorphism (C := C)).IsInduced := ⟨by
    ext X Y f
    rfl⟩
  let _ : (cofibrantOpLocalizerMorphism (C := C)).IsInduced := ⟨by
    ext X Y f
    rfl⟩
  let _ : (bifibrantOpLocalizerMorphism (C := C)).functor.IsEquivalence :=
    (bifibrantOpEquivalence (C := C)).isEquivalence_functor
  let _ : (cofibrantOpLocalizerMorphism (C := C)).functor.IsEquivalence :=
    (cofibrantOpEquivalence (C := C)).isEquivalence_functor
  exact LocalizerMorphism.isRightDerivabilityStructure_of_equivalences
    (T := ιCofibrantObjectLocalizerMorphism Cᵒᵖ)
    (L := bifibrantOpLocalizerMorphism (C := C))
    (R := cofibrantOpLocalizerMorphism (C := C)) (Iso.refl _)

end BifibrantObject

end HomotopicalAlgebra
