/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfLocalizedEquivalences
public import TauCeti.AlgebraicTopology.ModelCategory.Opposite

/-!
# Derivability structures for bifibrant objects

The inclusion of bifibrant objects into cofibrant objects is a right derivability
structure, and the inclusion of bifibrant objects into fibrant objects is a left
derivability structure. The second statement is deduced from the first by opposite-category
duality and transport along the resulting equivalences of full subcategories.

The proof of the first statement is adapted from the one for the inclusion of fibrant objects into
all objects in `Mathlib/AlgebraicTopology/ModelCategory/DerivabilityStructureFibrant.lean`
(Joël Riou), with bifibrant resolutions of cofibrant objects in place of fibrant resolutions.

## References

* B. Kahn and G. Maltsiniotis, *Structures de dérivabilité*, Advances in Mathematics 218 (2008),
  1286-1318; Corollaire 10.10 is the statement for fibrant objects.
-/

public section

open CategoryTheory Limits

universe v u

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

namespace BifibrantObject

private def bifibrantOpEquivalence : BifibrantObject Cᵒᵖ ≌ (BifibrantObject C)ᵒᵖ :=
  (ObjectProperty.fullSubcategoryCongr (bifibrantObjects_op C)).trans
    (bifibrantObjects C).opEquivalence

private def cofibrantOpEquivalence : CofibrantObject Cᵒᵖ ≌ (FibrantObject C)ᵒᵖ :=
  (ObjectProperty.fullSubcategoryCongr (cofibrantObjects_op C)).trans
    (fibrantObjects C).opEquivalence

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
    have sq : CommSq R.w.hom (CofibrantObject.iBifibrantResolutionObj X).hom
      (terminal.from R.X₁.obj)
      (terminal.from (CofibrantObject.bifibrantResolutionObj X).obj) :=
        ⟨Subsingleton.elim _ _⟩
    have hip : HasLiftingProperty (CofibrantObject.iBifibrantResolutionObj X).hom
      (terminal.from R.X₁.obj) := inferInstance
    have : sq.HasLift := hip.sq_hasLift sq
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

/-- The inclusion of bifibrant objects into cofibrant objects is a right derivability
structure. -/
instance isRightDerivabilityStructure_ιCofibrantObjectLocalizerMorphism :
    (ιCofibrantObjectLocalizerMorphism C).IsRightDerivabilityStructure := by
  let _ := isConnected_rightResolution (C := C)
  let _ := hasRightResolutions_arrow (C := C)
  exact LocalizerMorphism.IsRightDerivabilityStructure.mk' _

/-- The inclusion of bifibrant objects into fibrant objects is a left derivability
structure. -/
instance isLeftDerivabilityStructure_ιFibrantObjectLocalizerMorphism :
    (ιFibrantObjectLocalizerMorphism C).IsLeftDerivabilityStructure := by
  rw [LocalizerMorphism.isLeftDerivabilityStructure_iff_op]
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
