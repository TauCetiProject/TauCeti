/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.BaseChange
public import TauCeti.CategoryTheory.Sites.Descent.DescentToCoalgebra.Equivalence

/-!
# Faithfully flat descent of modules

Let `φ : A ⟶ B` be a faithfully flat map of commutative `R`-algebras, that is, a single-map cover
`Spec B ⟶ Spec A` of the affine test category `(CommAlgCat R)ᵒᵖ`. Descent data for the module
pseudofunctor along it are `B`-modules `N` with an isomorphism between the two pullbacks of `N` to
`B ⊗_A B` satisfying the cocycle condition. Pullback of `A`-modules to such descent data is an
equivalence of categories (`TauCeti.CommAlgCat.isEquivalence_toDescentData_of_faithfullyFlat`).

The proof composes three existing results. Mathlib's comonadicity of extension of scalars along
faithfully flat ring maps (`ModuleCat.comonadicExtendScalars`, by Beck's theorem) identifies
`A`-modules with coalgebras for the comonad `B ⊗_A -`. Since `moduleAdjFamily R` satisfies base
change along pushouts of algebras (`TauCeti.CommAlgCat.moduleAdjFamily_hasPullbackBaseChange`),
the general comparison
`Pseudofunctor.isEquivalence_toDescentData_iff_isEquivalence_comonadComparison` identifies descent
data along a single map with these coalgebras.

## Main declarations

* `TauCeti.CommAlgCat.isEquivalence_toDescentData_of_faithfullyFlat`: effective descent of modules
  along a faithfully flat map.
-/

public section

universe u

open CategoryTheory Opposite Bicategory ModuleCat Limits

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- Faithfully flat descent of modules: along a faithfully flat map of commutative algebras
`φ : A ⟶ B`, the functor from `A`-modules to descent data for `moduleAdjFamily R` along the
single-map cover `φ.op : op B ⟶ op A` is an equivalence. -/
theorem isEquivalence_toDescentData_of_faithfullyFlat (J : Type*) [Unique J]
    {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    (((moduleAdjFamily R).comp Adj.forget₁).toDescentData (fun _ : J ↦ φ.op)).IsEquivalence := by
  rw [Pseudofunctor.isEquivalence_toDescentData_iff_isEquivalence_comonadComparison
    (moduleAdjFamily R) moduleAdjFamily_hasPullbackBaseChange J φ.op]
  -- Beck's comonadicity theorem for `extendScalars ⊣ restrictScalars`, as in Mathlib's
  -- `ModuleCat.comonadicExtendScalars`, stated for this adjunction.
  have := preservesFiniteLimits_extendScalars_of_flat hφ.flat
  have := reflectsIsomorphisms_extendScalars_of_faithfullyFlat hφ
  have : Comonad.HasEqualizerOfIsCosplitPair (extendScalars.{u, u, u} φ.hom.toRingHom) :=
    ⟨inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair (extendScalars.{u, u, u} φ.hom.toRingHom) :=
    ⟨inferInstance⟩
  exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (extendRestrictScalarsAdj φ.hom.toRingHom)).eqv

end TauCeti.CommAlgCat
