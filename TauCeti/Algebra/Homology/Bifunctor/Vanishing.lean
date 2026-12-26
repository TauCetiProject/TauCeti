/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bifunctor.Basic
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# Detecting zero maps after totalization

Different bidegrees can contribute to the same total degree. Their inclusions are monic,
so no nonzero component of a bifunctor map disappears on totalization.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

/-- A totalized bifunctor map vanishes exactly when it vanishes in every bidegree. -/
theorem mapBifunctorMap_eq_zero_iff {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂]
    [Category* D] [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
    {I₁ I₂ J : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    {K L : HomologicalComplex C₁ c₁} {M N : HomologicalComplex C₂ c₂}
    (f : K ⟶ L) (g : M ⟶ N) (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
    [∀ X, (F.obj X).PreservesZeroMorphisms] (c : ComplexShape J) [DecidableEq J]
    [TotalComplexShape c₁ c₂ c] [HasMapBifunctor K M F c] [HasMapBifunctor L N F c] :
    mapBifunctorMap f g F c = 0 ↔
      ∀ i j, (F.map (f.f i)).app (M.X j) ≫ (F.obj (L.X i)).map (g.f j) = 0 := by
  constructor
  · intro h i j
    apply (cancel_mono (ιMapBifunctor L N F c i j (ComplexShape.π c₁ c₂ c (i, j)) rfl)).mp
    rw [Category.assoc, ← ι_mapBifunctorMap, h, zero_f, comp_zero, zero_comp]
  · intro h
    apply hom_ext
    intro n
    apply mapBifunctor.hom_ext
    intro i j hij
    rw [ι_mapBifunctorMap, ← Category.assoc, h, zero_comp, zero_f, comp_zero]

end HomologicalComplex
