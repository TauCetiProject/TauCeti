/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive

/-!
# Functors induced on homological complexes

For functors `F : W₁ ⥤ W₂` and `G : W₂ ⥤ W₃` preserving zero morphisms, Mathlib's
`CategoryTheory.Functor.mapHomologicalComplexCompIso` compares the composite of the induced
functors on complexes of shape `c` with the functor induced by a functor isomorphic to `F ⋙ G`.
For the identity of `F ⋙ G` this comparison is the identity on every complex. Mathlib builds the
comparison `CategoryTheory.Functor.mapDerivedCategoryCompIso` of derived functors from it.

## Main results

* `CategoryTheory.Functor.mapHomologicalComplexCompIso_refl_hom_app`,
  `CategoryTheory.Functor.mapHomologicalComplexCompIso_refl_inv_app`: for the identity of
  `F ⋙ G`, the comparison and its inverse are the identity on every complex.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {ι : Type*} {W₁ W₂ W₃ : Type*} [Category* W₁] [Category* W₂] [Category* W₃]
  [HasZeroMorphisms W₁] [HasZeroMorphisms W₂] [HasZeroMorphisms W₃]
  (F : W₁ ⥤ W₂) (G : W₂ ⥤ W₃) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (c : ComplexShape ι)

/-- For the identity of `F ⋙ G`, the comparison `mapHomologicalComplexCompIso` is the identity on
every complex. -/
@[simp]
lemma mapHomologicalComplexCompIso_refl_hom_app (K : HomologicalComplex W₁ c) :
    (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app K = 𝟙 _ := by
  ext n
  simp

/-- For the identity of `F ⋙ G`, the inverse of the comparison `mapHomologicalComplexCompIso` is
the identity on every complex. -/
@[simp]
lemma mapHomologicalComplexCompIso_refl_inv_app (K : HomologicalComplex W₁ c) :
    (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv.app K = 𝟙 _ := by
  ext n
  simp

end CategoryTheory.Functor
