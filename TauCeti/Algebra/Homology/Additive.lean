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
* `CategoryTheory.NatTrans.mapHomologicalComplex_app_comp_mapHomologicalComplexCompIso_hom_app`:
  the comparisons are compatible with natural transformations: a commutative square between the
  whiskering of `τ : G ⟶ G'` by `F` and `τ' : H ⟶ H'` induces a commutative square on complexes.
* `CategoryTheory.NatTrans.mapHomologicalComplex_app_comp_mapHomologicalComplex_app`: a
  commutative square of natural transformations induces commutative squares on complexes.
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

namespace CategoryTheory.NatTrans

variable {ι : Type*} {W₁ W₂ W₃ : Type*} [Category* W₁] [Category* W₂] [Category* W₃]
  [HasZeroMorphisms W₁] [HasZeroMorphisms W₂] [HasZeroMorphisms W₃]
  {F : W₁ ⥤ W₂} {G G' : W₂ ⥤ W₃} {H H' : W₁ ⥤ W₃} [F.PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] [G'.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [H'.PreservesZeroMorphisms]

/-- If the isomorphisms `e : F ⋙ G ≅ H` and `e' : F ⋙ G' ≅ H'` identify the whiskering of
`τ : G ⟶ G'` by `F` with `τ' : H ⟶ H'`, then the comparisons `mapHomologicalComplexCompIso`
identify the transformations induced by `τ` and `τ'` on complexes. -/
@[reassoc]
lemma mapHomologicalComplex_app_comp_mapHomologicalComplexCompIso_hom_app {τ : G ⟶ G'}
    {τ' : H ⟶ H'} (e : F ⋙ G ≅ H) (e' : F ⋙ G' ≅ H')
    (comm : Functor.whiskerLeft F τ ≫ e'.hom = e.hom ≫ τ') (c : ComplexShape ι)
    (K : HomologicalComplex W₁ c) :
    (τ.mapHomologicalComplex c).app ((F.mapHomologicalComplex c).obj K) ≫
        (Functor.mapHomologicalComplexCompIso e' c).hom.app K =
      (Functor.mapHomologicalComplexCompIso e c).hom.app K ≫
        (τ'.mapHomologicalComplex c).app K := by
  ext n
  simpa using congr_app comm (K.X n)

/-- A commutative square `τ ≫ b = a ≫ τ'` of natural transformations induces commutative squares of
the transformations on complexes. -/
@[reassoc]
lemma mapHomologicalComplex_app_comp_mapHomologicalComplex_app {F₁ G₁ F₂ G₂ : W₁ ⥤ W₂}
    [F₁.PreservesZeroMorphisms] [G₁.PreservesZeroMorphisms] [F₂.PreservesZeroMorphisms]
    [G₂.PreservesZeroMorphisms] {τ : F₁ ⟶ G₁} {τ' : F₂ ⟶ G₂} {a : F₁ ⟶ F₂} {b : G₁ ⟶ G₂}
    (comm : τ ≫ b = a ≫ τ') (c : ComplexShape ι) (K : HomologicalComplex W₁ c) :
    (τ.mapHomologicalComplex c).app K ≫ (b.mapHomologicalComplex c).app K =
      (a.mapHomologicalComplex c).app K ≫ (τ'.mapHomologicalComplex c).app K := by
  rw [← comp_app, ← mapHomologicalComplex_comp, comm, mapHomologicalComplex_comp, comp_app]

end CategoryTheory.NatTrans
