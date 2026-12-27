/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Cohomology in the essential image of an exact functor

For an exact functor `F` of abelian categories, cohomology takes the essential image of the
derived functor into that of `F`. Conversely, for a single sheaf placed in any one degree,
membership in the derived essential image is equivalent to membership of the sheaf in the
essential image of `F`. This also tests the degreewise truncation of a complex.

These are the single-degree steps for the pullbacks in Scholze, *Étale cohomology of diamonds*,
Proposition 14.16. The passage from individual degrees to an unbounded complex requires
additional hypotheses.
-/

public section

open CategoryTheory Limits DerivedCategory DerivedCategory.TStructure

universe w₁ w₂

namespace CategoryTheory.Functor

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Every cohomology object of a complex in the derived essential image lies in the
essential image of the original functor. -/
theorem homology_mem_essImage_of_mem_mapDerivedCategory_essImage
    {X : DerivedCategory C₂} (h : F.mapDerivedCategory.essImage X) (n : ℤ) :
    F.essImage ((homologyFunctor C₂ n).obj X) := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  exact ⟨(homologyFunctor C₁ n).obj Y,
    ⟨((F.mapDerivedCategoryCompHomologyFunctorIso n).app Y).symm ≪≫
      (homologyFunctor C₂ n).mapIso e⟩⟩

/-- A complex concentrated in a single degree belongs to the derived essential image
exactly when its coefficient object belongs to the original essential image. -/
theorem singleFunctor_mem_mapDerivedCategory_essImage_iff (A : C₂) (n : ℤ) :
    F.mapDerivedCategory.essImage ((singleFunctor C₂ n).obj A) ↔ F.essImage A := by
  constructor
  · intro h
    obtain ⟨B, ⟨e⟩⟩ := F.homology_mem_essImage_of_mem_mapDerivedCategory_essImage h n
    exact ⟨B, ⟨e ≪≫ (singleFunctorCompHomologyFunctorIso C₂ n).app A⟩⟩
  · rintro ⟨B, ⟨e⟩⟩
    exact ⟨(singleFunctor C₁ n).obj B,
      ⟨(F.mapDerivedCategorySingleFunctor n).app B ≪≫ (singleFunctor C₂ n).mapIso e⟩⟩

/-- For the canonical t-structure, membership of the degree `n` truncation in the
derived essential image is tested by the degree `n` cohomology object placed in degree zero. -/
theorem truncGETruncLT_mem_mapDerivedCategory_essImage_iff (X : DerivedCategory C₂) (n : ℤ) :
    F.mapDerivedCategory.essImage ((t.truncGE n).obj ((t.truncLT (n + 1)).obj X)) ↔
      F.mapDerivedCategory.essImage ((singleFunctor C₂ 0).obj ((homologyFunctor C₂ n).obj X)) := by
  rw [F.mapDerivedCategory.essImage.prop_iff_of_iso (truncGETruncLTIsoSingleFunctor X n),
    F.singleFunctor_mem_mapDerivedCategory_essImage_iff,
    F.singleFunctor_mem_mapDerivedCategory_essImage_iff]

end CategoryTheory.Functor
