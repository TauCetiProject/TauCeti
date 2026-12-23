/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.CategoryTheory.Triangulated.FiveLemma

/-!
# Morphisms of derived categories which are epimorphisms on `Hᵐ` and isomorphisms above

Let `C` be an abelian category and `m` an integer. A morphism `f` of the derived category `D(C)`
belongs to `DerivedCategory.homologyEpiIsoAbove C m` if it induces an epimorphism on the
cohomology `Hᵐ` and isomorphisms on `Hⁱ` for every `i > m`. These are the cohomological conditions
on the approximating morphism in the definition of `m`-pseudo-coherence (Stacks, Definition
20.47.1, Tag 08CB).

## Main results

* `DerivedCategory.homologyEpiIsoAbove C m` is multiplicative and contains the isomorphisms, so it
  respects isomorphisms, and it grows with `m` (`DerivedCategory.homologyEpiIsoAbove_monotone`).
* `DerivedCategory.homologyEpiIsoAbove_Q_map_ιStupidTrunc`: the inclusion `σ^{≥ n + 1} K ⟶ K` of
  the brutal truncation of a cochain complex in degrees `> n` lies in
  `DerivedCategory.homologyEpiIsoAbove C (n + 1)`.
* `CategoryTheory.Functor.homologyEpiIsoAbove_mapDerivedCategory_map`: the functor induced on
  derived categories by an exact functor preserves these morphisms.
* `DerivedCategory.homologyEpiIsoAbove_hom₃`: for a morphism `φ` of distinguished triangles, if
  `φ₁` lies in `DerivedCategory.homologyEpiIsoAbove C (m + 1)` and `φ₂` in
  `DerivedCategory.homologyEpiIsoAbove C m`, then `φ₃` lies in
  `DerivedCategory.homologyEpiIsoAbove C m`, by the four and five lemmas.

## References

* [The Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB).
-/

public section

open CategoryTheory Limits Pretriangulated

universe w w₁ w₂

namespace DerivedCategory

variable (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The morphisms `f` of `D(C)` which induce an epimorphism on `Hᵐ` and isomorphisms on `Hⁱ` for
every `i > m`. -/
def homologyEpiIsoAbove (m : ℤ) : MorphismProperty (DerivedCategory C) := fun _ _ f ↦
  Epi ((homologyFunctor C m).map f) ∧ ∀ i, m < i → IsIso ((homologyFunctor C i).map f)

variable {C}

/-- Unfolding of `DerivedCategory.homologyEpiIsoAbove`. -/
lemma homologyEpiIsoAbove_iff {m : ℤ} {A B : DerivedCategory C} (f : A ⟶ B) :
    homologyEpiIsoAbove C m f ↔
      Epi ((homologyFunctor C m).map f) ∧ ∀ i, m < i → IsIso ((homologyFunctor C i).map f) :=
  Iff.rfl

/-- An isomorphism of `D(C)` induces isomorphisms on all cohomology objects. -/
lemma isomorphisms_le_homologyEpiIsoAbove (m : ℤ) :
    MorphismProperty.isomorphisms (DerivedCategory C) ≤ homologyEpiIsoAbove C m :=
  fun _ _ _ (_ : IsIso _) ↦ ⟨inferInstance, fun _ _ ↦ inferInstance⟩

/-- Identities, and composites of morphisms which are epimorphisms on `Hᵐ` and isomorphisms
above, are again such morphisms. -/
instance (m : ℤ) : (homologyEpiIsoAbove C m).IsMultiplicative where
  id_mem _ :=
    isomorphisms_le_homologyEpiIsoAbove m _ (MorphismProperty.isomorphisms.infer_property _)
  comp_mem g f hg hf := by
    refine ⟨by have := hg.1; have := hf.1; rw [Functor.map_comp]; infer_instance,
      fun i hi ↦ ?_⟩
    have := hg.2 i hi
    have := hf.2 i hi
    rw [Functor.map_comp]
    infer_instance

/-- Composing with isomorphisms on either side preserves `DerivedCategory.homologyEpiIsoAbove`. -/
instance (m : ℤ) : (homologyEpiIsoAbove C m).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition (isomorphisms_le_homologyEpiIsoAbove m)

/-- The conditions defining `DerivedCategory.homologyEpiIsoAbove C m` become weaker as `m` grows:
an isomorphism on `Hⁿ` for `m < n` is in particular an epimorphism. -/
lemma homologyEpiIsoAbove_monotone : Monotone (homologyEpiIsoAbove C) := by
  intro m n h _ _ f hf
  refine ⟨?_, fun i hi ↦ hf.2 i (by omega)⟩
  rcases h.eq_or_lt with rfl | hlt
  · exact hf.1
  · have := hf.2 n hlt
    infer_instance

/-- The inclusion `σ^{≥ n + 1} K ⟶ K` of the brutal truncation of a cochain complex in degrees
`> n` induces an epimorphism on `Hⁿ⁺¹` and isomorphisms in higher degrees. -/
lemma homologyEpiIsoAbove_Q_map_ιStupidTrunc (K : CochainComplex C ℤ) (n : ℤ) :
    homologyEpiIsoAbove C (n + 1)
      (Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (n + 1)))) := by
  -- Cohomology of `Q.map ι` is the cohomology of the chain map `ι`.
  have key (i : ℤ) : (homologyFunctor C i).map
      (Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (n + 1)))) =
      (homologyFunctorFactors C i).hom.app _ ≫
        HomologicalComplex.homologyMap (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (n + 1))) i ≫
          (homologyFunctorFactors C i).inv.app _ :=
    (NatIso.naturality_2 (homologyFunctorFactors C i) _).symm
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have := K.epi_homologyMap_ιStupidTruncGE n (n + 1) (by omega)
    rw [key]
    infer_instance
  · have := K.isIso_homologyMap_ιStupidTruncGE n i hi
    rw [key]
    infer_instance

/-- **Triangles and `DerivedCategory.homologyEpiIsoAbove`.** For a morphism `φ` of distinguished
triangles of `D(C)`, if `φ₁` induces an epimorphism on `Hᵐ⁺¹` and isomorphisms above, and `φ₂`
induces an epimorphism on `Hᵐ` and isomorphisms above, then so does `φ₃`. -/
lemma homologyEpiIsoAbove_hom₃ {T T' : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
    (hT' : T' ∈ distTriang _) (φ : T ⟶ T') {m : ℤ}
    (h₁ : homologyEpiIsoAbove C (m + 1) φ.hom₁) (h₂ : homologyEpiIsoAbove C m φ.hom₂) :
    homologyEpiIsoAbove C m φ.hom₃ := by
  -- Compare the long exact cohomology sequences of the two triangles. The four and five lemmas
  -- are stated for the shifts of `H⁰`, which are the functors `Hⁱ` by `shift_homologyFunctor`.
  have hmono (i : ℤ) (hi : m < i) : Mono (((homologyFunctor C 0).shift i).map φ.hom₂) := by
    have := h₂.2 i hi
    rw [shift_homologyFunctor]
    infer_instance
  refine ⟨?_, fun i hi ↦ ?_⟩
  · simpa only [shift_homologyFunctor] using
      (homologyFunctor C 0).epi_shift_map_hom₃ hT hT' φ m (m + 1) rfl
        (by simpa only [shift_homologyFunctor] using h₂.1)
        (by simpa only [shift_homologyFunctor] using h₁.1) (hmono _ (by omega))
  · simpa only [shift_homologyFunctor] using
      (homologyFunctor C 0).isIso_shift_map_hom₃ hT hT' φ i (i + 1) rfl
        (by simpa only [shift_homologyFunctor] using
          (homologyEpiIsoAbove_monotone (show m + 1 ≤ i by omega) _ h₁).1)
        (by simpa only [shift_homologyFunctor] using h₂.2 i hi)
        (by simpa only [shift_homologyFunctor] using h₁.2 (i + 1) (by omega)) (hmono _ (by omega))

end DerivedCategory

namespace CategoryTheory.Functor

open DerivedCategory

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The functor induced on derived categories by an exact functor `F` preserves the morphisms
which induce an epimorphism on `Hᵐ` and isomorphisms above: it commutes with cohomology. -/
lemma homologyEpiIsoAbove_mapDerivedCategory_map {m : ℤ} {A B : DerivedCategory C₁} {f : A ⟶ B}
    (hf : homologyEpiIsoAbove C₁ m f) : homologyEpiIsoAbove C₂ m (F.mapDerivedCategory.map f) := by
  have key (i : ℤ) : (homologyFunctor _ i).map (F.mapDerivedCategory.map f) =
      (F.mapDerivedCategoryCompHomologyFunctorIso i).hom.app A ≫
        F.map ((homologyFunctor _ i).map f) ≫
          (F.mapDerivedCategoryCompHomologyFunctorIso i).inv.app B :=
    (NatIso.naturality_2 (F.mapDerivedCategoryCompHomologyFunctorIso i) f).symm
  refine ⟨by have := hf.1; rw [key]; infer_instance, fun i hi ↦ ?_⟩
  have := hf.2 i hi
  rw [key]
  infer_instance

end CategoryTheory.Functor
