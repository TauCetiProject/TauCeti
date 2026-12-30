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
* `DerivedCategory.homologyEpiIsoAbove_Q_map_iff`: the image in `D(C)` of a chain map lies in
  `DerivedCategory.homologyEpiIsoAbove C m` exactly when the chain map induces an epimorphism on
  `Hᵐ` and isomorphisms above.
* `DerivedCategory.homologyEpiIsoAbove_shift_iff`: `f⟦k⟧'` lies in
  `DerivedCategory.homologyEpiIsoAbove C n` exactly when `f` lies in
  `DerivedCategory.homologyEpiIsoAbove C (n + k)`.
* `DerivedCategory.homologyEpiIsoAbove_Q_map_ιStupidTrunc`: the inclusion `σ^{≥ n + 1} K ⟶ K` of
  the brutal truncation of a cochain complex in degrees `> n` lies in
  `DerivedCategory.homologyEpiIsoAbove C (n + 1)`.
* `DerivedCategory.homologyEpiIsoAbove_mor₁_iff`: the first morphism of a distinguished triangle
  `K ⟶ L ⟶ M ⟶ K[1]` lies in `DerivedCategory.homologyEpiIsoAbove C m` exactly when `M` has no
  cohomology in degrees `≥ m`.
* `CategoryTheory.Functor.homologyEpiIsoAbove_mapDerivedCategory_map`: the functor induced on
  derived categories by an exact functor preserves these morphisms;
  `CategoryTheory.Functor.homologyEpiIsoAbove_map_of_rightTExact`: so does every right t-exact
  triangulated functor.
* `DerivedCategory.homologyEpiIsoAbove_hom₃`: for a morphism `φ` of distinguished triangles, if
  `φ₁` lies in `DerivedCategory.homologyEpiIsoAbove C (m + 1)` and `φ₂` in
  `DerivedCategory.homologyEpiIsoAbove C m`, then `φ₃` lies in
  `DerivedCategory.homologyEpiIsoAbove C m`, by the four and five lemmas.
* `DerivedCategory.exists_homologyEpiIsoAbove_mappingCone`: if a chain map `c : P₁ ⟶ P₂` covers
  the first morphism of a distinguished triangle `K ⟶ L ⟶ M ⟶ K[1]` through morphisms in
  `DerivedCategory.homologyEpiIsoAbove C (m + 1)` and `DerivedCategory.homologyEpiIsoAbove C m`,
  then the mapping cone of `c` maps to `M` by a morphism in
  `DerivedCategory.homologyEpiIsoAbove C m`.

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

/-- The image `Q.map f` in `D(C)` of a chain map `f` lies in
`DerivedCategory.homologyEpiIsoAbove C m` exactly when `f` induces an epimorphism on `Hᵐ` and
isomorphisms on `Hⁱ` for every `i > m`. -/
lemma homologyEpiIsoAbove_Q_map_iff {m : ℤ} {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    homologyEpiIsoAbove C m (Q.map f) ↔ Epi (HomologicalComplex.homologyMap f m) ∧
      ∀ i, m < i → IsIso (HomologicalComplex.homologyMap f i) := by
  -- Cohomology of `Q.map f` is the cohomology of the chain map `f`.
  have key (i : ℤ) : (homologyFunctor C i).map (Q.map f) =
      (homologyFunctorFactors C i).hom.app _ ≫ HomologicalComplex.homologyMap f i ≫
        (homologyFunctorFactors C i).inv.app _ :=
    (NatIso.naturality_2 (homologyFunctorFactors C i) _).symm
  simp only [homologyEpiIsoAbove_iff, key, epi_comp_iff_of_epi, epi_comp_iff_of_isIso,
    isIso_comp_left_iff, isIso_comp_right_iff]

/-- The inclusion `σ^{≥ n + 1} K ⟶ K` of the brutal truncation of a cochain complex in degrees
`> n` induces an epimorphism on `Hⁿ⁺¹` and isomorphisms in higher degrees. -/
lemma homologyEpiIsoAbove_Q_map_ιStupidTrunc (K : CochainComplex C ℤ) (n : ℤ) :
    homologyEpiIsoAbove C (n + 1)
      (Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (n + 1)))) :=
  (homologyEpiIsoAbove_Q_map_iff _).2 ⟨K.epi_homologyMap_ιStupidTruncGE n (n + 1) (by omega),
    fun i hi ↦ K.isIso_homologyMap_ιStupidTruncGE n i hi⟩

/-- **Shifts and `DerivedCategory.homologyEpiIsoAbove`.** The shift `f⟦k⟧'` of a morphism `f` of
`D(C)` induces an epimorphism on `Hⁿ` and isomorphisms above exactly when `f` induces an
epimorphism on `Hᵐ` and isomorphisms above, for `n + k = m`. -/
lemma homologyEpiIsoAbove_shift_iff {A B : DerivedCategory C} (f : A ⟶ B) (k n m : ℤ)
    (h : n + k = m) : homologyEpiIsoAbove C n (f⟦k⟧') ↔ homologyEpiIsoAbove C m f := by
  -- Cohomology of `f⟦k⟧'` in degree `a` is cohomology of `f` in degree `k + a`. These are the
  -- shifts of `H⁰`, which are the functors `Hᵃ` by `shift_homologyFunctor`.
  have key (a : ℤ) : ((homologyFunctor C 0).shift a).map (f⟦k⟧') =
      ((homologyFunctor C 0).shiftIso k a (k + a) rfl).hom.app _ ≫
        ((homologyFunctor C 0).shift (k + a)).map f ≫
          ((homologyFunctor C 0).shiftIso k a (k + a) rfl).inv.app _ :=
    (NatIso.naturality_2 ((homologyFunctor C 0).shiftIso k a (k + a) rfl) f).symm
  have hepi (a : ℤ) :
      Epi ((homologyFunctor C a).map (f⟦k⟧')) ↔ Epi ((homologyFunctor C (k + a)).map f) := by
    rw [← shift_homologyFunctor C a, ← shift_homologyFunctor C (k + a), key,
      epi_comp_iff_of_epi, epi_comp_iff_of_isIso]
  have hiso (a : ℤ) :
      IsIso ((homologyFunctor C a).map (f⟦k⟧')) ↔ IsIso ((homologyFunctor C (k + a)).map f) := by
    rw [← shift_homologyFunctor C a, ← shift_homologyFunctor C (k + a), key,
      isIso_comp_left_iff, isIso_comp_right_iff]
  rw [homologyEpiIsoAbove_iff, homologyEpiIsoAbove_iff, hepi, show k + n = m by omega]
  refine and_congr_right fun _ ↦ ⟨fun H i hi ↦ ?_, fun H i hi ↦ (hiso i).2 (H (k + i) (by omega))⟩
  have := (hiso (i - k)).1 (H (i - k) (by omega))
  rwa [show k + (i - k) = i by omega] at this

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

/-- **Mapping cones and `DerivedCategory.homologyEpiIsoAbove`.** If a chain map `c : P₁ ⟶ P₂`
covers the first morphism of a distinguished triangle `K ⟶ L ⟶ M ⟶ K[1]` of `D(C)` through
morphisms `P₁ ⟶ K` and `P₂ ⟶ L` satisfying the conditions of
`DerivedCategory.homologyEpiIsoAbove C (m + 1)` and `DerivedCategory.homologyEpiIsoAbove C m`,
then the mapping cone of `c` maps to `M` by a morphism satisfying those of
`DerivedCategory.homologyEpiIsoAbove C m`. -/
lemma exists_homologyEpiIsoAbove_mappingCone (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang _) {m : ℤ} {P₁ P₂ : CochainComplex C ℤ} (f₁ : Q.obj P₁ ⟶ T.obj₁)
    (hf₁ : homologyEpiIsoAbove C (m + 1) f₁) (f₂ : Q.obj P₂ ⟶ T.obj₂)
    (hf₂ : homologyEpiIsoAbove C m f₂) (c : P₁ ⟶ P₂) (hc : Q.map c ≫ f₂ = f₁ ≫ T.mor₁) :
    ∃ f₃ : Q.obj (CochainComplex.mappingCone c) ⟶ T.obj₃, homologyEpiIsoAbove C m f₃ := by
  obtain ⟨f₃, h₂, h₃⟩ := complete_distinguished_triangle_morphism _ T
    (mappingCone_triangle_distinguished c) hT f₁ f₂ hc
  exact ⟨f₃, homologyEpiIsoAbove_hom₃ (mappingCone_triangle_distinguished c) hT
    (Triangle.homMk _ T f₁ f₂ f₃ hc h₂ h₃) hf₁ hf₂⟩

/-- **Cones and `DerivedCategory.homologyEpiIsoAbove`.** The first morphism of a distinguished
triangle `K ⟶ L ⟶ M ⟶ K[1]` of `D(C)` induces an epimorphism on `Hᵐ` and isomorphisms above
exactly when the third vertex `M` has no cohomology in degrees `≥ m`. -/
lemma homologyEpiIsoAbove_mor₁_iff {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
    (m : ℤ) : homologyEpiIsoAbove C m T.mor₁ ↔ T.obj₃.IsLE (m - 1) := by
  rw [homologyEpiIsoAbove_iff, isLE_iff]
  constructor
  · -- `Hⁱ(M)` sits between the zero maps `Hⁱ(L) ⟶ Hⁱ(M)` and `Hⁱ(M) ⟶ Hⁱ⁺¹(K)`.
    rintro ⟨h₁, h₂⟩ i hi
    have hepi : Epi ((homologyFunctor C i).map T.mor₁) := by
      obtain rfl | hi' := eq_or_lt_of_le (show m ≤ i by omega)
      · exact h₁
      · have := h₂ i hi'
        infer_instance
    have := h₂ (i + 1) (by omega)
    exact (HomologySequence.exact₃ T hT i (i + 1)).isZero_of_both_zeros
      ((HomologySequence.epi_homologyMap_mor₁_iff T hT i).1 hepi)
      ((HomologySequence.mono_homologyMap_mor₁_iff T hT i (i + 1)).1 inferInstance)
  · intro h
    have hepi (i : ℤ) (hi : m ≤ i) : Epi ((homologyFunctor C i).map T.mor₁) :=
      (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2 ((h i (by omega)).eq_of_tgt _ _)
    refine ⟨hepi m le_rfl, fun i hi ↦ ?_⟩
    have := hepi i hi.le
    have : Mono ((homologyFunctor C i).map T.mor₁) :=
      (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i).2
        ((h (i - 1) (by omega)).eq_of_src _ _)
    exact isIso_of_mono_of_epi _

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

/-- A right t-exact triangulated functor `G : D(C₁) ⥤ D(C₂)` preserves the morphisms which induce
an epimorphism on `Hᵐ` and isomorphisms above. -/
lemma homologyEpiIsoAbove_map_of_rightTExact (G : DerivedCategory C₁ ⥤ DerivedCategory C₂)
    [G.CommShift ℤ] [G.IsTriangulated] [G.RightTExact TStructure.t TStructure.t] {m : ℤ}
    {A B : DerivedCategory C₁} {f : A ⟶ B} (hf : homologyEpiIsoAbove C₁ m f) :
    homologyEpiIsoAbove C₂ m (G.map f) := by
  obtain ⟨M, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  have : M.IsLE (m - 1) := (homologyEpiIsoAbove_mor₁_iff hT m).1 hf
  exact (homologyEpiIsoAbove_mor₁_iff (G.map_distinguished _ hT) m).2
    (G.isLE_obj TStructure.t TStructure.t M (m - 1))

end CategoryTheory.Functor
