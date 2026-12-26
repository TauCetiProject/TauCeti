/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.AlgebraicTopology.CyclicCategory.Factorization
public import TauCeti.CategoryTheory.Comma.Over.Components

/-!
# The simplex category as a slice of the cyclic category

The inclusion of the simplex category in Connes' cyclic category lifts to an equivalence
`Δ ≌ Over (mk 0)` by equipping each simplex with the image of its unique map to `⦋0⦌`.
The triangle condition in the slice forces the rotation part of a cyclic map to vanish.
Conversely, a map to `mk 0` can be put in standard form by a rotation of its source.

This is Corollary B.2 of T. Nikolaus and P. Scholze, *On topological cyclic homology*,
Acta Math. 221 (2018), 203–409. Their cyclic ordinal of cardinality one is `mk 0`.

The equivalence also computes the left Kan extension of the point along the opposite
inclusion. The result is the cyclic set represented by `mk 0`. In the pointwise homotopy
calculation the classifying space of the comma category is naturally homotopy equivalent
to the classifying space of the discrete category of cyclic arrows to `mk 0`.
-/

public section

open CategoryTheory Simplicial TauCeti.CategoryTheory

namespace TauCeti.CyclicCategory

/-- Lift the inclusion `Δ ⥤ Λ` to the slice over the one-element cyclic ordinal. -/
@[expose, simps! obj_left obj_hom map_left]
def fromSimplexOver : SimplexCategory ⥤ Over (mk 0) :=
  -- Unfolding `fromSimplex` and `mk` identifies the target `fromSimplex.obj ⦋0⦌` with `mk 0`.
  Over.lift fromSimplex (X := fromSimplex.obj ⦋0⦌)
    { app m := fromSimplex.map (m.const ⦋0⦌ 0)
      naturality m n f := by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id, ← Functor.map_comp]
        exact congrArg _ (SimplexCategory.eq_const_to_zero _) }

@[simp]
lemma fromSimplexOver_comp_forget : fromSimplexOver ⋙ Over.forget (mk 0) = fromSimplex := rfl

/-- Postcomposition with a simplicial map preserves and reflects the property of
coming from the simplex category. -/
lemma exists_ofSimplex_eq_comp_iff {m n p : ℕ} (f : mk m ⟶ mk n) (ψ : ⦋n⦌ ⟶ ⦋p⦌) :
    (∃ χ : ⦋m⦌ ⟶ ⦋p⦌, ofSimplex χ = f ≫ ofSimplex ψ) ↔
      ∃ φ : ⦋m⦌ ⟶ ⦋n⦌, ofSimplex φ = f := by
  constructor
  · obtain ⟨⟨k, φ⟩, rfl⟩ := (homEquiv m n).symm.surjective f
    rw [homEquiv_symm_apply, Category.assoc, ← ofSimplex_comp]
    rintro ⟨χ, hχ⟩
    -- Postcomposition only changes the simplicial part of the factorization.
    have hk := homEquiv_τZModPow_comp 0 χ
    rw [τZModPow_zero, Category.id_comp, hχ, homEquiv_τZModPow_comp] at hk
    have : k = 0 := congrArg Prod.fst hk
    exact ⟨φ, by simp [this]⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ ≫ ψ, ofSimplex_comp _ _⟩

/-- **Nikolaus–Scholze, Corollary B.2**. The simplex category is equivalent to the slice
of the cyclic category over the one-element cyclic ordinal. -/
instance isEquivalence_fromSimplexOver : fromSimplexOver.IsEquivalence where
  faithful := by
    constructor
    intro m n f g h
    have hleft := congrArg Over.Hom.left h
    simp only [fromSimplexOver_map_left] at hleft
    -- The left objects of the lift reduce to the corresponding objects of `fromSimplex`.
    exact fromSimplex.map_injective hleft
  full := by
    constructor
    intro m n f
    -- The left object of the lift at `m` is `fromSimplex.obj m`, definitionally `mk m.len`.
    have h := exists_ofSimplex_eq_comp_iff (m := m.len) (n := n.len)
      f.left (⦋n.len⦌.const ⦋0⦌ 0)
    simp only [ofSimplex_eq] at h
    have hw := Over.w f
    simp only [fromSimplexOver_obj_hom] at hw
    obtain ⟨φ, hφ⟩ := h.mp ⟨m.const ⦋0⦌ 0, hw.symm⟩
    refine ⟨φ, Over.OverMorphism.ext ?_⟩
    simp only [fromSimplexOver_map_left]
    exact hφ
  essSurj := by
    constructor
    intro X
    obtain ⟨⟨k, φ⟩, h⟩ := (homEquiv X.left.len 0).symm.surjective X.hom
    let e := asIso (τZModPow X.left.len k)
    refine ⟨⦋X.left.len⦌, ⟨(Over.isoMk (f := X) (g := fromSimplexOver.obj ⦋X.left.len⦌) e ?_).symm⟩⟩
    rw [homEquiv_symm_apply, SimplexCategory.eq_const_to_zero φ, ofSimplex_eq] at h
    simp only [e, asIso_hom, fromSimplexOver_obj_hom]
    -- Every object of the cyclic category is definitionally `mk` of its length.
    exact h

/-- The constant point on the simplex category extends along the opposite of the
simplicial inclusion to the cyclic set represented by the one-element cyclic ordinal.
At each simplex the unit picks the simplicial map to that ordinal. -/
instance isLeftKanExtension_yoneda_mk_zero :
    (yoneda.obj (mk 0)).IsLeftKanExtension
      (show (Functor.const SimplexCategoryᵒᵖ).obj (PUnit.{1}) ⟶
        fromSimplex.op ⋙ yoneda.obj (mk 0) from Over.yonedaUnit fromSimplexOver) :=
  (Over.isPointwiseLeftKanExtensionYonedaUnit fromSimplexOver).isLeftKanExtension

/-- The pointwise homotopy left Kan extension of the point, in the classifying-space
model. At `X` the indexing category has the homotopy type of the discrete category of
cyclic arrows `X ⟶ mk 0`. The forward functor composes each arrow to a simplex with its
simplicial map to `mk 0`, naturally in `X` by `Over.map_comp_commaProjection`. -/
noncomputable def commaClassifyingSpaceHomotopyEquiv (X : CyclicCategory) :
    ContinuousMap.HomotopyEquiv
      (classifyingSpace (CostructuredArrow fromSimplex.op (Opposite.op X)))
      (classifyingSpace (Discrete (X ⟶ mk 0))) :=
  Adjunction.classifyingSpaceHomotopyEquiv
    (Adjunction.ofIsLeftAdjoint (Over.commaProjection fromSimplexOver X))

/-- The homotopy equivalence is induced by the component projection. -/
@[simp]
lemma commaClassifyingSpaceHomotopyEquiv_apply (X : CyclicCategory)
    (x : classifyingSpace (CostructuredArrow fromSimplex.op (Opposite.op X))) :
    commaClassifyingSpaceHomotopyEquiv X x =
      (Over.commaProjection fromSimplexOver X).classifyingSpaceMap x :=
  Adjunction.classifyingSpaceHomotopyEquiv_apply _ _

/-- The component comparison commutes with precomposition by every cyclic arrow. -/
lemma commaClassifyingSpaceHomotopyEquiv_naturality {X Y : CyclicCategory} (g : Y ⟶ X)
    (x : classifyingSpace (CostructuredArrow fromSimplex.op (Opposite.op X))) :
    commaClassifyingSpaceHomotopyEquiv Y
      ((CostructuredArrow.map (S := fromSimplex.op) g.op).classifyingSpaceMap x) =
    (Discrete.functor (fun f : X ⟶ mk 0 ↦ Discrete.mk (g ≫ f))).classifyingSpaceMap
      (commaClassifyingSpaceHomotopyEquiv X x) := by
  have h := congrArg Functor.classifyingSpaceMap
    (Over.map_comp_commaProjection fromSimplexOver X g)
  rw [Functor.classifyingSpaceMap_comp, Functor.classifyingSpaceMap_comp] at h
  rw [commaClassifyingSpaceHomotopyEquiv_apply, commaClassifyingSpaceHomotopyEquiv_apply]
  exact ConcreteCategory.congr_hom h x

end TauCeti.CyclicCategory
