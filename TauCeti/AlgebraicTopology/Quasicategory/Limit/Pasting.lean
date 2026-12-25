/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Rectangle
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Faces
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
import TauCeti.CategoryTheory.Monoidal.Mono

/-!
# Pasting squares in quasicategories

A map `Δ[2] ⊗ Δ[1] ⟶ C` into a quasicategory gives three squares by restricting to the
pairs of columns. If the left square is a pushout, the right square is a pushout exactly
when the outer square is. The dual statement cancels a right pullback square.

The pushout proof compares the cocone spaces of the right and outer spans. Restriction
across a pushout of shapes is a pullback of restriction maps
(`SSet.coslice.isPullback_map_of_isPushout`). The left pushout square allows its span to be
replaced by the entire square, while the bottom triangle allows its spine to be replaced
by its long edge. The resulting restriction maps are trivial fibrations and therefore
preserve and reflect colimit cocones. The pullback proof uses reversal of both coordinates.

## Main results

* `SSet.rectangle.isPushoutSquare_paste_horiz_iff` and
  `SSet.rectangle.isPullbackSquare_paste_horiz_iff`.
* `SSet.rectangle.exists_of_squares` fills the coherent rectangle from adjacent squares, and
  `SSet.rectangle.exists_of_squares_of_compStruct` does so with a prescribed row `0`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 4.4.2.1 and its dual.
* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.2 for the pushout of shapes comparison
  used in the proof.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial MorphismProperty

namespace SSet

namespace rectangle

open coslice (restrict rlp_restrict_of_inf rlp_restrict_of_range)

-- Subcomplexes of the rectangle used to compare the spaces of cocones.
private abbrev shape := (Δ[2] ⊗ Δ[1] : SSet.{u})

private abbrev bottomFace (s : Finset (Fin 3)) : (shape : SSet.{u}).Subcomplex :=
  (stdSimplex.face s).prod (stdSimplex.face {0})

private abbrev column (i : Fin 3) : (shape : SSet.{u}).Subcomplex :=
  (stdSimplex.face {i}).prod ⊤

private abbrev leftSquare : (shape : SSet.{u}).Subcomplex := (stdSimplex.face {0, 1}).prod ⊤

private abbrev leftSpan : (shape : SSet.{u}).Subcomplex := bottomFace {0, 1} ⊔ column 0

private abbrev bottomRow : (shape : SSet.{u}).Subcomplex := bottomFace Finset.univ

private abbrev bottomSpine : (shape : SSet.{u}).Subcomplex :=
  bottomFace {0, 1} ⊔ bottomFace {1, 2}

private abbrev leftSquareWithEdge : (shape : SSet.{u}).Subcomplex :=
  leftSquare ⊔ bottomFace {1, 2}

private abbrev leftSpanWithEdge : (shape : SSet.{u}).Subcomplex := leftSpan ⊔ bottomFace {1, 2}

private abbrev bottomRowWithColumn : (shape : SSet.{u}).Subcomplex := bottomRow ⊔ column 0

private abbrev rightSpan : (shape : SSet.{u}).Subcomplex := bottomFace {1, 2} ⊔ column 1

private abbrev outerSpan : (shape : SSet.{u}).Subcomplex := bottomFace {0, 2} ⊔ column 0

private lemma bottomFace_mono (s t : Finset (Fin 3)) (h : s ⊆ t) :
    bottomFace.{u} s ≤ bottomFace t := by
  exact Subcomplex.prod_monotone ((stdSimplex.face_le_face_iff _ _).2 h) le_rfl

private lemma leftSpan_le_leftSquare : leftSpan.{u} ≤ leftSquare := by
  exact sup_le (Subcomplex.prod_monotone le_rfl le_top)
    (Subcomplex.prod_monotone ((stdSimplex.face_le_face_iff _ _).2 (by decide)) le_rfl)

private lemma column_one_le_leftSquare : column.{u} 1 ≤ leftSquare :=
  Subcomplex.prod_monotone ((stdSimplex.face_le_face_iff _ _).2 (by decide)) le_rfl

private lemma range_face_two : Subcomplex.range (face.{u} 2) = leftSquare := by
  rw [face_def, Subcomplex.range_tensorHom, stdSimplex.range_δ, Subcomplex.range_eq_top]
  have h : ({2}ᶜ : Finset (Fin 3)) = {0, 1} := by decide
  rw [h]

private lemma range_bottom (i : Fin 3) :
    Subcomplex.range ((stdSimplex.δ i : Δ[1] ⟶ Δ[2]) ⊗ₘ
      (stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1])) = bottomFace.{u} {i}ᶜ := by
  rw [Subcomplex.range_tensorHom, stdSimplex.range_δ, stdSimplex.range_δ]
  have h : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
  rw [h]

private lemma range_span (i : Fin 3) :
    Subcomplex.range (square.span (face.{u} i)) =
      bottomFace ({i}ᶜ) ⊔ column (i.succAbove 0) := by
  let f := square.span (face.{u} i)
  have hr : Subcomplex.range f = Subcomplex.range (horn₂₀.ι₀₁ ≫ f) ⊔
      Subcomplex.range (horn₂₀.ι₀₂ ≫ f) := by
    apply le_antisymm ?_ (sup_le (Subfunctor.range_comp_le _ _) (Subfunctor.range_comp_le _ _))
    intro n z
    rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := Types.eq_or_eq_of_isPushout
      (horn₂₀.isPushout.{u}.map ((evaluation _ _).obj n)) x
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  -- Each arm is a product of a face and a one-point simplex.
  have h₀ : stdSimplex.{u}.δ (1 : Fin 2) = const (stdSimplex.const 1 0 _) :=
    (stdSimplex.const_const_eq_δ_rev 0).symm
  have h₁ : lift (𝟙 (Δ[1] : SSet.{u})) (const (stdSimplex.const 1 0 _)) ≫ face i =
      (fstStdSimplexZeroIso Δ[1]).inv ≫ (stdSimplex.δ i ⊗ₘ stdSimplex.δ (1 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [face_def]
    · simp only [Category.assoc, face_def, tensorHom_snd, Category.comp_id,
        lift_snd, fstStdSimplexZeroIso_inv, h₀, comp_const]
  let e := (fstStdSimplexZeroIso (Δ[1] : SSet.{u})).symm ≪≫ β_ Δ[1] Δ[0]
  have h₂ : lift (const (stdSimplex.const 1 0 _)) (𝟙 (Δ[1] : SSet.{u})) ≫ face i =
      e.hom ≫ ((stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ i) ⊗ₘ 𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, face_def, tensorHom_fst,
        fstStdSimplexZeroIso_inv, lift_fst_assoc, h₀, stdSimplex.const_comp_δ, comp_const]
    · simp [e, face_def]
  have hv : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ i =
      (stdSimplex.faceSingletonIso.{u} (i.succAbove 0)).hom ≫
        (stdSimplex.face {i.succAbove 0}).ι := by
    fin_cases i <;> decide
  dsimp only [f] at hr
  rw [hr, square.ι_two_comp_span, square.ι_one_comp_span, h₁, h₂, Subcomplex.range_comp_of_epi,
    Subcomplex.range_comp_of_epi, range_bottom, Subcomplex.range_tensorHom,
    Subcomplex.range_eq_top (𝟙 (Δ[1] : SSet.{u})), hv, Subcomplex.range_comp_of_epi]
  simp only [Subfunctor.range_ι]

private abbrev bottom : (Δ[2] ⊗ Δ[0] : SSet.{u}) ⟶ shape := 𝟙 _ ⊗ₘ stdSimplex.δ 1

private instance : Mono bottom.{u} := by
  rw [bottom, id_tensorHom]
  infer_instance

private lemma range_bottom_full : Subcomplex.range bottom.{u} = bottomRow := by
  rw [Subcomplex.range_tensorHom, Subcomplex.range_eq_top, stdSimplex.range_δ]
  have he : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
  rw [he]
  simp [bottomRow, bottomFace]

private lemma range_bottom_horn : Subcomplex.range
    ((Λ[2, 1].ι ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ bottom) = bottomSpine := by
  rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Subcomplex.range_tensorHom,
    stdSimplex.range_δ]
  simp only [Subfunctor.range_ι]
  rw [← horn₂₁.sq.sup_eq]
  have h : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
  rw [h]
  apply Subfunctor.ext
  funext n
  simp only [Subfunctor.max_obj, Subcomplex.prod_obj, Set.union_prod]

private lemma range_vertical : Subcomplex.range
    ((stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ face 2) = column 1 := by
  rw [face_def, tensorHom_comp_tensorHom, Category.comp_id, Subcomplex.range_tensorHom,
    Subcomplex.range_eq_top (𝟙 (Δ[1] : SSet.{u}))]
  have h : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      (stdSimplex.faceSingletonIso.{u} (1 : Fin 3)).hom ≫ (stdSimplex.face {1}).ι := by decide
  rw [h, Subcomplex.range_comp_of_epi]
  simp only [Subfunctor.range_ι]

private lemma leftSpanWithEdge_inf_leftSquare : leftSpanWithEdge.{u} ⊓ leftSquare = leftSpan := by
  refine le_antisymm ?_ (le_inf le_sup_left leftSpan_le_leftSquare)
  intro n s hs
  rcases hs with ⟨hL | hH, hQ⟩
  · exact hL
  · left
    obtain ⟨⟨n⟩⟩ := n
    refine ⟨?_, hH.2⟩
    exact hQ.1

private lemma rightSpan_inf_leftSquare : rightSpan.{u} ⊓ leftSquare = column 1 := by
  refine le_antisymm ?_ (le_inf le_sup_right column_one_le_leftSquare)
  intro n s hs
  rcases hs with ⟨hH | hV, hQ⟩
  · refine ⟨?_, trivial⟩
    rw [← horn₂₁.sq.inf_eq]
    exact ⟨hQ.1, hH.1⟩
  · exact hV

private lemma leftSpanWithEdge_inf_bottomRow :
    leftSpanWithEdge.{u} ⊓ bottomRow = bottomSpine := by
  refine le_antisymm ?_ (le_inf (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    (sup_le (bottomFace_mono _ _ (Finset.subset_univ _))
      (bottomFace_mono _ _ (Finset.subset_univ _))))
  intro n s hs
  rcases hs with ⟨(hH | hV) | hH, hB⟩
  · exact Or.inl hH
  · left
    exact ⟨(stdSimplex.face_le_face_iff _ _).2 (by decide) _ hV.1, hB.2⟩
  · exact Or.inr hH

private lemma outerSpan_inf_bottomRow : outerSpan.{u} ⊓ bottomRow = bottomFace {0, 2} := by
  refine le_antisymm ?_ (le_inf le_sup_left (bottomFace_mono _ _ (Finset.subset_univ _)))
  intro n s hs
  rcases hs with ⟨hH | hV, hB⟩
  · exact hH
  · exact ⟨(stdSimplex.face_le_face_iff _ _).2 (by decide) _ hV.1, hB.2⟩

variable {C : SSet.{u}} (p : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ C)

private lemma rlp_leftSpan_leftSquare (h : IsPushoutSquare (face 2 ≫ p)) :
    (monomorphisms SSet.{u}).rlp (restrict p leftSpan_le_leftSquare) := by
  have hL : Subcomplex.range (square.span (𝟙 _) ≫ face.{u} 2) = leftSpan := by
    simp only [square.span_def, Category.comp_id, Category.assoc]
    rw [← square.span_def, range_span]
    have he : ({(2 : Fin 3)}ᶜ : Finset (Fin 3)) = {0, 1} := by decide
    have hc : (2 : Fin 3).succAbove 0 = 0 := by decide
    rw [he, hc]
  apply rlp_restrict_of_range p _ (face 2) leftSpan_le_leftSquare hL range_face_two
  have hq : square.span (𝟙 _) ≫ (face 2 ≫ p) ≫ 𝟙 C = square.span (face 2 ≫ p) := by
    simp [square.span_def]
  exact (coslice.map_mem_iff _ _ hq).1 ((square.isPushoutSquare_iff_rlp_span _).1 h)

private lemma rlp_column_one_leftSquare [Quasicategory C] :
    (monomorphisms SSet.{u}).rlp (restrict p column_one_le_leftSquare) := by
  have : Mono (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
    rw [tensorHom_id]
    infer_instance
  apply rlp_restrict_of_range p _ (face 2) column_one_le_leftSquare range_vertical range_face_two
  apply (coslice.map_mem_iff _ _ _).2
  apply coslice.rlp_map_of_rightAnodyneExtensions
  have h : rightAnodyneExtensions (stdSimplex.{u}.δ (0 : Fin 2)) := by
    rw [CosimplicialObject.δ, SimplexCategory.δ_zero_eq_const]
    exact rightAnodyneExtensions_last.{u} 0
  exact h.whiskerRight _

private lemma rlp_bottomSpine_bottomRow [Quasicategory C] :
    (monomorphisms SSet.{u}).rlp (restrict p
      (sup_le (bottomFace_mono _ _ (Finset.subset_univ _))
        (bottomFace_mono _ _ (Finset.subset_univ _)) : bottomSpine ≤ bottomRow)) := by
  have : Mono (Λ[2, 1].ι ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [tensorHom_id]
    infer_instance
  apply rlp_restrict_of_range p _ bottom _ range_bottom_horn range_bottom_full
  apply (coslice.map_mem_iff _ _ _).2
  apply coslice.rlp_map_of_rightAnodyneExtensions
  exact (rightAnodyneExtensions.horn_ι (by decide)).whiskerRight _

private lemma rlp_bottomLongEdge_bottomRow [Quasicategory C] :
    (monomorphisms SSet.{u}).rlp (restrict p
      (bottomFace_mono _ _ (Finset.subset_univ _) : bottomFace {0, 2} ≤ bottomRow)) := by
  have he : Subcomplex.range
      ((stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ bottom) =
        bottomFace {0, 2} := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, range_bottom]
    have h : ({1}ᶜ : Finset (Fin 3)) = {0, 2} := by decide
    rw [h]
  have : Mono (stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [tensorHom_id]
    infer_instance
  apply rlp_restrict_of_range p _ bottom _ he range_bottom_full
  exact (coslice.map_mem_iff _ _ _).2
    (coslice.rlp_map_of_rightAnodyneExtensions _ (rightAnodyneExtensions.δ_two_one.whiskerRight _))

private noncomputable def coconeAtLast : join shape.{u} Δ[0] ⟶ shape :=
  lift (join.map (fst _ _) (𝟙 _) ≫ join.lastCocone 2) (join.map (snd _ _) (𝟙 _) ≫ join.lastCocone 1)

@[reassoc (attr := simp)]
private lemma coconeAtLast_inl : join.inl _ _ ≫ coconeAtLast.{u} = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [coconeAtLast]

@[reassoc (attr := simp)]
private lemma coconeAtLast_inr : join.inr _ _ ≫ coconeAtLast.{u} =
    lift (const (stdSimplex.const 2 2 _)) (const (stdSimplex.const 1 1 _)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [coconeAtLast]

private noncomputable def cocone {K : SSet.{u}} (f : K ⟶ shape.{u}) :
    (coslice (f ≫ p)) _⦋0⦌ :=
  coslice.objEquiv.symm ⟨join.map f (𝟙 _) ≫ coconeAtLast ≫ p, by simp⟩

private lemma restrict_cocone {J K : SSet.{u}} (i : J ⟶ K)
    (f : K ⟶ shape.{u}) (g : J ⟶ shape.{u})
    (h : i ≫ f = g) :
    (coslice.map i (𝟙 C) (by simp [← h]) : coslice (f ≫ p) ⟶ coslice (g ≫ p)).app _
      (cocone p f) = cocone p g := by
  refine coslice.objEquiv.injective (Subtype.ext ?_)
  rw [coslice.objEquiv_map_app_coe]
  simp [cocone, ← join.map_comp_assoc, h]

private lemma isColimit_restrict_iff {U W : (shape : SSet.{u}).Subcomplex} (h : U ≤ W)
    (hr : (monomorphisms SSet.{u}).rlp (restrict p h)) :
    coslice.IsColimit (U.ι ≫ p) (cocone p U.ι) ↔
      coslice.IsColimit (W.ι ≫ p) (cocone p W.ι) := by
  rw [← restrict_cocone p (Subcomplex.homOfLE h) W.ι U.ι (by simp), coslice.isColimit_iff,
    coslice.isColimit_iff]
  rw [coslice.restrict_def] at hr
  exact isInitialVertex_app_iff_of_rlp_monomorphisms hr _

private lemma isColimit_range_iff {K : SSet.{u}} (f : K ⟶ shape.{u}) [Mono f]
    {U : (shape : SSet.{u}).Subcomplex} (h : Subcomplex.range f = U) :
    coslice.IsColimit (f ≫ p) (cocone p f) ↔
      coslice.IsColimit (U.ι ≫ p) (cocone p U.ι) := by
  let e := Subcomplex.isoOfRangeEq f U.ι (h.trans (Subfunctor.range_ι U).symm)
  have he : e.hom ≫ U.ι = f := Subcomplex.isoOfRangeEq_hom_comp _ _ _
  rw [← restrict_cocone p e.hom U.ι f he]
  exact coslice.isColimit_map_iff_of_isIso _ _ _ _

private lemma isPushoutSquare_iff_cocone (i : Fin 3) (hi : i ≠ 2) :
    IsPushoutSquare (face i ≫ p) ↔
      coslice.IsColimit (square.span (face i) ≫ p) (cocone p (square.span (face i))) := by
  have h : square.span (face i ≫ p) = square.span (face i) ≫ p := by simp [square.span_def]
  rw [isPushoutSquare_iff_isColimit h]
  apply iff_of_eq
  congr 1
  apply coslice.objEquiv.injective
  apply Subtype.ext
  simp only [cocone, Equiv.apply_symm_apply]
  suffices e : square.coconeIso.hom ≫ face.{u} i =
      join.map (square.span (face i)) (𝟙 _) ≫ coconeAtLast by
    rw [← Category.assoc, e, Category.assoc]
  have ha : lift (stdSimplex.δ 0) (stdSimplex.δ 0) ≫ face.{u} i =
      lift (const (stdSimplex.const 2 2 _)) (const (stdSimplex.const 1 1 _)) := by
    have h₁ : stdSimplex.{u}.δ (0 : Fin 2) = const (stdSimplex.const 1 1 _) :=
      (stdSimplex.const_const_eq_δ_rev 1).symm
    have h₂ : i.succAbove 1 = 2 := by clear h; decide +revert
    rw [face_def, lift_map, h₁, stdSimplex.const_comp_δ, h₂, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  all_goals
    apply join.hom_ext_stdSimplex
    · simp [square.span_def]
    · simp only [Category.assoc, square.inr_comp_coconeIso_hom_assoc, join.inr_map_assoc,
        Category.id_comp, coconeAtLast_inr_assoc]
      rw [reassoc_of% ha]

/-- In a coherent rectangle in a quasicategory whose left square is a pushout, the right square
is a pushout if and only if the outer square is a pushout. -/
theorem isPushoutSquare_paste_horiz_iff [Quasicategory C] (p : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ C)
    (h : IsPushoutSquare (face 2 ≫ p)) :
    IsPushoutSquare (face 0 ≫ p) ↔ IsPushoutSquare (face 1 ≫ p) := by
  have hA : Subcomplex.range (square.span (face.{u} 0)) = rightSpan := by
    rw [range_span]
    have he : ({(0 : Fin 3)}ᶜ : Finset (Fin 3)) = {1, 2} := by decide
    have hc : (0 : Fin 3).succAbove 0 = 1 := by decide
    rw [he, hc]
  have hO : Subcomplex.range (square.span (face.{u} 1)) = outerSpan := by
    rw [range_span]
    have he : ({(1 : Fin 3)}ᶜ : Finset (Fin 3)) = {0, 2} := by decide
    have hc : (1 : Fin 3).succAbove 0 = 0 := by decide
    rw [he, hc]
  have hAM : rightSpan ≤ leftSquareWithEdge :=
    sup_le le_sup_right (column_one_le_leftSquare.trans le_sup_left)
  have hNM : leftSpanWithEdge ≤ leftSquareWithEdge :=
    sup_le (leftSpan_le_leftSquare.trans le_sup_left) le_sup_right
  have hNP : leftSpanWithEdge ≤ bottomRowWithColumn := by
    exact sup_le
      (sup_le ((bottomFace_mono _ _ (Finset.subset_univ _)).trans le_sup_left) le_sup_right)
      ((bottomFace_mono _ _ (Finset.subset_univ _)).trans le_sup_left)
  have hOP : outerSpan ≤ bottomRowWithColumn :=
    sup_le ((bottomFace_mono _ _ (Finset.subset_univ _)).trans le_sup_left) le_sup_right
  have h₁ : (monomorphisms SSet.{u}).rlp (restrict p hAM) := by
    have e : rightSpan ⊔ leftSquare = leftSquareWithEdge := by
      apply le_antisymm (sup_le hAM le_sup_left)
      exact sup_le le_sup_right (le_sup_left.trans le_sup_left)
    exact rlp_restrict_of_inf p column_one_le_leftSquare hAM e rightSpan_inf_leftSquare
      (rlp_column_one_leftSquare p)
  have h₂ : (monomorphisms SSet.{u}).rlp (restrict p hNM) := by
    have e : leftSpanWithEdge ⊔ leftSquare = leftSquareWithEdge := by
      apply le_antisymm (sup_le hNM le_sup_left)
      exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
    exact rlp_restrict_of_inf p leftSpan_le_leftSquare hNM e leftSpanWithEdge_inf_leftSquare
      (rlp_leftSpan_leftSquare p h)
  have h₃ : (monomorphisms SSet.{u}).rlp (restrict p hNP) := by
    have e : leftSpanWithEdge ⊔ bottomRow = bottomRowWithColumn := by
      apply le_antisymm (sup_le hNP le_sup_left)
      exact sup_le le_sup_right (le_sup_right.trans (le_sup_left.trans le_sup_left))
    exact rlp_restrict_of_inf p _ hNP e leftSpanWithEdge_inf_bottomRow (rlp_bottomSpine_bottomRow p)
  have h₄ : (monomorphisms SSet.{u}).rlp (restrict p hOP) := by
    have e : outerSpan ⊔ bottomRow = bottomRowWithColumn := by
      apply le_antisymm (sup_le hOP le_sup_left)
      exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
    exact rlp_restrict_of_inf p _ hOP e outerSpan_inf_bottomRow (rlp_bottomLongEdge_bottomRow p)
  rw [isPushoutSquare_iff_cocone p 0 (by decide), isPushoutSquare_iff_cocone p 1 (by decide),
    isColimit_range_iff p _ hA, isColimit_range_iff p _ hO,
    isColimit_restrict_iff p hAM h₁, ← isColimit_restrict_iff p hNM h₂,
    isColimit_restrict_iff p hNP h₃, isColimit_restrict_iff p hOP h₄]

/-- In a coherent rectangle in a quasicategory whose right square is a pullback, the left
square is a pullback if and only if the outer square is a pullback. -/
theorem isPullbackSquare_paste_horiz_iff {C : SSet.{u}} [Quasicategory C]
    (p : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ C) (h : IsPullbackSquare (face 0 ≫ p)) :
    IsPullbackSquare (face 2 ≫ p) ↔ IsPullbackSquare (face 1 ≫ p) := by
  let τ := (prodStdSimplex.opIso 2 1).inv ≫ opFunctor.map p
  have he (i : Fin 3) : face i ≫ τ =
      (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map (face i.rev ≫ p) := by
    rw [face_comp_opIso_inv_assoc, CategoryTheory.Functor.map_comp]
  have h₀ : face 0 ≫ τ = (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map (face 2 ≫ p) := he 0
  have h₁ : face 1 ≫ τ = (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map (face 1 ≫ p) := he 1
  have h₂ : face 2 ≫ τ = (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map (face 0 ≫ p) := he 2
  rw [square.isPullbackSquare_iff_isPushoutSquare_op, ← h₂] at h
  rw [square.isPullbackSquare_iff_isPushoutSquare_op,
    square.isPullbackSquare_iff_isPushoutSquare_op, ← h₀, ← h₁]
  exact isPushoutSquare_paste_horiz_iff τ h

/-- Two adjacent squares in a quasicategory with equal common edge extend to a coherent rectangle
whose row `0` is a given `2`-simplex on the edges of the two squares in this row. In particular, by
`SSet.rectangle.edgeFst_face_edge`, the edge of the outer square in this row can be any composite of
these edges. -/
theorem exists_of_squares_of_compStruct [Quasicategory C] (σ τ : Δ[1] ⊗ Δ[1] ⟶ C)
    (hστ : (square.edgeSnd σ 1).edge = (square.edgeSnd τ 0).edge) {x y z : C _⦋0⦌}
    {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (hf : (square.edgeFst σ 0).edge = f.edge) (hg : (square.edgeFst τ 0).edge = g.edge)
    (s : Edge.CompStruct f g h) :
    ∃ p : Δ[2] ⊗ Δ[1] ⟶ C, face 2 ≫ p = σ ∧ face 0 ≫ p = τ ∧
      yonedaEquiv (lift (𝟙 Δ[2]) (const (stdSimplex.const 1 0 _)) ≫ p) = s.simplex := by
  have hι (X : SSet.{u}) : X ◁ (stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]) =
      fst _ _ ≫ lift (𝟙 X) (const (stdSimplex.const 1 0 _)) := whiskerLeft_stdSimplex_δ_one X
  -- Glue the two squares along `Λ[2, 1] ⊗ Δ[1]` to the `2`-simplex on the row `0`.
  let sq := horn₂₁.isPushout.{u}.map (tensorRight (Δ[1] : SSet.{u}))
  let d : Λ[2, 1].toSSet ⊗ Δ[1] ⟶ C :=
    sq.desc σ τ ((square.δ_rev_tensorHom_id_comp_eq_iff σ τ 1 0).2 hστ)
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) Λ[2, 1].ι
    (stdSimplex.δ 1 : Δ[0] ⟶ Δ[1])
  have hP : innerAnodyneExtensions P.ι := innerAnodyneExtensions_pushoutObjObjι' P
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide))
  have hrow (ρ : Δ[1] ⊗ Δ[1] ⟶ C) {a b : C _⦋0⦌} (e : C.Edge a b) (j : Fin 3)
      (i : Δ[1] ⟶ Λ[2, 1].toSSet) (hi : i ≫ Λ[2, 1].ι = stdSimplex.δ j) (hd : i ▷ Δ[1] ≫ d = ρ)
      (hρ : (square.edgeFst ρ 0).edge = e.edge) (he : C.δ j s.simplex = e.edge) :
      i ▷ Δ[0] ≫ Λ[2, 1].toSSet ◁ stdSimplex.δ 1 ≫ d =
        i ▷ Δ[0] ≫ Λ[2, 1].ι ▷ Δ[0] ≫ fst _ _ ≫ yonedaEquiv.symm s.simplex := by
    have hρ' : lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ ρ =
        stdSimplex.δ j ≫ yonedaEquiv.symm s.simplex := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, he, ← hρ, square.edgeFst_edge,
        Equiv.symm_apply_apply]
    rw [← whisker_exchange_assoc, hd, hι]
    simp only [Category.assoc, hρ', whiskerRight_fst_assoc, reassoc_of% hi]
  have hw : Λ[2, 1].toSSet ◁ stdSimplex.δ 1 ≫ d =
      Λ[2, 1].ι ▷ Δ[0] ≫ fst _ _ ≫ yonedaEquiv.symm s.simplex := by
    apply (horn₂₁.isPushout.{u}.map (tensorRight (Δ[0] : SSet.{u}))).hom_ext
    · exact hrow σ f 2 _ (horn.ι_ι ..) (sq.inl_desc _ _ _) hf s.d₂
    · exact hrow τ g 0 _ (horn.ι_ι ..) (sq.inr_desc _ _ _) hg s.d₀
  have := hP _ (mem_innerFibrations (terminal.from C))
  let c : CommSq (P.isPushout.desc (fst _ _ ≫ yonedaEquiv.symm s.simplex) d hw.symm) P.ι
      (terminal.from C) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have hd : Λ[2, 1].ι ▷ Δ[1] ≫ c.lift = d := by
    have h := P.inr ≫= c.fac_left
    rwa [P.inr_ι_assoc, P.isPushout.inr_desc] at h
  have hs : Δ[2] ◁ stdSimplex.δ 1 ≫ c.lift = fst _ _ ≫ yonedaEquiv.symm s.simplex := by
    have h := P.inl ≫= c.fac_left
    rwa [P.inl_ι_assoc, P.isPushout.inl_desc] at h
  have hface (j : Fin 3) (i : Δ[1] ⟶ Λ[2, 1].toSSet) (hi : i ≫ Λ[2, 1].ι = stdSimplex.δ j) :
      face j ≫ c.lift = i ▷ Δ[1] ≫ d := by
    refine Eq.trans ?_ (congrArg (i ▷ Δ[1] ≫ ·) hd)
    rw [← comp_whiskerRight_assoc, hi, face_def, tensorHom_id]
  refine ⟨c.lift, (hface 2 _ (horn.ι_ι ..)).trans (sq.inl_desc _ _ _),
    (hface 0 _ (horn.ι_ι ..)).trans (sq.inr_desc _ _ _), ?_⟩
  have e : lift (𝟙 Δ[2]) (const (stdSimplex.const 1 0 _)) =
      lift (𝟙 Δ[2]) (stdSimplex.isTerminalObj₀.from _) ≫ Δ[2] ◁ stdSimplex.δ 1 := by
    rw [hι, lift_fst_assoc, Category.id_comp]
  rw [e, Category.assoc, hs, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- Two adjacent squares in a quasicategory with equal common side extend to a coherent
rectangle. -/
theorem exists_of_squares [Quasicategory C] (σ τ : Δ[1] ⊗ Δ[1] ⟶ C)
    (h : (stdSimplex.δ 0 ⊗ₘ 𝟙 Δ[1]) ≫ σ = (stdSimplex.δ 1 ⊗ₘ 𝟙 Δ[1]) ≫ τ) :
    ∃ p : Δ[2] ⊗ Δ[1] ⟶ C, face 2 ≫ p = σ ∧ face 0 ≫ p = τ := by
  have h' := (square.δ_rev_tensorHom_id_comp_eq_iff σ τ 1 0).1 h
  have hv : square.vertex τ 0 0 = square.vertex σ 1 0 := by
    rw [← (square.edgeSnd τ 0).src_eq, ← h', Edge.src_eq]
  obtain ⟨g, ⟨s⟩⟩ := (square.edgeFst σ 0).exists_compStruct ((square.edgeFst τ 0).ofEq hv rfl)
  obtain ⟨p, hσ, hτ, -⟩ := exists_of_squares_of_compStruct σ τ h' rfl rfl s
  exact ⟨p, hσ, hτ⟩

end rectangle

end SSet
