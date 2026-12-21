/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Suspension
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Op
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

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

In a stable quasicategory, two adjacent cofibre squares through the same zero vertex
exhibit the second cofibre as the suspension of the source of the first edge.

## Main results

* `SSet.rectangle.isPushoutSquare_pasting_iff` and `SSet.rectangle.isPullbackSquare_pasting_iff`.
* `SSet.rectangle.exists_of_squares` fills the coherent rectangle from adjacent squares.
* `SSet.square.isPushoutSquare_iff_rlp_span` and `SSet.square.isPullbackSquare_iff_rlp_cospan`
  characterize the universal properties by restriction of cocones and cones.
* `SSet.IsCofiberSquare.suspensionIsoOfAdjacentCofiberSquares` and
  `SSet.Edge.suspensionIsoCofiberToCofiber` identify the second cofibre with suspension.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.2.
* J. Lurie, *Higher Algebra*, Theorem 1.1.2.14.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial MorphismProperty

namespace SSet

namespace square

variable {C : SSet.{u}}

/-- A square is a pushout exactly when restriction of cocones from the square to its span
is a trivial fibration. -/
lemma isPushoutSquare_iff_rlp_span (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare σ ↔ (monomorphisms SSet.{u}).rlp
      (coslice.map (span (𝟙 _)) (𝟙 C) (by simp [span_def]) :
        coslice σ ⟶ coslice (span σ)) := by
  let q := yonedaEquiv.symm (cocone σ)
  have he : (coslice.homEquiv q).val = coconeIso.hom ≫ σ := by
    exact (congrArg Subtype.val (coslice.objEquiv_apply (cocone σ)).symm).trans
      (objEquiv_cocone σ)
  calc
    IsPushoutSquare σ ↔ (monomorphisms SSet.{u}).rlp
        (coslice.map (join.inl _ _) (𝟙 C) (by simp [(coslice.homEquiv q).property]) :
          coslice (coslice.homEquiv q).val ⟶ coslice (span σ)) := by
      rw [isPushoutSquare_iff, coslice.isColimit_iff, isInitialVertex_iff_rlp_monomorphisms_π,
        ← coslice.iteratedIso_hom_map_inl,
        cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]
    _ ↔ (monomorphisms SSet.{u}).rlp
        (coslice.map (join.inl _ _) (𝟙 C) (by simp [span_def]) :
          coslice (coconeIso.hom ≫ σ) ⟶ coslice (span σ)) :=
      coslice.rlp_map_iff_of_eq _ _ he _ _
    _ ↔ _ := by
      let a : coslice σ ⟶ coslice (coconeIso.hom ≫ σ) :=
        coslice.map coconeIso.hom (𝟙 C) (by simp)
      have ha : IsIso a := by dsimp [a]; infer_instance
      have e : a ≫ (coslice.map (join.inl _ _) (𝟙 C) (by simp [span_def]) :
          coslice (coconeIso.hom ≫ σ) ⟶ coslice (span σ)) =
          (coslice.map (span (𝟙 _)) (𝟙 C) (by simp [span_def]) :
            coslice σ ⟶ coslice (span σ)) := by
        dsimp [a]
        rw [coslice.map_comp]
        congr 1
        simp [span_def]
      rw [← e, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]

/-- A square is a pullback exactly when restriction of cones from the square to its cospan
is a trivial fibration. -/
lemma isPullbackSquare_iff_rlp_cospan (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare σ ↔ (monomorphisms SSet.{u}).rlp
      (slice.map (cospan (𝟙 _)) (𝟙 C) (by simp [cospan_def]) :
        slice σ ⟶ slice (cospan σ)) := by
  let q := yonedaEquiv.symm (cone σ)
  have he : (slice.homEquiv q).val = coneIso.hom ≫ σ := by
    exact (congrArg Subtype.val (slice.objEquiv_apply (cone σ)).symm).trans (objEquiv_cone σ)
  calc
    IsPullbackSquare σ ↔ (monomorphisms SSet.{u}).rlp
        (slice.map (join.inr _ _) (𝟙 C) (by simp [(slice.homEquiv q).property]) :
          slice (slice.homEquiv q).val ⟶ slice (cospan σ)) := by
      rw [isPullbackSquare_iff, slice.isLimit_iff, isTerminalVertex_iff_rlp_monomorphisms_π,
        ← slice.iteratedIso_hom_map_inr, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]
    _ ↔ (monomorphisms SSet.{u}).rlp
        (slice.map (join.inr _ _) (𝟙 C) (by simp [cospan_def]) :
          slice (coneIso.hom ≫ σ) ⟶ slice (cospan σ)) := by
      have key {r r' : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ C} (hr : r = r')
          (h : join.inr _ _ ≫ r ≫ 𝟙 C = cospan σ)
          (h' : join.inr _ _ ≫ r' ≫ 𝟙 C = cospan σ) :
          (monomorphisms SSet.{u}).rlp (slice.map _ _ h) ↔
            (monomorphisms SSet.{u}).rlp (slice.map _ _ h') := by
        subst hr
        rfl
      exact key he _ _
    _ ↔ _ := by
      let a : slice σ ⟶ slice (coneIso.hom ≫ σ) := slice.map coneIso.hom (𝟙 C) (by simp)
      have ha : IsIso a := by dsimp [a]; infer_instance
      have e : a ≫ (slice.map (join.inr _ _) (𝟙 C) (by simp [cospan_def]) :
          slice (coneIso.hom ≫ σ) ⟶ slice (cospan σ)) =
          (slice.map (cospan (𝟙 _)) (𝟙 C) (by simp [cospan_def]) :
            slice σ ⟶ slice (cospan σ)) := by
        dsimp [a]
        rw [slice.map_comp]
        congr 1
        simp [cospan_def]
      rw [← e, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]

end square

namespace rectangle

/-- The square in the rectangle obtained by omitting column `i`. -/
noncomputable def face (i : Fin 3) : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] :=
  stdSimplex.δ i ⊗ₘ 𝟙 _

/-- The face of the rectangle is the product of the selected edge and the identity of the row. -/
lemma face_def (i : Fin 3) : face.{u} i = stdSimplex.δ i ⊗ₘ 𝟙 _ := (rfl)

/-- Each pair of columns embeds in the rectangle. -/
instance mono_face (i : Fin 3) : Mono (face.{u} i) := by
  rw [face_def, tensorHom_id]
  exact CategoryTheory.Functor.map_mono (tensorRight (Δ[1] : SSet.{u})) _

private instance mono_span_face (i : Fin 3) : Mono (square.span (face.{u} i)) := by
  rw [square.span_def]
  infer_instance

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
  rfl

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
  have h₁ : lift (𝟙 (Δ[1] : SSet.{u})) (const (stdSimplex.const 1 0 _)) ≫ face i =
      (fstStdSimplexZeroIso Δ[1]).inv ≫ (stdSimplex.δ i ⊗ₘ stdSimplex.δ (1 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [face_def]
    · simp only [Category.assoc, face_def, tensorHom_snd, Category.comp_id,
        lift_snd, fstStdSimplexZeroIso_inv]
      rfl
  let e := (fstStdSimplexZeroIso (Δ[1] : SSet.{u})).symm ≪≫ β_ Δ[1] Δ[0]
  have h₂ : lift (const (stdSimplex.const 1 0 _)) (𝟙 (Δ[1] : SSet.{u})) ≫ face i =
      e.hom ≫ ((stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ i) ⊗ₘ 𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, face_def, tensorHom_fst,
        braiding_hom_fst_assoc, fstStdSimplexZeroIso_inv, lift_snd_assoc]
      rw [lift_fst_assoc, stdSimplex.δ_one_eq_const, ← Category.assoc, comp_const]
      rfl
    · simp [e, face_def]
  have hv : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ i =
      (stdSimplex.faceSingletonIso.{u} (i.succAbove 0)).hom ≫
        (stdSimplex.face {i.succAbove 0}).ι := by
    fin_cases i <;> decide
  dsimp only [f] at hr
  rw [hr, square.ι_two_comp_span, square.ι_one_comp_span, h₁, h₂]
  have hr₁ : Subcomplex.range ((fstStdSimplexZeroIso (Δ[1] : SSet.{u})).inv ≫
      (stdSimplex.δ i ⊗ₘ stdSimplex.δ (1 : Fin 2))) =
      Subcomplex.range (stdSimplex.δ i ⊗ₘ stdSimplex.δ (1 : Fin 2)) := by
    simp only [Subcomplex.range, Subfunctor.range_comp, Subfunctor.range_eq_top,
      Subfunctor.image_top]
  have hr₂ : Subcomplex.range
      (e.hom ≫ ((stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ i) ⊗ₘ 𝟙 Δ[1])) =
      Subcomplex.range ((stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ i) ⊗ₘ 𝟙 Δ[1]) := by
    simp only [Subcomplex.range, Subfunctor.range_comp, Subfunctor.range_eq_top,
      Subfunctor.image_top]
  rw [hr₁, hr₂, Subcomplex.range_tensorHom, Subcomplex.range_tensorHom,
    stdSimplex.range_δ, stdSimplex.range_δ, Subcomplex.range_eq_top (𝟙 (Δ[1] : SSet.{u})), hv]
  simp only [Subcomplex.range, Subfunctor.range_comp, Subfunctor.range_eq_top, Subfunctor.image_top,
    Subfunctor.range_ι]
  have h : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
  rw [h]

private lemma range_bottom (i : Fin 3) :
    Subcomplex.range ((stdSimplex.δ i : Δ[1] ⟶ Δ[2]) ⊗ₘ
      (stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1])) = bottomFace.{u} {i}ᶜ := by
  rw [Subcomplex.range_tensorHom, stdSimplex.range_δ, stdSimplex.range_δ]
  rfl

private abbrev bottom : (Δ[2] ⊗ Δ[0] : SSet.{u}) ⟶ shape := 𝟙 _ ⊗ₘ stdSimplex.δ 1

private lemma range_bottom_full : Subcomplex.range bottom.{u} = bottomRow := by
  rw [Subcomplex.range_tensorHom, Subcomplex.range_eq_top, stdSimplex.range_δ]
  have he : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
  rw [he]
  simp [bottomRow, bottomFace]

private lemma range_bottom_horn : Subcomplex.range
    ((Λ[2, 1].ι ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ bottom) = bottomSpine := by
  rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Subcomplex.range_tensorHom,
    stdSimplex.range_δ]
  have he : Subcomplex.range (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) = Λ[2, 1] :=
    Subfunctor.range_ι _
  rw [he, ← horn₂₁.sq.sup_eq]
  ext n ⟨x, y⟩
  have h : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
  rw [h]
  -- Unions and products of subcomplexes are computed pointwise.
  change ((x ∈ (stdSimplex.face {0, 1}).obj n ∨ x ∈ (stdSimplex.face {1, 2}).obj n) ∧
    y ∈ (stdSimplex.face {0}).obj n) ↔
    (x ∈ (stdSimplex.face {0, 1}).obj n ∧ y ∈ (stdSimplex.face {0}).obj n) ∨
    (x ∈ (stdSimplex.face {1, 2}).obj n ∧ y ∈ (stdSimplex.face {0}).obj n)
  tauto

private lemma range_vertical : Subcomplex.range
    ((stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ face 2) = column 1 := by
  rw [face_def, tensorHom_comp_tensorHom, Category.comp_id, Subcomplex.range_tensorHom,
    Subcomplex.range_eq_top (𝟙 (Δ[1] : SSet.{u}))]
  have h : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      (stdSimplex.faceSingletonIso.{u} (1 : Fin 3)).hom ≫ (stdSimplex.face {1}).ι := by decide
  rw [h]
  simp only [Subcomplex.range, Subfunctor.range_comp, Subfunctor.range_eq_top,
    Subfunctor.image_top, Subfunctor.range_ι]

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
  · obtain ⟨⟨n⟩⟩ := n
    refine ⟨?_, trivial⟩
    have h₁ := (stdSimplex.mem_face_iff {1, 2} s.1).1 hH.1
    have h₂ := (stdSimplex.mem_face_iff {0, 1} s.1).1 hQ.1
    apply (stdSimplex.mem_face_iff {1} s.1).2
    intro j
    have hj₁ := h₁ j
    have hj₂ := h₂ j
    generalize s.1 j = k at hj₁ hj₂ ⊢
    fin_cases k <;> simp_all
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

private noncomputable def restrict {U W : (shape : SSet.{u}).Subcomplex} (h : U ≤ W) :
    coslice (W.ι ≫ p) ⟶ coslice (U.ι ≫ p) :=
  coslice.map (Subcomplex.homOfLE h) (𝟙 C) (by simp)

-- The coslice comparison for a pushout of shapes transports a trivial fibration of
-- cocone spaces across the attachment of the same simplicial subcomplex.
private lemma rlp_restrict_of_inf {U W D E : (shape : SSet.{u}).Subcomplex} (h : U ≤ W)
    (hDE : D ≤ E) (hs : D ⊔ W = E) (hi : D ⊓ W = U)
    (hr : (monomorphisms SSet.{u}).rlp (restrict p h)) :
    (monomorphisms SSet.{u}).rlp (restrict p hDE) := by
  let sq : Subcomplex.BicartSq U D W E := ⟨hs, hi⟩
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (coslice.isPullback_map_of_isPushout sq.isPushout (p := E.ι ≫ p)
      (pA := U.ι ≫ p) (pB := D.ι ≫ p) (pD := W.ι ≫ p)
      (by simp) (by simp) (by simp) (by simp)).flip hr

private lemma rlp_restrict_of_range {K J : SSet.{u}} (i : J ⟶ K) (f : K ⟶ shape.{u})
    [Mono i] [Mono f] {U W : (shape : SSet.{u}).Subcomplex} (h : U ≤ W)
    (hU : Subcomplex.range (i ≫ f) = U) (hW : Subcomplex.range f = W)
    (hi : (monomorphisms SSet.{u}).rlp (coslice.map i (𝟙 C) (by simp) :
      coslice (f ≫ p) ⟶ coslice (i ≫ f ≫ p))) :
    (monomorphisms SSet.{u}).rlp (restrict p h) := by
  let eU := Subcomplex.isoOfRangeEq (i ≫ f) U.ι (hU.trans (Subfunctor.range_ι U).symm)
  let eW := Subcomplex.isoOfRangeEq f W.ι (hW.trans (Subfunctor.range_ι W).symm)
  let a : coslice (W.ι ≫ p) ⟶ coslice (f ≫ p) :=
    coslice.map eW.hom (𝟙 C) (by simp [eW])
  let b : coslice (U.ι ≫ p) ⟶ coslice (i ≫ f ≫ p) :=
    coslice.map eU.hom (𝟙 C) (by simp [eU])
  have : IsIso a := by dsimp [a]; infer_instance
  have : IsIso b := by dsimp [b]; infer_instance
  have eq : restrict p h ≫ b = a ≫ (coslice.map i (𝟙 C) (by simp) :
      coslice (f ≫ p) ⟶ coslice (i ≫ f ≫ p)) := by
    dsimp [restrict, a, b]
    rw [coslice.map_comp, coslice.map_comp]
    congr 1
    apply (cancel_mono W.ι).1
    simp [eU, eW]
  rw [← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ b, eq,
    cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp a _]
  exact hi

private lemma rlp_leftSpan_leftSquare (h : IsPushoutSquare (face 2 ≫ p)) :
    (monomorphisms SSet.{u}).rlp (restrict p leftSpan_le_leftSquare) := by
  have hL : Subcomplex.range (square.span (𝟙 _) ≫ face.{u} 2) = leftSpan := by
    simp only [square.span_def, Category.comp_id, Category.assoc]
    rw [← square.span_def, range_span]
    have he : ({(2 : Fin 3)}ᶜ : Finset (Fin 3)) = {0, 1} := by decide
    rw [he]
    rfl
  have hmono : Mono (square.span (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u}))) := by
    rw [square.span_def]
    infer_instance
  apply rlp_restrict_of_range p _ (face 2) leftSpan_le_leftSquare hL range_face_two
  have hq : square.span (𝟙 _) ≫ (face 2 ≫ p) ≫ 𝟙 C = square.span (face 2 ≫ p) := by
    simp [square.span_def]
  exact (coslice.map_mem_iff _ _ hq).1 ((square.isPushoutSquare_iff_rlp_span _).1 h)

private lemma rlp_column_one_leftSquare [Quasicategory C] :
    (monomorphisms SSet.{u}).rlp (restrict p column_one_le_leftSquare) := by
  have : Mono (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
    rw [tensorHom_id]
    exact CategoryTheory.Functor.map_mono (tensorRight (Δ[1] : SSet.{u})) _
  apply rlp_restrict_of_range p _ (face 2) column_one_le_leftSquare range_vertical range_face_two
  apply (coslice.map_mem_iff _ _ _).2
  apply coslice.rlp_map_of_rightAnodyneExtensions
  have h : rightAnodyneExtensions (stdSimplex.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1]) := by
    have he : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) =
        stdSimplex.δ (0 : Fin 2) := by decide
    exact he ▸ rightAnodyneExtensions_last.{u} 0
  exact h.whiskerRight _

private lemma rlp_bottomSpine_bottomRow [Quasicategory C] :
    (monomorphisms SSet.{u}).rlp (restrict p
      (sup_le (bottomFace_mono _ _ (Finset.subset_univ _))
        (bottomFace_mono _ _ (Finset.subset_univ _)) : bottomSpine ≤ bottomRow)) := by
  have : Mono bottom.{u} := by
    rw [bottom, id_tensorHom]
    exact CategoryTheory.Functor.map_mono (tensorLeft (Δ[2] : SSet.{u})) _
  have : Mono (Λ[2, 1].ι ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [tensorHom_id]
    exact CategoryTheory.Functor.map_mono (tensorRight (Δ[0] : SSet.{u})) _
  apply rlp_restrict_of_range p _ bottom _ range_bottom_horn range_bottom_full
  apply (coslice.map_mem_iff _ _ _).2
  apply coslice.rlp_map_of_rightAnodyneExtensions
  have hh : rightAnodyneExtensions (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) :=
    innerAnodyneExtensions_le_rightAnodyneExtensions _
      (innerAnodyneExtensions.horn_ι (by decide) (by decide))
  exact hh.whiskerRight _

private lemma rlp_bottomLongEdge_bottomRow [Quasicategory C] :
    (monomorphisms SSet.{u}).rlp (restrict p
      (bottomFace_mono _ _ (Finset.subset_univ _) : bottomFace {0, 2} ≤ bottomRow)) := by
  have hr : rightAnodyneExtensions (stdSimplex.δ (1 : Fin 3) : Δ[1] ⟶ Δ[2]) := by
    have h : rightAnodyneExtensions (stdSimplex.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1]) := by
      have he : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) =
          stdSimplex.δ (0 : Fin 2) := by decide
      exact he ▸ rightAnodyneExtensions_last.{u} 0
    rw [← horn.ι_ι 2 1 (by decide)]
    exact rightAnodyneExtensions.comp_mem _ _
      (rightAnodyneExtensions.of_isPushout horn₂₂.isPushout h)
      (rightAnodyneExtensions.horn_ι (by decide))
  have he : Subcomplex.range
      ((stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ bottom) =
        bottomFace {0, 2} := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, range_bottom]
    rfl
  have : Mono bottom.{u} := by
    rw [bottom, id_tensorHom]
    exact CategoryTheory.Functor.map_mono (tensorLeft (Δ[2] : SSet.{u})) _
  have : Mono (stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [tensorHom_id]
    exact CategoryTheory.Functor.map_mono (tensorRight (Δ[0] : SSet.{u})) _
  apply rlp_restrict_of_range p _ bottom _ he range_bottom_full
  exact (coslice.map_mem_iff _ _ _).2
    (coslice.rlp_map_of_rightAnodyneExtensions _ (hr.whiskerRight _))

/-- The cocone on a standard simplex whose apex is its last vertex. -/
private noncomputable def lastCocone (n : ℕ) : join (Δ[n] : SSet.{u}) Δ[0] ⟶ Δ[n] :=
  (join.stdSimplexIso n 0).hom ≫ stdSimplex.σ (Fin.last n)

@[reassoc (attr := simp)]
private lemma lastCocone_inl (n : ℕ) : join.inl _ _ ≫ lastCocone.{u} n = 𝟙 _ := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  rw [lastCocone, ← Category.assoc, yonedaEquiv_comp, stdSimplex.σ_app_apply,
    join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := n) (m := 0), stdSimplex.yonedaEquiv_id_apply]
  exact Fin.predAbove_last_castSucc

@[reassoc (attr := simp)]
private lemma lastCocone_inr (n : ℕ) : join.inr _ _ ≫ lastCocone.{u} n =
    const (stdSimplex.const n (Fin.last n) _) := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  rw [lastCocone, ← Category.assoc, yonedaEquiv_comp, stdSimplex.σ_app_apply,
    join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) (m := 0)]
  rw [yonedaEquiv_const]
  change (Fin.last n).predAbove (Fin.last (n + 1)) = Fin.last n
  exact Fin.predAbove_right_last

private noncomputable def coconeAtLast : join shape.{u} Δ[0] ⟶ shape :=
  lift (join.map (fst _ _) (𝟙 _) ≫ lastCocone 2) (join.map (snd _ _) (𝟙 _) ≫ lastCocone 1)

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
  apply CartesianMonoidalCategory.hom_ext
  all_goals
    apply join.hom_ext_stdSimplex
    · simp [square.span_def]
    · simp only [Category.assoc, square.inr_comp_coconeIso_hom_assoc, join.inr_map_assoc,
        Category.id_comp, coconeAtLast_inr_assoc]
      fin_cases i
      · decide
      · decide
      · exact (hi rfl).elim

/-- In a coherent rectangle in a quasicategory whose left square is a pushout, the right square
is a pushout if and only if the outer square is a pushout. -/
theorem isPushoutSquare_pasting_iff [Quasicategory C] (p : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ C)
    (h : IsPushoutSquare (face 2 ≫ p)) :
    IsPushoutSquare (face 0 ≫ p) ↔ IsPushoutSquare (face 1 ≫ p) := by
  have hA : Subcomplex.range (square.span (face.{u} 0)) = rightSpan := by
    rw [range_span]
    have he : ({(0 : Fin 3)}ᶜ : Finset (Fin 3)) = {1, 2} := by decide
    rw [he]
    rfl
  have hO : Subcomplex.range (square.span (face.{u} 1)) = outerSpan := by
    rw [range_span]
    have he : ({(1 : Fin 3)}ᶜ : Finset (Fin 3)) = {0, 2} := by decide
    rw [he]
    rfl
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

end rectangle

namespace square

variable {C : SSet.{u}}

private lemma opFunctor_map_span_comp_opIso_hom :
    opFunctor.map (span (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u}))) ≫
      (prodStdSimplex.opIso 1 1).hom = (horn.opIso 2 0).hom ≫ cospan (𝟙 _) := by
  have h₁ : (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map horn₂₀.ι₀₁ ≫
      (horn.opIso 2 0).hom = horn₂₂.ι₁₂ := by
    apply (cancel_mono (horn.opIso.{u} 2 0).inv).1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simpa using (horn.map_ι_comp_opIso_inv (i := (0 : Fin 3))
      (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) 2 (by decide) 0 (by decide)
      (by decide)).symm
  have h₂ : (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map horn₂₀.ι₀₂ ≫
      (horn.opIso 2 0).hom = horn₂₂.ι₀₂ := by
    apply (cancel_mono (horn.opIso.{u} 2 0).inv).1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simpa using (horn.map_ι_comp_opIso_inv (i := (0 : Fin 3))
      (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) 1 (by decide) 1 (by decide)
      (by decide)).symm
  apply (opFunctor.{u}.map_isPushout horn₂₀.isPushout).hom_ext
  · apply (cancel_epi (stdSimplex.opIso ⦋1⦌).inv).1
    simp only [reassoc_of% h₁, ← Functor.map_comp_assoc, ι_two_comp_span,
      Category.comp_id, ι_zero_comp_cospan]
    -- The two legs are reversed, and the fixed coordinate becomes 1.
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, prodStdSimplex.opIso_hom_fst, lift_fst,
        ← CategoryTheory.Functor.map_comp_assoc,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
    · simp only [Category.assoc, prodStdSimplex.opIso_hom_snd, lift_snd,
        ← CategoryTheory.Functor.map_comp_assoc,
        stdSimplex.opFunctor_map_const_comp_opIso_hom, comp_const]
      rfl
  · apply (cancel_epi (stdSimplex.opIso ⦋1⦌).inv).1
    simp only [reassoc_of% h₂, ← Functor.map_comp_assoc, ι_one_comp_span,
      Category.comp_id, ι_one_comp_cospan]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, prodStdSimplex.opIso_hom_fst, lift_fst,
        ← CategoryTheory.Functor.map_comp_assoc,
        stdSimplex.opFunctor_map_const_comp_opIso_hom, comp_const]
      rfl
    · simp only [Category.assoc, prodStdSimplex.opIso_hom_snd, lift_snd,
        ← CategoryTheory.Functor.map_comp_assoc,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- A pushout square in a simplicial set is a pullback square after passage to its opposite
and reversal of both coordinates. -/
lemma isPushoutSquare_iff_isPullbackSquare_op (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare σ ↔
      IsPullbackSquare ((prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map σ) := by
  rw [isPushoutSquare_iff_rlp_span, isPullbackSquare_iff_rlp_cospan]
  let i := span (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u}))
  let j := cospan (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u}))
  let e := prodStdSimplex.opIso.{u} 1 1
  let d := horn.opIso.{u} 2 0
  let τ := e.inv ≫ opFunctor.map σ
  have hcomm : j ≫ e.inv = d.inv ≫ opFunctor.map i := by
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [opFunctor_map_span_comp_opIso_hom, Iso.inv_hom_id_assoc]
  have hi : span σ = i ≫ σ := by simp [i, span_def]
  have hj : cospan τ = j ≫ τ := by simp [j, cospan_def]
  let a : slice (opFunctor.map σ) ⟶ slice τ := slice.map e.inv (𝟙 _) (by simp [τ])
  let b : slice (opFunctor.map (span σ)) ⟶ slice (cospan τ) :=
    slice.map d.inv (𝟙 _) (by
      simp only [Category.comp_id, hi, hj, Functor.map_comp, τ]
      rw [← Category.assoc, ← hcomm, Category.assoc])
  have ha : IsIso a := by dsimp [a]; infer_instance
  have hb : IsIso b := by dsimp [b]; infer_instance
  have hw : a ≫ (slice.map j (𝟙 _) (by simp [j, cospan_def]) :
      slice τ ⟶ slice (cospan τ)) =
      (slice.map (opFunctor.map i) (𝟙 _) (by simp [i, span_def, ← Functor.map_comp]) :
        slice (opFunctor.map σ) ⟶ slice (opFunctor.map (span σ))) ≫ b := by
    dsimp [a, b]
    rw [slice.map_comp, slice.map_comp]
    congr 1
  rw [← cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp (coslice.opSliceIso σ).inv,
    coslice.opSliceIso_inv_comp_map _ _ _ rfl (CategoryTheory.Functor.map_id _ _),
    cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp, rlp_monomorphisms_opFunctor_map_iff]
  rw [← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ b, ← hw,
    cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]

/-- An isomorphism of simplicial sets preserves and reflects pullback squares. -/
lemma isPullbackSquare_comp_iff {D : SSet.{u}} (σ : Δ[1] ⊗ Δ[1] ⟶ C)
    (f : C ⟶ D) [IsIso f] :
    IsPullbackSquare (σ ≫ f) ↔ IsPullbackSquare σ := by
  have h : 𝟙 _ ≫ cospan σ ≫ f = cospan (σ ≫ f) := by simp [cospan_def]
  have hc : (slice.map (𝟙 _) f h).app _ (cone σ) = cone (σ ≫ f) := by
    apply slice.objEquiv.injective
    apply Subtype.ext
    rw [slice.objEquiv_map_app_coe, objEquiv_cone, objEquiv_cone, join.map_id,
      Category.id_comp, Category.assoc]
  rw [isPullbackSquare_iff, isPullbackSquare_iff, ← hc, slice.isLimit_map_iff_of_isIso]

/-- A pullback square becomes a pushout square in the opposite simplicial set. -/
lemma isPullbackSquare_iff_isPushoutSquare_op (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare σ ↔
      IsPushoutSquare ((prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map σ) := by
  rw [isPushoutSquare_iff_isPullbackSquare_op, ← isPullbackSquare_comp_iff _
    (opFunctorCompOpFunctorIso.hom.app C)]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [prodStdSimplex.opIso_inv_comp_opFunctor_map_opIso_inv_assoc]
  have h := opFunctorCompOpFunctorIso.hom.naturality σ
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at h
  rw [h, Iso.inv_hom_id_app_assoc]

end square

namespace rectangle

private lemma face_comp_opIso_inv (i : Fin 3) :
    face.{u} i.rev ≫ (prodStdSimplex.opIso 2 1).inv =
      (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map (face i) := by
  apply (cancel_epi (prodStdSimplex.opIso 1 1).hom).1
  apply (cancel_mono (prodStdSimplex.opIso 2 1).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Category.comp_id]
  have hd : opFunctor.map (stdSimplex.δ i : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
      (stdSimplex.opIso ⦋2⦌).hom = (stdSimplex.opIso ⦋1⦌).hom ≫ stdSimplex.δ i.rev := by
    apply (cancel_mono (stdSimplex.opIso ⦋2⦌).inv).1
    have he : (stdSimplex.δ i.rev : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
        (stdSimplex.opIso ⦋2⦌).inv =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ i) := by
      simpa only [CosimplicialObject.δ, SimplexCategory.rev_map_δ, Fin.rev_rev] using
        (stdSimplex.map_comp_opIso_inv.{u} (SimplexCategory.δ i.rev))
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, he, Iso.hom_inv_id_assoc]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, face_def, tensorHom_fst, prodStdSimplex.opIso_hom_fst_assoc,
      prodStdSimplex.opIso_hom_fst, ← CategoryTheory.Functor.map_comp_assoc,
      CategoryTheory.Functor.map_comp,
      hd]
  · simp [face_def, ← CategoryTheory.Functor.map_comp_assoc]

/-- In a coherent rectangle in a quasicategory whose right square is a pullback, the left
square is a pullback if and only if the outer square is a pullback. -/
theorem isPullbackSquare_pasting_iff {C : SSet.{u}} [Quasicategory C]
    (p : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ C) (h : IsPullbackSquare (face 0 ≫ p)) :
    IsPullbackSquare (face 2 ≫ p) ↔ IsPullbackSquare (face 1 ≫ p) := by
  let τ := (prodStdSimplex.opIso 2 1).inv ≫ opFunctor.map p
  have he (i : Fin 3) : face i.rev ≫ τ =
      (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map (face i ≫ p) := by
    dsimp only [τ]
    rw [← Category.assoc, face_comp_opIso_inv, Category.assoc, CategoryTheory.Functor.map_comp]
  have h₀ := (square.isPullbackSquare_iff_isPushoutSquare_op _).1 h
  rw [← he 0] at h₀
  have h' := isPushoutSquare_pasting_iff τ h₀
  rw [square.isPullbackSquare_iff_isPushoutSquare_op,
    square.isPullbackSquare_iff_isPushoutSquare_op,
    ← he 2, ← he 1]
  exact h'

/-- The vertex in column `a` and row `b` of a coherent rectangle. -/
noncomputable def vertex {C : SSet.{u}} (p : Δ[2] ⊗ Δ[1] ⟶ C) (a : Fin 3) (b : Fin 2) :
    C _⦋0⦌ :=
  yonedaEquiv (lift (const (stdSimplex.const 2 a _)) (const (stdSimplex.const 1 b _)) ≫ p)

/-- The vertex in a specified column and row is the image of the corresponding product vertex. -/
lemma vertex_def {C : SSet.{u}} (p : Δ[2] ⊗ Δ[1] ⟶ C) (a : Fin 3) (b : Fin 2) :
    vertex p a b =
      yonedaEquiv (lift (const (stdSimplex.const 2 a _)) (const (stdSimplex.const 1 b _)) ≫ p) :=
  (rfl)

/-- The vertices of any of the three squares of a rectangle are its vertices in the selected
columns. -/
@[simp]
lemma vertex_face {C : SSet.{u}} (p : Δ[2] ⊗ Δ[1] ⟶ C) (i : Fin 3) (a b : Fin 2) :
    square.vertex (face i ≫ p) a b = vertex p (i.succAbove a) b := by
  rw [square.vertex_def, vertex_def, face_def, ← stdSimplex.const_const_eq_δ_rev,
    ← stdSimplex.const_const_eq_δ_rev]
  congr 1

/-- Two adjacent squares in a quasicategory with equal common side extend to a coherent
rectangle. -/
theorem exists_of_squares {C : SSet.{u}} [Quasicategory C] (σ τ : Δ[1] ⊗ Δ[1] ⟶ C)
    (h : (stdSimplex.δ 0 ⊗ₘ 𝟙 Δ[1]) ≫ σ = (stdSimplex.δ 1 ⊗ₘ 𝟙 Δ[1]) ≫ τ) :
    ∃ p : Δ[2] ⊗ Δ[1] ⟶ C, face 2 ≫ p = σ ∧ face 0 ≫ p = τ := by
  let sq := horn₂₁.isPushout.{u}.map (tensorRight (Δ[1] : SSet.{u}))
  let d := sq.desc σ τ h
  have ha : innerAnodyneExtensions (Λ[2, 1].ι ▷ (Δ[1] : SSet.{u})) :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerRight _
  have := ha _ (mem_innerFibrations (terminal.from C))
  let s : CommSq d (Λ[2, 1].ι ▷ Δ[1]) (terminal.from C) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  refine ⟨s.lift, ?_, ?_⟩
  · have e : face.{u} 2 = (horn₂₁.ι₀₁ ▷ Δ[1]) ≫ (Λ[2, 1].ι ▷ Δ[1]) := by
      rw [face_def, tensorHom_id, ← comp_whiskerRight, horn.ι_ι]
    rw [e, Category.assoc, s.fac_left]
    exact sq.inl_desc _ _ _
  · have e : face.{u} 0 = (horn₂₁.ι₁₂ ▷ Δ[1]) ≫ (Λ[2, 1].ι ▷ Δ[1]) := by
      rw [face_def, tensorHom_id, ← comp_whiskerRight, horn.ι_ι]
    rw [e, Category.assoc, s.fac_left]
    exact sq.inr_desc _ _ _

end rectangle

namespace square

variable {C : SSet.{u}}

private noncomputable def swapSpanIso : (Λ[2, 0] : SSet.{u}) ≅ Λ[2, 0] where
  hom := horn₂₀.isPushout.desc
    horn₂₀.ι₀₂ horn₂₀.ι₀₁ horn₂₀.isPushout.w.symm
  inv := horn₂₀.isPushout.desc
    horn₂₀.ι₀₂ horn₂₀.ι₀₁ horn₂₀.isPushout.w.symm
  hom_inv_id := by apply horn₂₀.isPushout.hom_ext <;> simp
  inv_hom_id := by apply horn₂₀.isPushout.hom_ext <;> simp

private lemma swapSpanIso_hom_comp_span : swapSpanIso.{u}.hom ≫ span (𝟙 _) =
    span (𝟙 _) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  apply horn₂₀.isPushout.hom_ext
  · simp only [swapSpanIso, horn₂₀.isPushout.inl_desc_assoc, ι_one_comp_span,
      Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp only [swapSpanIso, horn₂₀.isPushout.inr_desc_assoc, ι_two_comp_span,
      Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Transposing the two coordinates of a pushout square preserves its universal property. -/
lemma isPushoutSquare_swap_iff (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) ↔ IsPushoutSquare σ := by
  rw [isPushoutSquare_iff_rlp_span, isPushoutSquare_iff_rlp_span]
  let τ := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ
  let a : coslice σ ⟶ coslice τ := coslice.map (β_ _ _).hom (𝟙 _) (by simp [τ])
  let b : coslice (span σ) ⟶ coslice (span τ) := coslice.map swapSpanIso.hom (𝟙 _) (by
    have h := congrArg (· ≫ σ) swapSpanIso_hom_comp_span
    simpa [span_def, τ, Category.assoc] using h)
  have ha : IsIso a := by dsimp [a]; infer_instance
  have hb : IsIso b := by dsimp [b]; infer_instance
  have he : a ≫ (coslice.map (span (𝟙 _)) (𝟙 _) (by simp [span_def]) :
      coslice τ ⟶ coslice (span τ)) =
      (coslice.map (span (𝟙 _)) (𝟙 _) (by simp [span_def]) :
        coslice σ ⟶ coslice (span σ)) ≫ b := by
    dsimp [a, b]
    rw [coslice.map_comp, coslice.map_comp]
    congr 1
    exact swapSpanIso_hom_comp_span.symm
  rw [← cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp a, he,
    cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp]

/-- Transposing a square interchanges its two vertex coordinates. -/
@[simp]
lemma vertex_swap (σ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) :
    vertex ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) a b = vertex σ b a := by
  rw [vertex_def, vertex_def, ← Category.assoc]
  congr 1

private lemma side_eq_snd_comp_lift (a : Fin 2) :
    stdSimplex.δ a.rev ⊗ₘ 𝟙 (Δ[1] : SSet.{u}) =
      snd _ _ ≫ lift (const (stdSimplex.const 1 a _)) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [tensorHom_fst, Category.assoc, lift_fst, comp_const,
      ← stdSimplex.const_const_eq_δ_rev, comp_const]
  · simp

private lemma adjacent_transpose_of_edge_eq {σ τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : (edgeSnd σ 1).edge = (edgeFst τ 0).edge) :
    (stdSimplex.δ 0 ⊗ₘ 𝟙 Δ[1]) ≫ σ =
      (stdSimplex.δ 1 ⊗ₘ 𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ τ := by
  have h₁ : lift (const (stdSimplex.const 1 1 _)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      lift (𝟙 _) (const (stdSimplex.const 1 0 _)) ≫ τ :=
    yonedaEquiv.injective (by simpa only [edgeSnd_edge, edgeFst_edge] using h)
  have h₂ : lift (const (stdSimplex.const 1 0 _)) (𝟙 (Δ[1] : SSet.{u})) ≫ (β_ _ _).hom =
      lift (𝟙 _) (const (stdSimplex.const 1 0 _)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h₃ : stdSimplex.δ 0 ⊗ₘ 𝟙 (Δ[1] : SSet.{u}) =
      snd _ _ ≫ lift (const (stdSimplex.const 1 1 _)) (𝟙 _) := side_eq_snd_comp_lift 1
  have h₄ : stdSimplex.δ 1 ⊗ₘ 𝟙 (Δ[1] : SSet.{u}) =
      snd _ _ ≫ lift (const (stdSimplex.const 1 0 _)) (𝟙 _) := side_eq_snd_comp_lift 0
  rw [h₃, h₄, Category.assoc, h₁, Category.assoc, ← Category.assoc (lift _ _), h₂]

end square

namespace IsCofiberSquare

variable {C : SSet.{u}} [Quasicategory C] [IsStable C] {x y o : C _⦋0⦌}

/-- In a stable quasicategory, if two cofibre squares with zero corner `o` have matching side
from `y` to the cofibre of `f : x ⟶ y`, the second cofibre is the suspension of `x` in the
homotopy category. -/
noncomputable def suspensionIsoOfAdjacentCofiberSquares {f : C.Edge x y}
    {σ τ : Δ[1] ⊗ Δ[1] ⟶ C} (hs : IsCofiberSquare f σ)
    (ht : IsCofiberSquare hs.toCofiber τ) (ho : C.IsZeroVertex o)
    (h₀ : square.vertex σ 0 1 = o) (h₁ : square.vertex τ 0 1 = o) :
    (HomotopyCategory.suspension ho).obj (HomotopyCategory.mk x) ≅
      HomotopyCategory.mk (square.vertex τ 1 1) := by
  let e := rectangle.exists_of_squares σ ((β_ _ _).hom ≫ τ)
    (square.adjacent_transpose_of_edge_eq (hs.toCofiber_edge.symm.trans ht.edgeFst_zero_edge.symm))
  let p := e.choose
  have hp₁ : rectangle.face 2 ≫ p = σ := e.choose_spec.1
  have hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ := e.choose_spec.2
  have hp := (rectangle.isPushoutSquare_pasting_iff p (hp₁.symm ▸ hs.isPushoutSquare)).1
    (hp₂.symm ▸ (square.isPushoutSquare_swap_iff τ).2 ht.isPushoutSquare)
  have hleft : square.vertex (rectangle.face 1 ≫ p) 0 0 = x := by
    rw [← hs.vertex_zero_zero, ← hp₁, rectangle.vertex_face, rectangle.vertex_face]
    rfl
  have hzero₁ : square.vertex (rectangle.face 1 ≫ p) 0 1 = o := by
    rw [← h₀, ← hp₁, rectangle.vertex_face, rectangle.vertex_face]
    rfl
  have hzero₂ : square.vertex (rectangle.face 1 ≫ p) 1 0 = o := by
    rw [← h₁, ← square.vertex_swap τ 1 0, ← hp₂, rectangle.vertex_face,
      rectangle.vertex_face]
    rfl
  have hright : square.vertex (rectangle.face 1 ≫ p) 1 1 = square.vertex τ 1 1 := by
    rw [← square.vertex_swap τ 1 1, ← hp₂, rectangle.vertex_face, rectangle.vertex_face]
    rfl
  exact eqToIso (by rw [hleft]) ≪≫ HomotopyCategory.suspensionIsoOfIsPushoutSquare ho
    (by rw [square.corners_def, hzero₁, hzero₂]) hp ≪≫ eqToIso (by rw [hright])

end IsCofiberSquare

namespace Edge

variable {C : SSet.{u}} [Quasicategory C] [IsStable C] {x y o : C _⦋0⦌}

/-- The cofibre of the edge from `y` to the chosen cofibre of `f : x ⟶ y` is isomorphic to the
suspension of `x` in the homotopy category of a stable quasicategory. -/
noncomputable def suspensionIsoCofiberToCofiber (f : C.Edge x y) (ho : C.IsZeroVertex o) :
    (HomotopyCategory.suspension ho).obj (HomotopyCategory.mk x) ≅
      HomotopyCategory.mk ((f.toCofiber ho).cofiber ho) := by
  have hs := f.isCofiberSquare_cofiberSquare ho
  have ht := (f.toCofiber ho).isCofiberSquare_cofiberSquare ho
  have he : (f.toCofiber ho).edge = hs.toCofiber.edge :=
    (f.toCofiber_edge ho).trans hs.toCofiber_edge.symm
  have ht' : IsCofiberSquare hs.toCofiber ((f.toCofiber ho).cofiberSquare ho) :=
    ⟨ht.edgeFst_zero_edge.trans he, ht.isZeroVertex, ht.isPushoutSquare⟩
  rw [Edge.cofiber_def]
  exact hs.suspensionIsoOfAdjacentCofiberSquares ht' ho (f.vertex_cofiberSquare_zero_one ho)
    ((f.toCofiber ho).vertex_cofiberSquare_zero_one ho)

end Edge

end SSet
