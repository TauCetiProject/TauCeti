/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.IteratedSlice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout

/-!
# Colimits across a pushout of shapes

Let `K = B ⨿_A D` be a pushout of simplicial sets along a monomorphism `A ⟶ D`, and let
`p : K ⟶ X` be a diagram in a quasicategory. Given colimit cocones `c_B`, `c_D` and `c_A` under the
restrictions of `p` to `B`, `D` and `A`, the restrictions of `c_B` and `c_D` to `A` receive edges
from `c_A`, which form a span of cocones; its cone points form a span in `X`. We show that the
colimits of `p` are the pushouts of this span (HTT, Proposition 4.4.2.2), and dually for limits
(HTT, Remark 4.4.2.3).

The comparison runs through the simplicial set of *compatible cocones*: edges out of `c_B` and
`c_D` together with a cocone under the span of cocones that restricts to them. Both the map gluing a
compatible cocone into a cocone under `p` (through `SSet.coslice.isPullback_map_of_isPushout`) and
the map sending it to a cocone under the span of cone points are trivial fibrations, and trivial
fibrations preserve and reflect initial vertices
(`SSet.isInitialVertex_app_iff_of_rlp_monomorphisms`). The lifting properties follow the join
lifting argument of HTT §4.2.3: cocones under a span with initial source are pairs of cocones
under its targets (`SSet.coslice.rlp_lift_map_horn₂₀`), and restriction along the vertex of a span
is anodyne, so that relative coslice maps along it are trivial fibrations
(`SSet.coslice.rlp_restrictionMap_of_anodyneExtensions`).

## Main definitions

* `SSet.coslice.ComparisonSpan sq p`: cocones `c_B`, `c_D` under the restrictions of `p` together
  with a span of cocones under the restriction to `A` from a vertex to their restrictions.
* `SSet.coslice.ComparisonSpan.pointSpan`: the span of cone points, `Λ[2, 0] ⟶ X`.
* `SSet.coslice.ComparisonSpan.cocones`: the compatible cocones, with the maps
  `SSet.coslice.ComparisonSpan.toCoslice` and `SSet.coslice.ComparisonSpan.toCoslicePointSpan`.
  Its components are `SSet.coslice.ComparisonSpan.toLeft`, `SSet.coslice.ComparisonSpan.toSpan`
  and `SSet.coslice.ComparisonSpan.toRight`; maps into it are built by
  `SSet.coslice.ComparisonSpan.mkHom` and compared by
  `SSet.coslice.ComparisonSpan.cocones_hom_ext`.

## Main results

* `SSet.coslice.ComparisonSpan.rlp_toCoslicePointSpan`,
  `SSet.coslice.ComparisonSpan.rlp_toCoslice`: the two comparison maps are trivial fibrations.
* `SSet.coslice.ComparisonSpan.isColimit_toCoslice_iff`,
  `SSet.coslice.ComparisonSpan.exists_isColimit_iff`: transfer of the universal property in both
  directions: colimits of `p` are pushouts of the span of cone points.
* `SSet.coslice.ComparisonSpan.exists_of_isColimit`: colimit cocones on the pieces extend to a
  comparison span.
* `SSet.coslice.exists_isLimit_iff`: the dual statement for limits.
* `SSet.coslice.exists_isColimit_iff_of_isPushout_boundary`: the case of attaching a simplex along
  its boundary.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.2, Remark 4.4.2.3 and §4.2.3.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial

namespace SSet

open modelCategoryQuillen

namespace coslice

section ShapePushout

variable {A B D K X : SSet.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ K} {b : D ⟶ K}

/-- A *comparison span* for a diagram `p : K ⟶ X` indexed by a pushout `K = B ⨿_A D`: cocones
`c_B` and `c_D` under the restrictions of `p` to `B` and to `D`, and a span `c_A ⟶ c_B|_A`,
`c_A ⟶ c_D|_A` of cocones under the restriction of `p` to `A`. When the three cocones are colimit
cocones, the colimits of `p` are the pushouts of the span of cone points
(`SSet.coslice.ComparisonSpan.exists_isColimit_iff`). -/
structure ComparisonSpan (sq : IsPushout t l r b) (p : K ⟶ X) where
  /-- A cocone under the restriction of `p` to `B`. -/
  coconeLeft : (coslice (r ≫ p)) _⦋0⦌
  /-- A cocone under the restriction of `p` to `D`. -/
  coconeRight : (coslice (b ≫ p)) _⦋0⦌
  /-- A span of cocones under the restriction of `p` to `A`, from its vertex `0` to the
  restrictions of the two cocones. -/
  span : (Λ[2, 0] : SSet.{u}) ⟶ coslice (l ≫ b ≫ p)
  /-- The vertex `1` of the span is the restriction of the cocone on `B`. -/
  span_one : stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ span =
    yonedaEquiv.symm coconeLeft ≫ map t (𝟙 X) (by rw [Category.comp_id, sq.w_assoc])
  /-- The vertex `2` of the span is the restriction of the cocone on `D`. -/
  span_two : stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ span =
    yonedaEquiv.symm coconeRight ≫ map l (𝟙 X) (by rw [Category.comp_id])

namespace ComparisonSpan

variable {sq : IsPushout t l r b} {p : K ⟶ X} (F : ComparisonSpan sq p)

/-- The span of cone points of a comparison span. -/
noncomputable abbrev pointSpan : (Λ[2, 0] : SSet.{u}) ⟶ X :=
  F.span ≫ π (l ≫ b ≫ p)

/-- Restriction of edges out of the cocone on `B` to edges out of the vertex `1` of the span. -/
noncomputable def restrictLeft :
    coslice (yonedaEquiv.symm F.coconeLeft) ⟶ coslice (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ F.span) :=
  map (𝟙 Δ[0]) (map t (𝟙 X) (by rw [Category.comp_id, sq.w_assoc]))
    ((Category.id_comp _).trans F.span_one.symm)

/-- Restriction of edges out of the cocone on `D` to edges out of the vertex `2` of the span. -/
noncomputable def restrictRight :
    coslice (yonedaEquiv.symm F.coconeRight) ⟶ coslice (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ F.span) :=
  map (𝟙 Δ[0]) (map l (𝟙 X) (by rw [Category.comp_id]))
    ((Category.id_comp _).trans F.span_two.symm)

/-- Restriction of cocones under the span to its vertex `1`. -/
noncomputable def restrictOne :
    coslice F.span ⟶ coslice (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ F.span) :=
  map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 _) (by simp)

/-- Restriction of cocones under the span to its vertex `2`. -/
noncomputable def restrictTwo :
    coslice F.span ⟶ coslice (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ F.span) :=
  map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) (𝟙 _) (by simp)

/-- The *compatible cocones* of a comparison span: an edge from `c_B` to a cocone under `p|_B`,
an edge from `c_D` to a cocone under `p|_D`, and a cocone under the span of cocones whose
restrictions to the vertices `1` and `2` are these edges, restricted to `A`. -/
noncomputable abbrev cocones : SSet.{u} :=
  pullback (pullback.snd F.restrictLeft F.restrictOne ≫ F.restrictTwo) F.restrictRight

/-- The edge out of `c_B` of a compatible cocone. -/
noncomputable def toLeft : F.cocones ⟶ coslice (yonedaEquiv.symm F.coconeLeft) :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- The cocone under the span of cocones of a compatible cocone. -/
noncomputable def toSpan : F.cocones ⟶ coslice F.span :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- The edge out of `c_D` of a compatible cocone. -/
noncomputable def toRight : F.cocones ⟶ coslice (yonedaEquiv.symm F.coconeRight) :=
  pullback.snd _ _

private lemma restrictLeft_π : F.restrictLeft ≫ π _ =
    π _ ≫ map t (𝟙 X) (by rw [Category.comp_id, sq.w_assoc]) :=
  map_π _ _ _

private lemma restrictRight_π :
    F.restrictRight ≫ π _ = π _ ≫ map l (𝟙 X) (by rw [Category.comp_id]) :=
  map_π _ _ _

private lemma restrictOne_π : F.restrictOne ≫ π _ = F.restrictTwo ≫ π _ := by
  rw [restrictOne, restrictTwo, map_π, map_π]

/-- The edge out of `c_B` and the cocone under the span of a compatible cocone agree on the
vertex `1`. -/
@[reassoc]
lemma toLeft_restrictLeft : F.toLeft ≫ F.restrictLeft = F.toSpan ≫ F.restrictOne := by
  rw [toLeft, toSpan, Category.assoc, Category.assoc, pullback.condition]

/-- The edge out of `c_D` and the cocone under the span of a compatible cocone agree on the
vertex `2`. -/
@[reassoc]
lemma toRight_restrictRight : F.toRight ≫ F.restrictRight = F.toSpan ≫ F.restrictTwo := by
  rw [toRight, toSpan, Category.assoc, ← pullback.condition]

private lemma toLeft_π : F.toLeft ≫ π _ ≫ map t (𝟙 X) (by rw [Category.comp_id, sq.w_assoc]) =
    F.toSpan ≫ π F.span := by
  rw [← restrictLeft_π, reassoc_of% F.toLeft_restrictLeft, restrictOne, map_π,
    Category.comp_id]

private lemma toRight_π : F.toRight ≫ π _ ≫ map l (𝟙 X) (by rw [Category.comp_id]) =
    F.toSpan ≫ π F.span := by
  rw [← restrictRight_π, reassoc_of% F.toRight_restrictRight, restrictTwo, map_π,
    Category.comp_id]

variable (sq) in
/-- The coslice under a diagram indexed by a pushout is the fibre product of the coslices under its
restrictions. -/
private lemma isPullback (p : K ⟶ X) :
    IsPullback (map r (𝟙 X) rfl : coslice p ⟶ coslice (r ≫ p))
      (map b (𝟙 X) rfl : coslice p ⟶ coslice (b ≫ p))
      (map t (𝟙 X) (by rw [Category.comp_id, sq.w_assoc]))
      (map l (𝟙 X) (by rw [Category.comp_id])) :=
  isPullback_map_of_isPushout sq _ _ _ _

/-- The cocone under `p` of a compatible cocone, glued from its cocones under `p|_B` and
`p|_D`. -/
noncomputable def toCoslice : F.cocones ⟶ coslice p :=
  (isPullback sq p).lift (F.toLeft ≫ π _) (F.toRight ≫ π _) (by
    simp only [Category.assoc, toLeft_π, toRight_π])

/-- The glued cocone of a compatible cocone restricts on `B` to its cocone under `p|_B`. -/
@[reassoc (attr := simp)]
lemma toCoslice_map_left :
    F.toCoslice ≫ map r (𝟙 X) rfl = F.toLeft ≫ π _ :=
  (isPullback sq p).lift_fst _ _ _

/-- The glued cocone of a compatible cocone restricts on `D` to its cocone under `p|_D`. -/
@[reassoc (attr := simp)]
lemma toCoslice_map_right :
    F.toCoslice ≫ map b (𝟙 X) rfl = F.toRight ≫ π _ :=
  (isPullback sq p).lift_snd _ _ _

/-- The cocone under the span of cone points of a compatible cocone. -/
noncomputable def toCoslicePointSpan : F.cocones ⟶ coslice F.pointSpan :=
  F.toSpan ≫ map (𝟙 _) (π _) (by simp [pointSpan])

private lemma coconeLeft_π :
    𝟙 Δ[0] ≫ yonedaEquiv.symm F.coconeLeft ≫ π (r ≫ p) =
      stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ F.span ≫ π (l ≫ b ≫ p) := by
  rw [Category.id_comp, reassoc_of% F.span_one, map_π, Category.comp_id]

private lemma vertex_one_pointSpan :
    (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) ≫ F.pointSpan ≫ 𝟙 X =
      stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ F.span ≫ π (l ≫ b ≫ p) := by
  rw [Category.comp_id, Category.assoc]

/-- Restricting edges out of `c_B` to `A` and then pushing them forward to `X` is pushing them
forward to `X`. -/
private lemma restrictLeft_map_π (h) :
    F.restrictLeft ≫ map (𝟙 Δ[0]) (π (l ≫ b ≫ p)) h = map (𝟙 Δ[0]) (π (r ≫ p)) F.coconeLeft_π :=
  map_comp_map_eq _ _ (Category.id_comp _) (by rw [map_π, Category.comp_id]) _

private lemma restrictOne_map_π (h) :
    F.restrictOne ≫ map (𝟙 Δ[0]) (π (l ≫ b ≫ p)) h =
      map (𝟙 _) (π (l ≫ b ≫ p)) (Category.id_comp _) ≫
        map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 X) F.vertex_one_pointSpan := by
  rw [restrictOne, map_comp, map_comp]
  exact map_eq_map (by simp) (by simp) _ _

/-- The cocone under the span of cone points of a compatible cocone is the image of its cocone
under the span of cocones. -/
lemma toSpan_map_π :
    F.toSpan ≫ map (𝟙 _) (π (l ≫ b ≫ p)) (Category.id_comp _) = F.toCoslicePointSpan := by
  rw [toCoslicePointSpan]

/-- A map to the compatible cocones, from its three components. -/
noncomputable def mkHom {Q : SSet.{u}} (x : Q ⟶ coslice (yonedaEquiv.symm F.coconeLeft))
    (σ : Q ⟶ coslice F.span) (y : Q ⟶ coslice (yonedaEquiv.symm F.coconeRight))
    (h₁ : σ ≫ F.restrictOne = x ≫ F.restrictLeft)
    (h₂ : σ ≫ F.restrictTwo = y ≫ F.restrictRight) :
    Q ⟶ F.cocones :=
  pullback.lift (pullback.lift x σ h₁.symm) y (by rw [pullback.lift_snd_assoc, h₂])

/-- The edge out of `c_B` of `SSet.coslice.ComparisonSpan.mkHom` is its first component. -/
@[reassoc (attr := simp)]
lemma mkHom_toLeft {Q : SSet.{u}} (x σ y h₁ h₂) :
    F.mkHom (Q := Q) x σ y h₁ h₂ ≫ F.toLeft = x := by
  simp [mkHom, toLeft]

/-- The cocone under the span of `SSet.coslice.ComparisonSpan.mkHom` is its second
component. -/
@[reassoc (attr := simp)]
lemma mkHom_toSpan {Q : SSet.{u}} (x σ y h₁ h₂) :
    F.mkHom (Q := Q) x σ y h₁ h₂ ≫ F.toSpan = σ := by
  simp [mkHom, toSpan]

/-- The edge out of `c_D` of `SSet.coslice.ComparisonSpan.mkHom` is its third component. -/
@[reassoc (attr := simp)]
lemma mkHom_toRight {Q : SSet.{u}} (x σ y h₁ h₂) :
    F.mkHom (Q := Q) x σ y h₁ h₂ ≫ F.toRight = y := by
  simp [mkHom, toRight]

/-- Maps to the compatible cocones are determined by their three components. -/
lemma cocones_hom_ext {Q : SSet.{u}} {f g : Q ⟶ F.cocones}
    (h₁ : f ≫ F.toLeft = g ≫ F.toLeft) (h₂ : f ≫ F.toSpan = g ≫ F.toSpan)
    (h₃ : f ≫ F.toRight = g ≫ F.toRight) : f = g :=
  pullback.hom_ext (pullback.hom_ext (by simpa [toLeft] using h₁) (by simpa [toSpan] using h₂))
    (by simpa [toRight] using h₃)

/-- Restriction of cocones under the span of cocones along its vertex `1`, relative to the
projection to `X`, is a trivial fibration: the vertex is anodyne. -/
private lemma rlp_lift_restrictOne [Quasicategory X] :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift F.restrictOne (map (𝟙 _) (π (l ≫ b ≫ p)) (Category.id_comp _))
        (F.restrictOne_map_π (Category.id_comp _)) :
        coslice F.span ⟶ pullback (map (𝟙 Δ[0]) (π (l ≫ b ≫ p)) (Category.id_comp _))
          (map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 X) F.vertex_one_pointSpan)) := by
  have e : (pullback.lift F.restrictOne (map (𝟙 _) (π (l ≫ b ≫ p)) (Category.id_comp _))
      (F.restrictOne_map_π (Category.id_comp _)) :
      coslice F.span ⟶ pullback (map (𝟙 Δ[0]) (π (l ≫ b ≫ p)) (Category.id_comp _))
        (map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 X) F.vertex_one_pointSpan)) =
      restrictionMap (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (π (l ≫ b ≫ p)) F.span :=
    pullback.hom_ext (by rw [pullback.lift_fst, restrictionMap_fst]; rfl)
      (by rw [pullback.lift_snd, restrictionMap_snd])
  rw [e]
  exact rlp_restrictionMap_of_anodyneExtensions anodyneExtensions_horn₂₀_vertex_one _ _

/-- **Transfer of cocones to the span of cone points.** For `p` with values in a quasicategory and
`A ⟶ D` a monomorphism, sending a compatible cocone to the cocone under the span of cone points is
a trivial fibration: it has the right lifting property with respect to all monomorphisms. -/
theorem rlp_toCoslicePointSpan [Quasicategory X] [Mono l] :
    (monomorphisms SSet.{u}).rlp F.toCoslicePointSpan := by
  intro P Q i hi
  have : Mono i := hi
  refine ⟨fun {a β} S ↦ ?_⟩
  -- First extend the edge out of the cone point of `c_B`, as an edge in `X`.
  have hΦ := rlp_map_of_leftFibration (π (r ≫ p)) (yonedaEquiv.symm F.coconeLeft)
    F.coconeLeft_π i hi
  have sq₁ : CommSq (a ≫ F.toLeft) i (map (𝟙 Δ[0]) (π (r ≫ p)) F.coconeLeft_π)
      (β ≫ map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 X) F.vertex_one_pointSpan) := ⟨by
    rw [Category.assoc, ← F.restrictLeft_map_π (Category.id_comp _),
      reassoc_of% F.toLeft_restrictLeft, restrictOne_map_π,
      ← Category.assoc F.toSpan, F.toSpan_map_π, reassoc_of% S.w]⟩
  -- Then extend the cocone under the span of cocones, which is anodyne over its vertex `1`.
  have := F.rlp_lift_restrictOne i hi
  have hc : (sq₁.lift ≫ F.restrictLeft) ≫ map (𝟙 Δ[0]) (π (l ≫ b ≫ p)) (Category.id_comp _) =
      β ≫ map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 X) F.vertex_one_pointSpan := by
    rw [Category.assoc sq₁.lift, F.restrictLeft_map_π, sq₁.fac_right]
  have sq₂ : CommSq (a ≫ F.toSpan) i
      (pullback.lift F.restrictOne (map (𝟙 _) (π (l ≫ b ≫ p)) (Category.id_comp _))
        (F.restrictOne_map_π (Category.id_comp _)))
      (pullback.lift (sq₁.lift ≫ F.restrictLeft) β hc) := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [reassoc_of% sq₁.fac_left, F.toLeft_restrictLeft]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [← S.w, ← toSpan_map_π]⟩
  have hσ₁ : sq₂.lift ≫ F.restrictOne = sq₁.lift ≫ F.restrictLeft := by
    simpa only [Category.assoc, pullback.lift_fst] using
      congrArg (· ≫ pullback.fst _ _) sq₂.fac_right
  have hσ₂ : sq₂.lift ≫ map (𝟙 _) (π (l ≫ b ≫ p)) (Category.id_comp _) = β := by
    simpa only [Category.assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.snd _ _) sq₂.fac_right
  -- Finally extend the edge out of `c_D` along the left fibration of restriction to `A`.
  have : HasLiftingProperty i F.restrictRight :=
    rlp_map_of_leftFibration (map l (𝟙 X) (congrArg (l ≫ ·) (Category.comp_id _)) :
      coslice (b ≫ p) ⟶ coslice (l ≫ b ≫ p))
      (yonedaEquiv.symm F.coconeRight) ((Category.id_comp _).trans F.span_two.symm) i hi
  have sq₃ : CommSq (a ≫ F.toRight) i F.restrictRight (sq₂.lift ≫ F.restrictTwo) := ⟨by
    simp only [Category.assoc, toRight_restrictRight, sq₂.fac_left_assoc]⟩
  exact ⟨⟨{ l := F.mkHom sq₁.lift sq₂.lift sq₃.lift hσ₁ sq₃.fac_right.symm
            fac_left := F.cocones_hom_ext (by simp) (by simp) (by simp)
            fac_right := by simpa [toCoslicePointSpan] using hσ₂ }⟩⟩

/-- **Transfer of colimit cocones to the pushout.** If the cocones `c_B` and `c_D` are colimit
cocones and the vertex `0` of the span of cocones is a colimit cocone, then sending a compatible
cocone to the glued cocone under `p` is a trivial fibration. -/
theorem rlp_toCoslice (hL : coslice.IsColimit (r ≫ p) F.coconeLeft)
    (hR : coslice.IsColimit (b ≫ p) F.coconeRight)
    (hA : coslice.IsColimit (l ≫ b ≫ p) (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ F.span))) :
    (monomorphisms SSet.{u}).rlp F.toCoslice := by
  intro P Q i hi
  have : Mono i := hi
  refine ⟨fun {a β} S ↦ ?_⟩
  rw [isColimit_iff, isInitialVertex_iff_rlp_monomorphisms_π] at hL hR
  have sq₁ : CommSq (a ≫ F.toLeft) i (π _) (β ≫ map r (𝟙 X) rfl) := ⟨by
    rw [Category.assoc, ← toCoslice_map_left, reassoc_of% S.w]⟩
  have := hL i hi
  have sq₂ : CommSq (a ≫ F.toRight) i (π _) (β ≫ map b (𝟙 X) rfl) := ⟨by
    rw [Category.assoc, ← toCoslice_map_right, reassoc_of% S.w]⟩
  have := hR i hi
  have : HasLiftingProperty i (pullback.lift F.restrictOne F.restrictTwo F.restrictOne_π) :=
    rlp_lift_map_horn₂₀ ((isColimit_iff _).1 hA) i hi
  have sq₃ : CommSq (a ≫ F.toSpan) i (pullback.lift F.restrictOne F.restrictTwo F.restrictOne_π)
      (pullback.lift (sq₁.lift ≫ F.restrictLeft) (sq₂.lift ≫ F.restrictRight) (by
        rw [Category.assoc, Category.assoc, restrictLeft_π, restrictRight_π,
          reassoc_of% sq₁.fac_right, reassoc_of% sq₂.fac_right]
        exact β ≫= (isPullback sq p).w)) := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [reassoc_of% sq₁.fac_left, F.toLeft_restrictLeft]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [reassoc_of% sq₂.fac_left, F.toRight_restrictRight]⟩
  have hσ₁ : sq₃.lift ≫ F.restrictOne = sq₁.lift ≫ F.restrictLeft := by
    simpa only [Category.assoc, pullback.lift_fst] using
      congrArg (· ≫ pullback.fst _ _) sq₃.fac_right
  have hσ₂ : sq₃.lift ≫ F.restrictTwo = sq₂.lift ≫ F.restrictRight := by
    simpa only [Category.assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.snd _ _) sq₃.fac_right
  exact ⟨⟨{ l := F.mkHom sq₁.lift sq₃.lift sq₂.lift hσ₁ hσ₂
            fac_left := F.cocones_hom_ext (by simp) (by simp) (by simp)
            fac_right := (isPullback sq p).hom_ext
              (by rw [Category.assoc, toCoslice_map_left, mkHom_toLeft_assoc, sq₁.fac_right])
              (by rw [Category.assoc, toCoslice_map_right, mkHom_toRight_assoc, sq₂.fac_right]) }⟩⟩

section Colimit

variable [Quasicategory X] [Mono l] (hL : coslice.IsColimit (r ≫ p) F.coconeLeft)
  (hR : coslice.IsColimit (b ≫ p) F.coconeRight)
  (hA : coslice.IsColimit (l ≫ b ≫ p) (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ F.span)))
include hL hR hA

/-- **Colimits across a pushout of shapes** (HTT, Proposition 4.4.2.2). When the cocones of a
comparison span are colimit cocones, a compatible cocone is a colimit cocone under `p` exactly when
its cocone under the span of cone points is a pushout. -/
theorem isColimit_toCoslice_iff (w : F.cocones _⦋0⦌) :
    coslice.IsColimit p (F.toCoslice.app _ w) ↔
      coslice.IsColimit F.pointSpan (F.toCoslicePointSpan.app _ w) := by
  rw [isColimit_iff, isColimit_iff,
    isInitialVertex_app_iff_of_rlp_monomorphisms (F.rlp_toCoslice hL hR hA),
    isInitialVertex_app_iff_of_rlp_monomorphisms F.rlp_toCoslicePointSpan]

/-- **Colimits across a pushout of shapes** (HTT, Proposition 4.4.2.2). When the cocones of a
comparison span are colimit cocones, `p` has a colimit exactly when the span of cone points has a
pushout. -/
theorem exists_isColimit_iff :
    (∃ c, coslice.IsColimit p c) ↔ ∃ c, coslice.IsColimit F.pointSpan c := by
  simpa only [isColimit_iff] using
    (exists_isInitialVertex_iff_of_rlp (F.rlp_toCoslice hL hR hA)).symm.trans
      (exists_isInitialVertex_iff_of_rlp F.rlp_toCoslicePointSpan)

end Colimit

variable (sq p) in
/-- Every pair of cocones under the restrictions of `p` to `B` and to `D`, together with a colimit
cocone `c_A` under the restriction to `A`, extends to a comparison span whose vertex `0` is
`c_A`. -/
theorem exists_of_isColimit (cL : (coslice (r ≫ p)) _⦋0⦌) (cR : (coslice (b ≫ p)) _⦋0⦌)
    {cA : (coslice (l ≫ b ≫ p)) _⦋0⦌} (hA : coslice.IsColimit (l ≫ b ≫ p) cA) :
    ∃ F : ComparisonSpan sq p, F.coconeLeft = cL ∧ F.coconeRight = cR ∧
      yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ F.span) = cA := by
  obtain ⟨e₁⟩ := hA.nonempty_edge
    ((map t (𝟙 X) (by rw [Category.comp_id, sq.w_assoc]) :
      coslice (r ≫ p) ⟶ coslice (l ≫ b ≫ p)).app _ cL)
  obtain ⟨e₂⟩ := hA.nonempty_edge
    ((map l (𝟙 X) (by rw [Category.comp_id]) :
      coslice (b ≫ p) ⟶ coslice (l ≫ b ≫ p)).app _ cR)
  have hw : stdSimplex.δ 1 ≫ yonedaEquiv.symm e₁.edge =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm e₂.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e₁.src_eq,
      e₂.src_eq]
  refine ⟨{ coconeLeft := cL
            coconeRight := cR
            span := horn₂₀.isPushout.desc _ _ hw
            span_one := ?_
            span_two := ?_ }, rfl, rfl, ?_⟩
  · rw [horn₂₀.isPushout.inl_desc, stdSimplex.δ_comp_yonedaEquiv_symm, e₁.tgt_eq,
      yonedaEquiv_symm_comp]
  · rw [horn₂₀.isPushout.inr_desc, stdSimplex.δ_comp_yonedaEquiv_symm, e₂.tgt_eq,
      yonedaEquiv_symm_comp]
  · rw [horn₂₀.isPushout.inl_desc, stdSimplex.δ_comp_yonedaEquiv_symm, e₁.src_eq,
      Equiv.apply_symm_apply]

section Map

variable {Y : SSet.{u}} (F : ComparisonSpan sq p) (G : X ⟶ Y)

/-- Push a comparison span for `p : K ⟶ X` forward along a functor `G : X ⟶ Y`. -/
noncomputable def map : ComparisonSpan sq (p ≫ G) where
  coconeLeft := (coslice.map (𝟙 B) G (by simp [Category.assoc]) :
    coslice (r ≫ p) ⟶ coslice (r ≫ p ≫ G)).app _ F.coconeLeft
  coconeRight := (coslice.map (𝟙 D) G (by simp [Category.assoc]) :
    coslice (b ≫ p) ⟶ coslice (b ≫ p ≫ G)).app _ F.coconeRight
  span := F.span ≫ coslice.map (𝟙 A) G (by simp [Category.assoc])
  span_one := by
    rw [reassoc_of% F.span_one, ← yonedaEquiv_symm_comp,
      Category.assoc (yonedaEquiv.symm F.coconeLeft), coslice.map_comp, coslice.map_comp]
    congr 1
  span_two := by
    rw [reassoc_of% F.span_two, ← yonedaEquiv_symm_comp,
      Category.assoc (yonedaEquiv.symm F.coconeRight), coslice.map_comp, coslice.map_comp]
    congr 1

@[simp]
lemma map_coconeLeft :
    (F.map G).coconeLeft =
      (coslice.map (𝟙 B) G (by simp [Category.assoc]) :
        coslice (r ≫ p) ⟶ coslice (r ≫ p ≫ G)).app _ F.coconeLeft := by rfl

@[simp]
lemma map_coconeRight :
    (F.map G).coconeRight =
      (coslice.map (𝟙 D) G (by simp [Category.assoc]) :
        coslice (b ≫ p) ⟶ coslice (b ≫ p ≫ G)).app _ F.coconeRight := by rfl

@[simp]
lemma map_span :
    (F.map G).span = F.span ≫ coslice.map (𝟙 A) G (by simp [Category.assoc]) := by rfl

/-- Postcomposition carries the cocone on the overlap to the mapped overlap cocone. -/
lemma map_coconeOverlap :
    yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ (F.map G).span) =
      (coslice.map (𝟙 A) G (by simp [Category.assoc])).app _
        (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ F.span)) := by
  rw [map_span, ← yonedaEquiv_comp, Category.assoc, Category.assoc]

lemma map_pointSpan : (F.map G).pointSpan = F.pointSpan ≫ G := by
  simp only [ComparisonSpan.map, pointSpan, Category.assoc, coslice.map_π]

private lemma map_comp_eq_map_comp {I J J' L X Y Y' Z : SSet.{u}}
    {p : I ⟶ X} {q : J ⟶ Y} {q' : J' ⟶ Y'} {r : L ⟶ Z}
    {i : J ⟶ I} {j : L ⟶ J} {i' : J' ⟶ I} {j' : L ⟶ J'}
    {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X ⟶ Y'} {b' : Y' ⟶ Z}
    {h : i ≫ p ≫ a = q} {k : j ≫ q ≫ b = r}
    {h' : i' ≫ p ≫ a' = q'} {k' : j' ≫ q' ≫ b' = r}
    (hi : j ≫ i = j' ≫ i') (ha : a ≫ b = a' ≫ b') :
    coslice.map i a h ≫ coslice.map j b k = coslice.map i' a' h' ≫ coslice.map j' b' k' := by
  rw [coslice.map_comp, coslice.map_comp]
  exact coslice.map_eq_map hi ha _ _

private lemma mapCocones_left :
    (F.toLeft ≫ coslice.map (𝟙 Δ[0]) (coslice.map (𝟙 B) G (by simp [Category.assoc])) (by
      rw [Category.id_comp, ComparisonSpan.map, yonedaEquiv_symm_comp])) ≫
      (F.map G).restrictLeft =
    (F.toSpan ≫ coslice.map (𝟙 _) (coslice.map (𝟙 A) G (by simp [Category.assoc])) (by
      rw [Category.id_comp, map_span])) ≫ (F.map G).restrictOne := by
  let gA : coslice (l ≫ b ≫ p) ⟶ coslice (l ≫ b ≫ p ≫ G) :=
    coslice.map (𝟙 A) G (by simp [Category.assoc])
  symm
  trans F.toSpan ≫ F.restrictOne ≫
      coslice.map (𝟙 Δ[0]) gA
        (by rw [Category.id_comp, ComparisonSpan.map, Category.assoc, Category.assoc])
  · rw [Category.assoc F.toSpan, restrictOne, restrictOne]
    congr 1
    exact map_comp_eq_map_comp (by simp) (by simp [gA])
  · rw [← Category.assoc F.toSpan, ← F.toLeft_restrictLeft, Category.assoc F.toLeft,
      Category.assoc F.toLeft, restrictLeft, restrictLeft]
    congr 1
    refine map_comp_eq_map_comp (by simp) ?_
    exact map_comp_eq_map_comp (by simp) (by simp)

private lemma mapCocones_right :
    (F.toRight ≫ coslice.map (𝟙 Δ[0]) (coslice.map (𝟙 D) G (by simp [Category.assoc])) (by
      rw [Category.id_comp, ComparisonSpan.map, yonedaEquiv_symm_comp])) ≫
      (F.map G).restrictRight =
    (F.toSpan ≫ coslice.map (𝟙 _) (coslice.map (𝟙 A) G (by simp [Category.assoc])) (by
      rw [Category.id_comp, map_span])) ≫ (F.map G).restrictTwo := by
  let gA : coslice (l ≫ b ≫ p) ⟶ coslice (l ≫ b ≫ p ≫ G) :=
    coslice.map (𝟙 A) G (by simp [Category.assoc])
  symm
  trans F.toSpan ≫ F.restrictTwo ≫
      coslice.map (𝟙 Δ[0]) gA
        (by rw [Category.id_comp, ComparisonSpan.map, Category.assoc, Category.assoc])
  · rw [Category.assoc F.toSpan, restrictTwo, restrictTwo]
    congr 1
    exact map_comp_eq_map_comp (by simp) (by simp [gA])
  · rw [← Category.assoc F.toSpan, ← F.toRight_restrictRight, Category.assoc F.toRight,
      Category.assoc F.toRight, restrictRight, restrictRight]
    congr 1
    refine map_comp_eq_map_comp (by simp) ?_
    exact map_comp_eq_map_comp (by simp) (by simp)

/-- Push compatible cocones of `F` forward along `G` to compatible cocones of `F.map G`. -/
noncomputable def mapCocones : F.cocones ⟶ (F.map G).cocones :=
  (F.map G).mkHom
    (F.toLeft ≫ coslice.map (𝟙 Δ[0]) (coslice.map (𝟙 B) G (by simp [Category.assoc])) (by
      rw [Category.id_comp, ComparisonSpan.map, yonedaEquiv_symm_comp]))
    (F.toSpan ≫ coslice.map (𝟙 _) (coslice.map (𝟙 A) G (by simp [Category.assoc])) (by
      rw [Category.id_comp, map_span]))
    (F.toRight ≫ coslice.map (𝟙 Δ[0]) (coslice.map (𝟙 D) G (by simp [Category.assoc])) (by
      rw [Category.id_comp, ComparisonSpan.map, yonedaEquiv_symm_comp]))
    (F.mapCocones_left G).symm (F.mapCocones_right G).symm

@[reassoc]
lemma mapCocones_toCoslice :
    F.mapCocones G ≫ (F.map G).toCoslice =
      F.toCoslice ≫ coslice.map (𝟙 K) G (Category.id_comp _) := by
  refine (isPullback sq (p ≫ G)).hom_ext ?_ ?_
  · rw [Category.assoc, toCoslice_map_left, mapCocones, mkHom_toLeft_assoc, Category.assoc,
      coslice.map_π, ← Category.assoc F.toLeft, ← toCoslice_map_left, Category.assoc F.toCoslice,
      Category.assoc F.toCoslice, coslice.map_comp, coslice.map_comp]
    congr 1
  · rw [Category.assoc, toCoslice_map_right, mapCocones, mkHom_toRight_assoc, Category.assoc,
      coslice.map_π, ← Category.assoc F.toRight, ← toCoslice_map_right, Category.assoc F.toCoslice,
      Category.assoc F.toCoslice, coslice.map_comp, coslice.map_comp]
    congr 1

@[reassoc]
lemma mapCocones_toCoslicePointSpan :
    F.mapCocones G ≫ (F.map G).toCoslicePointSpan =
      F.toCoslicePointSpan ≫ coslice.map (𝟙 _) G (by rw [Category.id_comp, map_pointSpan]) := by
  rw [toCoslicePointSpan, toCoslicePointSpan, mapCocones, mkHom_toSpan_assoc,
    Category.assoc F.toSpan, Category.assoc F.toSpan, coslice.map_comp, coslice.map_comp]
  congr 1
  exact coslice.map_eq_map (by simp) (coslice.map_π _ _ _) _ _

end Map

end ComparisonSpan

/-- **Limits across a pushout of shapes**, dual to
`SSet.coslice.ComparisonSpan.exists_isColimit_iff` (HTT, Remark 4.4.2.3). A comparison span of
the opposite diagram `pᵒᵖ` in `Xᵒᵖ`, whose cocones are colimit cocones, consists of limit cones
over the restrictions of `p`; then `p` has a limit exactly when the opposite of its span of cone
points, a cospan in `X`, has a pullback. -/
theorem exists_isLimit_iff (sq : IsPushout t l r b) [Quasicategory X] [Mono l] {p : K ⟶ X}
    (F : ComparisonSpan (opFunctor.{u}.map_isPushout sq) (opFunctor.{u}.map p))
    (hL : coslice.IsColimit _ F.coconeLeft) (hR : coslice.IsColimit _ F.coconeRight)
    (hA : coslice.IsColimit _ (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ F.span))) :
    (∃ c, slice.IsLimit p c) ↔
      ∃ c, slice.IsLimit
        (opFunctor.{u}.map F.pointSpan ≫ opFunctorCompOpFunctorIso.{u}.hom.app X) c := by
  have : Mono (opFunctor.{u}.map l) := Functor.map_mono _ _
  rw [slice.exists_isLimit_iff_of_isIso (q := p) (p := opFunctor.{u}.map (opFunctor.{u}.map p))
      (opFunctorCompOpFunctorIso.{u}.inv.app K) (opFunctorCompOpFunctorIso.{u}.hom.app X)
      ((opFunctorCompOpFunctorIso.{u}.inv.naturality_assoc p _).symm.trans (by simp)),
    ← coslice.exists_isColimit_iff_exists_isLimit_op, F.exists_isColimit_iff hL hR hA,
    coslice.exists_isColimit_iff_exists_isLimit_op,
    slice.exists_isLimit_iff_of_isIso (p := opFunctor.{u}.map F.pointSpan) (𝟙 _)
      (opFunctorCompOpFunctorIso.{u}.hom.app X) (Category.id_comp _)]

/-- **Attaching a simplex.** Let `K` be obtained from `B` by attaching an `n`-simplex along its
boundary, and let `p : K ⟶ X` have colimit cocones `c_B`, `c_Δ` and `c_∂` under its restrictions
to `B`, to `Δ[n]` and to `∂Δ[n]`. Then `c_B` and `c_Δ` belong to a comparison span with source
`c_∂`, and `p` has a colimit exactly when its span of cone points has a pushout. -/
theorem exists_isColimit_iff_of_isPushout_boundary [Quasicategory X] {n : ℕ}
    {f : (∂Δ[n] : SSet.{u}) ⟶ B} {r : B ⟶ K} {b : Δ[n] ⟶ K} (sq : IsPushout f ∂Δ[n].ι r b)
    (p : K ⟶ X) {cB : (coslice (r ≫ p)) _⦋0⦌} {cD : (coslice (b ≫ p)) _⦋0⦌}
    {cA : (coslice (∂Δ[n].ι ≫ b ≫ p)) _⦋0⦌} (hB : coslice.IsColimit _ cB)
    (hD : coslice.IsColimit _ cD) (hA : coslice.IsColimit _ cA) :
    ∃ F : ComparisonSpan sq p, F.coconeLeft = cB ∧ F.coconeRight = cD ∧
      yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ F.span) = cA ∧
      ((∃ c, coslice.IsColimit p c) ↔ ∃ c, coslice.IsColimit F.pointSpan c) := by
  obtain ⟨F, rfl, rfl, hF⟩ := ComparisonSpan.exists_of_isColimit sq p cB cD hA
  exact ⟨F, rfl, rfl, hF, F.exists_isColimit_iff hB hD (hF ▸ hA)⟩

end ShapePushout

end coslice

end SSet
