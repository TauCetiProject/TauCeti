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
lifting argument of HTT §4.2.3: iterated coslices are compared with coslices of joins through
`SSet.coslice.iteratedIso`, and restriction along the vertex of a span is anodyne.

## Main definitions

* `SSet.coslice.ComparisonSpan sq p`: cocones `c_B`, `c_D` under the restrictions of `p` together
  with a span of cocones under the restriction to `A` from a vertex to their restrictions.
* `SSet.coslice.ComparisonSpan.pointSpan`: the span of cone points, `Λ[2, 0] ⟶ X`.
* `SSet.coslice.ComparisonSpan.cocones`: the compatible cocones, with the maps
  `SSet.coslice.ComparisonSpan.toCoslice` and `SSet.coslice.ComparisonSpan.toCoslicePointSpan`.

## Main results

* `SSet.coslice.rlp_restrictionMap_of_anodyneExtensions`: relative coslice maps along anodyne
  extensions are trivial fibrations for left fibrations.
* `SSet.coslice.rlp_lift_map_horn₂₀`: cocones under a span with initial source are pairs of
  cocones under its targets with a common cone point, up to a trivial fibration.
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

variable {A B K L X Y S : SSet.{u}}

/-- For a left fibration `p : X ⟶ S`, an anodyne extension `j : A ⟶ B` and a diagram
`τ : B ⟶ X`, the relative coslice map `X_{τ/} ⟶ X_{j ≫ τ/} ×_{S_{j ≫ τ ≫ p/}} S_{τ ≫ p/}` is a
trivial fibration: the pushout-join of `j` with a monomorphism is left anodyne. -/
lemma rlp_restrictionMap_of_anodyneExtensions {j : A ⟶ B} (hj : anodyneExtensions j)
    (p : X ⟶ S) [LeftFibration p] (τ : B ⟶ X) :
    (monomorphisms SSet.{u}).rlp (restrictionMap j p τ) := by
  intro M N i hi
  have : Mono i := hi
  have hw : join.map (𝟙 A) i ≫ join.map j (𝟙 N) = join.map j (𝟙 M) ≫ join.map (𝟙 B) i := by
    simp [← join.map_comp]
  exact (forall_hasLiftingProperty_restrictionMap_iff_of_isPushout j i p
      (IsPushout.of_hasPushout _ _) (pushout.inl_desc _ _ hw) (pushout.inr_desc _ _ hw)).2
    ((join.leftAnodyneExtensions_of_isPushout hj (IsPushout.of_hasPushout _ _)
      (pushout.inl_desc _ _ hw) (pushout.inr_desc _ _ hw)).hasLiftingProperty p) τ

/-- **Join lifting** (HTT, §4.2.3). Let `p : K ⟶ Y` be a diagram whose cocones form a trivial
fibration over `Y`, such as an initial vertex, and let `c : K ⋆ L ⟶ Y` restrict to `p` on `K` and to
`y` on `L`. Then restricting cocones under `c` to pairs of cocones under `p` and under `y` with the
same cone point is a trivial fibration. -/
lemma rlp_lift_map_inl_map_inr {p : K ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp (π p))
    {y : L ⟶ Y} (c : K.join L ⟶ Y) (hl : join.inl K L ≫ c = p) (hr : join.inr K L ≫ c = y) :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift (map (join.inl K L) (𝟙 Y) (by rw [Category.comp_id, hl]))
        (map (join.inr K L) (𝟙 Y) (by rw [Category.comp_id, hr])) (by rw [map_π, map_π]) :
          coslice c ⟶ pullback (π p) (π y)) := by
  -- Write `c` as the cocone under `p` given by a map `q : L ⟶ Y_{p/}`, so that `y = q ≫ π p`.
  obtain ⟨q, rfl⟩ : ∃ q : L ⟶ coslice p, (homEquiv q).val = c := ⟨homEquiv.symm ⟨c, hl⟩, by simp⟩
  obtain rfl : q ≫ π p = y := by rw [comp_π, hr]
  rw [← cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp (iteratedIso q).hom]
  convert rlp_monomorphisms_lift hp q using 1
  apply pullback.hom_ext
  · simp [iteratedIso_hom_map_inl]
  · simp [iteratedIso_hom_map_inr]

/-- Maps of coslices with equal underlying maps are equal. -/
private lemma map_eq_map {L' K' C D : SSet.{u}} {p : K' ⟶ C} {q : L' ⟶ D} {i i' : L' ⟶ K'}
    {g g' : C ⟶ D} (hi : i = i') (hg : g = g') (h : i ≫ p ≫ g = q) (h' : i' ≫ p ≫ g' = q) :
    map i g h = map i' g' h' := by
  subst hi hg
  rfl

/-- A composite of maps of coslices is the map of coslices induced by any maps equal to the
composites of the underlying maps. -/
private lemma map_comp_map_eq {L' K' M C D E : SSet.{u}} {p : K' ⟶ C} {q : L' ⟶ D} {r : M ⟶ E}
    {i : L' ⟶ K'} {g : C ⟶ D} (h : i ≫ p ≫ g = q) {i' : M ⟶ L'} {g' : D ⟶ E}
    (h' : i' ≫ q ≫ g' = r) {j : M ⟶ K'} {k : C ⟶ E} (hj : i' ≫ i = j) (hk : g ≫ g' = k)
    (hjk : j ≫ p ≫ k = r) :
    map i g h ≫ map i' g' h' = map j k hjk := by
  rw [map_comp]
  exact map_eq_map hj hk _ _

/-- The span `Λ[2, 0]` is the pushout of two copies of `Δ[0] ⋆ Δ[0] ≅ Δ[1]` along their cone
point. -/
private lemma isPushout_horn₂₀_join :
    IsPushout (join.inl (Δ[0] : SSet.{u}) Δ[0]) (join.inl Δ[0] Δ[0])
      ((join.stdSimplexIso 0 0).hom ≫ horn₂₀.ι₀₁) ((join.stdSimplexIso 0 0).hom ≫ horn₂₀.ι₀₂) :=
  horn₂₀.isPushout.of_iso (Iso.refl _) (join.stdSimplexIso 0 0).symm
    (join.stdSimplexIso 0 0).symm (Iso.refl _)
    (by simp [join.δ_one_comp_stdSimplexIso_inv]) (by simp [join.δ_one_comp_stdSimplexIso_inv])
    (by simp) (by simp)

/-- The inclusion of the cone point into `Δ[0] ⋆ Δ[0] ≅ Δ[1]` is the vertex `0`. -/
private lemma inl_stdSimplexIso_hom :
    join.inl (Δ[0] : SSet.{u}) Δ[0] ≫ (join.stdSimplexIso 0 0).hom = stdSimplex.δ 1 := by
  rw [← join.δ_one_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inclusion of the base into `Δ[0] ⋆ Δ[0] ≅ Δ[1]` is the vertex `1`. -/
private lemma inr_stdSimplexIso_hom :
    join.inr (Δ[0] : SSet.{u}) Δ[0] ≫ (join.stdSimplexIso 0 0).hom = stdSimplex.δ 0 := by
  rw [← join.δ_zero_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Lifting through a fibre product.** Let `S = E₁ ×_C E₂`, let `C ⟶ T` be a trivial fibration
and, for `k = 1, 2`, let `E_k ⟶ C ×_T V_k` be a trivial fibration. Then the induced map
`S ⟶ V₁ ×_T V₂` is a trivial fibration. -/
private lemma rlp_lift_of_isPullback {S E₁ E₂ C T V₁ V₂ : SSet.{u}} {σ₁ : S ⟶ E₁} {σ₂ : S ⟶ E₂}
    {m₁ : E₁ ⟶ C} {m₂ : E₂ ⟶ C} (hP : IsPullback σ₁ σ₂ m₁ m₂) {π₀ : C ⟶ T}
    (h₀ : (monomorphisms SSet.{u}).rlp π₀) {n₁ : E₁ ⟶ V₁} {n₂ : E₂ ⟶ V₂} {w₁ : V₁ ⟶ T}
    {w₂ : V₂ ⟶ T} (c₁ : m₁ ≫ π₀ = n₁ ≫ w₁) (c₂ : m₂ ≫ π₀ = n₂ ≫ w₂)
    (h₁ : (monomorphisms SSet.{u}).rlp (pullback.lift m₁ n₁ c₁))
    (h₂ : (monomorphisms SSet.{u}).rlp (pullback.lift m₂ n₂ c₂)) :
    (monomorphisms SSet.{u}).rlp (pullback.lift (σ₁ ≫ n₁) (σ₂ ≫ n₂)
      (by rw [Category.assoc, Category.assoc, ← c₁, ← c₂, hP.w_assoc]) : S ⟶ pullback w₁ w₂) := by
  intro M N i hi
  have := h₀ i hi
  have := h₁ i hi
  have := h₂ i hi
  refine ⟨fun {a b} sq ↦ ⟨⟨?_⟩⟩⟩
  have hb₁ := congrArg (· ≫ pullback.fst _ _) sq.w
  have hb₂ := congrArg (· ≫ pullback.snd _ _) sq.w
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at hb₁ hb₂
  -- First lift the common image in `C`, then the two components.
  have sq₀ : CommSq (a ≫ σ₁ ≫ m₁) i π₀ (b ≫ pullback.fst _ _ ≫ w₁) := ⟨by
    simp only [Category.assoc]
    rw [c₁, reassoc_of% hb₁]⟩
  have sq₁ : CommSq (a ≫ σ₁) i (pullback.lift m₁ n₁ c₁)
      (pullback.lift sq₀.lift (b ≫ pullback.fst _ _) (by rw [sq₀.fac_right, Category.assoc])) :=
    ⟨pullback.hom_ext (by simp) (by simp [hb₁])⟩
  have sq₂ : CommSq (a ≫ σ₂) i (pullback.lift m₂ n₂ c₂)
      (pullback.lift sq₀.lift (b ≫ pullback.snd _ _)
        (by rw [sq₀.fac_right, pullback.condition, Category.assoc])) :=
    ⟨pullback.hom_ext (by simp [hP.w]) (by simp [hb₂])⟩
  have e₁ := congrArg (· ≫ pullback.fst _ _) sq₁.fac_right
  have e₂ := congrArg (· ≫ pullback.fst _ _) sq₂.fac_right
  have e₁' := congrArg (· ≫ pullback.snd _ _) sq₁.fac_right
  have e₂' := congrArg (· ≫ pullback.snd _ _) sq₂.fac_right
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at e₁ e₂ e₁' e₂'
  refine { l := hP.lift sq₁.lift sq₂.lift (e₁.trans e₂.symm), fac_left := ?_, fac_right := ?_ }
  · apply hP.hom_ext
    · rw [Category.assoc, hP.lift_fst, sq₁.fac_left]
    · rw [Category.assoc, hP.lift_snd, sq₂.fac_left]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hP.lift_fst_assoc, e₁']
    · rw [Category.assoc, pullback.lift_snd, hP.lift_snd_assoc, e₂']

/-- **Cocones under a span with an initial source.** Let `s : Λ[2, 0] ⟶ Y` be a span whose source,
the vertex `0`, is an initial vertex of `Y`. Then restricting cocones under `s` to pairs of
cocones under its other two vertices `1` and `2` with the same cone point is a trivial
fibration. -/
theorem rlp_lift_map_horn₂₀ {s : (Λ[2, 0] : SSet.{u}) ⟶ Y}
    (hs : Y.IsInitialVertex (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s))) :
    (monomorphisms SSet.{u}).rlp (pullback.lift
      (map (q := stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 Y) (by simp))
      (map (q := stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) (𝟙 Y) (by simp))
      (by rw [map_π, map_π]) : coslice s ⟶ pullback (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s))
        (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s))) := by
  set x : Δ[0] ⟶ Y := stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s with hx_def
  have hx : (monomorphisms SSet.{u}).rlp (π x) := by
    rwa [isInitialVertex_iff_rlp_monomorphisms_π, Equiv.symm_apply_apply] at hs
  -- The two edges of the span, as maps `c₁ c₂ : Δ[0] ⋆ Δ[0] ⟶ Λ[2, 0]` out of the vertex `0`.
  set c₁ := (join.stdSimplexIso 0 0).hom ≫ horn₂₀.ι₀₁ with hc₁_def
  set c₂ := (join.stdSimplexIso 0 0).hom ≫ horn₂₀.ι₀₂ with hc₂_def
  have hl₁ : join.inl _ _ ≫ c₁ = stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ := by
    rw [hc₁_def, reassoc_of% inl_stdSimplexIso_hom]
  have hl₂ : join.inl _ _ ≫ c₂ = stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ := by
    rw [hc₂_def, reassoc_of% inl_stdSimplexIso_hom, horn₂₀.isPushout.w]
  have hr₁ : join.inr _ _ ≫ c₁ = stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ := by
    rw [hc₁_def, reassoc_of% inr_stdSimplexIso_hom]
  have hr₂ : join.inr _ _ ≫ c₂ = stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ := by
    rw [hc₂_def, reassoc_of% inr_stdSimplexIso_hom]
  -- Cocones under `s` are pairs of cocones under its edges which agree on the vertex `0`, and
  -- cocones under an edge out of the initial vertex `x` are cocones under its target.
  have hP := isPullback_map_of_isPushout isPushout_horn₂₀_join (p := s) (pB := c₁ ≫ s)
    (pD := c₂ ≫ s) (pA := x) (by rw [Category.comp_id]) (by rw [Category.comp_id])
    (by rw [Category.comp_id, reassoc_of% hl₁]) (by rw [Category.comp_id, reassoc_of% hl₂])
  let G₁ : coslice (c₁ ≫ s) ⟶ pullback (π x) (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s)) :=
    pullback.lift (map (join.inl _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hl₁]))
      (map (join.inr _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hr₁]))
      (by rw [map_π, map_π])
  let G₂ : coslice (c₂ ≫ s) ⟶ pullback (π x) (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s)) :=
    pullback.lift (map (join.inl _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hl₂]))
      (map (join.inr _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hr₂]))
      (by rw [map_π, map_π])
  have F₁ : (monomorphisms SSet.{u}).rlp G₁ :=
    rlp_lift_map_inl_map_inr hx (c₁ ≫ s) (by rw [reassoc_of% hl₁]) (by rw [reassoc_of% hr₁])
  have F₂ : (monomorphisms SSet.{u}).rlp G₂ :=
    rlp_lift_map_inl_map_inr hx (c₂ ≫ s) (by rw [reassoc_of% hl₂]) (by rw [reassoc_of% hr₂])
  -- The restrictions of cocones under `s` to the vertices `1` and `2` factor through its edges.
  have f₁ : (map c₁ (𝟙 Y) (by rw [Category.comp_id]) : coslice s ⟶ coslice (c₁ ≫ s)) ≫
      map (join.inr _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hr₁]) =
      map (q := stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 Y) (by simp) :=
    map_comp_map_eq _ _ hr₁ (Category.id_comp _) _
  have f₂ : (map c₂ (𝟙 Y) (by rw [Category.comp_id]) : coslice s ⟶ coslice (c₂ ≫ s)) ≫
      map (join.inr _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hr₂]) =
      map (q := stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) (𝟙 Y) (by simp) :=
    map_comp_map_eq _ _ hr₂ (Category.id_comp _) _
  convert rlp_lift_of_isPullback hP hx ((map_π _ _ _).trans (map_π _ _ _).symm)
    ((map_π _ _ _).trans (map_π _ _ _).symm) F₁ F₂ using 1
  exact pullback.hom_ext (by rw [pullback.lift_fst, pullback.lift_fst, f₁])
    (by rw [pullback.lift_snd, pullback.lift_snd, f₂])

/-- The inclusion of a vertex into `Δ[1]` is anodyne: it is the horn `Λ[1, i]`. -/
private lemma anodyneExtensions_δ (j : Fin 2) :
    anodyneExtensions (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have := horn.isIso_ι_one.{u} j.rev j (by fin_cases j <;> decide)
  rw [← horn.ι_ι j.rev j (by fin_cases j <;> decide)]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
    (anodyneExtensions.horn_ι _)

/-- The inclusion of the vertex `1` into the span `Λ[2, 0]` is anodyne. -/
private lemma anodyneExtensions_vertex_one :
    anodyneExtensions (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ : (Δ[0] : SSet.{u}) ⟶ Λ[2, 0]) :=
  anodyneExtensions.comp_mem _ _ (anodyneExtensions_δ 0)
    (anodyneExtensions.of_isPushout horn₂₀.isPushout (anodyneExtensions_δ 1))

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
private noncomputable def toLeft : F.cocones ⟶ coslice (yonedaEquiv.symm F.coconeLeft) :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- The cocone under the span of cocones of a compatible cocone. -/
private noncomputable def toSpan : F.cocones ⟶ coslice F.span :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- The edge out of `c_D` of a compatible cocone. -/
private noncomputable def toRight : F.cocones ⟶ coslice (yonedaEquiv.symm F.coconeRight) :=
  pullback.snd _ _

private lemma restrictLeft_π : F.restrictLeft ≫ π _ =
    π _ ≫ map t (𝟙 X) (by rw [Category.comp_id, sq.w_assoc]) :=
  map_π _ _ _

private lemma restrictRight_π :
    F.restrictRight ≫ π _ = π _ ≫ map l (𝟙 X) (by rw [Category.comp_id]) :=
  map_π _ _ _

private lemma restrictOne_π : F.restrictOne ≫ π _ = F.restrictTwo ≫ π _ := by
  rw [restrictOne, restrictTwo, map_π, map_π]

private lemma toLeft_restrictLeft : F.toLeft ≫ F.restrictLeft = F.toSpan ≫ F.restrictOne := by
  rw [toLeft, toSpan, Category.assoc, Category.assoc, pullback.condition]

private lemma toRight_restrictRight : F.toRight ≫ F.restrictRight = F.toSpan ≫ F.restrictTwo := by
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

@[reassoc (attr := simp)]
private lemma toCoslice_map_left :
    F.toCoslice ≫ map r (𝟙 X) rfl = F.toLeft ≫ π _ :=
  (isPullback sq p).lift_fst _ _ _

@[reassoc (attr := simp)]
private lemma toCoslice_map_right :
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

private lemma toSpan_map_π :
    F.toSpan ≫ map (𝟙 _) (π (l ≫ b ≫ p)) (Category.id_comp _) = F.toCoslicePointSpan :=
  rfl

/-- A map to the compatible cocones, from its three components. -/
private noncomputable def mkHom {Q : SSet.{u}} (x : Q ⟶ coslice (yonedaEquiv.symm F.coconeLeft))
    (σ : Q ⟶ coslice F.span) (y : Q ⟶ coslice (yonedaEquiv.symm F.coconeRight))
    (h₁ : σ ≫ F.restrictOne = x ≫ F.restrictLeft)
    (h₂ : σ ≫ F.restrictTwo = y ≫ F.restrictRight) :
    Q ⟶ F.cocones :=
  pullback.lift (pullback.lift x σ h₁.symm) y (by rw [pullback.lift_snd_assoc, h₂])

@[reassoc (attr := simp)]
private lemma mkHom_toLeft {Q : SSet.{u}} (x σ y h₁ h₂) :
    F.mkHom (Q := Q) x σ y h₁ h₂ ≫ F.toLeft = x := by
  simp [mkHom, toLeft]

@[reassoc (attr := simp)]
private lemma mkHom_toSpan {Q : SSet.{u}} (x σ y h₁ h₂) :
    F.mkHom (Q := Q) x σ y h₁ h₂ ≫ F.toSpan = σ := by
  simp [mkHom, toSpan]

@[reassoc (attr := simp)]
private lemma mkHom_toRight {Q : SSet.{u}} (x σ y h₁ h₂) :
    F.mkHom (Q := Q) x σ y h₁ h₂ ≫ F.toRight = y := by
  simp [mkHom, toRight]

private lemma cocones_hom_ext {Q : SSet.{u}} {f g : Q ⟶ F.cocones}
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
  exact rlp_restrictionMap_of_anodyneExtensions anodyneExtensions_vertex_one _ _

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

/-- A trivial fibration is surjective on vertices. -/
private lemma exists_app_eq_of_rlp {Y Z : SSet.{u}} {f : Y ⟶ Z}
    (hf : (monomorphisms SSet.{u}).rlp f) (z : Z _⦋0⦌) : ∃ y, f.app _ y = z := by
  have := isSplitEpi_of_rlp_monomorphisms hf
  exact ⟨(section_ f).app _ z, congrArg (fun g ↦ g.app _ z) (IsSplitEpi.id f)⟩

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
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨w, rfl⟩ := exists_app_eq_of_rlp (F.rlp_toCoslice hL hR hA) c
    exact ⟨_, (F.isColimit_toCoslice_iff hL hR hA w).1 hc⟩
  · rintro ⟨c, hc⟩
    obtain ⟨w, rfl⟩ := exists_app_eq_of_rlp F.rlp_toCoslicePointSpan c
    exact ⟨_, (F.isColimit_toCoslice_iff hL hR hA w).2 hc⟩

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
      ((∃ c, coslice.IsColimit p c) ↔ ∃ c, coslice.IsColimit F.pointSpan c) := by
  obtain ⟨F, rfl, rfl, hF⟩ := ComparisonSpan.exists_of_isColimit sq p cB cD hA
  exact ⟨F, rfl, rfl, F.exists_isColimit_iff hB hD (hF ▸ hA)⟩

end ShapePushout

end coslice

end SSet
