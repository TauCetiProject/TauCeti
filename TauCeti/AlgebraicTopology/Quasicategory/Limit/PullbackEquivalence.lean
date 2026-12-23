/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Pullbacks along equivalences in a quasicategory

Let `q : Λ[2, 2] ⟶ C` be a cospan `x ⟶ z ⟵ y` in a quasicategory whose edge `f : y ⟶ z` is an
equivalence. Then restricting cones over `q` to cones over the vertex `x`, the vertex `0` of
`Λ[2, 2]` (`SSet.horn₂₂.vertex₀`), is a trivial fibration
(`SSet.slice.rlp_map_const_horn₂₂_of_isEquivalence`). Indeed the slice over `q` is the fibre
product of the slices over its two edges over the slice over `z`, and restriction of cones over
`f` to its target is a trivial fibration exactly because `f` is an equivalence; restricting cones
over the edge `x ⟶ z` to its source is a trivial fibration because the inclusion of the source of
`Δ[1]` is left anodyne.

Consequently a cone over `q` is a limit cone exactly when its leg at `x` is an equivalence
(`SSet.slice.isLimit_iff_isEquivalence_edge_of_isEquivalence`), and such a limit cone exists
(`SSet.slice.exists_isLimit_horn₂₂_of_isEquivalence`). For squares: a square whose edge from
`(0, 1)` to `(1, 1)` is an equivalence is a pullback square exactly when the opposite edge, from
`(0, 0)` to `(1, 0)`, is an equivalence (`SSet.square.isPullbackSquare_iff_isEquivalence`), and
every cospan whose edge from `1` to `2` is an equivalence is the cospan of a pullback square
(`SSet.exists_isPullbackSquare_of_isEquivalence`). In other words, pullbacks along equivalences
exist and are equivalences.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.4.3, §1.2.13 and §4.4.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MorphismProperty Simplicial

namespace SSet

variable {C : SSet.{u}} [Quasicategory C]

namespace horn₂₂

/-- The vertex `0` of the cospan `Λ[2, 2]`, the source of its edge from `0` to `2`. -/
noncomputable def vertex₀ : (Λ[2, 2] : SSet.{u}) _⦋0⦌ :=
  yonedaEquiv (stdSimplex.δ 1 ≫ ι₀₂)

/-- The vertex `0` of `Λ[2, 2]` is the source of its edge from `0` to `2`. -/
lemma const_vertex₀ :
    (const vertex₀.{u} : Δ[0] ⟶ (Λ[2, 2] : SSet.{u})) = stdSimplex.δ 1 ≫ ι₀₂ := by
  rw [← yonedaEquiv_symm_zero, vertex₀, Equiv.symm_apply_apply]

end horn₂₂

namespace slice

/-- If the edge `f : y ⟶ z` of a cospan `q : Λ[2, 2] ⟶ C` is an equivalence, restricting cones over
`q` to cones over its other edge `x ⟶ z` is a trivial fibration: it is a base change of the
restriction of cones over `f` to cones over `z`. -/
lemma rlp_map_ι₀₂_of_isEquivalence (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ q))).IsEquivalence) :
    (monomorphisms SSet.{u}).rlp
      (map horn₂₂.ι₀₂ (𝟙 C) (by simp) : slice q ⟶ slice (horn₂₂.ι₀₂ ≫ q)) := by
  refine (monomorphisms SSet.{u}).rlp.of_isPullback (slice.isPullback_horn₂₂ q).flip ?_
  exact (rlp_map_iff_of_eq (stdSimplex.δ 0) (𝟙 C) (by simp) _ _).1
    ((Edge.isEquivalence_iff_rlp_slice_map _).1 hq)

/-- If the edge `f : y ⟶ z` of a cospan `q : Λ[2, 2] ⟶ C` is an equivalence, restricting cones over
`q` to cones over the vertex `x` is a trivial fibration. -/
lemma rlp_map_const_horn₂₂_of_isEquivalence (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ q))).IsEquivalence) {r : Δ[0] ⟶ C}
    (h : const horn₂₂.vertex₀ ≫ q ≫ 𝟙 C = r) :
    (monomorphisms SSet.{u}).rlp (map (const horn₂₂.vertex₀) (𝟙 C) h : slice q ⟶ slice r) := by
  have h' : (stdSimplex.δ 1 ≫ horn₂₂.ι₀₂) ≫ q ≫ 𝟙 C = r := by
    rwa [← horn₂₂.const_vertex₀]
  suffices (monomorphisms SSet.{u}).rlp (map (stdSimplex.δ 1 ≫ horn₂₂.ι₀₂) (𝟙 C) h' :
      slice q ⟶ slice r) by
    convert this using 2
    rw [horn₂₂.const_vertex₀]
  obtain rfl : stdSimplex.δ 1 ≫ horn₂₂.ι₀₂ ≫ q = r := by simpa using h'
  have e : stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0) = stdSimplex.δ 1 :=
    congrArg _ SimplexCategory.δ_one_eq_const.symm
  have H := (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_map_ι₀₂_of_isEquivalence q hq)
    (rlp_map_of_leftAnodyneExtensions (horn₂₂.ι₀₂ ≫ q) (e ▸ leftAnodyneExtensions_zero.{u} 0))
  rw [map_comp] at H
  convert H using 2
  simp

/-- **Limits of cospans along an equivalence.** If the edge `f : y ⟶ z` of a cospan
`q : x ⟶ z ⟵ y` is an equivalence, a cone over `q` is a limit cone exactly when its leg at `x` is an
equivalence. -/
theorem isLimit_iff_isEquivalence_edge_of_isEquivalence (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ q))).IsEquivalence) (c : (slice q) _⦋0⦌) :
    IsLimit q c ↔ (edge c horn₂₂.vertex₀).IsEquivalence := by
  rw [← isLimit_map_const_iff_isEquivalence_edge horn₂₂.vertex₀ rfl, isLimit_iff, isLimit_iff,
    isTerminalVertex_iff_of_rlp_monomorphisms (rlp_map_const_horn₂₂_of_isEquivalence q hq rfl)]

/-- **Pullbacks along an equivalence exist.** A cospan `q : x ⟶ z ⟵ y` whose edge `y ⟶ z` is an
equivalence has a limit cone. -/
theorem exists_isLimit_horn₂₂_of_isEquivalence (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ q))).IsEquivalence) :
    ∃ c, IsLimit q c := by
  have hr : (const horn₂₂.vertex₀ : Δ[0] ⟶ _) ≫ q ≫ 𝟙 C = const (q.app _ horn₂₂.vertex₀) := by
    rw [Category.comp_id, const_comp]
  have hp := rlp_map_const_horn₂₂_of_isEquivalence q hq hr
  obtain ⟨d, hd⟩ := exists_isLimit_const (q.app _ horn₂₂.vertex₀)
  obtain ⟨c, rfl⟩ := app_surjective_of_rlp_monomorphisms hp _ d
  exact ⟨c, (isLimit_iff _).2 ((isTerminalVertex_iff_of_rlp_monomorphisms hp c).1
    ((isLimit_iff _).1 hd))⟩

end slice

namespace square

/-- Maps from `Δ[1]` to `Δ[1] ⊗ Δ[1]` are determined by their two vertices. -/
private lemma hom_ext_stdSimplex_one {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h₀ : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) (h₁ : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g) :
    f = g := by
  have key (a b : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (h₀ : stdSimplex.δ 0 ≫ a = stdSimplex.δ 0 ≫ b)
      (h₁ : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b) : a = b := by
    refine stdSimplex.hom_ext fun y ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    have e : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i) = stdSimplex.δ i.rev := by
      rw [yonedaEquiv_symm_zero]
      exact stdSimplex.const_const_eq_δ_rev i
    rw [← yonedaEquiv.apply_symm_apply (stdSimplex.obj₀Equiv.symm i), ← yonedaEquiv_comp,
      ← yonedaEquiv_comp, e]
    fin_cases i
    · exact congrArg yonedaEquiv h₁
    · exact congrArg yonedaEquiv h₀
  refine CartesianMonoidalCategory.hom_ext _ _ (key _ _ ?_ ?_) (key _ _ ?_ ?_) <;>
    simp only [← Category.assoc, h₀, h₁]

/-- The cone point of the cone of a square, joined to the vertex `0` of the cospan, is the edge of
the square from `(0, 0)` to `(1, 0)`. -/
private lemma stdSimplexIso_inv_comp_map_const_vertex₀_comp_coneIso_hom :
    (join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 Δ[0]) (const horn₂₂.vertex₀) ≫
      coneIso.{u}.hom =
    CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) := by
  have e₀ : (const (stdSimplex.const 1 0 _) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.δ 1 :=
    stdSimplex.const_const_eq_δ_rev 0
  have e₁ : (const (stdSimplex.const 1 1 _) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.δ 0 :=
    stdSimplex.const_const_eq_δ_rev 1
  refine hom_ext_stdSimplex_one ?_ ?_
  · rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc,
      horn₂₂.const_vertex₀, Category.assoc, ι_one_comp_inr_comp_coneIso_hom,
      CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, comp_const,
      comp_const, Category.comp_id, Category.comp_id, e₀, e₁]
  · rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc, Category.id_comp,
      inl_comp_coneIso_hom, CartesianMonoidalCategory.comp_lift, comp_const, Category.comp_id, e₀]

omit [Quasicategory C] in
/-- The leg of the cone of a square `σ` at the vertex `0` of its cospan is the edge of `σ` from
`(0, 0)` to `(1, 0)`. -/
lemma edge_cone_horn₂₂_vertex₀ (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    (slice.edge (cone σ) horn₂₂.vertex₀).edge = (edgeFst σ 0).edge := by
  rw [slice.edge_edge, objEquiv_cone, edgeFst_edge,
    ← stdSimplexIso_inv_comp_map_const_vertex₀_comp_coneIso_hom]
  simp only [Category.assoc]

/-- **Pullback squares along an equivalence.** A square whose edge from `(0, 1)` to `(1, 1)` is an
equivalence is a pullback square exactly when its edge from `(0, 0)` to `(1, 0)` is an
equivalence. -/
theorem isPullbackSquare_iff_isEquivalence (σ : Δ[1] ⊗ Δ[1] ⟶ C)
    (hσ : (edgeFst σ 1).IsEquivalence) :
    IsPullbackSquare σ ↔ (edgeFst σ 0).IsEquivalence := by
  have hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ cospan σ))).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq (by simp [edgeFst_edge])).2 hσ
  rw [isPullbackSquare_iff, slice.isLimit_iff_isEquivalence_edge_of_isEquivalence _ hq,
    Edge.isEquivalence_iff_of_edge_eq (edge_cone_horn₂₂_vertex₀ σ)]

end square

/-- **Pullbacks along an equivalence exist.** Every cospan `q : x ⟶ z ⟵ y` whose edge `y ⟶ z` is an
equivalence is the cospan of a pullback square. -/
theorem exists_isPullbackSquare_of_isEquivalence (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ q))).IsEquivalence) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C, square.cospan σ = q ∧ IsPullbackSquare σ :=
  have ⟨_, hc⟩ := slice.exists_isLimit_horn₂₂_of_isEquivalence q hq
  exists_isPullbackSquare_of_isLimit hc

end SSet
