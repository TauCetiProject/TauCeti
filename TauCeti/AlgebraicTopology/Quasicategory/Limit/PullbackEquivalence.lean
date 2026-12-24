/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# Pullbacks along equivalences in a quasicategory

Let `q : Λ[2, 2] ⟶ C` be a cospan `x ⟶ z ⟵ y` in a quasicategory whose edge `f : y ⟶ z` is an
equivalence. Then restricting cones over `q` to cones over the vertex `x`, the vertex `0` of
`Λ[2, 2]` (`SSet.horn.const 0 2 0`), is a trivial fibration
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

Dually, a square whose edge from `(0, 0)` to `(1, 0)` is an equivalence is a pushout square exactly
when the opposite edge, from `(0, 1)` to `(1, 1)`, is an equivalence
(`SSet.square.isPushoutSquare_iff_isEquivalence`). In particular a square which is constant in the
first direction is a pushout square (`SSet.square.isPushoutSquare_snd_comp`).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.4.3, §1.2.13 and §4.4.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial

namespace SSet

variable {C : SSet.{u}} [Quasicategory C]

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
    (h : const (horn.const 0 2 0 _) ≫ q ≫ 𝟙 C = r) :
    (monomorphisms SSet.{u}).rlp
      (map (const (horn.const 0 2 0 _)) (𝟙 C) h : slice q ⟶ slice r) := by
  apply (slice.map_mem_iff _ _ h).2
  rw [horn₂₂.const_horn_const_zero]
  have H := (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_map_ι₀₂_of_isEquivalence q hq)
    fun _ _ i hi ↦ have : Mono i := hi
      slice.hasLiftingProperty_map_δ_one (horn₂₂.ι₀₂ ≫ q)
        (p := (stdSimplex.δ 1 ≫ horn₂₂.ι₀₂) ≫ q) (by simp) i
  simpa using H

/-- **Limits of cospans along an equivalence.** If the edge `f : y ⟶ z` of a cospan
`q : x ⟶ z ⟵ y` is an equivalence, a cone over `q` is a limit cone exactly when its leg at `x` is an
equivalence. -/
theorem isLimit_iff_isEquivalence_edge_of_isEquivalence (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ q))).IsEquivalence) (c : (slice q) _⦋0⦌) :
    IsLimit q c ↔ (edge c (horn.const 0 2 0 _)).IsEquivalence := by
  rw [← isLimit_map_const_iff_isEquivalence_edge (K := Λ[2, 2]) (horn.const 0 2 0 _) rfl,
    isLimit_iff, isLimit_iff,
    isTerminalVertex_iff_of_rlp_monomorphisms (rlp_map_const_horn₂₂_of_isEquivalence q hq rfl)]

/-- **Pullbacks along an equivalence exist.** A cospan `q : x ⟶ z ⟵ y` whose edge `y ⟶ z` is an
equivalence has a limit cone. -/
theorem exists_isLimit_horn₂₂_of_isEquivalence (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ q))).IsEquivalence) :
    ∃ c, IsLimit q c := by
  have hr : (const (horn.const 0 2 0 _) : Δ[0] ⟶ _) ≫ q ≫ 𝟙 C =
      const (q.app _ (horn.const 0 2 0 _)) := by
    rw [Category.comp_id, const_comp]
  have hp := rlp_map_const_horn₂₂_of_isEquivalence q hq hr
  obtain ⟨d, hd⟩ := exists_isLimit_const (q.app _ (horn.const 0 2 0 _))
  obtain ⟨c, rfl⟩ := app_surjective_of_rlp_monomorphisms hp _ d
  exact ⟨c, (isLimit_iff _).2 ((isTerminalVertex_iff_of_rlp_monomorphisms hp c).1
    ((isLimit_iff _).1 hd))⟩

end slice

namespace square

/-- **Pullback squares along an equivalence.** A square whose edge from `(0, 1)` to `(1, 1)` is an
equivalence is a pullback square exactly when its edge from `(0, 0)` to `(1, 0)` is an
equivalence. -/
theorem isPullbackSquare_iff_isEquivalence (σ : Δ[1] ⊗ Δ[1] ⟶ C)
    (hσ : (edgeFst σ 1).IsEquivalence) :
    IsPullbackSquare σ ↔ (edgeFst σ 0).IsEquivalence := by
  have hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ cospan σ))).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq (by simp [edgeFst_edge])).2 hσ
  rw [isPullbackSquare_iff, slice.isLimit_iff_isEquivalence_edge_of_isEquivalence _ hq,
    Edge.isEquivalence_iff_of_edge_eq (edge_cone_horn_const_zero σ)]

/-- **Pushout squares along an equivalence.** A square whose edge from `(0, 0)` to `(1, 0)` is an
equivalence is a pushout square exactly when its edge from `(0, 1)` to `(1, 1)` is an
equivalence. -/
theorem isPushoutSquare_iff_isEquivalence (σ : Δ[1] ⊗ Δ[1] ⟶ C)
    (hσ : (edgeFst σ 0).IsEquivalence) :
    IsPushoutSquare σ ↔ (edgeFst σ 1).IsEquivalence := by
  have h (b : Fin 2) :
      (edgeFst ((prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map σ) b).IsEquivalence ↔
        (edgeFst σ b.rev).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq
      (by simp [edgeFst_opIso_inv_comp_opFunctor_map_edge])).trans
        (Edge.isEquivalence_opEquiv_iff _)
  rw [isPushoutSquare_iff_isPullbackSquare_op, isPullbackSquare_iff_isEquivalence _ ((h 1).2 hσ)]
  exact h 0

/-- **A square in a quasicategory which is constant in the first direction is a pushout square.** -/
theorem isPushoutSquare_snd_comp (g : Δ[1] ⟶ C) : IsPushoutSquare (snd Δ[1] Δ[1] ≫ g) := by
  -- The edges in the first direction are degenerate.
  have h (b : Fin 2) : (edgeFst (snd Δ[1] Δ[1] ≫ g) b).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.id (g.app _ (stdSimplex.const 1 b _))) (by
      rw [edgeFst_edge, lift_snd_assoc, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const])).2
      (Edge.isEquivalence_id _)
  exact (isPushoutSquare_iff_isEquivalence _ (h 0)).2 (h 1)

end square

/-- **Pullbacks along an equivalence exist.** Every cospan `q : x ⟶ z ⟵ y` whose edge `y ⟶ z` is an
equivalence is the cospan of a pullback square. -/
theorem exists_isPullbackSquare_of_isEquivalence (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫ q))).IsEquivalence) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C, square.cospan σ = q ∧ IsPullbackSquare σ :=
  have ⟨_, hc⟩ := slice.exists_isLimit_horn₂₂_of_isEquivalence q hq
  exists_isPullbackSquare_of_isLimit hc

end SSet
