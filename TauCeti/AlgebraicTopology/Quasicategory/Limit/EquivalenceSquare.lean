/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit

/-!
# Squares with an edge which is an equivalence

Let `τ` be a square in a quasicategory
```
x --f--> y
|        |
v        v
z --g--> w
```
If `f` is an equivalence, then `τ` is a pushout square exactly when `g` is an equivalence
(`SSet.square.isPushoutSquare_iff_isEquivalence_edgeFst`). Dually, if `g` is an equivalence, then
`τ` is a pullback square exactly when `f` is an equivalence
(`SSet.square.isPullbackSquare_iff_isEquivalence_edgeFst`). In particular a square which is
constant in the horizontal direction is both a pushout and a pullback square.

Restricting a cocone under the span of `τ` to the edge from `x` to `z` is a base change of the
restriction from cocones under `f` to objects under `x`, which is a trivial fibration when `f` is
an equivalence. So `τ` is a pushout square exactly when its restriction is a colimit cocone under
the edge from `x` to `z`. The vertex `z` is terminal in the shape `Δ[1]` of this edge, so this
holds exactly when the edge `g` from `z` to the cone point is an equivalence.

## References

* J. Lurie, *Higher Topos Theory*, §4.4.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial MorphismProperty

namespace SSet.square

variable {C : SSet.{u}}

-- The edge from the vertex `(0, 1)` to the cone point, in the cocone presentation of the square.
private lemma coneEdge_comp_coconeIso_hom :
    (join.stdSimplexIso 0 0).inv ≫
      join.map (const (horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)))) (𝟙 _) ≫
        coconeIso.{u}.hom = lift (𝟙 Δ[1]) (const (stdSimplex.const 1 1 _)) := by
  -- A map from `Δ[1]` to the square is determined by its restrictions to the two vertices.
  have key {a b : (Δ[1] : SSet.{u}) ⟶ Δ[1]} (h₁ : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b)
      (h₀ : stdSimplex.δ 0 ≫ a = stdSimplex.δ 0 ≫ b) : a = b := by
    refine yonedaEquiv.injective (congrArg Edge.edge (Subsingleton.elim
      (Edge.mk (yonedaEquiv a) rfl rfl) (Edge.mk (yonedaEquiv b) ?_ ?_)))
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h₁]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h₀]
  suffices ∀ {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}, stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g →
      stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g → f = g by
    apply this
    · rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc, ← const_comp,
        Category.assoc, ι_one_comp_inl_comp_coconeIso_hom]
      simp only [comp_lift, Category.comp_id, comp_const]
      exact congrArg (lift · _) (stdSimplex.const_const_eq_δ_rev 0)
    · rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc, Category.id_comp,
        inr_comp_coconeIso_hom, comp_lift, Category.comp_id, comp_const]
      exact congrArg (lift _ ·) (stdSimplex.const_const_eq_δ_rev 1).symm
  intro f g h₁ h₀
  apply CartesianMonoidalCategory.hom_ext
  · exact key (by simpa using congrArg (· ≫ fst _ _) h₁) (by simpa using congrArg (· ≫ fst _ _) h₀)
  · exact key (by simpa using congrArg (· ≫ snd _ _) h₁) (by simpa using congrArg (· ≫ snd _ _) h₀)

/-- **Pushouts of equivalences**: if the edge of a square in a quasicategory from `(0, 0)` to
`(1, 0)` is an equivalence, the square is a pushout square if and only if the opposite edge, from
`(0, 1)` to `(1, 1)`, is an equivalence. -/
theorem isPushoutSquare_iff_isEquivalence_edgeFst [Quasicategory C] {τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : (edgeFst τ 0).IsEquivalence) :
    IsPushoutSquare τ ↔ (edgeFst τ 1).IsEquivalence := by
  have h₂ : horn₂₀.ι₀₂ ≫ span τ ≫ 𝟙 C = horn₂₀.ι₀₂ ≫ span τ := by rw [Category.comp_id]
  have hu : (monomorphisms SSet.{u}).rlp (coslice.map horn₂₀.ι₀₂ (𝟙 C) h₂) := by
    refine (monomorphisms SSet.{u}).rlp.of_isPullback (coslice.isPullback_map_of_isPushout
      horn₂₀.isPushout (p := span τ) (pA := stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ span τ)
      (pB := horn₂₀.ι₀₁ ≫ span τ) (by simp) h₂ (by simp)
      (by rw [Category.comp_id, horn₂₀.isPushout.w_assoc])) ?_
    have he : yonedaEquiv.symm (edgeFst τ 0).edge = horn₂₀.ι₀₁ ≫ span τ := by
      rw [ι_two_comp_span, edgeFst_edge, Equiv.symm_apply_apply]
    exact (coslice.rlp_map_iff_of_eq _ _ he _ _).1 ((Edge.isEquivalence_iff_rlp_coslice_map _).1 h)
  rw [isPushoutSquare_iff, coslice.isColimit_iff,
    ← isInitialVertex_app_iff_of_rlp_monomorphisms hu, ← coslice.isColimit_iff,
    (stdSimplex.isTerminalVertex_last 1).isColimit_iff_isEquivalence_edge]
  refine Edge.isEquivalence_iff_of_edge_eq ?_
  rw [coslice.edge_map_app, NatTrans.id_app, types_id_apply, coslice.edge_edge, objEquiv_cocone,
    edgeFst_edge, ← coneEdge_comp_coconeIso_hom]
  simp only [Category.assoc]

/-- **Pullbacks of equivalences**: if the edge of a square in a quasicategory from `(0, 1)` to
`(1, 1)` is an equivalence, the square is a pullback square if and only if the opposite edge, from
`(0, 0)` to `(1, 0)`, is an equivalence. -/
theorem isPullbackSquare_iff_isEquivalence_edgeFst [Quasicategory C] {τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : (edgeFst τ 1).IsEquivalence) :
    IsPullbackSquare τ ↔ (edgeFst τ 0).IsEquivalence := by
  have he (b : Fin 2) :
      (edgeFst ((prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map τ) b).IsEquivalence ↔
        (edgeFst τ b.rev).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.opEquiv (edgeFst τ b.rev))
      (by rw [edgeFst_opIso_inv_comp_edge, Edge.opEquiv_edge])).trans
        (Edge.isEquivalence_opEquiv_iff _)
  rw [isPullbackSquare_iff_isPushoutSquare_op,
    isPushoutSquare_iff_isEquivalence_edgeFst ((he 0).2 h)]
  exact he 1

/-- The horizontal edges of a square which is constant in the horizontal direction are the
identities of the vertices of its vertical edge. -/
lemma edgeFst_snd_comp_edge (e : Δ[1] ⟶ C) (b : Fin 2) :
    (edgeFst (snd Δ[1] Δ[1] ≫ e) b).edge = (Edge.id (C.δ b.rev (yonedaEquiv e))).edge := by
  rw [edgeFst_edge, lift_snd_assoc, ← stdSimplex.yonedaEquiv_δ_comp,
    ← stdSimplex.const_const_eq_δ_rev, const_comp, const_comp, yonedaEquiv_const,
    yonedaEquiv_const_one]

/-- The horizontal edges of a square which is constant in the horizontal direction are
equivalences. -/
lemma isEquivalence_edgeFst_snd_comp (e : Δ[1] ⟶ C) (b : Fin 2) :
    (edgeFst (snd Δ[1] Δ[1] ≫ e) b).IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq (edgeFst_snd_comp_edge e b)).2 (Edge.isEquivalence_id _)

/-- A square in a quasicategory which is constant in the horizontal direction is a pushout
square. -/
lemma isPushoutSquare_snd_comp [Quasicategory C] (e : Δ[1] ⟶ C) :
    IsPushoutSquare (snd Δ[1] Δ[1] ≫ e) :=
  (isPushoutSquare_iff_isEquivalence_edgeFst (isEquivalence_edgeFst_snd_comp e 0)).2
    (isEquivalence_edgeFst_snd_comp e 1)

/-- A square in a quasicategory which is constant in the horizontal direction is a pullback
square. -/
lemma isPullbackSquare_snd_comp [Quasicategory C] (e : Δ[1] ⟶ C) :
    IsPullbackSquare (snd Δ[1] Δ[1] ≫ e) :=
  (isPullbackSquare_iff_isEquivalence_edgeFst (isEquivalence_edgeFst_snd_comp e 1)).2
    (isEquivalence_edgeFst_snd_comp e 0)

end SSet.square
