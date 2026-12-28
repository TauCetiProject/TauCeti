/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting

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
constant in the horizontal direction is both a pushout and a pullback square. Pasting such a square
to the left of a pushout square replaces the edge `f` of the latter by any homotopic edge
(`SSet.IsPushoutSquare.exists_of_homMk_eq`). Pasting a square on an equivalence `e : z ⟶ z'` below
a pushout square replaces the vertex `z` of the latter by `z'`
(`SSet.IsPushoutSquare.exists_of_compStruct`).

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
    edgeFst_edge, ← stdSimplexIso_inv_comp_map_const_comp_coconeIso_hom]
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

/-- The horizontal edges of a square which is constant in the horizontal direction are
equivalences. -/
@[simp]
lemma isEquivalence_edgeFst_snd_comp (e : Δ[1] ⟶ C) (b : Fin 2) :
    (edgeFst (snd Δ[1] Δ[1] ≫ e) b).IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq (edgeFst_snd_comp_edge e b)).2 (Edge.isEquivalence_id _)

/-- A square in a quasicategory which is constant in the horizontal direction is a pushout
square. -/
@[simp]
lemma isPushoutSquare_snd_comp [Quasicategory C] (e : Δ[1] ⟶ C) :
    IsPushoutSquare (snd Δ[1] Δ[1] ≫ e) :=
  (isPushoutSquare_iff_isEquivalence_edgeFst (isEquivalence_edgeFst_snd_comp e 0)).2
    (isEquivalence_edgeFst_snd_comp e 1)

/-- A square in a quasicategory which is constant in the horizontal direction is a pullback
square. -/
@[simp]
lemma isPullbackSquare_snd_comp [Quasicategory C] (e : Δ[1] ⟶ C) :
    IsPullbackSquare (snd Δ[1] Δ[1] ≫ e) :=
  (isPullbackSquare_iff_isEquivalence_edgeFst (isEquivalence_edgeFst_snd_comp e 1)).2
    (isEquivalence_edgeFst_snd_comp e 0)

end SSet.square

namespace SSet.IsPushoutSquare

open HomotopyCategory

variable {C : SSet.{u}} [Quasicategory C]

/-- **Replacement of an edge of a pushout square**: if `f` and `f'` are homotopic, that is, equal in
the homotopy category, a pushout square with the edge `f` from `(0, 0)` to `(1, 0)` can be replaced
by one with the edge `f'` there and with the same two vertical edges. -/
theorem exists_of_homMk_eq {τ : Δ[1] ⊗ Δ[1] ⟶ C} (hτ : IsPushoutSquare τ) {x y : C _⦋0⦌}
    {f f' : C.Edge x y} (hf : (square.edgeFst τ 0).edge = f.edge) (h : homMk f = homMk f') :
    ∃ τ' : Δ[1] ⊗ Δ[1] ⟶ C, IsPushoutSquare τ' ∧ (square.edgeFst τ' 0).edge = f'.edge ∧
      ∀ a, (square.edgeSnd τ' a).edge = (square.edgeSnd τ a).edge := by
  obtain ⟨s⟩ := (homMk_eq_homMk_iff f f').1 h
  -- Paste a degenerate square to the left of `τ`, with the homotopy as the row `0`.
  let σ : Δ[1] ⊗ Δ[1] ⟶ C := snd _ _ ≫ yonedaEquiv.symm (square.edgeSnd τ 0).edge
  have hσ (a : Fin 2) : (square.edgeSnd σ a).edge = (square.edgeSnd τ 0).edge := by simp [σ]
  have hid : (square.edgeFst σ 0).edge = (Edge.id x).edge := by
    have hx : C.δ 1 (square.edgeSnd τ 0).edge = x := by
      rw [Edge.src_eq, ← (square.edgeFst τ 0).src_eq, hf, f.src_eq]
    rw [square.edgeFst_snd_comp_edge, Equiv.apply_symm_apply]
    exact congrArg (fun v ↦ (Edge.id v).edge) hx
  obtain ⟨p, h₂, h₀, hs⟩ := rectangle.exists_of_squares_of_compStruct σ τ (hσ 1) hid hf s
  refine ⟨rectangle.face 1 ≫ p, ?_, ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · exact (rectangle.isPushoutSquare_paste_horiz_iff p
      (h₂ ▸ square.isPushoutSquare_snd_comp _)).1 (h₀ ▸ hτ)
  · rw [rectangle.edgeFst_face_edge, hs, s.d₁]
  · rw [rectangle.edgeSnd_face_one_zero_edge, h₂, hσ]
  · rw [rectangle.edgeSnd_face_one_one_edge, h₀]

/-- **Replacement of a vertex of a pushout square**: let `d : z ⟶ w` be the edge of a pushout square
from `(0, 1)` to `(1, 1)`, and let `d` be a composite of an equivalence `e : z ⟶ z'` and an edge
`k : z' ⟶ w`. The square can be replaced by a pushout square with the edge `k` from `(0, 1)` to
`(1, 1)` and with the same edge from `(0, 0)` to `(1, 0)`. The edge from `(1, 0)` to `(1, 1)` is
replaced by a homotopic one. -/
theorem exists_of_compStruct {τ : Δ[1] ⊗ Δ[1] ⟶ C} (hτ : IsPushoutSquare τ) {y z z' w : C _⦋0⦌}
    {e : C.Edge z z'} {k : C.Edge z' w} {d : C.Edge z w} (s : Edge.CompStruct e k d)
    (he : e.IsEquivalence) (hd : (square.edgeFst τ 1).edge = d.edge) {j : C.Edge y w}
    (hj : (square.edgeSnd τ 1).edge = j.edge) :
    ∃ τ' : Δ[1] ⊗ Δ[1] ⟶ C, IsPushoutSquare τ' ∧
      (square.edgeFst τ' 0).edge = (square.edgeFst τ 0).edge ∧
      (square.edgeFst τ' 1).edge = k.edge ∧
      ∃ j' : C.Edge y w, (square.edgeSnd τ' 1).edge = j'.edge ∧ homMk j' = homMk j := by
  -- Paste to the transpose of `τ` a square on `e` whose opposite edge is the identity of `w`.
  obtain ⟨κ, -, -, h₁, h₂, h₃, h₄⟩ := s.exists_square (.compId d)
  have hκ : IsPushoutSquare κ := (square.isPushoutSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq h₁).2 he)).2
      ((Edge.isEquivalence_iff_of_edge_eq h₄).2 (Edge.isEquivalence_id _))
  obtain ⟨q, hq₂, hq₀⟩ := rectangle.exists_of_squares ((β_ _ _).hom ≫ τ) κ
    ((square.δ_rev_tensorHom_id_comp_eq_iff _ _ 1 0).2
      (by rw [square.edgeSnd_flip_edge, hd, h₃]))
  let j' : C.Edge y w := (square.edgeFst (rectangle.face 1 ≫ q) 1).ofEq
    (by rw [rectangle.vertex_face_one_zero, hq₂, square.vertex_flip,
      ← (square.edgeSnd τ 1).src_eq, hj, j.src_eq])
    (by rw [rectangle.vertex_face_one_one, hq₀, ← (square.edgeSnd κ 1).tgt_eq, h₂, k.tgt_eq])
  refine ⟨(β_ _ _).hom ≫ rectangle.face 1 ≫ q, ?_, ?_, ?_, j', ?_, ?_⟩
  · exact (square.isPushoutSquare_flip_iff _).2 ((rectangle.isPushoutSquare_paste_horiz_iff q
      (hq₂ ▸ (square.isPushoutSquare_flip_iff τ).2 hτ)).1 (hq₀ ▸ hκ))
  · rw [square.edgeFst_flip_edge, rectangle.edgeSnd_face_one_zero_edge, hq₂,
      square.edgeSnd_flip_edge]
  · rw [square.edgeFst_flip_edge, rectangle.edgeSnd_face_one_one_edge, hq₀, h₂]
  · rw [square.edgeSnd_flip_edge]
    rfl
  · rw [← homMk_comp_homMk (rectangle.compStruct q 1 (f := j) (g := .id w) (h := j')
      (by rw [hq₂, square.edgeFst_flip_edge, hj]) (by rw [hq₀, h₄]) rfl), homMk_id,
      Category.comp_id]

end SSet.IsPushoutSquare
