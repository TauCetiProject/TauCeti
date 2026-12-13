/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Colourings at a pendant vertex

If `x` has exactly one neighbour `y`, a proper colouring of `G` consists of a proper colouring
of `G.induce {x}ᶜ` and a colour for `x` different from the colour of `y`.

* `SimpleGraph.Coloring.pendantEquiv` gives this equivalence for any colour type.
* `SimpleGraph.natCard_coloring_fin_of_forall_adj_eq` counts colourings with `k` colours:
  the count is `k - 1` times the count for the graph with `x` removed. This is the leaf-removal
  step for counting tree colourings.

The counting argument follows the proof of `IsTree.chromaticPolynomial_eq` in B. Braams,
`lean-ASGT`, file `ASGT/GraphPolynomials/Chromatic.lean`
(<https://github.com/bjbraams/lean-ASGT>), and N. Biggs, *Algebraic Graph Theory*, 2nd ed.,
Cambridge University Press, 1993, p. 65.
-/

public section

namespace SimpleGraph

variable {V α : Type*} {G : SimpleGraph V} {x y : V}

/-- If `y` is the only neighbour of the vertex `x`, then a proper colouring of `G` is a proper
colouring `C` of the graph `G.induce {x}ᶜ` with `x` removed, together with a colour for `x`
other than `C y`. -/
def Coloring.pendantEquiv [DecidableEq V] (hxy : G.Adj x y) (hy : ∀ z, G.Adj x z → z = y) :
    G.Coloring α ≃ Σ C : (G.induce {x}ᶜ).Coloring α, {a : α // a ≠ C ⟨y, hxy.ne'⟩} where
  toFun C := ⟨C.comp (Embedding.induce {x}ᶜ).toHom, C x, C.valid hxy⟩
  invFun s := Coloring.mk (fun w ↦ if h : w = x then (s.2 : α) else s.1 ⟨w, h⟩) fun {v w} hvw ↦ by
    by_cases hv : v = x <;> by_cases hw : w = x
    · exact absurd (hv.trans hw.symm) hvw.ne
    · subst hv
      obtain rfl := hy w hvw
      simpa [hw] using s.2.property
    · subst hw
      obtain rfl := hy v hvw.symm
      simpa [hv] using s.2.property.symm
    · simpa [hv, hw] using s.1.valid (induce_adj.2 hvw : (G.induce {x}ᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩)
  left_inv C := by
    ext w
    by_cases hw : w = x <;> simp [Coloring.mk, hw]
  right_inv s := by
    refine Sigma.subtype_ext ?_ ?_
    · ext w
      simp [Coloring.mk, Set.mem_compl_singleton_iff.1 w.property]
    · simp [Coloring.mk]

/-- The first component of `Coloring.pendantEquiv` is the restriction of the colouring. -/
@[simp]
theorem Coloring.pendantEquiv_apply_fst [DecidableEq V] (hxy : G.Adj x y)
    (hy : ∀ z, G.Adj x z → z = y) (C : G.Coloring α) (w : ({x}ᶜ : Set V)) :
    (Coloring.pendantEquiv hxy hy C).1 w = C w := (rfl)

/-- The second component of `Coloring.pendantEquiv` is the colour of the removed vertex. -/
@[simp]
theorem Coloring.pendantEquiv_apply_snd [DecidableEq V] (hxy : G.Adj x y)
    (hy : ∀ z, G.Adj x z → z = y) (C : G.Coloring α) :
    ((Coloring.pendantEquiv hxy hy C).2 : α) = C x := (rfl)

/-- The colouring built by `Coloring.pendantEquiv` from a colouring of `G.induce {x}ᶜ` and a
colour for `x`. -/
@[simp]
theorem Coloring.pendantEquiv_symm_apply [DecidableEq V] (hxy : G.Adj x y)
    (hy : ∀ z, G.Adj x z → z = y)
    (s : Σ C : (G.induce {x}ᶜ).Coloring α, {a : α // a ≠ C ⟨y, hxy.ne'⟩}) (w : V) :
    (Coloring.pendantEquiv hxy hy).symm s w = if h : w = x then (s.2 : α) else s.1 ⟨w, h⟩ := (rfl)

/-- If `y` is the only neighbour of the vertex `x`, then `G` has `k - 1` times as many proper
colourings with `k` colours as the graph `G.induce {x}ᶜ` with `x` removed. -/
theorem natCard_coloring_fin_of_forall_adj_eq (hxy : G.Adj x y) (hy : ∀ z, G.Adj x z → z = y)
    (k : ℕ) :
    Nat.card (G.Coloring (Fin k)) = Nat.card ((G.induce {x}ᶜ).Coloring (Fin k)) * (k - 1) := by
  classical
  cases k with
  | zero =>
    have : IsEmpty (G.Coloring (Fin 0)) := ⟨fun C ↦ (C x).elim0⟩
    rw [Nat.card_of_isEmpty, Nat.zero_sub, mul_zero]
  | succ n =>
    rw [Nat.card_congr ((Coloring.pendantEquiv hxy hy).trans
      ((Equiv.sigmaCongrRight fun C : (G.induce {x}ᶜ).Coloring (Fin (n + 1)) ↦
        (finSuccAboveEquiv (C ⟨y, hxy.ne'⟩)).symm).trans (Equiv.sigmaEquivProd _ _))),
      Nat.card_prod, Nat.card_fin, Nat.add_sub_cancel]

end SimpleGraph
