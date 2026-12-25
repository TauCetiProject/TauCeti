/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

/-!
# Simple graphs with one more vertex

A graph on `Option V` is a graph on `V` together with the set of the vertices of `V` that are
joined to the new vertex `none`. This is the form in which a vertex is deleted from, or added to,
all graphs on a vertex type at once, as in the recursive counts of labelled graphs.

## Main declarations

* `SimpleGraph.optionEquiv`: the graphs on `Option V` are the pairs of a set of vertices of `V`, the
  neighbours of `none`, and a graph on `V`.
* `SimpleGraph.neighborSet_optionEquiv_symm_none`,
  `SimpleGraph.neighborSet_optionEquiv_symm_some_of_mem`,
  `SimpleGraph.neighborSet_optionEquiv_symm_some_of_notMem`: the neighbours of the vertices in the
  graph on `Option V` built from such a pair.
* `SimpleGraph.ncard_neighborSet_optionEquiv_symm_none`,
  `SimpleGraph.ncard_neighborSet_optionEquiv_symm_some`: their numbers.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- A graph on `Option V` amounts to the set of the neighbours of `none` in `V` and the graph it
induces on `V`. -/
def optionEquiv : SimpleGraph (Option V) ≃ Set V × SimpleGraph V where
  toFun G := ({x | G.Adj none (some x)}, G.comap some)
  invFun p :=
    { Adj
        | none, none => False
        | none, some y => y ∈ p.1
        | some x, none => x ∈ p.1
        | some x, some y => p.2.Adj x y
      symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact p.2.symm.symm _ _ h⟩
      loopless := ⟨by rintro (_ | x) h <;> first | exact h | exact p.2.loopless.irrefl x h⟩ }
  left_inv G := by
    ext (_ | x) (_ | y)
    · simp
    · rfl
    · exact G.adj_comm _ _
    · rfl
  right_inv p := rfl

@[simp]
theorem mem_optionEquiv_fst {G : SimpleGraph (Option V)} {x : V} :
    x ∈ (optionEquiv G).1 ↔ G.Adj none (some x) :=
  Iff.rfl

@[simp]
theorem optionEquiv_snd (G : SimpleGraph (Option V)) : (optionEquiv G).2 = G.comap some :=
  (rfl)

/-- A graph on `Option V` is recovered from the neighbours of `none` and the graph it induces on
`V`. This is `Equiv.symm_apply_apply` with the second component in the form that
`SimpleGraph.optionEquiv_snd` gives it. -/
@[simp]
theorem optionEquiv_symm_fst_comap_some (G : SimpleGraph (Option V)) :
    optionEquiv.symm ((optionEquiv G).1, G.comap some) = G :=
  optionEquiv.symm_apply_apply G

@[simp]
theorem optionEquiv_symm_adj_none_some {p : Set V × SimpleGraph V} {x : V} :
    (optionEquiv.symm p).Adj none (some x) ↔ x ∈ p.1 :=
  Iff.rfl

@[simp]
theorem optionEquiv_symm_adj_some_none {p : Set V × SimpleGraph V} {x : V} :
    (optionEquiv.symm p).Adj (some x) none ↔ x ∈ p.1 :=
  Iff.rfl

@[simp]
theorem optionEquiv_symm_adj_some_some {p : Set V × SimpleGraph V} {x y : V} :
    (optionEquiv.symm p).Adj (some x) (some y) ↔ p.2.Adj x y :=
  Iff.rfl

/-- In the graph on `Option V` built from a set `s` and a graph on `V`, the neighbours of the new
vertex `none` are the elements of `s`. -/
@[simp]
theorem neighborSet_optionEquiv_symm_none (p : Set V × SimpleGraph V) :
    (optionEquiv.symm p).neighborSet none = some '' p.1 := by
  ext (_ | x) <;> simp

/-- In the graph on `Option V` built from a set `s` and a graph `G` on `V`, a vertex `x ∈ s` has
the new vertex `none` as a neighbour besides its neighbours in `G`. -/
theorem neighborSet_optionEquiv_symm_some_of_mem {p : Set V × SimpleGraph V} {x : V}
    (hx : x ∈ p.1) :
    (optionEquiv.symm p).neighborSet (some x) = insert none (some '' p.2.neighborSet x) := by
  ext (_ | y) <;> simp [hx]

/-- In the graph on `Option V` built from a set `s` and a graph `G` on `V`, a vertex `x ∉ s` of `V`
has only its neighbours in `G`. -/
theorem neighborSet_optionEquiv_symm_some_of_notMem {p : Set V × SimpleGraph V} {x : V}
    (hx : x ∉ p.1) :
    (optionEquiv.symm p).neighborSet (some x) = some '' p.2.neighborSet x := by
  ext (_ | y) <;> simp [hx]

/-- In the graph on `Option V` built from a set `s` and a graph on `V`, the new vertex `none` has as
many neighbours as `s` has elements. -/
theorem ncard_neighborSet_optionEquiv_symm_none (p : Set V × SimpleGraph V) :
    ((optionEquiv.symm p).neighborSet none).ncard = p.1.ncard := by
  rw [neighborSet_optionEquiv_symm_none, Set.ncard_image_of_injective _ (Option.some_injective V)]

/-- In the graph on `Option V` built from a set `s` and a graph `G` on `V`, a vertex `x` of `V` has
its neighbours in `G`, and the new vertex as a further one if `x ∈ s`. -/
theorem ncard_neighborSet_optionEquiv_symm_some (p : Set V × SimpleGraph V) (x : V)
    [Finite (p.2.neighborSet x)] [Decidable (x ∈ p.1)] :
    ((optionEquiv.symm p).neighborSet (some x)).ncard =
      (p.2.neighborSet x).ncard + if x ∈ p.1 then 1 else 0 := by
  have hi := Set.ncard_image_of_injective (p.2.neighborSet x) (Option.some_injective V)
  split_ifs with hx
  · rw [neighborSet_optionEquiv_symm_some_of_mem hx, Set.ncard_insert_of_notMem (by simp), hi]
  · rw [neighborSet_optionEquiv_symm_some_of_notMem hx, hi, add_zero]

end SimpleGraph
