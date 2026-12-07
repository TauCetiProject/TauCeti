/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Walks with labelled vertices

`SimpleGraph.Walk.card_toFinset_filterMap_support_le` bounds the number of labels along a walk
when adjacent labelled vertices have equal labels. The bound is used to count components after
vertex deletion.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a b : V}

/-- Along a walk labelled by `f`, if adjacent labelled vertices have equal labels, the distinct
labels number at most the unlabelled visits plus one if the first vertex is labelled. -/
theorem Walk.card_toFinset_filterMap_support_le {C : Type*} [DecidableEq C]
    (p : G.Walk a b) (f : V → Option C)
    (hf : ∀ ⦃u v c d⦄, G.Adj u v → f u = some c → f v = some d → c = d) :
    (p.support.filterMap f).toFinset.card ≤
      p.support.countP (fun v ↦ (f v).isNone) + (if (f a).isNone then 0 else 1) := by
  induction p with
  | @nil u =>
    cases h : f u <;> simp [support_nil, h]
  | @cons u v w huv p ih =>
    rw [support_cons, List.countP_cons]
    cases hu : f u with
    | none =>
      rw [List.filterMap_cons_none hu]
      simp only [Option.isNone_none, ite_true, Nat.add_zero]
      exact ih.trans (Nat.add_le_add_left (by split <;> omega) _)
    | some c =>
      rw [List.filterMap_cons_some hu, List.toFinset_cons]
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, Nat.add_zero]
      cases hv : f v with
      | none =>
        refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
        simpa only [hv, Option.isNone_none, ite_true, Nat.add_zero] using ih
      | some d =>
        have hc : c ∈ (p.support.filterMap f).toFinset := List.mem_toFinset.mpr
          (List.mem_filterMap.mpr ⟨v, p.start_mem_support, hf huv hu hv ▸ hv⟩)
        simpa only [Finset.insert_eq_of_mem hc, hv, Option.isNone_some, Bool.false_eq_true,
          ite_false] using ih

end SimpleGraph
