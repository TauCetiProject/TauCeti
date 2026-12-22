/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Excess
public import Mathlib.Data.Fintype.BigOperators

/-!
# Degrees of an arrow family

The out-degree and in-degree count arrows leaving and entering a vertex of a finite arrow
family. Parallel arrows are counted separately and a loop counts once in each degree. The sum
of either degree function is the total number of arrows; adjoining a loop increases both
degrees at its vertex by one.

The excess of a constant arrow assignment is the in-degree multiple of its value minus the
out-degree multiple. This connects degree balance to conservation of the unused arrows of a walk.

The conventions follow R. P. Stanley, *Topics in Algebraic Combinatorics*, draft of
1 February 2013, Chapter 10, pp. 190–192.
-/

public section

namespace TauCeti

open Finset

universe u v

variable {V : Type u} (Q : V → V → Type v)

section Degrees

variable [Fintype V] [∀ x y, Fintype (Q x y)]

/-- The number of arrows leaving `v`, counting parallel arrows separately and loops once. -/
def outDegree (v : V) : ℕ := Fintype.card (Σ w, Q v w)

/-- The number of arrows entering `v`, counting parallel arrows separately and loops once. -/
def inDegree (v : V) : ℕ := Fintype.card (Σ w, Q w v)

/-- The out-degree counts the arrows with the given source. -/
theorem outDegree_def (v : V) : outDegree Q v = Fintype.card (Σ w, Q v w) := (rfl)

/-- The in-degree counts the arrows with the given target. -/
theorem inDegree_def (v : V) : inDegree Q v = Fintype.card (Σ w, Q w v) := (rfl)

/-- Counting all arrows with source `v` gives the out-degree. -/
@[simp]
theorem card_filter_fst_eq_outDegree [DecidableEq V] (v : V) :
    (univ.filter (fun a : Σ x y, Q x y ↦ a.1 = v)).card = outDegree Q v := by
  rw [← Fintype.card_subtype, outDegree_def]
  exact Fintype.card_congr (Equiv.sigmaSubtype (β := fun x ↦ Σ y, Q x y) v)

/-- Counting all arrows with target `v` gives the in-degree. -/
@[simp]
theorem card_filter_snd_fst_eq_inDegree [DecidableEq V] (v : V) :
    (univ.filter (fun a : Σ x y, Q x y ↦ a.2.1 = v)).card = inDegree Q v := by
  rw [← Fintype.card_subtype, inDegree_def]
  exact Fintype.card_congr
    { toFun := fun ⟨⟨x, y, e⟩, h⟩ ↦ ⟨x, (congrArg (Q x) h).mp e⟩
      invFun := fun a ↦ ⟨⟨a.1, v, a.2⟩, rfl⟩
      left_inv := fun ⟨⟨x, y, e⟩, h⟩ ↦ by cases h; rfl
      right_inv := fun _ ↦ rfl }

/-- The out-degree is the sum of the numbers of arrows to the individual target vertices. -/
theorem outDegree_eq_sum (v : V) : outDegree Q v = ∑ w, Fintype.card (Q v w) :=
  Fintype.card_sigma

/-- The in-degree is the sum of the numbers of arrows from the individual source vertices. -/
theorem inDegree_eq_sum (v : V) : inDegree Q v = ∑ w, Fintype.card (Q w v) :=
  Fintype.card_sigma

/-- Assigning the same value to every arrow gives the in-degree multiple of that value minus
its out-degree multiple as excess. -/
@[simp]
theorem excessAt_const {K : Type*} [AddCommGroup K] (q : K) (v : V) :
    excessAt (fun (x y : V) (_ : Q x y) ↦ q) v = inDegree Q v • q - outDegree Q v • q := by
  simp [excessAt_def, inDegree_eq_sum, outDegree_eq_sum, Finset.sum_nsmul_assoc]

/-- Summing the out-degrees counts every arrow once. -/
theorem sum_outDegree : ∑ v, outDegree Q v = Fintype.card (Σ x y, Q x y) := by
  simp [outDegree_def, Fintype.card_sigma]

/-- Summing the in-degrees counts every arrow once. -/
theorem sum_inDegree : ∑ v, inDegree Q v = Fintype.card (Σ x y, Q x y) := by
  simp only [inDegree_eq_sum, Fintype.card_sigma]
  exact Finset.sum_comm

/-- A vertex has positive out-degree exactly when it is the source of an arrow. -/
theorem outDegree_pos_iff (v : V) : 0 < outDegree Q v ↔ ∃ w, Nonempty (Q v w) := by
  simp only [outDegree_def, Fintype.card_pos_iff, nonempty_sigma]

/-- A vertex has positive in-degree exactly when it is the target of an arrow. -/
theorem inDegree_pos_iff (v : V) : 0 < inDegree Q v ↔ ∃ w, Nonempty (Q w v) := by
  simp only [inDegree_def, Fintype.card_pos_iff, nonempty_sigma]

/-- Adjoining one loop at `a` increases the out-degree at `a` by one and leaves the other
out-degrees unchanged. The right summand supplies precisely the new loop. -/
theorem outDegree_add_loop [DecidableEq V] (a v : V) :
    outDegree (fun x y ↦ Q x y ⊕ PLift (x = a ∧ y = a)) v =
      outDegree Q v + if v = a then 1 else 0 := by
  simp only [outDegree_eq_sum, Fintype.card_sum, Finset.sum_add_distrib]
  congr 1
  by_cases hv : v = a
  · subst v
    simp only [true_and, ite_true]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  · simp [hv]

/-- Adjoining one loop at `a` increases the in-degree at `a` by one and leaves the other
in-degrees unchanged. The right summand supplies precisely the new loop. -/
theorem inDegree_add_loop [DecidableEq V] (a v : V) :
    inDegree (fun x y ↦ Q x y ⊕ PLift (x = a ∧ y = a)) v =
      inDegree Q v + if v = a then 1 else 0 := by
  simp only [inDegree_eq_sum, Fintype.card_sum, Finset.sum_add_distrib]
  congr 1
  by_cases hv : v = a
  · subst v
    simp only [and_true, ite_true]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  · simp [hv]

end Degrees

end TauCeti
