/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Routing a load through a graph to one vertex

A load `m` on the vertices of a finite graph, supported on vertices reachable from a vertex `s`,
can be routed along the edges to `s`: there is an antisymmetric function `f` on the pairs of
adjacent vertices whose net outflow is `m` at every vertex other than `s`. The total load arrives
at `s`, so when the load is balanced the net outflow is `m` everywhere. Each vertex sends its load
along one path, which uses every edge at most once, so no edge carries more than `∑ |m|`.

## Main results

* `SimpleGraph.exists_antisymm_sum_eq`: the bounded routing of a load to one vertex.
-/

public section

namespace SimpleGraph

variable {V R : Type*} [Fintype V] {G : SimpleGraph V}
  [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- A path carries a unit flow from its first to its last vertex. The flow vanishes off the
support of the path, which keeps it bounded by one when an edge is prepended. -/
private theorem Walk.IsPath.exists_antisymm_sum_eq [DecidableEq V] {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) :
    ∃ f : V → V → ℤ, (∀ x y, f y x = -f x y) ∧ (∀ x y, ¬G.Adj x y → f x y = 0) ∧
      (∀ x y, x ∉ p.support → f x y = 0) ∧
      (∀ x, ∑ y, f x y = (if x = u then 1 else 0) - if x = v then 1 else 0) ∧
      ∀ x y, |f x y| ≤ 1 := by
  induction p with
  | nil => exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  | @cons u w v h p ih =>
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨f, hf, hadj, hsupp, hsum, hle⟩ := ih hp.1
    have hu (y : V) : f u y = 0 := hsupp u y hp.2
    have hu' (x : V) : f x u = 0 := by rw [hf u x, hu, neg_zero]
    refine ⟨fun x y ↦ f x y + ((if x = u ∧ y = w then 1 else 0) -
      if x = w ∧ y = u then 1 else 0), fun x y ↦ ?_, fun x y hxy ↦ ?_, fun x y hx ↦ ?_,
      fun x ↦ ?_, fun x y ↦ ?_⟩
    · simp only [hf x y, and_comm (a := y = _)]
      ring
    · have h₁ : ¬(x = u ∧ y = w) := fun ⟨hx, hy⟩ ↦ hxy (hx ▸ hy ▸ h)
      have h₂ : ¬(x = w ∧ y = u) := fun ⟨hx, hy⟩ ↦ hxy (hx ▸ hy ▸ h.symm)
      simp [hadj x y hxy, h₁, h₂]
    · rw [Walk.support_cons, List.mem_cons, not_or] at hx
      have h₂ : x ≠ w := fun h ↦ hx.2 (h ▸ p.start_mem_support)
      simp [hsupp x y hx.2, hx.1, h₂]
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, ite_and]
      by_cases h₁ : x = u <;> by_cases h₂ : x = w <;> simp [h₁, h₂]
    · by_cases h₁ : x = u
      · have h₂ : x ≠ w := h₁ ▸ h.ne
        subst h₁
        simp only [hu, true_and, h₂, false_and]
        split_ifs <;> simp
      by_cases h₂ : y = u
      · subst h₂
        simp only [hu', h₁, false_and, and_true]
        split_ifs <;> simp
      simpa [h₁, h₂] using hle x y

/-- **Routing a load to one vertex.** Let `m` be a load on the vertices of a finite graph which
vanishes at the vertices not reachable from `s`. There is an antisymmetric function `f`, supported
on the edges and bounded by `∑ |m|`, whose net outflow is `m` at every vertex except `s`, where the
total load is absorbed. For a load of total zero the net outflow is `m` at every vertex. -/
theorem exists_antisymm_sum_eq [DecidableEq V] (s : V) (m : V → R)
    (hm : ∀ v, m v ≠ 0 → G.Reachable v s) :
    ∃ f : V → V → R, (∀ u v, f v u = -f u v) ∧ (∀ u v, ¬G.Adj u v → f u v = 0) ∧
      (∀ v, ∑ w, f v w = m v - if v = s then ∑ w, m w else 0) ∧
      ∀ u v, |f u v| ≤ ∑ w, |m w| := by
  have h (x : V) : ∃ f : V → V → R, (∀ u v, f v u = -f u v) ∧ (∀ u v, ¬G.Adj u v → f u v = 0) ∧
      (∀ v, ∑ w, f v w = (if v = x then m x else 0) - if v = s then m x else 0) ∧
      ∀ u v, |f u v| ≤ |m x| := by
    by_cases hx : m x = 0
    · exact ⟨0, by simp, by simp, by simp [hx], by simp⟩
    obtain ⟨p, hp⟩ := (hm x hx).exists_isPath
    obtain ⟨f, hf, hadj, -, hsum, hle⟩ := hp.exists_antisymm_sum_eq
    refine ⟨fun u v ↦ f u v • m x, fun u v ↦ by simp only [hf u v, neg_smul],
      fun u v huv ↦ by simp only [hadj u v huv, zero_smul],
      fun v ↦ by simp only [← Finset.sum_smul, hsum, sub_smul, ite_smul, one_smul, zero_smul],
      fun u v ↦ ?_⟩
    rw [abs_zsmul]
    exact (zsmul_le_zsmul_left (abs_nonneg _) (hle u v)).trans_eq (one_zsmul _)
  choose f hf hadj hsum hle using h
  refine ⟨fun u v ↦ ∑ x, f x u v, fun u v ↦ ?_, fun u v huv ↦ ?_, fun v ↦ ?_, fun u v ↦ ?_⟩
  · simp only [hf _ u v, Finset.sum_neg_distrib]
  · exact Finset.sum_eq_zero fun x _ ↦ hadj x u v huv
  · rw [Finset.sum_comm]
    simp only [hsum, Finset.sum_sub_distrib]
    split_ifs <;> simp
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ hle x u v)

end SimpleGraph
