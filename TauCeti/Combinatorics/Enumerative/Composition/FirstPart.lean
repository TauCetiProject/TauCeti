/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Sums over compositions by their first part

A composition of `n > 0` is a first part `k` with `1 ≤ k ≤ n` followed by a composition of
`n - k`, which is empty when `k = n`. So a sum over the compositions of `n` is a double sum over
the first part and the remaining composition (`Composition.sum_eq_sum_Icc_sum`). This is the form
in which recursions that remove the first part of a composition are summed.
-/

public section

namespace Composition

/-- A sum over the compositions of `n > 0` is a sum over the first part `k` and the composition
of `n - k` formed by the remaining parts. The two summands are compared through the lists of
blocks, so that no cast between `k + (n - k)` and `n` is needed. -/
theorem sum_eq_sum_Icc_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n ≠ 0)
    (f : Composition n → M) (g : ∀ k : ℕ, Composition (n - k) → M)
    (h : ∀ (α : Composition n) (k : ℕ) (β : Composition (n - k)),
      α.blocks = k :: β.blocks → f α = g k β) :
    ∑ α, f α = ∑ k ∈ Finset.Icc 1 n, ∑ β, g k β := by
  rw [Finset.sum_sigma']
  symm
  have hmem {x : Σ k, Composition (n - k)}
      (hx : x ∈ (Finset.Icc 1 n).sigma fun _ ↦ Finset.univ) : 1 ≤ x.1 ∧ x.1 ≤ n := by
    simpa using hx
  refine Finset.sum_bij
    (fun x hx ↦ ⟨x.1 :: x.2.blocks,
      List.forall_mem_cons.2 ⟨(hmem hx).1, fun _ ↦ x.2.blocks_pos⟩ _, by
        rw [List.sum_cons, x.2.blocks_sum, Nat.add_sub_cancel' (hmem hx).2]⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ fun x _ ↦ (h _ x.1 x.2 rfl).symm
  · rintro ⟨k, β⟩ _ ⟨l, γ⟩ _ hkl
    obtain ⟨rfl, hβ⟩ := List.cons.inj (congrArg blocks hkl)
    exact congrArg (Sigma.mk k) (Composition.ext hβ)
  · intro α _
    cases hα : α.blocks with
    | nil => exact absurd (α.blocks_eq_nil.1 hα) hn
    | cons k l =>
      have hsum : k + l.sum = n := by simpa [hα] using α.blocks_sum
      have hpos : ∀ i ∈ k :: l, 0 < i := fun i hi ↦ α.blocks_pos (hα ▸ hi)
      refine ⟨⟨k, l, fun hi ↦ hpos _ (List.mem_cons_of_mem _ hi), by omega⟩, ?_,
        Composition.ext hα.symm⟩
      have := hpos k List.mem_cons_self
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_univ, and_true]
      omega

end Composition
