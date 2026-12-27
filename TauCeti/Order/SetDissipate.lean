/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.SetDissipate

/-!
# Choosing sets with a large finite intersection

Let `m` be a set function which is continuous along increasing sequences of sets, and let `A n` be,
for each `n`, an increasing sequence of sets whose union contains `s`. One can choose a set in each
sequence such that `m` stays above any given `a < m s` on the intersections of `s` with finitely
many chosen sets (`TauCeti.exists_seq_lt_map_inter_dissipate`). This is the selection step of the
proofs of Choquet's capacitability theorem, for topological capacities and for the capacities of an
abstract paving.

## References

* S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*, CRC Press, 1992,
  Theorem 1.34.
* PlanetMath, *proof of Choquet's capacitability theorem*, by user gel,
  https://planetmath.org/proofofchoquetscapacitabilitytheorem

## Provenance

Adapted from the proof of `isCapacitable_of_mem_countableInfClosure_countableSupClosure` in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Choquet/Capacity.lean` by Rémy Degenne, with code by Yongxi Lin.
-/

public section

open Set

namespace TauCeti

/-- Let `m` be a set function which is continuous along increasing sequences of sets. If `s` is
contained in the union of each increasing sequence `A n`, one can choose a set in each sequence such
that `m` exceeds a given `a < m s` on the intersection of `s` with any finite number of the chosen
sets. -/
theorem exists_seq_lt_map_inter_dissipate {α β : Type*} [CompleteLinearOrder β] {m : Set α → β}
    (hm : ∀ f : ℕ → Set α, Monotone f → m (⋃ n, f n) = ⨆ n, m (f n)) {A : ℕ → ℕ → Set α}
    (hA : ∀ n, Monotone (A n)) {s : Set α} (hs : ∀ n, s ⊆ ⋃ j, A n j) {a : β} (ha : a < m s) :
    ∃ k : ℕ → ℕ, ∀ n, a < m (s ∩ dissipate (fun i ↦ A i (k i)) n) := by
  have step n (t : Set α) (ht : t ⊆ s ∧ a < m t) : ∃ j, a < m (t ∩ A n j) := by
    have hat := ht.2
    rw [← inter_eq_left.mpr (ht.1.trans (hs n)), inter_iUnion,
      hm _ fun i j hij ↦ inter_subset_inter_right _ (hA n hij)] at hat
    exact lt_iSup_iff.mp hat
  choose! k hk using step
  -- define recursively `D 0 = s` and `D (n + 1) = D n ∩ A n (k n (D n))`
  let D : ℕ → Set α := fun n ↦ Nat.rec s (fun n D ↦ D ∩ A n (k n D)) n
  have hD n : D n ⊆ s ∧ a < m (D n) := by
    induction n with
    | zero => exact ⟨subset_rfl, ha⟩
    | succ n ih => exact ⟨inter_subset_left.trans ih.1, hk n (D n) ih⟩
  have hD_eq n : D (n + 1) = s ∩ dissipate (fun i ↦ A i (k i (D i))) n := by
    induction n with
    | zero => simp only [dissipate_zero_nat]; rfl
    | succ n ih => rw [dissipate_succ, ← inter_assoc, ← ih]
  exact ⟨fun n ↦ k n (D n), fun n ↦ hD_eq n ▸ (hD (n + 1)).2⟩

end TauCeti
