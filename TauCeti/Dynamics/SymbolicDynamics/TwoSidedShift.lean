/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.PiNat

/-!
# The metric on two-sided sequences

For a discrete alphabet `A`, this file gives the space `ℤ → A` of two-sided sequences the metric
`dist x y = (1/2)^N`, where `N` is the least `|i|` with `x i ≠ y i`. It induces the product
topology. It is the two-sided form of Mathlib's `PiNat.metricSpace`, and like it, it is not
registered as a global instance.

## Main definitions

* `SymbolicDynamics.FullShift.twoSidedMetricSpace`: the metric on `ℤ → A`.

## Main results

* `SymbolicDynamics.FullShift.exists_forall_natAbs_le_mem_of_isOpen`: an open set contains, with
  `x`, every sequence that agrees with `x` at the indices `|i| ≤ m`, for some `m`.
* `SymbolicDynamics.FullShift.isEmbedding_fold`: folding a two-sided sequence at `0` is an
  embedding into the sequences of pairs. The metric is pulled back along it.
* `SymbolicDynamics.FullShift.dist_twoSided_le_iff`: `dist x y ≤ (1/2)^n` exactly when `x` and `y`
  agree at every `i` with `|i| < n`.
* `SymbolicDynamics.FullShift.dist_twoSided_lt_iff`: `dist x y < (1/2)^n` exactly when `x` and `y`
  agree at every `i` with `|i| ≤ n`.
* `SymbolicDynamics.FullShift.exists_dist_twoSided_eq`: for `x ≠ y`, the distance is `(1/2)^N` for
  the least `|i| = N` with `x i ≠ y i`.
-/

public section

open Function Topology

namespace SymbolicDynamics.FullShift

variable {A : Type*} [TopologicalSpace A]

/-- Folding a two-sided sequence at `0` gives a sequence of pairs, `n ↦ (x n, x (-n))`; this is a
topological embedding. -/
theorem isEmbedding_fold :
    IsEmbedding fun (x : ℤ → A) (n : ℕ) ↦ (x n, x (-n)) := by
  let g (y : ℕ → A × A) (i : ℤ) : A := if 0 ≤ i then (y i.natAbs).1 else (y i.natAbs).2
  refine .of_leftInverse (f := g) (fun x ↦ funext fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    (by fun_prop)
  · rcases le_or_gt 0 i with hi | hi
    · simp [g, hi, abs_of_nonneg hi]
    · simp [g, hi.not_ge, abs_of_neg hi]
  · by_cases hi : 0 ≤ i
    · simp only [g, hi, ↓reduceIte]
      fun_prop
    · simp only [g, hi, ↓reduceIte]
      fun_prop

/-- An open set of two-sided sequences contains, with `x`, every sequence that agrees with `x` at
the indices `|i| ≤ m`, for some `m`. -/
theorem exists_forall_natAbs_le_mem_of_isOpen {U : Set (ℤ → A)} (hU : IsOpen U) {x : ℤ → A}
    (hx : x ∈ U) : ∃ m : ℕ, ∀ z : ℤ → A, (∀ i : ℤ, i.natAbs ≤ m → z i = x i) → z ∈ U := by
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU x hx
  exact ⟨I.sup Int.natAbs, fun z hz ↦ hIU fun i hi ↦
    (hz i (Finset.le_sup (f := Int.natAbs) hi)).symm ▸ (hu i hi).2⟩

variable [DiscreteTopology A]

/-- The metric on two-sided sequences over a discrete alphabet: `dist x y = (1/2)^N`, where `N` is
the least `|i|` with `x i ≠ y i`. It induces the product topology. Not registered as a global
instance. -/
@[expose, instance_reducible]
noncomputable def twoSidedMetricSpace : MetricSpace (ℤ → A) :=
  letI := PiNat.metricSpace (E := fun _ : ℕ ↦ A × A)
  IsEmbedding.comapMetricSpace (fun (x : ℤ → A) (n : ℕ) ↦ (x n, x (-n))) isEmbedding_fold

attribute [local instance] twoSidedMetricSpace

/-- The distance of two-sided sequences is Mathlib's distance `PiNat.dist` of the folded sequences.
This holds by definition: pulling back a metric along an embedding only replaces the topology by an
equal one, and leaves the distance unchanged. -/
private theorem dist_twoSided_eq (x y : ℤ → A) :
    dist x y = (PiNat.dist (E := fun _ : ℕ ↦ A × A)).dist (fun k ↦ (x k, x (-k)))
      (fun k ↦ (y k, y (-k))) :=
  rfl

/-- Two sequences are `(1/2)^n`-close exactly when they agree at every `i` with `|i| < n`. -/
theorem dist_twoSided_le_iff {x y : ℤ → A} {n : ℕ} :
    dist x y ≤ (1 / 2) ^ n ↔ ∀ i : ℤ, i.natAbs < n → x i = y i := by
  rw [dist_twoSided_eq, ← PiNat.mem_cylinder_iff_dist_le, PiNat.mem_cylinder_iff]
  simp only [Prod.mk.injEq]
  refine ⟨fun h i hi ↦ ?_, fun h k hk ↦ ⟨h k (by omega), h (-k) (by omega)⟩⟩
  rcases i.natAbs_eq with hi' | hi' <;> rw [hi']
  exacts [(h _ hi).1, (h _ hi).2]

/-- Two different two-sided sequences are at distance `(1/2)^N`, where `N` is the least `|i|` with
`x i ≠ y i`. -/
theorem exists_dist_twoSided_eq {x y : ℤ → A} (h : x ≠ y) :
    ∃ i : ℤ, x i ≠ y i ∧ (∀ j : ℤ, j.natAbs < i.natAbs → x j = y j) ∧
      dist x y = (1 / 2) ^ i.natAbs := by
  have hne := isEmbedding_fold.injective.ne h
  have hdist := PiNat.dist_eq_of_ne hne
  have hN := PiNat.apply_firstDiff_ne hne
  rw [← dist_twoSided_eq] at hdist
  set N := PiNat.firstDiff (fun k : ℕ ↦ (x k, x (-k))) (fun k : ℕ ↦ (y k, y (-k)))
  have hlt := dist_twoSided_le_iff.1 hdist.le
  simp only [ne_eq, Prod.mk.injEq, not_and_or] at hN
  rcases hN with hN | hN
  · exact ⟨N, hN, by simpa using hlt, by simpa using hdist⟩
  · exact ⟨-N, hN, by simpa using hlt, by simpa using hdist⟩

/-- Two sequences are strictly `(1/2)^n`-close exactly when they agree at every `i` with
`|i| ≤ n`. -/
theorem dist_twoSided_lt_iff {x y : ℤ → A} {n : ℕ} :
    dist x y < (1 / 2) ^ n ↔ ∀ i : ℤ, i.natAbs ≤ n → x i = y i := by
  refine ⟨fun h ↦ ?_, fun h ↦ (dist_twoSided_le_iff.2 fun i hi ↦ h i (by omega)).trans_lt
    (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) n.lt_succ_self)⟩
  rcases eq_or_ne x y with rfl | hxy
  · exact fun _ _ ↦ rfl
  obtain ⟨i, -, hlt, hdist⟩ := exists_dist_twoSided_eq hxy
  rw [hdist, pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)] at h
  exact fun j hj ↦ hlt j (by omega)

/-- The metric on two-sided sequences is bounded by `1`. -/
theorem dist_twoSided_le_one (x y : ℤ → A) : dist x y ≤ 1 := by
  simpa using (dist_twoSided_le_iff (x := x) (y := y) (n := 0)).2 fun i hi ↦
    (Nat.not_lt_zero _ hi).elim

end SymbolicDynamics.FullShift
