/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.Data.Fin.Basic

/-!
# Meshes and one-step methods

A one-step method for the initial value problem `y' = f (t, y)`, `y t₀ = y₀`, on a real normed
space `E` is given by an *increment function* `Φ : ℝ → E → ℝ → E`, with arguments time, state and
step: one step from `(t, y)` with step `h` leads to `y + h • Φ t y h`. The explicit Euler method
has `Φ t y h = f t y`; Runge–Kutta methods have more elaborate increment functions.

This file sets up the objects of the convergence theory of such methods on a mesh with variable
steps.

* `TauCeti.meshNode t₀ h n = t₀ + h 0 + ⋯ + h (n - 1)`: the nodes of the mesh with first node
  `t₀` and steps `h : ℕ → ℝ`.
* `TauCeti.oneStepSeq Φ t₀ h y₀`: the numerical solution, `Y 0 = y₀` and
  `Y (n + 1) = Y n + h n • Φ (t_n) (Y n) (h n)`.
* `TauCeti.oneStepDefect Φ y t h = y (t + h) - y t - h • Φ t (y t) h`: the defect of a curve `y`
  under one step of the method. The local truncation error of the literature is the defect
  divided by `h`; the defect needs no division and vanishes at `h = 0`.

The definitions allow steps of any sign; the stability and convergence theorems assume
nonnegative steps.

## Main results

* `TauCeti.monotoneOn_meshNode`: with nonnegative steps the nodes are nondecreasing.
* `TauCeti.exists_mem_Icc_meshNode`, `TauCeti.exists_continuousOn_eqOn_meshNode`: the intervals of
  a mesh with `N > 0` steps cover `[t₀, t_N]`, and on a mesh with nonnegative steps, curves
  continuous on the intervals and agreeing at the nodes glue to a continuous curve.
* `TauCeti.oneStepDefect_meshNode`: inserting the values `y (t_n)` of a curve into one step of
  the method leaves exactly the defect of `y`.
* `TauCeti.sub_oneStepSeq_eq_add_sum_oneStepDefect`: for an increment function that does not depend
  on the state at the nodes, the global error is the initial error plus the sum of the defects.
* `TauCeti.meshNode_congr`, `TauCeti.oneStepSeq_congr`: the `n`-th node and the `n`-th value of
  the numerical solution depend only on the first `n` steps.
* `TauCeti.continuous_oneStepSeq`: for a jointly continuous increment function, the `n`-th value
  of the numerical solution is jointly continuous in the initial value and the steps.
* `TauCeti.continuous_oneStepSeq_of_continuous`: for an increment function continuous in the
  state, the `n`-th value of the numerical solution is continuous in the initial value.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 2.
-/

public section

open Finset

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Meshes -/

/-- The `n`-th node `t₀ + h 0 + ⋯ + h (n - 1)` of the mesh with first node `t₀` and steps `h`. -/
def meshNode (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) : ℝ := t₀ + ∑ i ∈ range n, h i

theorem meshNode_def (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    meshNode t₀ h n = t₀ + ∑ i ∈ range n, h i := (rfl)

/-- The signed displacement from the first node to the `n`-th node is the sum of the first `n`
steps, which may have any sign. -/
theorem meshNode_sub_self (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    meshNode t₀ h n - t₀ = ∑ i ∈ range n, h i := by
  rw [meshNode_def, add_sub_cancel_left]

@[simp]
theorem meshNode_zero (t₀ : ℝ) (h : ℕ → ℝ) : meshNode t₀ h 0 = t₀ := by
  simp [meshNode_def]

@[simp]
theorem meshNode_succ (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    meshNode t₀ h (n + 1) = meshNode t₀ h n + h n := by
  simp [meshNode_def, sum_range_succ, add_assoc]

/-- For a nonnegative step, the length of the part of `[t_k, t_(k+1)]` to the left of `t` is
`min t t_(k+1) - min t t_k`. -/
theorem min_max_sub_meshNode_eq {t₀ t : ℝ} {h : ℕ → ℝ} {k : ℕ} (hk : 0 ≤ h k) :
    min (max (t - meshNode t₀ h k) 0) (h k) =
      min t (meshNode t₀ h (k + 1)) - min t (meshNode t₀ h k) := by
  rw [meshNode_succ]
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- The nodes of a uniform mesh with step `η` are `t₀ + n η`. -/
@[simp]
theorem meshNode_const (t₀ η : ℝ) (n : ℕ) : meshNode t₀ (fun _ ↦ η) n = t₀ + n * η := by
  simp [meshNode_def]

/-- The `n`-th node depends only on the first `n` steps `h 0, …, h (n - 1)`. -/
theorem meshNode_congr {t₀ : ℝ} {h h' : ℕ → ℝ} {n : ℕ} (hh : ∀ i < n, h i = h' i) :
    meshNode t₀ h n = meshNode t₀ h' n := by
  simp only [meshNode_def]
  congr 1
  exact sum_congr rfl fun i hi ↦ hh i (mem_range.1 hi)

/-- If the first `N` steps are nonnegative, the nodes are nondecreasing up to index `N`. -/
theorem monotoneOn_meshNode {t₀ : ℝ} {h : ℕ → ℝ} {N : ℕ} (hh : ∀ n < N, 0 ≤ h n) :
    MonotoneOn (meshNode t₀ h) (Set.Iic N) := by
  intro m _ n hn hmn
  simp only [meshNode_def, add_le_add_iff_left]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hmn) fun i hi _ ↦
    hh i ((mem_range.1 hi).trans_le hn)

/-- If the first `N` steps are nonnegative, the nodes up to index `N` lie to the right of the
first node. -/
theorem self_le_meshNode {t₀ : ℝ} {h : ℕ → ℝ} {N n : ℕ} (hh : ∀ n < N, 0 ≤ h n)
    (hn : n ≤ N) : t₀ ≤ meshNode t₀ h n := by
  simpa using monotoneOn_meshNode hh (Set.mem_Iic.2 (Nat.zero_le N)) hn (Nat.zero_le n)

/-- A node of a mesh with nonnegative steps is at most every later node up to `N`. -/
theorem meshNode_le_meshNode_of_le {t₀ : ℝ} {h : ℕ → ℝ} {N n : ℕ}
    (hh : ∀ k < N, 0 ≤ h k) (hn : n ≤ N) : meshNode t₀ h n ≤ meshNode t₀ h N :=
  monotoneOn_meshNode hh hn (Set.mem_Iic.2 le_rfl) hn

/-- If a mesh has nonnegative steps and ends by `c`, all its nodes lie in `[t₀, c]`. -/
theorem meshNode_mem_Icc {t₀ c : ℝ} {h : ℕ → ℝ} {N n : ℕ} (hh : ∀ k < N, 0 ≤ h k)
    (hN : meshNode t₀ h N ≤ c) (hn : n ≤ N) : meshNode t₀ h n ∈ Set.Icc t₀ c :=
  ⟨self_le_meshNode hh hn, (meshNode_le_meshNode_of_le hh hn).trans hN⟩

/-- Every time `t ∈ [t₀, t_N]` of a mesh with `N > 0` steps lies in one of its intervals
`[t_n, t_(n+1)]` with `n < N`. -/
theorem exists_mem_Icc_meshNode {t₀ t : ℝ} {h : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (ht : t ∈ Set.Icc t₀ (meshNode t₀ h N)) :
    ∃ n < N, t ∈ Set.Icc (meshNode t₀ h n) (meshNode t₀ h (n + 1)) := by
  obtain ⟨i, hi⟩ := exists_mem_Icc_castSucc_succ (fun i : Fin (N + 1) ↦ meshNode t₀ h i)
    hN.ne' (by simpa [meshNode_zero] using ht)
  exact ⟨i, i.isLt, by simpa using hi⟩

/-- If the steps are bounded by `δ ≥ 0`, every time `t ∈ [t₀, t_N]` lies at most `δ` to the right
of some node `t_n` with `n ≤ N`. -/
theorem exists_meshNode_le_sub_le {t₀ δ t : ℝ} {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, h k ≤ δ)
    (hδ : 0 ≤ δ) (ht : t ∈ Set.Icc t₀ (meshNode t₀ h N)) :
    ∃ n ≤ N, meshNode t₀ h n ≤ t ∧ t - meshNode t₀ h n ≤ δ := by
  rcases N.eq_zero_or_pos with rfl | hN
  · rw [meshNode_zero] at ht
    exact ⟨0, le_rfl, (meshNode_zero t₀ h).symm ▸ ht.1, by rw [meshNode_zero]; linarith [ht.2]⟩
  obtain ⟨n, hn, htn⟩ := exists_mem_Icc_meshNode hN ht
  refine ⟨n, hn.le, htn.1, ?_⟩
  have := htn.2
  rw [meshNode_succ] at this
  linarith [hh n hn]

/-- **Gluing along a mesh.** Curves `U n` continuous on the intervals `[t_n, t_(n+1)]` of a mesh
with nonnegative steps, consecutive ones agreeing at their common node, glue to a curve that is
continuous on `[t₀, t_N]` and equal to `U n` on each interval. -/
theorem exists_continuousOn_eqOn_meshNode {X : Type*} [TopologicalSpace X] {t₀ : ℝ}
    {h : ℕ → ℝ} {N : ℕ} {U : ℕ → ℝ → X} (hh : ∀ n < N, 0 ≤ h n)
    (hU : ∀ n < N, ContinuousOn (U n) (Set.Icc (meshNode t₀ h n) (meshNode t₀ h (n + 1))))
    (hjoin : ∀ n, n + 1 < N → U (n + 1) (meshNode t₀ h (n + 1)) = U n (meshNode t₀ h (n + 1))) :
    ∃ V : ℝ → X, ContinuousOn V (Set.Icc t₀ (meshNode t₀ h N)) ∧
      ∀ n < N, Set.EqOn V (U n) (Set.Icc (meshNode t₀ h n) (meshNode t₀ h (n + 1))) := by
  -- At `t`, use the curve of the last left node at most `t`.
  let k : ℝ → ℕ := fun t ↦ Nat.findGreatest (fun n : ℕ ↦ meshNode t₀ h n ≤ t) (N - 1)
  have hmono := monotoneOn_meshNode (t₀ := t₀) hh
  have heq : ∀ n < N, Set.EqOn (fun t ↦ U (k t) t) (U n)
      (Set.Icc (meshNode t₀ h n) (meshNode t₀ h (n + 1))) := by
    intro n hn t ht
    have hnk : n ≤ k t := Nat.le_findGreatest (by omega) ht.1
    have hkN : k t ≤ N - 1 := Nat.findGreatest_le _
    have hkt : meshNode t₀ h (k t) ≤ t :=
      Nat.findGreatest_spec (P := fun n : ℕ ↦ meshNode t₀ h n ≤ t) (by omega) ht.1
    -- Between `n + 1` and `k t` all nodes equal `t`, so the curves agree at `t` by `hjoin`.
    have hchain : ∀ i, n + i ≤ k t → U (n + i) t = U n t := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have hnode : meshNode t₀ h (n + i + 1) = t := by
          refine le_antisymm ((hmono (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega))
            hi).trans hkt) ((ht.2).trans (hmono (Set.mem_Iic.2 (by omega))
            (Set.mem_Iic.2 (by omega)) (by omega)))
        rw [← add_assoc, ← ih (by omega), ← hnode, hjoin _ (by omega)]
    simpa [Nat.add_sub_cancel' hnk] using hchain (k t - n) (by omega)
  refine ⟨fun t ↦ U (k t) t, ?_, heq⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · simp only [meshNode_zero, Set.Icc_self]
    exact continuousOn_singleton _ _
  -- The finitely many closed intervals of the mesh cover `[t₀, t_N]`.
  have hcont : ContinuousOn (fun t ↦ U (k t) t)
      (⋃ i : Fin N, Set.Icc (meshNode t₀ h i) (meshNode t₀ h (i + 1))) :=
    (locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc)
      fun i ↦ (hU i i.isLt).congr (heq i i.isLt)
  refine hcont.mono fun t ht ↦ ?_
  obtain ⟨n, hn, htn⟩ := exists_mem_Icc_meshNode hN ht
  exact Set.mem_iUnion.2 ⟨⟨n, hn⟩, htn⟩

/-- The `n`-th node is continuous in the steps, for the product topology on step sequences. -/
@[fun_prop]
theorem continuous_meshNode (t₀ : ℝ) (n : ℕ) : Continuous fun h : ℕ → ℝ ↦ meshNode t₀ h n := by
  simp only [meshNode_def]
  fun_prop

/-! ### One-step methods -/

/-- The numerical solution of the one-step method with increment function `Φ` on the mesh with
first node `t₀` and steps `h`, started at `y₀`: `Y 0 = y₀` and
`Y (n + 1) = Y n + h n • Φ (t_n) (Y n) (h n)`, where `t_n = meshNode t₀ h n`. -/
def oneStepSeq (Φ : ℝ → E → ℝ → E) (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | n + 1 => oneStepSeq Φ t₀ h y₀ n + h n • Φ (meshNode t₀ h n) (oneStepSeq Φ t₀ h y₀ n) (h n)

@[simp]
theorem oneStepSeq_zero (Φ : ℝ → E → ℝ → E) (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) :
    oneStepSeq Φ t₀ h y₀ 0 = y₀ := (rfl)

@[simp]
theorem oneStepSeq_succ (Φ : ℝ → E → ℝ → E) (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (n : ℕ) :
    oneStepSeq Φ t₀ h y₀ (n + 1) =
      oneStepSeq Φ t₀ h y₀ n + h n • Φ (meshNode t₀ h n) (oneStepSeq Φ t₀ h y₀ n) (h n) :=
  (rfl)

/-- The value of the numerical solution of a one-step method as the initial value plus the sum
of the increments. -/
theorem oneStepSeq_eq_add_sum (Φ : ℝ → E → ℝ → E) (t₀ : ℝ) (h : ℕ → ℝ) (y₀ : E) (n : ℕ) :
    oneStepSeq Φ t₀ h y₀ n =
      y₀ + ∑ k ∈ range n, h k • Φ (meshNode t₀ h k) (oneStepSeq Φ t₀ h y₀ k) (h k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [oneStepSeq_succ, sum_range_succ, ← add_assoc, ← ih]

/-- The `n`-th value of the numerical solution depends only on the first `n` steps
`h 0, …, h (n - 1)`. -/
theorem oneStepSeq_congr {Φ : ℝ → E → ℝ → E} {t₀ : ℝ} {h h' : ℕ → ℝ} {y₀ : E} {n : ℕ}
    (hh : ∀ i < n, h i = h' i) : oneStepSeq Φ t₀ h y₀ n = oneStepSeq Φ t₀ h' y₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh' : ∀ i < n, h i = h' i := fun i hi ↦ hh i (hi.trans n.lt_succ_self)
    rw [oneStepSeq_succ, oneStepSeq_succ, ih hh', meshNode_congr hh', hh n n.lt_succ_self]

/-- If the increment function is jointly continuous, the `n`-th value of the numerical solution
is jointly continuous in the initial value and the steps, for the product topology on step
sequences. -/
theorem continuous_oneStepSeq {Φ : ℝ → E → ℝ → E}
    (hΦ : Continuous fun q : ℝ × E × ℝ ↦ Φ q.1 q.2.1 q.2.2) (t₀ : ℝ) (n : ℕ) :
    Continuous fun p : E × (ℕ → ℝ) ↦ oneStepSeq Φ t₀ p.2 p.1 n := by
  induction n with
  | zero => simpa using continuous_fst
  | succ n ih =>
    simp only [oneStepSeq_succ]
    have hh : Continuous fun p : E × (ℕ → ℝ) ↦ p.2 n := (continuous_apply n).comp continuous_snd
    have hnode : Continuous fun p : E × (ℕ → ℝ) ↦ meshNode t₀ p.2 n :=
      (continuous_meshNode t₀ n).comp continuous_snd
    exact ih.add (hh.smul (hΦ.comp (hnode.prodMk (ih.prodMk hh))))

/-- If the increment function is continuous in the state at each time and step, the `n`-th value
of the numerical solution is continuous in the initial value. -/
theorem continuous_oneStepSeq_of_continuous {Φ : ℝ → E → ℝ → E}
    (hΦ : ∀ t s, Continuous fun u ↦ Φ t u s) (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    Continuous fun y₀ ↦ oneStepSeq Φ t₀ h y₀ n := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.add (continuous_const.smul ((hΦ _ _).comp ih))

/-! ### The defect -/

/-- The defect `y (t + h) - y t - h • Φ t (y t) h` of a curve `y` under one step of the
one-step method with increment function `Φ`, from time `t` with step `h`: the exact increment
minus the numerical one. The local truncation error is the defect divided by `h`. -/
def oneStepDefect (Φ : ℝ → E → ℝ → E) (y : ℝ → E) (t h : ℝ) : E :=
  y (t + h) - y t - h • Φ t (y t) h

theorem oneStepDefect_def (Φ : ℝ → E → ℝ → E) (y : ℝ → E) (t h : ℝ) :
    oneStepDefect Φ y t h = y (t + h) - y t - h • Φ t (y t) h := (rfl)

/-- The defect vanishes for the zero step. -/
@[simp]
theorem oneStepDefect_zero_right (Φ : ℝ → E → ℝ → E) (y : ℝ → E) (t : ℝ) :
    oneStepDefect Φ y t 0 = 0 := by
  simp [oneStepDefect_def]

/-- The defect of the zero increment function is the increment of the curve. -/
@[simp]
theorem oneStepDefect_zero_left (y : ℝ → E) (t h : ℝ) :
    oneStepDefect 0 y t h = y (t + h) - y t := by
  simp [oneStepDefect_def]

/-- Inserting the values `z n = y (t_n)` of a curve at the nodes into one step of the method
leaves the defect of `y`: `z (n + 1) - z n - h n • Φ (t_n) (z n) (h n)` is the defect of `y` at
`t_n` with step `h n`. -/
theorem oneStepDefect_meshNode (Φ : ℝ → E → ℝ → E) (y : ℝ → E) (t₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    oneStepDefect Φ y (meshNode t₀ h n) (h n) =
      y (meshNode t₀ h (n + 1)) - y (meshNode t₀ h n) -
        h n • Φ (meshNode t₀ h n) (y (meshNode t₀ h n)) (h n) := by
  rw [oneStepDefect_def, meshNode_succ]

/-- If the increment function does not depend on the state at the first `n` nodes, the defects of a
curve along the mesh add up: the global error at the `n`-th node is the initial error plus the sum
of the defects. -/
theorem sub_oneStepSeq_eq_add_sum_oneStepDefect {Φ : ℝ → E → ℝ → E} {t₀ : ℝ} {h : ℕ → ℝ} {n : ℕ}
    (hΦ : ∀ k < n, ∀ u v, Φ (meshNode t₀ h k) u (h k) = Φ (meshNode t₀ h k) v (h k))
    (y : ℝ → E) (y₀ : E) :
    y (meshNode t₀ h n) - oneStepSeq Φ t₀ h y₀ n =
      y t₀ - y₀ + ∑ k ∈ range n, oneStepDefect Φ y (meshNode t₀ h k) (h k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih fun k hk ↦ hΦ k (hk.trans n.lt_succ_self),
      oneStepDefect_meshNode, oneStepSeq_succ,
      hΦ n n.lt_succ_self (oneStepSeq Φ t₀ h y₀ n) (y (meshNode t₀ h n))]
    abel

end TauCeti
