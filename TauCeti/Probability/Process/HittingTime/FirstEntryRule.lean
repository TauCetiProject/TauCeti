/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.HittingTime.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# First entry under history-dependent tests

A test at time `n` can inspect all positions from time zero through `n`. The first
successful test defines a stopping time on any adapted discrete process. In particular,
on a ray of a branching random walk this gives the time the ray meets a stopping line
(cf. Biggins and Kyprianou, *Measure change in multitype branching*, §6).

We use `Function.hittingAfter` on the process of test outcomes. The prefix criterion
allows finite branches to be continued arbitrarily beyond the candidate vertex.
-/

public section

open MeasureTheory Set Filter

namespace TauCeti

/-- A measurable acceptance set for each finite, nonempty position history. -/
@[ext]
structure FirstEntryRule (E : Type*) [MeasurableSpace E] where
  /-- Histories accepted at time `n`, irrespective of earlier tests. -/
  test : (n : ℕ) → Set (Fin (n + 1) → E)
  measurableSet_test : ∀ n, MeasurableSet (test n)

namespace FirstEntryRule

variable {E : Type*} [MeasurableSpace E] (B : FirstEntryRule E) (x : ℕ → E)

/-- The first successful test, including the initial position, or infinity if none succeeds. -/
noncomputable def time : WithTop ℕ :=
  Function.hittingAfter (fun n ↦ (fun j : Fin (n + 1) ↦ x j) ∈ B.test n) {True} 0

theorem time_def :
    B.time x =
      Function.hittingAfter (fun n ↦ (fun j : Fin (n + 1) ↦ x j) ∈ B.test n) {True} 0 :=
  (rfl)

/-- A hit by the horizon is equivalent to acceptance of some prefix through it. -/
theorem time_le_iff (n : ℕ) :
    B.time x ≤ n ↔ ∃ k ≤ n, (fun j : Fin (k + 1) ↦ x j) ∈ B.test k := by
  rw [time_def, Nat.cast_withTop, Function.hittingAfter_le_iff]
  simp

/-- A hit strictly before the horizon is equivalent to acceptance of an earlier prefix. -/
theorem time_lt_iff (n : ℕ) :
    B.time x < n ↔ ∃ k < n, (fun j : Fin (k + 1) ↦ x j) ∈ B.test k := by
  rw [time_def, Nat.cast_withTop, Function.hittingAfter_lt_iff]
  simp

/-- No prefix through the horizon is accepted. -/
theorem lt_time_iff (n : ℕ) :
    (n : WithTop ℕ) < B.time x ↔ ∀ k ≤ n, (fun j : Fin (k + 1) ↦ x j) ∉ B.test k := by
  rw [← not_le, time_le_iff]
  simp

theorem time_eq_top_iff :
    B.time x = ⊤ ↔ ∀ k, (fun j : Fin (k + 1) ↦ x j) ∉ B.test k := by
  simp [time_def, Function.hittingAfter_eq_top_iff]

/-- Exactly the last prefix is accepted among the prefixes through time `n`. -/
theorem time_eq_iff (n : ℕ) :
    B.time x = n ↔ (fun j : Fin (n + 1) ↦ x j) ∈ B.test n ∧
      ∀ k < n, (fun j : Fin (k + 1) ↦ x j) ∉ B.test k := by
  rw [time_def, Nat.cast_withTop, Function.hittingAfter_eq_iff]
  simp

@[simp] theorem time_eq_zero_iff :
    B.time x = 0 ↔ (fun _ ↦ x 0) ∈ B.test 0 := by
  simpa using B.time_eq_iff x 0

/-- The first-entry event is independent of the continuation beyond the candidate time. -/
theorem time_eq_iff_of_eqOn {x y : ℕ → E} {n : ℕ} (h : EqOn x y (Iic n)) :
    B.time x = n ↔ B.time y = n := by
  have he (k : ℕ) (hk : k ≤ n) :
      (fun j : Fin (k + 1) ↦ x j) = fun j : Fin (k + 1) ↦ y j :=
    funext fun j ↦ h (Nat.le_trans (Nat.le_of_lt_succ j.isLt) hk)
  simp only [time_eq_iff, he n le_rfl]
  exact and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ by
    rw [he k hk.le]

/-- First entry is a stopping time for any adapted process. -/
theorem isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω} {f : Filtration ℕ m}
    {X : ℕ → Ω → E} (hX : Adapted f X) :
    IsStoppingTime f (fun ω ↦ B.time (X · ω)) := by
  have ha : Adapted f (fun n ω ↦ (fun j : Fin (n + 1) ↦ X j ω) ∈ B.test n) := by
    intro n
    let _ : MeasurableSpace Ω := f n
    have hp : Measurable[f n] (fun ω (j : Fin (n + 1)) ↦ X j ω) :=
      Measurable.of_eval fun j ↦ hX.measurable_le (Nat.le_of_lt_succ j.isLt)
    exact (B.measurableSet_test n).mem.comp hp
  simp only [time_def]
  exact ha.isStoppingTime_hittingAfter (measurableSet_singleton True)

/-- Shrinking every acceptance set delays the first entry. -/
theorem time_le_time {B C : FirstEntryRule E} (h : ∀ n, C.test n ⊆ B.test n) :
    B.time x ≤ C.time x := by
  rw [C.time_def, Function.le_hittingAfter_iff]
  intro n _ hn
  exact (B.time_le_iff x n).2 ⟨n, le_rfl, h n (by simpa using hn)⟩

/-- Eventual rejection of each fixed prefix suffices for escape past any finite horizon.
No nesting of the rules is required. -/
theorem eventually_lt_time {ι : Type*} {l : Filter ι} {C : ι → FirstEntryRule E}
    (h : ∀ k, ∀ᶠ i in l, (fun j : Fin (k + 1) ↦ x j) ∉ (C i).test k) (n : ℕ) :
    ∀ᶠ i in l, (n : WithTop ℕ) < (C i).time x := by
  simp only [lt_time_iff]
  exact (eventually_all_finite (finite_Iic n)).2 fun k _ ↦ h k

/-- Accept exactly at the prescribed generation. -/
def generation (E : Type*) [MeasurableSpace E] (m : ℕ) : FirstEntryRule E where
  test n := {_p | n = m}
  measurableSet_test n := by by_cases h : n = m <;> simp [h]

@[simp] theorem mem_generation_test {m n : ℕ} {p : Fin (n + 1) → E} :
    p ∈ (generation E m).test n ↔ n = m := Iff.rfl

@[simp] theorem time_generation (m : ℕ) : (generation E m).time x = m := by
  rw [time_eq_iff]
  exact ⟨mem_generation_test.mpr rfl, fun _ hk h ↦ hk.ne (mem_generation_test.mp h)⟩

/-- Accept a history when its last position belongs to a fixed measurable set. -/
def endpoint (s : Set E) (hs : MeasurableSet s) : FirstEntryRule E where
  test n := (fun p ↦ p (Fin.last n)) ⁻¹' s
  measurableSet_test _ := hs.preimage (measurable_pi_apply _)

@[simp] theorem mem_endpoint_test {s : Set E} {hs : MeasurableSet s} {n : ℕ}
    {p : Fin (n + 1) → E} :
    p ∈ (endpoint s hs).test n ↔ p (Fin.last n) ∈ s := Iff.rfl

/-- Endpoint tests recover the usual hitting time on the original path. -/
theorem time_endpoint (s : Set E) (hs : MeasurableSet s) :
    (endpoint s hs).time x = Function.hittingAfter x s 0 := by
  simp only [time_def, mem_endpoint_test, Fin.val_last]
  have h : (fun y ↦ y ∈ s) ⁻¹' {True} = s := by ext; simp
  simpa only [Function.comp_def, h] using Function.hittingAfter_comp x (fun y ↦ y ∈ s) {True} 0

variable [TopologicalSpace E] [OpensMeasurableSpace E]
  {a b : E} {n : ℕ} {p : Fin (n + 1) → E}

section Preorder

variable [Preorder E] [ClosedIciTopology E]

/-- Closed ascent to a level. -/
def upper (b : E) : FirstEntryRule E := endpoint (Ici b) measurableSet_Ici

theorem upper_eq_endpoint (b : E) : upper b = endpoint (Ici b) measurableSet_Ici := (rfl)

@[simp] theorem mem_upper_test : p ∈ (upper b).test n ↔ b ≤ p (Fin.last n) := by
  rw [upper_eq_endpoint, mem_endpoint_test, mem_Ici]

variable [ClosedIicTopology E]

/-- Exit from a closed interval, including immediate exit if it is empty. -/
def exit (a b : E) : FirstEntryRule E :=
  endpoint (Icc a b)ᶜ (by
    rw [← Ici_inter_Iic]
    exact (measurableSet_Ici.inter measurableSet_Iic).compl)

theorem exit_eq_endpoint (a b : E) :
    exit a b = endpoint (Icc a b)ᶜ (by
      rw [← Ici_inter_Iic]
      exact (measurableSet_Ici.inter measurableSet_Iic).compl) := (rfl)

@[simp] theorem mem_exit_test :
    p ∈ (exit a b).test n ↔ ¬ (a ≤ p (Fin.last n) ∧ p (Fin.last n) ≤ b) := by
  rw [exit_eq_endpoint, mem_endpoint_test, mem_compl_iff, mem_Icc]

end Preorder

variable [LinearOrder E] [ClosedIciTopology E]

/-- Strict descent below a level. -/
def lower (b : E) : FirstEntryRule E := endpoint (Iio b) measurableSet_Iio

theorem lower_eq_endpoint (b : E) : lower b = endpoint (Iio b) measurableSet_Iio := (rfl)

@[simp] theorem mem_lower_test : p ∈ (lower b).test n ↔ p (Fin.last n) < b := by
  rw [lower_eq_endpoint, mem_endpoint_test, mem_Iio]

variable (y : ℕ → E)

theorem time_upper_eq_iff :
    (upper b).time y = n ↔ b ≤ y n ∧ ∀ k < n, y k < b := by
  simp [time_eq_iff]

theorem time_lower_eq_iff :
    (lower b).time y = n ↔ y n < b ∧ ∀ k < n, b ≤ y k := by
  simp [time_eq_iff]

theorem time_exit_eq_iff [ClosedIicTopology E] :
    (exit a b).time y = n ↔ (y n < a ∨ b < y n) ∧ ∀ k < n, a ≤ y k ∧ y k ≤ b := by
  simp only [time_eq_iff, mem_exit_test, Fin.val_last, not_not]
  grind

end FirstEntryRule
end TauCeti
