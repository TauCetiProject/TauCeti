/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic

/-!
# Steps of a tuple across a value

A predicate on `Fin (k + 1)` that starts false and ends true changes from false to true at
some step (`Fin.exists_not_castSucc_and_succ`). No monotonicity is required.

Read a tuple `f : Fin (k + 1) → α` in a linear order as the path `f 0 → f 1 → ⋯ → f k`. If the
path starts at or below `c` and ends above `c`, one of its steps crosses `c`: some `l : Fin k`
has `f l.castSucc ≤ c < f l.succ` (`Fin.exists_castSucc_le_and_lt_succ`). Along a monotone path
at most one step crosses `c` (`Monotone.eq_of_castSucc_le_and_lt_succ`). So such a path either has
a decreasing step or crosses `c` in exactly one step
(`Fin.exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ`).

A nondecreasing path `0 = x₀ ≤ x₁ ≤ ⋯ ≤ xₖ = n` cuts a tuple `a₁, …, aₙ` into the consecutive,
possibly empty, blocks between the `xⱼ`; these two statements say that each input lies in
exactly one block.

A monotone path in finitely many values that is long enough stays at one value along a window of
any prescribed length (`Monotone.exists_forall_apply_add_eq`): a cut of `a₁, …, aₙ` into many blocks
has a long run of empty ones.

For a tuple in any type, a path whose values at two steps `i ≤ j` differ changes value at some
step between them (`Fin.exists_le_castSucc_and_succ_le_and_ne`).
-/

public section

namespace Fin

/-- If a predicate fails at the first index and holds at the last, then at some step
it fails at the left endpoint and holds at the right endpoint. -/
theorem exists_not_castSucc_and_succ {k : ℕ} (p : Fin (k + 1) → Prop)
    (h0 : ¬ p 0) (hk : p (last k)) : ∃ l : Fin k, ¬ p l.castSucc ∧ p l.succ := by
  by_contra! h
  exact Fin.induction (motive := fun i ↦ ¬ p i) h0 h (last k) hk

/-- **A path across `c` has a step across `c`.** A tuple `f : Fin (k + 1) → α` with
`f 0 ≤ c < f (last k)` has a step `l` with `f l.castSucc ≤ c < f l.succ`. -/
theorem exists_castSucc_le_and_lt_succ {α : Type*} [LinearOrder α] {k : ℕ}
    (f : Fin (k + 1) → α) {c : α} (h0 : f 0 ≤ c) (hk : c < f (last k)) :
    ∃ l : Fin k, f l.castSucc ≤ c ∧ c < f l.succ := by
  obtain ⟨l, hl, hl'⟩ := exists_not_castSucc_and_succ (fun i ↦ c < f i) (not_lt.mpr h0) hk
  exact ⟨l, not_lt.mp hl, hl'⟩

end Fin

/-- **Along a monotone path at most one step crosses `c`.** -/
theorem Monotone.eq_of_castSucc_le_and_lt_succ {α : Type*} [Preorder α] {k : ℕ}
    {f : Fin (k + 1) → α} (hf : Monotone f) {c : α} {l l' : Fin k}
    (h : f l.castSucc ≤ c ∧ c < f l.succ) (h' : f l'.castSucc ≤ c ∧ c < f l'.succ) : l = l' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact lt_irrefl c ((h.2.trans_le (hf (Fin.succ_le_castSucc_iff.mpr hlt))).trans_le h'.1)
  · exact lt_irrefl c ((h'.2.trans_le (hf (Fin.succ_le_castSucc_iff.mpr hlt))).trans_le h.1)

/-- **A long monotone path is constant along a window.** A monotone path of length at least
`(m + 1) * K` in the `m + 1` values `0, …, m` takes the same value at `K + 1` consecutive points. -/
theorem Monotone.exists_forall_apply_add_eq {k m K : ℕ} {f : Fin (k + 1) → Fin (m + 1)}
    (hf : Monotone f) (hk : (m + 1) * K ≤ k) :
    ∃ (s : ℕ) (hs : s + K ≤ k), ∀ (l : ℕ) (hl : l ≤ K),
      f ⟨s + l, by omega⟩ = f ⟨s, by omega⟩ := by
  by_contra! h
  have hbound (j : ℕ) (hj : j ≤ m + 1) :
      j ≤ (f ⟨j * K, by have := Nat.mul_le_mul_right K hj; omega⟩ : ℕ) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hjK : j * K + K ≤ k := by
        have := Nat.mul_le_mul_right K hj
        rw [Nat.succ_mul] at this
        omega
      obtain ⟨l, hl, hne⟩ := h (j * K) hjK
      have h₁ : f ⟨j * K, by omega⟩ < f ⟨j * K + l, by omega⟩ :=
        lt_of_le_of_ne (hf (Fin.le_def.mpr (by simp))) hne.symm
      have h₂ : f ⟨j * K + l, by omega⟩ ≤ f ⟨(j + 1) * K, by rw [Nat.succ_mul]; omega⟩ :=
        hf (Fin.le_def.mpr (by simp only [Nat.succ_mul]; omega))
      have := ih (by omega)
      rw [Fin.lt_def] at h₁
      rw [Fin.le_def] at h₂
      omega
  have := hbound (m + 1) le_rfl
  have := (f ⟨(m + 1) * K, by omega⟩).isLt
  omega

namespace Fin

/-- **A path across `c` either has a decreasing step or crosses `c` in exactly one step.** A
tuple `f : Fin (k + 1) → α` with `f 0 ≤ c < f (last k)` either has a step `l` with
`f l.succ < f l.castSucc`, or has exactly one step `l` with `f l.castSucc ≤ c < f l.succ`. -/
theorem exists_succ_lt_castSucc_or_existsUnique_castSucc_le_and_lt_succ {α : Type*}
    [LinearOrder α] {k : ℕ} (f : Fin (k + 1) → α) {c : α} (h0 : f 0 ≤ c) (hk : c < f (last k)) :
    (∃ l : Fin k, f l.succ < f l.castSucc) ∨ ∃! l : Fin k, f l.castSucc ≤ c ∧ c < f l.succ := by
  by_cases hdec : ∃ l : Fin k, f l.succ < f l.castSucc
  · exact Or.inl hdec
  · push Not at hdec
    obtain ⟨l, hl⟩ := exists_castSucc_le_and_lt_succ f h0 hk
    exact Or.inr ⟨l, hl, fun l' hl' =>
      (monotone_iff_le_succ.mpr hdec).eq_of_castSucc_le_and_lt_succ hl' hl⟩

end Fin

namespace Fin

/-- **A path whose values at two steps differ changes value at a step in between.** If
`f i ≠ f j` for `i ≤ j`, some step `l` between `i` and `j` has `f l.castSucc ≠ f l.succ`. -/
theorem exists_le_castSucc_and_succ_le_and_ne {α : Type*} {k : ℕ} (f : Fin (k + 1) → α)
    {i j : Fin (k + 1)} (hij : i ≤ j) (h : f i ≠ f j) :
    ∃ l : Fin k, i ≤ l.castSucc ∧ l.succ ≤ j ∧ f l.castSucc ≠ f l.succ := by
  by_contra! hc
  -- Every step from `i` to `j` preserves the value of `f`.
  have key (m : ℕ) (hm : (i : ℕ) + m ≤ j) : f ⟨i + m, by omega⟩ = f i := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hl : (i : ℕ) + m < k := by omega
      exact (hc ⟨i + m, hl⟩ (le_def.mpr (by simp)) (le_def.mpr (by simp; omega))).symm.trans
        (ih (by omega))
  exact h ((key (j - i) (by omega)).symm.trans (congrArg f (Fin.ext (by simp; omega))))

end Fin
