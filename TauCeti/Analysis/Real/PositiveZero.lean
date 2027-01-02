/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TauCeti.Order.NthLeast
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Data.Set.Card

/-!
# The enumeration of the positive zeros of a real function

For `f : ℝ → ℝ`, `Real.positiveZero f m` chooses a positive zero `x` of `f` for which the set
of zeros in `(0, x)` has `Set.ncard` equal to `m - 1`. The value is arbitrary if no such zero
exists. Since `Set.ncard` is zero on infinite sets, a zero with infinitely many predecessors
also qualifies when `m ≤ 1`.

When finitely many positive zeros lie below each bound, this choice gives the `m`th positive
zero whenever it exists, counting from `m = 1`. The zeros `j_{ν,m}` of the Bessel function
`J_ν` are an example.

If a strictly increasing sequence `e` lists all positive zeros
of `f`, then `positiveZero f (n + 1) = e n`. Such a sequence exists when `f` has infinitely many
positive zeros, of which finitely many lie below each bound. Then
`n ↦ positiveZero f (n + 1)` lists the positive zeros of `f` in strictly increasing order,
each exactly once, and tends to infinity.

## Main declarations

* `Real.positiveZero`: choice by `Set.ncard`, with `Real.positiveZero_def`,
  `Real.positiveZero_spec`, `Real.positiveZero_zero` and `Real.positiveZero_congr`.
* `Real.positiveZero_add_one_eq_nthLeast` relates the two index conventions.
* `Real.positiveZero_add_one_eq`: a strictly increasing list of all positive zeros is
  `n ↦ positiveZero f (n + 1)`.
* `Real.positiveZero_eq_of_ncard_eq`, `Real.exists_eq_positiveZero`: uniqueness of the `m`th
  positive zero, and every positive zero has an index, when finitely many lie below each bound.
* `Real.exists_strictMono_range_eq_setOf_pos_and_eq_zero`: the list exists when the positive zeros
  are infinitely many and finitely many lie below each bound.
* `Real.strictMono_positiveZero_add_one`, `Real.range_positiveZero_add_one`,
  `Real.tendsto_positiveZero_atTop`: `n ↦ positiveZero f (n + 1)` is this list.
* `Real.positiveZero_mem`, `Real.ncard_setOf_lt_positiveZero`,
  `Real.positiveZero_lt_positiveZero_add_one`: the same facts for a single index.
-/

public section

noncomputable section

open Filter Set

namespace Real

variable {f g : ℝ → ℝ}

/-- Choose a positive zero `x` of `f` for which the zeros in `(0, x)` have `Set.ncard` equal to
`m - 1`, with arbitrary value if none exists. When finitely many positive zeros lie below each
bound, this gives the `m`th positive zero if it exists, counting from `1`. In general, `Set.ncard`
also gives `0` for an infinite set. -/
def positiveZero (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  Classical.epsilon fun x => 0 < x ∧ f x = 0 ∧ {y | 0 < y ∧ y < x ∧ f y = 0}.ncard = m - 1

/-- Unfolds `Real.positiveZero` to the choice defining it. -/
theorem positiveZero_def (f : ℝ → ℝ) (m : ℕ) :
    positiveZero f m = Classical.epsilon fun x =>
      0 < x ∧ f x = 0 ∧ {y | 0 < y ∧ y < x ∧ f y = 0}.ncard = m - 1 :=
  (rfl)

/-- The index `0` repeats the value at index `1`, since `0 - 1 = 0` in `ℕ`. -/
@[simp]
theorem positiveZero_zero (f : ℝ → ℝ) : positiveZero f 0 = positiveZero f 1 := by
  simp [positiveZero_def]

/-- `positiveZero f` depends only on the set of positive zeros of `f`. -/
theorem positiveZero_congr (h : ∀ x, 0 < x → (f x = 0 ↔ g x = 0)) :
    positiveZero f = positiveZero g := by
  have h' (x y : ℝ) : 0 < y ∧ y < x ∧ f y = 0 ↔ 0 < y ∧ y < x ∧ g y = 0 :=
    and_congr_right fun hy => and_congr_right fun _ => h y hy
  funext m
  simp only [positiveZero_def, h']
  congr 1
  funext x
  exact propext (and_congr_right fun hx => and_congr_left fun _ => h x hx)

/-- If some positive zero of `f` has a set of smaller positive zeros with `Set.ncard` equal to
`m - 1`, then `positiveZero f m` has the same property. For `m ≤ 1`, this allows infinitely many
smaller positive zeros, since their `Set.ncard` is also zero. -/
theorem positiveZero_spec {m : ℕ} {x : ℝ} (hx : 0 < x) (hfx : f x = 0)
    (hm : {y | 0 < y ∧ y < x ∧ f y = 0}.ncard = m - 1) :
    0 < positiveZero f m ∧ f (positiveZero f m) = 0 ∧
      {y | 0 < y ∧ y < positiveZero f m ∧ f y = 0}.ncard = m - 1 :=
  Classical.epsilon_spec
    (p := fun x => 0 < x ∧ f x = 0 ∧ {y | 0 < y ∧ y < x ∧ f y = 0}.ncard = m - 1) ⟨x, hx, hfx, hm⟩

/-- If a strictly increasing sequence `e` lists all positive zeros of `f`, then exactly `n` of
them lie below `e n`. -/
theorem ncard_setOf_pos_and_lt_and_eq_zero {e : ℕ → ℝ} (he : StrictMono e)
    (hr : range e = {x | 0 < x ∧ f x = 0}) (n : ℕ) :
    {y | 0 < y ∧ y < e n ∧ f y = 0}.ncard = n := by
  have hmem (k : ℕ) : e k ∈ {x | 0 < x ∧ f x = 0} := hr ▸ mem_range_self k
  have hexh (x : ℝ) (hx : x ∈ {x | 0 < x ∧ f x = 0}) : ∃ k, x = e k := by
    obtain ⟨k, rfl⟩ : x ∈ range e := hr ▸ hx
    exact ⟨k, rfl⟩
  simpa only [mem_ofPred_eq, id_eq, and_assoc, and_left_comm, and_comm, ncard_empty,
    zero_add] using ncard_sep_lt_eq_ncard_add (f := id) finite_empty (empty_subset _)
      hmem he (by simp) (fun x hx => Or.inr (hexh x hx)) n

/-- A strictly increasing sequence `e` that lists all positive zeros of `f` is the enumeration by
`positiveZero f`: the zero number `n + 1` is `e n`. -/
theorem positiveZero_add_one_eq {e : ℕ → ℝ} (he : StrictMono e)
    (hr : range e = {x | 0 < x ∧ f x = 0}) (n : ℕ) : positiveZero f (n + 1) = e n := by
  have hn : e n ∈ {x | 0 < x ∧ f x = 0} := hr ▸ mem_range_self n
  have hcard := ncard_setOf_pos_and_lt_and_eq_zero he hr
  obtain ⟨h₁, h₂, h₃⟩ := positiveZero_spec (m := n + 1) hn.1 hn.2 (hcard n)
  obtain ⟨k, hk⟩ : positiveZero f (n + 1) ∈ range e := hr ▸ ⟨h₁, h₂⟩
  rw [← hk, hcard, Nat.add_sub_cancel] at h₃
  rw [← hk, h₃]

section Enumeration

variable (hfin : ∀ R, {x | 0 < x ∧ x ≤ R ∧ f x = 0}.Finite)

include hfin

/-- If finitely many positive zeros of `f` lie below each bound, then the positive zero `x` with
exactly `m - 1` zeros of `f` in `(0, x)` is unique, and it is `positiveZero f m`. -/
theorem positiveZero_eq_of_ncard_eq {m : ℕ} {x : ℝ} (hx : 0 < x) (hfx : f x = 0)
    (hm : {y | 0 < y ∧ y < x ∧ f y = 0}.ncard = m - 1) : positiveZero f m = x := by
  obtain ⟨h₁, h₂, h₃⟩ := positiveZero_spec hx hfx hm
  refine (injOn_id {x | 0 < x ∧ f x = 0}).injOn_ncard_sep_lt
    (fun a _ => (hfin a).subset fun y hy => ⟨hy.1.1, le_of_lt hy.2, hy.1.2⟩)
    ⟨h₁, h₂⟩ ⟨hx, hfx⟩ ?_
  simpa only [mem_ofPred_eq, id_eq, and_assoc, and_left_comm, and_comm] using h₃.trans hm.symm

/-- If finitely many positive zeros of `f` lie below each bound, then every positive zero of `f` is
`positiveZero f m` for some `m ≥ 1`. -/
theorem exists_eq_positiveZero {x : ℝ} (hx : 0 < x) (hfx : f x = 0) :
    ∃ m, 1 ≤ m ∧ x = positiveZero f m :=
  ⟨_, Nat.le_add_left 1 _,
    (positiveZero_eq_of_ncard_eq hfin hx hfx (Nat.add_sub_cancel ..).symm).symm⟩

private theorem finite_positiveZeros_inter_Iio (R : ℝ) :
    ({x | 0 < x ∧ f x = 0} ∩ Iio R).Finite :=
  (hfin R).subset fun _ hx => ⟨hx.1.1, le_of_lt hx.2, hx.1.2⟩

variable (hinf : {x | 0 < x ∧ f x = 0}.Infinite)

include hinf

/-- If `f` has infinitely many positive zeros, finitely many of them below each bound, then a
strictly increasing sequence lists them all. -/
theorem exists_strictMono_range_eq_setOf_pos_and_eq_zero :
    ∃ e : ℕ → ℝ, StrictMono e ∧ range e = {x | 0 < x ∧ f x = 0} := by
  have hf := fun R (_ : R ∈ {x | 0 < x ∧ f x = 0}) => finite_positiveZeros_inter_Iio hfin R
  exact ⟨_, hinf.strictMono_nthLeast hf, hinf.range_nthLeast hf⟩

/-- For infinitely many positive zeros with finite lower sections, the one-based choice
agrees with the zero-based enumeration by infima. -/
theorem positiveZero_add_one_eq_nthLeast (n : ℕ) :
    positiveZero f (n + 1) = nthLeast {x | 0 < x ∧ f x = 0} n := by
  have hf := fun R (_ : R ∈ {x | 0 < x ∧ f x = 0}) => finite_positiveZeros_inter_Iio hfin R
  exact positiveZero_add_one_eq (hinf.strictMono_nthLeast hf) (hinf.range_nthLeast hf) n

/-- Infinitely many positive zeros with finite lower sections are listed in increasing order. -/
theorem strictMono_positiveZero_add_one : StrictMono fun n => positiveZero f (n + 1) := by
  simp only [positiveZero_add_one_eq_nthLeast hfin hinf]
  exact hinf.strictMono_nthLeast fun R _ => finite_positiveZeros_inter_Iio hfin R

/-- With infinitely many positive zeros and finite lower sections, the list exhausts them. -/
theorem range_positiveZero_add_one :
    (range fun n => positiveZero f (n + 1)) = {x | 0 < x ∧ f x = 0} := by
  simp only [positiveZero_add_one_eq_nthLeast hfin hinf]
  exact hinf.range_nthLeast fun R _ => finite_positiveZeros_inter_Iio hfin R

/-- Infinitely many positive zeros with finite lower sections tend to infinity in order. -/
theorem tendsto_positiveZero_atTop : Tendsto (positiveZero f) atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 1).1
  simpa only [positiveZero_add_one_eq_nthLeast hfin hinf] using
    hinf.tendsto_nthLeast_atTop (finite_positiveZeros_inter_Iio hfin)

/-- For every index `m`, `positiveZero f m` is positive and a zero of `f`. -/
theorem positiveZero_mem (m : ℕ) : positiveZero f m ∈ {x | 0 < x ∧ f x = 0} := by
  rw [← range_positiveZero_add_one hfin hinf]
  cases m with
  | zero => exact ⟨0, (positiveZero_zero f).symm⟩
  | succ n => exact mem_range_self n

/-- For infinitely many positive zeros with finite lower sections, exactly `m - 1` of them
lie below `positiveZero f m`. -/
theorem ncard_setOf_lt_positiveZero (m : ℕ) :
    {y | 0 < y ∧ y < positiveZero f m ∧ f y = 0}.ncard = m - 1 := by
  have h := hinf.ncard_inter_Iio_nthLeast (fun R _ => finite_positiveZeros_inter_Iio hfin R)
    (m - 1)
  rw [← positiveZero_add_one_eq_nthLeast hfin hinf] at h
  have he : positiveZero f (m - 1 + 1) = positiveZero f m := by cases m <;> simp
  simpa only [he, inter_def, mem_Iio, mem_ofPred_eq, and_assoc, and_left_comm, and_comm] using h

/-- Consecutive positive zeros are in increasing order. -/
theorem positiveZero_lt_positiveZero_add_one {m : ℕ} (hm : 1 ≤ m) :
    positiveZero f m < positiveZero f (m + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact strictMono_positiveZero_add_one hfin hinf n.lt_succ_self

end Enumeration

end Real
