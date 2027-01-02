/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
import TauCeti.Data.Set.Card
import TauCeti.Order.Northcott.Enumeration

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

/-- No zero lies strictly between consecutive positive zeros. Local finiteness suffices,
even if the list of positive zeros is finite. -/
theorem ne_zero_of_mem_Ioo_positiveZero {x : ℝ} {m : ℕ}
    (hx : x ∈ Ioo (positiveZero f m) (positiveZero f (m + 1))) : f x ≠ 0 := by
  intro h
  let s := {t | 0 < t ∧ f t = 0}
  let below := fun t => {y ∈ s | id y < id t}
  have below_eq (t : ℝ) : {y | 0 < y ∧ y < t ∧ f y = 0} = below t := by
    ext y
    simp [below, s, and_assoc, and_comm]
  have fin (t : ℝ) : (below t).Finite :=
    (hfin t).subset fun y hy => ⟨hy.1.1, le_of_lt hy.2, hy.1.2⟩
  have rank {t : ℝ} (ht : t ∈ s) : ((below t).ncard : ℕ∞) < s.encard := by
    rw [(fin t).cast_ncard_eq]
    exact (fin t).encard_lt_encard ⟨sep_subset _ _, fun he => lt_irrefl _ (he ht).2⟩
  have spec (n : ℕ) (hn : ((n - 1 : ℕ) : ℕ∞) < s.encard) :
      positiveZero f n ∈ s ∧ (below (positiveZero f n)).ncard = n - 1 := by
    obtain ⟨t, ht, he⟩ := exists_mem_ncard_sep_lt_eq (injOn_id s) (fun t _ => fin t) hn
    rw [positiveZero_eq_of_ncard_eq hfin ht.1 ht.2 (m := n) (by rw [below_eq]; exact he)]
    exact ⟨ht, he⟩
  -- If the lower index is out of range, both choices have the same empty predicate.
  have hm : ((m - 1 : ℕ) : ℕ∞) < s.encard := by
    by_contra! hle
    apply (hx.1.trans hx.2).ne
    rw [positiveZero_def, positiveZero_def]
    congr 1
    funext t
    rw [below_eq]
    refine propext (and_congr_right fun ht => and_congr_right fun hft => ?_)
    have hlt : (below t).ncard < m - 1 := by exact_mod_cast (rank ⟨ht, hft⟩).trans_le hle
    omega
  obtain ⟨ha, he⟩ := spec m hm
  have ht : x ∈ s := ⟨ha.1.trans hx.1, h⟩
  have hlt : (below (positiveZero f m)).ncard < (below x).ncard :=
    ncard_sep_lt_lt_ncard_sep_lt (f := id) ha hx.1 (fin x)
  have hle : m + 1 - 1 ≤ (below x).ncard := by omega
  obtain ⟨-, he'⟩ := spec (m + 1) (lt_of_le_of_lt (by exact_mod_cast hle) (rank ht))
  have : (below x).ncard < (below (positiveZero f (m + 1))).ncard :=
    ncard_sep_lt_lt_ncard_sep_lt (f := id) ht hx.2 (fin _)
  omega

variable (hinf : {x | 0 < x ∧ f x = 0}.Infinite)

include hinf

/-- If `f` has infinitely many positive zeros, finitely many of them below each bound, then a
strictly increasing sequence lists them all. -/
theorem exists_strictMono_range_eq_setOf_pos_and_eq_zero :
    ∃ e : ℕ → ℝ, StrictMono e ∧ range e = {x | 0 < x ∧ f x = 0} := by
  obtain ⟨e, hinj, he, hr⟩ :=
    hinf.exists_injective_monotone_comp_range_eq_of_finite_sep_le id fun R =>
      (hfin R).subset fun x hx => ⟨hx.1.1, hx.2, hx.1.2⟩
  exact ⟨e, he.strictMono_of_injective hinj, hr⟩

/-- The positive zeros of `f` are listed in strictly increasing order. -/
theorem strictMono_positiveZero_add_one : StrictMono fun n => positiveZero f (n + 1) := by
  obtain ⟨e, he, hr⟩ := exists_strictMono_range_eq_setOf_pos_and_eq_zero hfin hinf
  simpa only [positiveZero_add_one_eq he hr] using he

/-- Every positive zero of `f` is listed, and nothing else is. -/
theorem range_positiveZero_add_one :
    (range fun n => positiveZero f (n + 1)) = {x | 0 < x ∧ f x = 0} := by
  obtain ⟨e, he, hr⟩ := exists_strictMono_range_eq_setOf_pos_and_eq_zero hfin hinf
  simpa only [positiveZero_add_one_eq he hr] using hr

/-- The `m`th positive zero of `f` tends to infinity with `m`. -/
theorem tendsto_positiveZero_atTop : Tendsto (positiveZero f) atTop atTop := by
  have hmono := strictMono_positiveZero_add_one hfin hinf
  have hmem (n : ℕ) : positiveZero f (n + 1) ∈ {x | 0 < x ∧ f x = 0} :=
    range_positiveZero_add_one hfin hinf ▸ mem_range_self n
  exact (tendsto_add_atTop_iff_nat 1).1
    (TauCeti.tendsto_comp_atTop_of_finite_setOf_le (f := fun n => positiveZero f (n + 1))
      (fun R => ((hfin R).preimage hmono.injective.injOn).subset fun n hn =>
        ⟨(hmem n).1, hn, (hmem n).2⟩) Function.injective_id)

/-- For every index `m`, `positiveZero f m` is positive and a zero of `f`. -/
theorem positiveZero_mem (m : ℕ) : positiveZero f m ∈ {x | 0 < x ∧ f x = 0} := by
  rw [← range_positiveZero_add_one hfin hinf]
  cases m with
  | zero => exact ⟨0, (positiveZero_zero f).symm⟩
  | succ n => exact mem_range_self n

/-- Exactly `m - 1` positive zeros of `f` lie below `positiveZero f m`. -/
theorem ncard_setOf_lt_positiveZero (m : ℕ) :
    {y | 0 < y ∧ y < positiveZero f m ∧ f y = 0}.ncard = m - 1 := by
  have h := ncard_setOf_pos_and_lt_and_eq_zero (strictMono_positiveZero_add_one hfin hinf)
    (range_positiveZero_add_one hfin hinf)
  cases m with
  | zero => simpa using h 0
  | succ n => exact h n

/-- Consecutive positive zeros are in increasing order. -/
theorem positiveZero_lt_positiveZero_add_one {m : ℕ} (hm : 1 ≤ m) :
    positiveZero f m < positiveZero f (m + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact strictMono_positiveZero_add_one hfin hinf n.lt_succ_self

end Enumeration

end Real
