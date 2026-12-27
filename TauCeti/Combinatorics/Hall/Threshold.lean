/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Fin

/-!
# Dominating one finite family by another

Let `e : ι → α` and `e' : κ → α` be finite families in a linear order. This file compares two
ways of saying that `e'` dominates `e`:

* there is an injection `σ : ι → κ` with `e i ≤ e' (σ i)` for every `i`;
* for every threshold `a`, at least as many members of `e'` as of `e` are `≥ a`.

The first implies the second because `σ` carries the members of `e` above `a` injectively to
members of `e'` above `a`. Conversely, Hall's marriage theorem applies to the relation
`e i ≤ e' j`: a finite set `A` of indices of `e` with least value `e i₀` is related to every `j`
with `e i₀ ≤ e' j`, and there are at least `#A` of these by the counting condition at `e i₀`.

When both families are sorted in decreasing order and indexed by `Fin s` and `Fin t`, the counting
condition says that the `i`-th largest member of `e` is at most the `i`-th largest member of `e'`,
and in particular that `s ≤ t` as soon as `s` is nonzero. Applied to the elementary divisors of
finitely generated torsion modules over a discrete valuation ring, these are the comparisons of
`s(N) ≤ s(M)` and of `d_i(N) ≤ d_i(M)` for a submodule `N` of `M`.

## Main results

* `Fintype.exists_injective_forall_le_iff_forall_card_le`: a dominating injection exists exactly
  when the counting condition holds.
* `Finset.exists_injOn_forall_le_of_forall_card_le`: for finite sets satisfying the counting
  condition, a dominating injection can be chosen to fix the common elements.
* `Fin.exists_lt_and_le_of_forall_card_le`: for decreasing families on `Fin s` and `Fin t`
  satisfying the counting condition, every index `i < s` is also `< t`, and the `i`-th members
  compare.
* `Fin.exists_lt_and_le_of_forall_card_le_add`: if the counts of `e` exceed those of `e'` by at
  most `c`, then the `(i + c)`-th member of `e` is at most the `i`-th member of `e'`.
* `Fintype.card_filter_le_le_add_of_forall_card_filter_lt_le_add`: for positive families in `ℕ`,
  the counts `#{i | k < e i}` of members exceeding each `k` control the counts above every
  threshold.
* `Finite.exists_lt_forall_lt_iff_le`: in a dense order, the members of a finite family that are at
  least `r` are those above some `t < r`, so that counts for strict thresholds determine the counts
  for thresholds.
-/

public section

open Finset Function

variable {α : Type*} [LinearOrder α]

/-- **Strict thresholds.** For a finite family `c` in a dense linear order and `a < r`, there is a
threshold `t` strictly between `a` and `r` such that a member of `c` exceeds `t` exactly when it is
at least `r`. -/
theorem Finite.exists_lt_forall_lt_iff_le [DenselyOrdered α] {ι : Type*} [Finite ι] (c : ι → α)
    {a r : α} (har : a < r) : ∃ t, a < t ∧ t < r ∧ ∀ i, t < c i ↔ r ≤ c i := by
  have := Fintype.ofFinite ι
  -- `t` lies above `a` and above all the members of `c` below `r`
  let s : Finset α := insert a ((univ.filter fun i ↦ c i < r).image c)
  have hs : s.max' (insert_nonempty _ _) < r := by
    simp [s, max'_lt_iff, har]
  obtain ⟨t, hst, htr⟩ := exists_between hs
  refine ⟨t, (s.le_max' a (mem_insert_self _ _)).trans_lt hst, htr, fun i ↦
    ⟨fun hi ↦ le_of_not_gt fun hir ↦ ?_, htr.trans_le⟩⟩
  exact (hi.trans_le (s.le_max' _ (by simpa [s] using Or.inr ⟨i, hir, rfl⟩))).not_gt hst

/-- **Domination of finite families.** For finite families `e : ι → α` and `e' : κ → α` in a
linear order, there is an injection `σ : ι → κ` with `e i ≤ e' (σ i)` for every `i` exactly when,
for every threshold `a`, at least as many members of `e'` as of `e` are at least `a`. -/
theorem Fintype.exists_injective_forall_le_iff_forall_card_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] (e : ι → α) (e' : κ → α) :
    (∃ σ : ι → κ, Injective σ ∧ ∀ i, e i ≤ e' (σ i)) ↔
      ∀ a, #{i | a ≤ e i} ≤ #{j | a ≤ e' j} := by
  constructor
  · rintro ⟨σ, hσ, hle⟩ a
    refine card_le_card_of_injOn σ (fun i hi ↦ ?_) hσ.injOn
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hi ⊢
    exact hi.trans (hle i)
  · intro h
    refine (Fintype.all_card_le_filter_rel_iff_exists_injective fun i j ↦ e i ≤ e' j).mp
      fun A ↦ ?_
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    -- `A` is related to every `j` lying above its least value `e i₀`.
    obtain ⟨i₀, hi₀, hmin⟩ := A.exists_min_image e hA
    calc #A ≤ #{i | e i₀ ≤ e i} :=
          card_le_card fun i hi ↦ by simpa using hmin i hi
      _ ≤ #{j | e i₀ ≤ e' j} := h (e i₀)
      _ ≤ #{j | ∃ i ∈ A, e i ≤ e' j} :=
          card_le_card fun j hj ↦ by
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            exact ⟨i₀, hi₀, hj⟩

/-- **Domination of finite sets, fixing the common elements.** Let `s` and `t` be finite sets in a
linear order such that, for every threshold `a`, at least as many elements of `t` as of `s` are at
least `a`. Then there is an injection `f` of `s` into `t` with `x ≤ f x` for every `x ∈ s`, which
fixes the elements of `s ∩ t`. -/
theorem Finset.exists_injOn_forall_le_of_forall_card_le {s t : Finset α}
    (h : ∀ a, #{x ∈ s | a ≤ x} ≤ #{x ∈ t | a ≤ x}) :
    ∃ f : α → α, Set.MapsTo f s t ∧ Set.InjOn f s ∧ (∀ x ∈ s, x ≤ f x) ∧
      ∀ x ∈ s, x ∈ t → f x = x := by
  -- Match `s \ t` with `t \ s`; the counting condition passes to the differences.
  have hcard (a : α) : #{x : ↥(s \ t) | a ≤ x} ≤ #{x : ↥(t \ s) | a ≤ x} := by
    have hsub (u : Finset α) : #{x : ↥u | a ≤ x} = #{x ∈ u | a ≤ x} := by
      rw [univ_eq_attach, filter_attach (a ≤ ·), card_map, card_attach]
    have hf (u w : Finset α) : {x ∈ u \ w | a ≤ x} = {x ∈ u | a ≤ x} \ {x ∈ w | a ≤ x} := by grind
    rw [hsub, hsub, hf, hf]
    exact card_sdiff_le_card_sdiff_iff.mpr (h a)
  obtain ⟨σ, hσ, hle⟩ := (Fintype.exists_injective_forall_le_iff_forall_card_le _ _).mpr hcard
  have hσt (x) : (σ x : α) ∈ t ∧ (σ x : α) ∉ s := mem_sdiff.mp (σ x).property
  refine ⟨fun x => if hx : x ∈ s \ t then σ ⟨x, hx⟩ else x, fun x hx => ?_, fun x hx y hy hxy => ?_,
    fun x _ => ?_, fun x _ hxt => by simp [hxt]⟩
  · dsimp only
    split_ifs with hxt
    · exact (hσt _).1
    · by_contra hx'
      exact hxt (mem_sdiff.mpr ⟨hx, hx'⟩)
  · dsimp only at hxy
    split_ifs at hxy with hxt hyt hyt
    · exact congrArg Subtype.val (hσ (Subtype.ext hxy))
    · exact absurd (hxy ▸ hy) (hσt _).2
    · exact absurd (hxy ▸ hx) (hσt _).2
    · exact hxy
  · dsimp only
    split_ifs with hxt
    · exact hle ⟨x, hxt⟩
    · exact le_rfl

/-- **Domination of sorted families.** Let `e : Fin s → α` and `e' : Fin t → α` be decreasing,
and suppose that for every threshold `a` at least as many members of `e'` as of `e` are at least
`a`. Then every index `i < s` satisfies `i < t`, and the `i`-th member of `e` is at most the `i`-th
member of `e'`. -/
theorem Fin.exists_lt_and_le_of_forall_card_le {s t : ℕ} {e : Fin s → α} {e' : Fin t → α}
    (he : Antitone e) (he' : Antitone e') (h : ∀ a, #{i | a ≤ e i} ≤ #{j | a ≤ e' j})
    (i : Fin s) : ∃ hi : (i : ℕ) < t, e i ≤ e' ⟨i, hi⟩ := by
  by_contra hcon
  push Not at hcon
  -- The members `e 0, …, e i` are all at least `e i`, so at least `i + 1` members of `e'` are.
  have hcard : (i : ℕ) + 1 ≤ #{j | e i ≤ e' j} := by
    refine le_trans ?_ (h (e i))
    rw [← Fin.card_Iic i]
    exact card_le_card fun i' hi' ↦ by simpa using he (Finset.mem_Iic.mp hi')
  -- But a member `e' j` at least `e i` must have `j < i`: otherwise `e' j ≤ e' i < e i`.
  have hlt : #{j | e i ≤ e' j} ≤ (i : ℕ) := by
    refine (card_le_card_of_injOn (fun j : Fin t ↦ (j : ℕ)) (fun j hj ↦ ?_)
      Fin.val_injective.injOn).trans_eq (card_range _)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, coe_range, Set.mem_Iio] at hj ⊢
    by_contra hij
    push Not at hij
    have hit : (i : ℕ) < t := hij.trans_lt j.isLt
    exact (hj.trans (he' (Fin.le_iff_val_le_val.mpr hij : (⟨i, hit⟩ : Fin t) ≤ j))).not_gt
      (hcon hit)
  omega

/-- **Domination of sorted families up to a shift.** Let `e : Fin s → α` and `e' : Fin t → α` be
decreasing, and suppose that for every threshold `a` at most `c` more members of `e` than of `e'`
are at least `a`. Then every index `i` with `i + c < s` satisfies `i < t`, and the `(i + c)`-th
member of `e` is at most the `i`-th member of `e'`. -/
theorem Fin.exists_lt_and_le_of_forall_card_le_add {s t c : ℕ} {e : Fin s → α} {e' : Fin t → α}
    (he : Antitone e) (he' : Antitone e') (h : ∀ a, #{i | a ≤ e i} ≤ #{j | a ≤ e' j} + c)
    (i : ℕ) (hi : i + c < s) : ∃ hi' : i < t, e ⟨i + c, hi⟩ ≤ e' ⟨i, hi'⟩ := by
  induction c generalizing s with
  | zero => exact Fin.exists_lt_and_le_of_forall_card_le he he' h ⟨i, hi⟩
  | succ c ih =>
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine ih (e := fun l ↦ e l.succ) (fun l l' hll' ↦ he (Fin.succ_le_succ_iff.2 hll'))
      (fun a ↦ ?_) (by omega)
    -- dropping the largest member `e 0` lowers every nonzero count by one
    rcases Nat.eq_zero_or_pos #{l : Fin s | a ≤ e l.succ} with h0 | hpos
    · omega
    obtain ⟨l₀, hl₀⟩ := card_pos.1 hpos
    have h0 : a ≤ e 0 := (by simpa using hl₀ : a ≤ e l₀.succ).trans (he (Fin.zero_le _))
    have := h a
    rw [Fin.card_filter_univ_succ', ite_eq_left h0] at this
    omega

/-- **Counts above thresholds from counts of exceeding members.** For families `e : ι → ℕ` and
`e' : κ → ℕ` with `e` positive, if for every `k` at most `c` more members of `e` than of `e'`
exceed `k`, then for every threshold `a` at most `c` more members of `e` than of `e'` are at
least `a`. -/
theorem Fintype.card_filter_le_le_add_of_forall_card_filter_lt_le_add {ι κ : Type*} [Fintype ι]
    [Fintype κ] {e : ι → ℕ} {e' : κ → ℕ} {c : ℕ} (he : ∀ i, 0 < e i)
    (h : ∀ k, #{i | k < e i} ≤ #{j | k < e' j} + c) (a : ℕ) :
    #{i | a ≤ e i} ≤ #{j | a ≤ e' j} + c := by
  rcases a with _ | k
  · calc #{i | 0 ≤ e i} = #{i | 0 < e i} := by simp [he]
      _ ≤ #{j | 0 < e' j} + c := h 0
      _ ≤ #{j | 0 ≤ e' j} + c :=
        Nat.add_le_add_right (card_le_card (monotone_filter_right _ fun _ _ ↦ le_of_lt)) _
  · simpa only [Nat.add_one_le_iff] using h k
