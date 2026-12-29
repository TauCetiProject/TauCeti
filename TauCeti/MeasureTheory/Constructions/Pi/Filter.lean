/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Forall2
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Independent points filtered by a measurable set

Let `ρ` be a σ-finite measure, `E` a measurable set, and `x 0, …, x (k - 1)` the coordinates of the
product of `k` copies of `ρ`. Keep the points `x i` that lie in `E`, in their order. For sets
`S₁, …, S_r`, this file computes the product measure of the set of families `x` with exactly `r`
kept points, the `l`-th of which lies in `S_l`: it is `C(k, r) ρ(Eᶜ)^(k - r) ∏_l ρ(E ∩ S_l)`. The
sets `S_l` need not be measurable; in general this is an identity of outer measures.

When `ρ` is a probability measure and the sets `S_l` are measurable, the points `x i` are
independent with law `ρ`, and the formula is the probability of an event. It gives the joint law of
the number of kept points and of the kept points themselves: the number of kept points is binomial,
and given this number the kept points are independent with law `ρ` conditioned on `E`.

This is the computation behind the thinning of a branching process, where each child of an
individual is kept or not independently of the others.

## Main statements

* `MeasureTheory.measurableSet_setOf_forall₂_filter_ofFn`: the set of these families is
  measurable when the sets `S_l` are.
* `MeasureTheory.Measure.pi_setOf_forall₂_filter_ofFn`: the product measure of this set, for
  arbitrary sets `S_l`.
-/

public section

open Set

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- The set of finite families whose points in the measurable set `E`, in order, belong to the
successive sets of the list `Ss` is measurable when these sets are. -/
theorem _root_.MeasureTheory.measurableSet_setOf_forall₂_filter_ofFn {E : Set α}
    [DecidablePred (· ∈ E)] (hE : MeasurableSet E) (k : ℕ) {Ss : List (Set α)}
    (hS : ∀ S ∈ Ss, MeasurableSet S) :
    MeasurableSet {x : Fin k → α |
      List.Forall₂ (· ∈ ·) ((List.ofFn x).filter (· ∈ E)) Ss} := by
  induction k generalizing Ss with
  | zero => simp
  | succ k ih =>
    have h0 : Measurable fun x : Fin (k + 1) → α ↦ x 0 := measurable_pi_apply 0
    have hs : Measurable fun (x : Fin (k + 1) → α) (i : Fin k) ↦ x i.succ := by fun_prop
    -- The first point lies outside `E`, or in `E` and in the first set of the list.
    cases Ss with
    | nil =>
      convert (h0 hE.compl).inter (hs (ih hS)) using 1
      ext x
      by_cases hx : x 0 ∈ E <;> simp [List.ofFn_succ, hx]
    | cons S Ss =>
      obtain ⟨hS0, hSs⟩ := List.forall_mem_cons.1 hS
      convert ((h0 hE.compl).inter (hs (ih hS))).union
        ((h0 (hE.inter hS0)).inter (hs (ih hSs))) using 1
      ext x
      by_cases hx : x 0 ∈ E <;> simp [List.ofFn_succ, hx]

/-- **Independent points filtered by a set.** Let `Ss` be a list of `r` sets. In the product of `k`
copies of a σ-finite measure `ρ`, the set of families with exactly `r` points in the measurable set
`E`, the `l`-th of them in the `l`-th set of `Ss`, has measure
`C(k, r) ρ(Eᶜ)^(k - r) ∏ ρ(E ∩ S)`, the product being over the sets `S` of the list. These sets need
not be measurable, so in general this is an identity of outer measures. When `ρ` is a probability
measure and they are measurable, it is the probability that, among `k` independent points of law
`ρ`, exactly `r` lie in `E`, the `l`-th of them in the `l`-th set. -/
theorem pi_setOf_forall₂_filter_ofFn (ρ : Measure α) [SigmaFinite ρ] {E : Set α}
    [DecidablePred (· ∈ E)] (hE : MeasurableSet E) (k : ℕ) (Ss : List (Set α)) :
    Measure.pi (fun _ : Fin k ↦ ρ)
        {x | List.Forall₂ (· ∈ ·) ((List.ofFn x).filter (· ∈ E)) Ss} =
      k.choose Ss.length * ρ Eᶜ ^ (k - Ss.length) * (Ss.map fun S ↦ ρ (E ∩ S)).prod := by
  induction k generalizing Ss with
  | zero =>
    rw [pi_of_empty]
    cases Ss <;> simp
  | succ k ih =>
    -- Split off the first point, and distinguish whether it lies in `E`.
    set A : Set (α × (Fin k → α)) :=
      {p | List.Forall₂ (· ∈ ·) ((p.1 :: List.ofFn p.2).filter (· ∈ E)) Ss} with hA
    have hpre : {x : Fin (k + 1) → α | List.Forall₂ (· ∈ ·) ((List.ofFn x).filter (· ∈ E)) Ss} =
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0 ⁻¹' A := by
      ext x
      simp [hA, List.ofFn_succ, Fin.tail_def, MeasurableEquiv.piFinSuccAbove]
    have hout : A \ (E ×ˢ univ) =
        Eᶜ ×ˢ {x | List.Forall₂ (· ∈ ·) ((List.ofFn x).filter (· ∈ E)) Ss} := by
      ext ⟨a, x⟩
      by_cases ha : a ∈ E <;> simp [hA, ha]
    rw [hpre, (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ρ) 0).measure_preimage_equiv,
      ← measure_inter_add_sdiff A (hE.prod .univ), hout, prod_prod, ih]
    cases Ss with
    | nil =>
      have hin : A ∩ (E ×ˢ univ) = ∅ := by
        ext ⟨a, x⟩
        by_cases ha : a ∈ E <;> simp [hA, ha]
      simp [hin, pow_succ']
    | cons S Ss =>
      have hin : A ∩ (E ×ˢ univ) =
          (E ∩ S) ×ˢ {x | List.Forall₂ (· ∈ ·) ((List.ofFn x).filter (· ∈ E)) Ss} := by
        ext ⟨a, x⟩
        by_cases ha : a ∈ E <;> simp [hA, ha]
      rw [hin, prod_prod, ih, List.length_cons, List.map_cons, List.prod_cons,
        Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]
      rcases le_or_gt k Ss.length with h | h
      · simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le h), Nat.cast_zero]
        ring
      · rw [show k - Ss.length = k - (Ss.length + 1) + 1 by omega]
        ring

end MeasureTheory.Measure
