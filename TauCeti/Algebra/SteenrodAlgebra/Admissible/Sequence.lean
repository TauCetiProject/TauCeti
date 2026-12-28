/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.List.ToFinsupp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Finsupp.Weight

/-!
# Admissible sequences

A sequence `i₁, …, iₖ` of positive integers is *admissible* for a number `p` if `iⱼ ≥ p iⱼ₊₁` for
all `j`. For a prime `p` these sequences index the Serre–Cartan basis of the algebra of reduced
powers, which for `p = 2` is the mod 2 Steenrod algebra with its basis `Sq^i₁ ⋯ Sq^iₖ`.

An admissible sequence is determined by the numbers `rⱼ = iⱼ - p iⱼ₊₁`, where `iₖ₊₁ = 0`, and these
are arbitrary natural numbers, almost all zero. They are the exponents of a monomial
`ξ₁ ^ r₁ ξ₂ ^ r₂ ⋯` in the dual algebra, and Milnor used this correspondence to compare the
Serre–Cartan basis with the monomials. This file contains the correspondence and what it does to
degrees.

## Main definitions

* `TauCeti.IsAdmissibleSequence`: admissible sequences.
* `TauCeti.admissibleExponent`: the exponents `rⱼ`.
* `TauCeti.admissibleExponentEquiv`: for `p ≠ 0`, admissible sequences correspond to exponents.

## Main results

* `TauCeti.IsAdmissibleSequence.filter_ne_zero_of_isChain`: a sequence with `iⱼ ≥ p iⱼ₊₁` for
  all `j` becomes admissible when its zeros are removed.
* `TauCeti.IsAdmissibleSequence.weight_pow_admissibleExponent`: `∑ rⱼ p ^ (j - 1) = i₁` for
  admissible sequences.
* `TauCeti.IsAdmissibleSequence.weight_pow_sub_one_admissibleExponent`:
  `∑ rⱼ (p ^ j - 1) = (p - 1) ∑ iⱼ` for admissible sequences.

## References

* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171, §4.
-/

public section

open Finset Finsupp

namespace TauCeti

variable {p : ℕ}

/-- A list `i₁, …, iₖ` of natural numbers is an *admissible sequence* for `p` if its entries are
positive and `iⱼ ≥ p iⱼ₊₁` for all `j`. -/
def IsAdmissibleSequence (p : ℕ) (l : List ℕ) : Prop :=
  l.IsChain (fun i j ↦ p * j ≤ i) ∧ 0 ∉ l

/-- The definition of admissible sequences. -/
theorem isAdmissibleSequence_iff {l : List ℕ} :
    IsAdmissibleSequence p l ↔ l.IsChain (fun i j ↦ p * j ≤ i) ∧ 0 ∉ l :=
  Iff.rfl

@[simp]
theorem isAdmissibleSequence_nil : IsAdmissibleSequence p [] := by
  simp [isAdmissibleSequence_iff]

/-- A sequence `i, i₁, …` is admissible if `i` is positive, `i ≥ p i₁` and the rest is
admissible. -/
@[simp]
theorem isAdmissibleSequence_cons {i : ℕ} {l : List ℕ} :
    IsAdmissibleSequence p (i :: l) ↔
      i ≠ 0 ∧ p * l.headD 0 ≤ i ∧ IsAdmissibleSequence p l := by
  cases l <;> simp only [isAdmissibleSequence_iff] <;> grind

/-- Removing the zeros from a sequence `i₁, …, iₖ` with `iⱼ ≥ p iⱼ₊₁` gives an admissible
sequence. -/
theorem IsAdmissibleSequence.filter_ne_zero_of_isChain {l : List ℕ}
    (hl : l.IsChain fun i j ↦ p * j ≤ i) : IsAdmissibleSequence p (l.filter (· ≠ 0)) := by
  have : IsTrans ℕ fun i j ↦ p * j ≤ i := ⟨fun a b c hab hbc ↦ by
    rcases p.eq_zero_or_pos with rfl | hp
    · simp
    · exact hbc.trans ((Nat.le_mul_of_pos_left b hp).trans hab)⟩
  exact isAdmissibleSequence_iff.2 ⟨hl.sublist List.filter_sublist, by simp⟩

/-- A sequence with `iⱼ ≥ p iⱼ₊₁` which starts with zero vanishes. -/
theorem _root_.List.IsChain.filter_ne_zero_eq_nil {i : ℕ} {l : List ℕ} (hp : p ≠ 0)
    (hl : (i :: l).IsChain fun i j ↦ p * j ≤ i) (hi : i = 0) : l.filter (· ≠ 0) = [] := by
  induction l generalizing i with
  | nil => simp
  | cons j l ih =>
    obtain ⟨h, hl⟩ := List.isChain_cons_cons.1 hl
    have hj : j = 0 := by simpa [hi, hp] using h
    simpa [hj] using ih hl hj

/-- The exponents `rⱼ = iⱼ - p iⱼ₊₁` of a sequence `i₁, i₂, …`, extended by zero. The value at `s`
is `r` with index `s + 1`. -/
noncomputable def admissibleExponent (p : ℕ) (l : List ℕ) : ℕ →₀ ℕ :=
  l.toFinsupp - p • l.tail.toFinsupp

@[simp]
theorem admissibleExponent_apply (l : List ℕ) (s : ℕ) :
    admissibleExponent p l s = l.getD s 0 - p * l.getD (s + 1) 0 := by
  simp [admissibleExponent, List.getD_eq_getElem?_getD]

@[simp]
theorem admissibleExponent_nil : admissibleExponent p [] = 0 := by
  ext s
  simp

/-- The exponents of `i, i₁, …` are `i - p i₁`, followed by those of `i₁, …`. -/
theorem admissibleExponent_cons (i : ℕ) (l : List ℕ) :
    admissibleExponent p (i :: l) =
      single 0 (i - p * l.headD 0) + (admissibleExponent p l).mapDomain (· + 1) := by
  ext s
  cases s with
  | zero => cases l <;> simp [mapDomain_of_notMem_range]
  | succ s => simp [mapDomain_apply_of_injective (add_left_injective 1)]

namespace IsAdmissibleSequence

/-- The first entry of an admissible sequence is `∑ rⱼ p ^ (j - 1)`. -/
theorem weight_pow_admissibleExponent {l : List ℕ} (hl : IsAdmissibleSequence p l) :
    weight (fun s ↦ p ^ s) (admissibleExponent p l) = l.headD 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨-, hi, hl⟩ := isAdmissibleSequence_cons.1 hl
    have h : weight (fun s ↦ p ^ s) ((admissibleExponent p l).mapDomain (· + 1)) =
        p * l.headD 0 := by
      rw [Finsupp.weight_mapDomain,
        show (fun s ↦ p ^ s) ∘ (· + 1) = p • fun s ↦ p ^ s from funext fun s ↦ pow_succ' p s,
        Finsupp.weight_smul_left, ih hl, smul_eq_mul]
    rw [admissibleExponent_cons, map_add, h, weight_single]
    simpa using Nat.sub_add_cancel hi

/-- The exponents of an admissible sequence satisfy `∑ rⱼ (p ^ j - 1) = (p - 1) ∑ iⱼ`. -/
theorem weight_pow_sub_one_admissibleExponent {l : List ℕ} (hl : IsAdmissibleSequence p l) :
    weight (fun s ↦ p ^ (s + 1) - 1) (admissibleExponent p l) = (p - 1) * l.sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨-, hi, hl⟩ := isAdmissibleSequence_cons.1 hl
    -- Shifting the exponents adds `(p - 1) p ^ (s + 1)` to the weight of the exponent at `s`.
    have h : weight (fun s ↦ p ^ (s + 1) - 1) ((admissibleExponent p l).mapDomain (· + 1)) =
        (p - 1) * l.sum + (p - 1) * (p * l.headD 0) := by
      rw [Finsupp.weight_mapDomain, ← ih hl, ← hl.weight_pow_admissibleExponent, weight_apply,
        weight_apply, weight_apply, Finsupp.mul_sum, Finsupp.mul_sum, ← sum_add]
      refine sum_congr fun s _ ↦ ?_
      rcases p.eq_zero_or_pos with rfl | hp
      · simp
      · have h₁ : 1 ≤ p ^ (s + 1) := Nat.one_le_pow _ _ hp
        have h₂ : 1 ≤ p ^ (s + 1 + 1) := Nat.one_le_pow _ _ hp
        simp only [smul_eq_mul, Function.comp_apply]
        zify [h₁, h₂, hp]
        ring
    rw [admissibleExponent_cons, map_add, h, weight_single, List.sum_cons, mul_add]
    have := congrArg ((p - 1) * ·) (Nat.sub_add_cancel hi)
    simp only [mul_add, zero_add, pow_one, smul_eq_mul] at this ⊢
    linarith

end IsAdmissibleSequence

/-- An admissible sequence is determined by its exponents. -/
theorem admissibleExponent_injOn :
    Set.InjOn (admissibleExponent p) {l | IsAdmissibleSequence p l} := by
  intro l hl l' hl' h
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons i' l' =>
      have := IsAdmissibleSequence.weight_pow_admissibleExponent hl'
      rw [← h, admissibleExponent_nil, map_zero] at this
      exact absurd this.symm (isAdmissibleSequence_cons.1 hl').1
  | cons i l ih =>
    have hw := IsAdmissibleSequence.weight_pow_admissibleExponent hl
    rw [h, IsAdmissibleSequence.weight_pow_admissibleExponent hl'] at hw
    cases l' with
    | nil => simp_all
    | cons i' l' =>
      have ht : admissibleExponent p l = admissibleExponent p l' := by
        ext s
        simpa using DFunLike.congr_fun h (s + 1)
      simp only [Set.mem_ofPred_eq, isAdmissibleSequence_cons] at hl hl'
      rw [ih hl.2.2 hl'.2.2 ht]
      simpa using hw.symm

/-- For `p ≠ 0`, every finitely supported family of exponents belongs to an admissible sequence. -/
private theorem exists_isAdmissibleSequence_admissibleExponent_eq (hp : p ≠ 0) (c : ℕ →₀ ℕ) :
    ∃ l, IsAdmissibleSequence p l ∧ admissibleExponent p l = c := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ s, n ≤ s → c s = 0 := by
    obtain ⟨n, hn⟩ := c.support.exists_nat_subset_range
    exact ⟨n, fun s hs ↦ by_contra fun h ↦
      absurd (hn (mem_support_iff.2 h)) (by simpa using hs)⟩
  induction n generalizing c with
  | zero => exact ⟨[], by simp, by ext s; simp [hn s (Nat.zero_le s)]⟩
  | succ n ih =>
    have hc : c = single 0 (c 0) +
        (c.comapDomain (· + 1) (add_left_injective 1).injOn).mapDomain (· + 1) :=
      (single_add_erase 0 c).symm.trans
        (congrArg (single 0 (c 0) + ·) (mapDomain_comapDomain_nat_add_one c).symm)
    obtain ⟨l, hl, hlc⟩ := ih (c.comapDomain (· + 1) (add_left_injective 1).injOn) fun s hs ↦ by
      simpa using hn (s + 1) (by lia)
    by_cases h0 : c 0 + p * l.headD 0 = 0
    · obtain rfl : l = [] := by
        cases l with
        | nil => rfl
        | cons i l => simp [hp, (isAdmissibleSequence_cons.1 hl).1] at h0
      refine ⟨[], by simp, ?_⟩
      rw [hc, ← hlc, (Nat.add_eq_zero_iff.1 h0).1]
      simp
    · refine ⟨(c 0 + p * l.headD 0) :: l,
        isAdmissibleSequence_cons.2 ⟨h0, Nat.le_add_left _ _, hl⟩, ?_⟩
      rw [admissibleExponent_cons, hlc, Nat.add_sub_cancel]
      exact hc.symm

/-- **Admissible sequences correspond to exponents of monomials**: for `p ≠ 0`, the map
`(i₁, i₂, …) ↦ (i₁ - p i₂, i₂ - p i₃, …)` is a bijection from admissible sequences to finitely
supported sequences of natural numbers. -/
noncomputable def admissibleExponentEquiv (hp : p ≠ 0) :
    {l // IsAdmissibleSequence p l} ≃ (ℕ →₀ ℕ) :=
  .ofBijective (fun l ↦ admissibleExponent p l)
    ⟨fun l l' h ↦ Subtype.ext (admissibleExponent_injOn l.property l'.property h), fun c ↦
      (exists_isAdmissibleSequence_admissibleExponent_eq hp c).elim fun l h ↦ ⟨⟨l, h.1⟩, h.2⟩⟩

@[simp]
theorem admissibleExponentEquiv_apply (hp : p ≠ 0) (l : {l // IsAdmissibleSequence p l}) :
    admissibleExponentEquiv hp l = admissibleExponent p l := (rfl)

end TauCeti
