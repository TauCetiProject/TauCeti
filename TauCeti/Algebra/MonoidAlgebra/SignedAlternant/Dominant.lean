/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import TauCeti.Algebra.MonoidAlgebra.SignedAlternant
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
import Mathlib.Data.Int.Order.Units
import Mathlib.Order.Interval.Finset.Nat

/-!
# Signed alternants of dominant weights

Let `ε` label a finite set `ι`, and let `l` be a map from `ι` to a linear order that is injective
on each label. Call `κ : ι → A` strictly dominant if it is strictly increasing in `l` on each label.
The strictly dominant exponents represent the regular orbits of the group `fiberSubgroup ε` of the
permutations that preserve the labels:

* the signed alternant of a strictly dominant `κ` has coefficient `1` at `κ` and `0` at every other
  strictly dominant exponent;
* every exponent is, up to a permutation preserving the labels, increasing in `l` on each label
  (`TauCeti.exists_mem_fiberSubgroup_le`);
* a Weyl antisymmetric function vanishes at the exponents that take a value twice on a label
  (`TauCeti.IsWeylAntisymm.apply_eq_zero`).

For integral exponents let `δ a` be the number of the `b` with the label of `a` and `l b < l a`.
This is the half sum of the positive roots up to a constant on each label. Then `ν` is dominant,
that is `TauCeti.IsKDominant` for the order opposite to `l`, if and only if `ν + δ` is strictly
dominant. Hence an antisymmetric function is determined by its values at the `ν + δ` with `ν`
dominant. This is how the multiplicity of an irreducible character is read off from one coefficient
in Weyl's character formula.

## Main results

* `TauCeti.coeff_signedAlternant_of_lt`: the coefficients at strictly dominant exponents.
* `TauCeti.isKDominant_toDual_iff_add_card_lt`: `ν` is dominant if and only if `ν + δ` is strictly
  dominant.
* `TauCeti.IsKDominant.coeff_signedAlternant_add_card_lt`: the coefficient of the alternant of
  `ν + δ` at `ν' + δ`, for dominant `ν` and `ν'`.
* `TauCeti.exists_isKDominant_forall_isWeylAntisymm`: the value of an antisymmetric function at any
  exponent is `0` or up to sign its value at some `ν + δ` with `ν` dominant.

## Provenance

Adapted from `New.Orbital.alternant_coeff_of_isKDominant`,
`New.Orbital.isKDominant_sub_lowerCount` and `New.Orbital.exists_sign_isKDominant` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the labels
are signs, `l` is integral and injective, and the coefficients are complex.
-/

public section

open Finset

namespace TauCeti

open AddMonoidAlgebra Equiv Function

variable {ι S α A R : Type*} [LinearOrder α] {ε : ι → S} {l : ι → α}

section Order

variable [LinearOrder A]

variable [Fintype ι] [DecidableEq ι] [Ring R]

/-- **Coefficients at strictly dominant exponents.** If `κ` and `κ'` are strictly increasing in `l`
on each label, the coefficient of the signed alternant of `κ` at `κ'` is `1` if `κ' = κ`, and `0`
otherwise. -/
theorem coeff_signedAlternant_of_lt (hl : Injective fun a ↦ (ε a, l a)) {κ κ' : ι → A}
    (hκ : ∀ a b, ε a = ε b → l a < l b → κ a < κ b)
    (hκ' : ∀ a b, ε a = ε b → l a < l b → κ' a < κ' b) :
    (signedAlternant R ε κ).coeff κ' = if κ' = κ then 1 else 0 := by
  have hinj : Injective fun a ↦ (ε a, κ a) := fun a b h ↦ by
    obtain ⟨hε, hab⟩ := Prod.ext_iff.1 h
    refine hl (Prod.ext hε (le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_)))
    · exact (hκ b a hε.symm hlt).ne' hab
    · exact (hκ a b hε hlt).ne hab
  split_ifs with h
  · rw [h, coeff_signedAlternant_self hinj]
  by_contra hne
  obtain ⟨w, hw, rfl⟩ := exists_of_coeff_signedAlternant_ne_zero hne
  have hεw := mem_fiberSubgroup.1 hw
  -- Let `i` be a moved index with the largest `l`, and `w j = i`. Both `w i` and `j` are moved.
  obtain ⟨i, hi, hmax⟩ := w.supportFinset.exists_max_image l
    (nonempty_of_ne_empty fun h1 ↦ h (by rw [Perm.supportFinset_eq_empty_iff.1 h1]; simp))
  obtain ⟨j, rfl⟩ := w.surjective i
  have hj : w j ≠ j := fun hj ↦ Perm.mem_supportFinset_iff.1 hi (congrArg w hj)
  have hlt {a : ι} (ha : a ∈ w.supportFinset) (hε : ε a = ε (w j)) (hne : a ≠ w j) :
      l a < l (w j) :=
    (hmax a ha).lt_of_ne fun h ↦ hne (hl (Prod.ext hε h))
  have h1 : κ (w (w j)) < κ (w j) :=
    hκ _ _ (hεw _)
      (hlt (Perm.apply_mem_supportFinset.2 hi) (hεw _) (Perm.mem_supportFinset_iff.1 hi))
  have h2 : κ (w j) < κ (w (w j)) :=
    hκ' _ _ (hεw j).symm (hlt (Perm.mem_supportFinset_iff.2 hj) (hεw j).symm hj.symm)
  exact h1.asymm h2

end Order

section Integral

variable [Fintype ι] [DecidableEq S]

/-- Let `δ a` be the number of the `b` with the label of `a` and `l b < l a`. A weight `ν` is
dominant, that is increasing in `l` on each label, if and only if `ν + δ` is strictly increasing in
`l` on each label. -/
theorem isKDominant_toDual_iff_add_card_lt (hl : Injective fun a ↦ (ε a, l a)) {ν : ι → ℤ} :
    IsKDominant ε (OrderDual.toDual ∘ l) ν ↔ ∀ a b, ε a = ε b → l a < l b →
      ν a + #{c | ε c = ε a ∧ l c < l a} < ν b + #{c | ε c = ε b ∧ l c < l b} := by
  classical
  let below (a : ι) : Finset ι := {c | ε c = ε a ∧ l c < l a}
  have hsub {a b : ι} (hε : ε a = ε b) (hab : l a < l b) : below a ⊂ below b := by
    refine (ssubset_iff_of_subset fun c hc ↦ ?_).2 ⟨a, by simp [below, hε, hab], by simp [below]⟩
    simp only [below, mem_filter_univ] at hc ⊢
    exact ⟨hc.1.trans hε, hc.2.trans hab⟩
  rw [isKDominant_iff]
  -- The two cardinalities in the statement are those of `below a` and `below b`, by definition.
  change _ ↔ ∀ a b, ε a = ε b → l a < l b → ν a + #(below a) < ν b + #(below b)
  refine ⟨fun hν a b hε hab ↦ ?_, fun h b a hε hab ↦ ?_⟩
  · exact add_lt_add_of_le_of_lt (hν b a hε.symm (OrderDual.toDual_lt_toDual.2 hab))
      (Int.ofNat_lt.2 (card_lt_card (hsub hε hab)))
  · -- The indices `c` with `l a ≤ l c < l b` have distinct values `ν c + δ c` in an interval.
    replace hab : l a < l b := OrderDual.toDual_lt_toDual.1 hab
    let κ (c : ι) : ℤ := ν c + #(below c)
    have hmem {c : ι} (hc : c ∈ below b \ below a) : ε c = ε b ∧ l c < l b ∧ l a ≤ l c := by
      simp only [below, mem_sdiff, mem_filter_univ, not_and, not_lt] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2 (hc.1.1.trans hε)⟩
    have hmaps : Set.MapsTo κ ↑(below b \ below a) ↑(Ico (κ a) (κ b)) := fun c hc ↦ by
      obtain ⟨hcε, hcb, hac⟩ := hmem hc
      refine coe_Ico (κ a) (κ b) ▸ ⟨?_, h c b hcε hcb⟩
      rcases hac.lt_or_eq with hlt | heq
      · exact (h a c (hε.symm.trans hcε.symm) hlt).le
      · exact (congrArg κ (hl (Prod.ext (hε.symm.trans hcε.symm) heq))).le
    have hinj : Set.InjOn κ ↑(below b \ below a) := fun c hc d hd hcd ↦ by
      have hεcd := (hmem hc).1.trans (hmem hd).1.symm
      refine hl (Prod.ext hεcd (le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_)))
      · exact (h d c hεcd.symm hlt).ne' hcd
      · exact (h c d hεcd hlt).ne hcd
    have hcard := card_le_card_of_injOn κ hmaps hinj
    have hsdiff := card_sdiff_add_card_eq_card (hsub hε.symm hab).subset
    have hIco := Int.card_Ico_of_le _ _ (h a b hε.symm hab).le
    simp only [κ] at hcard hIco
    omega

/-- **Coefficients at dominant weights.** Let `δ a` be the number of the `b` with the label of `a`
and `l b < l a`. For dominant `ν` and `ν'` the coefficient of the signed alternant of `ν + δ` at
`ν' + δ` is `1` if `ν' = ν`, and `0` otherwise. -/
theorem IsKDominant.coeff_signedAlternant_add_card_lt [DecidableEq ι] [Ring R]
    (hl : Injective fun a ↦ (ε a, l a)) {ν ν' : ι → ℤ}
    (hν : IsKDominant ε (OrderDual.toDual ∘ l) ν) (hν' : IsKDominant ε (OrderDual.toDual ∘ l) ν') :
    (signedAlternant R ε fun a ↦ ν a + #{b | ε b = ε a ∧ l b < l a}).coeff
      (fun a ↦ ν' a + #{b | ε b = ε a ∧ l b < l a}) = if ν' = ν then 1 else 0 := by
  rw [coeff_signedAlternant_of_lt hl ((isKDominant_toDual_iff_add_card_lt hl).1 hν)
    ((isKDominant_toDual_iff_add_card_lt hl).1 hν')]
  simp [funext_iff]

/-- **Reduction to dominant weights.** Let `δ a` be the number of the `b` with the label of `a` and
`l b < l a`. For every exponent `γ` there are `s` in `{-1, 0, 1}` and a dominant weight `ν`
such that `t γ = s * t (ν + δ)` for all Weyl antisymmetric functions `t`. -/
theorem exists_isKDominant_forall_isWeylAntisymm [DecidableEq ι] (R : Type*) [Ring R]
    [NoZeroDivisors R] [CharZero R] (hl : Injective fun a ↦ (ε a, l a)) (γ : ι → ℤ) :
    ∃ (s : ℤ) (ν : ι → ℤ), |s| ≤ 1 ∧ IsKDominant ε (OrderDual.toDual ∘ l) ν ∧
      ∀ t : (ι → ℤ) → R, IsWeylAntisymm ε t →
        t γ = (s : R) * t fun a ↦ ν a + #{b | ε b = ε a ∧ l b < l a} := by
  by_cases! hγ : ∃ i j, ε i = ε j ∧ γ i = γ j ∧ i ≠ j
  · obtain ⟨i, j, hε, hγ, hij⟩ := hγ
    exact ⟨0, 0, by simp, isKDominant_iff.2 fun _ _ _ _ ↦ le_rfl,
      fun t ht ↦ by simp [ht.apply_eq_zero hij hε hγ]⟩
  -- Otherwise sorting makes `γ` strictly increasing on each label.
  obtain ⟨w, hw, hle⟩ := exists_mem_fiberSubgroup_le hl γ
  have hεw := mem_fiberSubgroup.1 hw
  let ν (a : ι) : ℤ := γ (w a) - #{b | ε b = ε a ∧ l b < l a}
  have hν (a : ι) : ν a + #{b | ε b = ε a ∧ l b < l a} = γ (w a) := sub_add_cancel _ _
  have hdom : IsKDominant ε (OrderDual.toDual ∘ l) ν := by
    refine (isKDominant_toDual_iff_add_card_lt hl).2 fun a b hε hab ↦ ?_
    rw [hν, hν]
    exact (hle a b hε hab.le).lt_of_ne fun h ↦ hab.ne (congrArg l (w.injective
      (hγ _ _ ((hεw a).trans (hε.trans (hεw b).symm)) h)))
  refine ⟨Perm.sign w, ν, (Int.isUnit_iff_abs_eq.1 (Units.isUnit _)).le, hdom, fun t ht ↦ ?_⟩
  rw [show (fun a ↦ ν a + #{b | ε b = ε a ∧ l b < l a}) = γ ∘ w from funext hν, ht.apply hw,
    ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

end Integral

end TauCeti
