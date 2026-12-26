/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PropertyCounts
public import TauCeti.Combinatorics.Enumerative.SignReversingInvolution.Basic
import Mathlib.Algebra.Ring.CharZero
import TauCeti.Data.Finset.Basic

/-!
# The involution of the combinatorial sieve

Let each object `x` of a finite type `A` have a set `P x` of properties, taken from a finite linear
order. On the pairs `(x, Y)` with `Y ⊆ P x`, signed by the parity of `#Y`, adding the least property
of `x` to `Y`, or removing it if it is there, is a sign-reversing involution. Its fixed points are
the pairs `(x, ∅)` for which `x` has no property. This is a bijective proof of inclusion–exclusion:
it matches the objects with no property and the pairs with `#Y` odd, taken together, with the pairs
with `#Y` even. The resulting identity between weights has no signs and holds in every additive
commutative monoid.

The element toggled is the least property of `x`, not the least element of `Y`: toggling the latter
would send both `(x, ∅)` and `(x, {i})` to `(x, ∅)`.

## Main definitions

* `TauCeti.sieveInvolution P`: the sign-reversing involution of the pairs `(x, Y)` with `Y ⊆ P x`.
* `TauCeti.noneSumOddEquivEven P`: the bijection from the objects with no property and the pairs
  with `#Y` odd onto the pairs with `#Y` even.

## Main results

* `TauCeti.sieveInvolution_eq_self_iff`: among the pairs `(x, Y)` with `Y ⊆ P x`, the fixed points
  are the pairs `(x, ∅)` with `P x = ∅`.
* `TauCeti.exactWeight_empty_add_sum_odd`: the weight of the objects with no property, plus the sum
  of `atLeastWeight P w Y` over the `Y` of odd size, is its sum over the `Y` of even size.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.6, equation (2.30) and the maps `σ` and `τ` after it.
* D. Zeilberger, *Garsia and Milne's bijective proof of the inclusion–exclusion principle*,
  Discrete Math. 51 (1984), 109–110.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/InclusionExclusion/SignReversingInvolution.lean`:
  `EnumerativeCombinatorics.sieveSigma`, `EnumerativeCombinatorics.sieveTau`,
  `EnumerativeCombinatorics.bijOn_sieveSigma`, `EnumerativeCombinatorics.sieveTau_eq_self_iff`,
  `EnumerativeCombinatorics.filter_sieveTau_eq_self`,
  `EnumerativeCombinatorics.isSignReversingInvolution_sieveTau` and
  `EnumerativeCombinatorics.sum_none_add_sum_odd_eq_sum_even`.
-/

public section

open Finset

open scoped symmDiff

namespace TauCeti

variable {A S : Type*} [Fintype A] [Fintype S]

section Involution

variable [LinearOrder S] (P : A → Finset S)

/-- **The involution of the combinatorial sieve.** On the pairs `(x, Y)` with `Y ⊆ P x`, signed by
the parity of `#Y`, toggle the least property of `x` in `Y`; the pairs `(x, ∅)` with `P x = ∅`
are fixed. -/
def sieveInvolution :
    SignReversingInvolution ({p | p.2 ⊆ P p.1} : Finset (A × Finset S)) fun p ↦ (-1) ^ #p.2 where
  toFun p := if h : p.2 ⊆ P p.1 ∧ (P p.1).Nonempty then (p.1, p.2 ∆ {(P p.1).min' h.2}) else p
  map_mem' p hp := by
    split_ifs with h
    · simpa using symmDiff_le_sup.trans
        (union_subset h.1 (singleton_subset_iff.2 (min'_mem _ h.2)))
    · exact hp
  map_of_notMem' p hp := dite_eq_right fun h ↦ hp (by simpa using h.1)
  map_map' p _ := by
    by_cases h : p.2 ⊆ P p.1 ∧ (P p.1).Nonempty
    · simp [h, symmDiff_le_sup.trans
        (union_subset h.1 (singleton_subset_iff.2 (min'_mem _ h.2)))]
    · simp [h]
  sign_map' p _ hne := by
    split_ifs at hne ⊢ with h
    · have hc := congrArg (fun n ↦ (-1 : ℤˣ) ^ n)
        (card_symmDiff_add_two_mul_card_inter p.2 {(P p.1).min' h.2})
      simpa [pow_add, pow_mul] using hc
    · exact absurd rfl hne
  sign_eq_one' p hp hfix := by
    have hp' : p.2 ⊆ P p.1 := by simpa using hp
    split_ifs at hfix with h
    · -- A pair with `P x` nonempty is moved.
      exact absurd (congrArg Prod.snd hfix) (by simp)
    · have hY : p.2 = ∅ := by
        simpa [not_nonempty_iff_eq_empty.1 fun hne ↦ h ⟨hp', hne⟩] using hp'
      simp [hY]

variable {P} {p : A × Finset S}

private theorem sieveInvolution_eq_dite : sieveInvolution P p =
    if h : p.2 ⊆ P p.1 ∧ (P p.1).Nonempty then (p.1, p.2 ∆ {(P p.1).min' h.2}) else p := (rfl)

/-- On a pair `(x, Y)` such that `x` has a property, the sieve involution toggles the least
property of `x` in `Y`. -/
theorem sieveInvolution_apply (hp : p.2 ⊆ P p.1) (h : (P p.1).Nonempty) :
    sieveInvolution P p = (p.1, p.2 ∆ {(P p.1).min' h}) := by
  rw [sieveInvolution_eq_dite, dite_eq_left ⟨hp, h⟩]

@[simp] theorem sieveInvolution_apply_of_eq_empty (h : P p.1 = ∅) :
    sieveInvolution P p = p := by
  simp [sieveInvolution_eq_dite, h]

variable (P p) in
@[simp] theorem fst_sieveInvolution : (sieveInvolution P p).1 = p.1 := by
  rw [sieveInvolution_eq_dite]
  split_ifs <;> rfl

/-- Among the pairs `(x, Y)` with `Y ⊆ P x`, those fixed by the sieve involution are the pairs
`(x, ∅)` such that `x` has no property. -/
theorem sieveInvolution_eq_self_iff (hp : p.2 ⊆ P p.1) :
    sieveInvolution P p = p ↔ P p.1 = ∅ ∧ p.2 = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ sieveInvolution_apply_of_eq_empty h.1⟩
  obtain hP | hP := (P p.1).eq_empty_or_nonempty
  · exact ⟨hP, subset_empty.1 (hP ▸ hp)⟩
  · rw [sieveInvolution_apply hp hP] at h
    simpa using congrArg Prod.snd h

variable (P)

/-- The set of the fixed points of the sieve involution among the pairs `(x, Y)` with `Y ⊆ P x` is
the product of the set of objects with no property and `{∅}`. -/
theorem filter_sieveInvolution_eq_self [DecidableEq A] :
    {p ∈ ({p | p.2 ⊆ P p.1} : Finset (A × Finset S)) | sieveInvolution P p = p} =
      ({x | P x = ∅} : Finset A) ×ˢ {∅} := by
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
  refine ⟨fun h ↦ (sieveInvolution_eq_self_iff h.1).1 h.2, fun h ↦ ?_⟩
  have hp : p.2 ⊆ P p.1 := by simp [h.2]
  exact ⟨hp, (sieveInvolution_eq_self_iff hp).2 h⟩

/-- The objects with no property are in bijection with the fixed points of the sieve involution. -/
private def noneEquivFixed :
    {x // P x = ∅} ≃ {p // p ∈ ({p | p.2 ⊆ P p.1} : Finset (A × Finset S)) ∧
      sieveInvolution P p = p} where
  toFun x := ⟨(x, ∅), by simp, sieveInvolution_apply_of_eq_empty x.property⟩
  invFun p := ⟨p.val.1, ((sieveInvolution_eq_self_iff (by simpa using p.property.1)).1
    p.property.2).1⟩
  left_inv x := rfl
  right_inv p := Subtype.ext <| Prod.ext rfl <| Eq.symm
    ((sieveInvolution_eq_self_iff (by simpa using p.property.1)).1 p.property.2).2

/-- **Stanley's bijection for inclusion–exclusion.** The objects with no property and the pairs
`(x, Y)` with `Y ⊆ P x` and `#Y` odd, taken together, are in bijection with the pairs with `#Y`
even: an object `x` is sent to `(x, ∅)`, and a pair to its image under `sieveInvolution P`. -/
noncomputable def noneSumOddEquivEven :
    {x // P x = ∅} ⊕ {p : A × Finset S // p.2 ⊆ P p.1 ∧ Odd #p.2} ≃
      {p : A × Finset S // p.2 ⊆ P p.1 ∧ Even #p.2} :=
  open Classical in
  ((noneEquivFixed P).sumCongr (Equiv.subtypeEquivRight fun p ↦ by
    simp [neg_one_pow_eq_neg_one_iff_odd (neg_units_ne_self (1 : ℤˣ))])).trans <|
  (sieveInvolution P).fixedSumNegEquivPos.trans <| Equiv.subtypeEquivRight fun p ↦ by
    simp [neg_one_pow_eq_one_iff_even (neg_units_ne_self (1 : ℤˣ))]

@[simp] theorem coe_noneSumOddEquivEven_inl (x : {x // P x = ∅}) :
    (noneSumOddEquivEven P (.inl x) : A × Finset S) = (x.val, ∅) := by
  simp [noneSumOddEquivEven, noneEquivFixed]

@[simp] theorem coe_noneSumOddEquivEven_inr
    (p : {p : A × Finset S // p.2 ⊆ P p.1 ∧ Odd #p.2}) :
    (noneSumOddEquivEven P (.inr p) : A × Finset S) = sieveInvolution P p := by
  simp [noneSumOddEquivEven]

end Involution

/-- **Inclusion–exclusion without signs** (Stanley, (2.30)): the weight of the objects with no
property, plus the sum of `atLeastWeight P w Y` over the sets `Y` of odd size, is the sum of
`atLeastWeight P w Y` over the sets `Y` of even size. -/
theorem exactWeight_empty_add_sum_odd [DecidableEq S] {M : Type*} [AddCommMonoid M]
    (P : A → Finset S) (w : A → M) :
    exactWeight P w ∅ + ∑ Y with Odd #Y, atLeastWeight P w Y =
      ∑ Y with Even #Y, atLeastWeight P w Y := by
  classical
  -- The statement needs no order on the properties; choose one to use the sieve involution.
  obtain ⟨_⟩ : Nonempty (LinearOrder S) :=
    ⟨LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective⟩
  obtain rfl : ‹DecidableEq S› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have key (q : Finset S → Prop) [DecidablePred q] :
      ∑ p ∈ ({p | p.2 ⊆ P p.1} : Finset (A × Finset S)) with q p.2, w p.1 =
        ∑ Y with q Y, atLeastWeight P w Y := by
    simp only [atLeastWeight_def]
    exact sum_finset_product_right _ _ (fun Y ↦ {x | Y ⊆ P x}) (by simp [and_comm])
  have h := (sieveInvolution P).sum_fixed_add_sum_neg (f := fun p ↦ w p.1) (by simp)
  simp only [neg_one_pow_eq_neg_one_iff_odd (neg_units_ne_self (1 : ℤˣ)),
    neg_one_pow_eq_one_iff_even (neg_units_ne_self (1 : ℤˣ)), filter_sieveInvolution_eq_self,
    sum_product, sum_singleton, ← exactWeight_def] at h
  rwa [key (Odd #·), key (Even #·)] at h

end TauCeti
