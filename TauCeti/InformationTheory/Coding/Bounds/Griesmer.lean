/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
public import Mathlib.Data.Rat.Floor
import Mathlib.Combinatorics.Pigeonhole
import TauCeti.InformationTheory.Coding.Bounds.Singleton

/-!
# The Griesmer bound

A linear code of dimension `k` and minimum distance `d` over a field of order `q`
has length at least the sum of the ceilings of `d / q^i` for `0 ≤ i < k`.

Deleting the support of a word of minimum nonzero weight gives the residual code.
Shortening on that support has dimension one by the Singleton bound. Retaining
its complement therefore reduces dimension by one. Each nonzero residual word has
weight at least `⌈d / q⌉`: among the translates of a lift by scalar multiples of the
deleted word, some translate vanishes on at least this many deleted coordinates.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Exercise 4.18.
* J. H. Griesmer, *A bound for error-correcting codes*, IBM J. Res. Dev. 4 (1960).
-/

public section

namespace TauCeti

open Function Set Finset Module

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {c : ι → F}

/-- Deleting the support of a minimum-weight nonzero word drops dimension by exactly one. -/
theorem finrank_puncture_compl_support_add_one (hc : c ∈ C) (hc₀ : c ≠ 0)
    (hw : hammingNorm c = (C : Set (ι → F)).hammingMinDist) :
    finrank F (puncture C (support c)ᶜ) + 1 = finrank F C := by
  classical
  set s := support c
  have hmem : s.domRestrict c ∈ shorten C s :=
    mem_shorten.mpr ⟨c, hc, fun i hi ↦ notMem_support.mp hi, fun _ ↦ rfl⟩
  have hS : shorten C s ≠ ⊥ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc₀
    intro h
    have hz : s.domRestrict c = 0 := by simpa [h] using hmem
    exact hi (congrFun hz ⟨i, hi⟩)
  -- Shortening has positive dimension and length equal to its lower bound on distance.
  have hpos := Submodule.finrank_eq_zero.not.mpr hS
  have hd := hammingMinDist_le_hammingMinDist_shorten C s hS
  have hbound := finrank_add_hammingMinDist_le (shorten C s)
  have hcard : Fintype.card s = hammingNorm c := by
    rw [hammingNorm_eq_ncard_support, ← fintypeCard_eq_ncard]
  have hrank := finrank_shorten_add_finrank_puncture_compl C s
  omega

open Classical in
/-- Over a finite field of order `q`, a nonzero word of weight `w` in the residual
code of a minimum-weight word satisfies `d ≤ q * w`, where `d` is the minimum distance
of the original code. -/
theorem hammingMinDist_le_card_mul_hammingNorm_puncture [Finite F] (hc : c ∈ C)
    (hw : hammingNorm c = (C : Set (ι → F)).hammingMinDist)
    {y : ↥(support c)ᶜ → F} (hy : y ∈ puncture C (support c)ᶜ) (hy₀ : y ≠ 0) :
    (C : Set (ι → F)).hammingMinDist ≤ Nat.card F * hammingNorm y := by
  classical
  let := Fintype.ofFinite F
  let s := support c
  have hcard : Fintype.card s = hammingNorm c := by
    rw [hammingNorm_eq_ncard_support, fintypeCard_eq_ncard]
  obtain ⟨x, hx, hxy⟩ := mem_puncture.mp hy
  by_contra! hlt
  rw [Nat.card_eq_fintype_card, ← hw, ← hcard] at hlt
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (f := fun i : s ↦ x i / c i) hlt
  let z := x - a • c
  have hz : sᶜ.domRestrict z = y := by
    funext i
    simpa [z, domRestrict, notMem_support.mp i.property] using hxy i
  have hz₀ : z ≠ 0 := fun h ↦ hy₀ (by rw [← hz, h]; rfl)
  have hd := hammingMinDist_le_hammingNorm C.zero_mem (C.sub_mem hx (C.smul_mem a hc)) hz₀
  rw [← hw, hammingNorm_eq_domRestrict_add_domRestrict_compl s z, hz] at hd
  have hcanc : #{i : s | x i / c i = a} + hammingNorm (s.domRestrict z) = Fintype.card s := by
    have heq (i : s) : x i / c i = a ↔ x i = a * c i := div_eq_iff (mem_support.mp i.property)
    simpa [hammingNorm, heq, z, domRestrict, sub_ne_zero] using
      (card_filter_add_card_filter_not (s := (univ : Finset s)) (fun i ↦ x i / c i = a))
  rw [← hcard] at hd
  omega

/-- **The Griesmer bound.** The length of a linear code of dimension `k` and minimum
distance `d` is at least the sum of `⌈d / q^i⌉` for `0 ≤ i < k`, where `q` is the
cardinality of the field. For an infinite field only the first summand can be nonzero. -/
theorem sum_ceil_div_pow_le (C : LinearCode F ι) :
    ∑ i ∈ range (finrank F C), ⌈((C : Set (ι → F)).hammingMinDist : ℚ) / Nat.card F ^ i⌉₊ ≤
      Fintype.card ι := by
  classical
  cases finite_or_infinite F with
  | inr h =>
    cases finrank F C with
    | zero => simp
    | succ k => simpa [sum_range_succ', pow_succ] using
        (hammingMinDist_le_card (C := (C : Set (ι → F))))
  | inl h =>
    generalize hk : finrank F C = k
    induction k generalizing ι with
    | zero => simp
    | succ k ih =>
      have hC : C.toAddSubgroup ≠ ⊥ :=
        Submodule.toAddSubgroup_injective.ne (Submodule.finrank_eq_zero.not.mp (by omega))
      obtain ⟨c, hc, hc₀, hw⟩ := exists_hammingNorm_eq_hammingMinDist hC
      simp only [Submodule.coe_toAddSubgroup] at hw
      let s := support c
      let D := puncture C sᶜ
      have hrank : finrank F D = k := Nat.succ.inj
        ((finrank_puncture_compl_support_add_one hc hc₀ hw).trans hk)
      have htail := ih D hrank
      have hcard : Fintype.card s = (C : Set (ι → F)).hammingMinDist := by
        rw [← hw, hammingNorm_eq_ncard_support, fintypeCard_eq_ncard]
      rw [sum_range_succ']
      simp only [pow_zero, div_one, Nat.ceil_natCast]
      have hle : ∑ i ∈ range k, ⌈((C : Set (ι → F)).hammingMinDist : ℚ) / Nat.card F ^ (i + 1)⌉₊
          ≤ ∑ i ∈ range k, ⌈((D : Set (↥sᶜ → F)).hammingMinDist : ℚ) / Nat.card F ^ i⌉₊ := by
        refine sum_le_sum fun i hi ↦ ?_
        have hik := mem_range.mp hi
        have hD : D.toAddSubgroup ≠ ⊥ :=
          Submodule.toAddSubgroup_injective.ne (Submodule.finrank_eq_zero.not.mp (by omega))
        obtain ⟨y, hy, hy₀, hyw⟩ := exists_hammingNorm_eq_hammingMinDist hD
        simp only [Submodule.coe_toAddSubgroup] at hyw
        have hdist : (C : Set (ι → F)).hammingMinDist ≤ Nat.card F * hammingNorm y :=
          hammingMinDist_le_card_mul_hammingNorm_puncture hc hw hy hy₀
        rw [hyw] at hdist
        have hq : (0 : ℚ) < Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
        apply Nat.ceil_mono
        rw [pow_succ', ← div_div]
        exact div_le_div_of_nonneg_right ((div_le_iff₀ hq).2 (by
          rw [mul_comm]; exact_mod_cast hdist)) (by positivity)
      rw [Fintype.card_compl_set, hcard] at htail
      have := hammingMinDist_le_card (C := (C : Set (ι → F)))
      omega

end TauCeti
