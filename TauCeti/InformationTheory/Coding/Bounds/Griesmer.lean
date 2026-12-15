/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Puncture.Basic
import TauCeti.InformationTheory.Coding.MinimumDistance.Residual
import TauCeti.InformationTheory.Hamming

/-!
# The Griesmer bound

A linear code of dimension `k` and minimum distance `d` over a division ring `F`
has length at least the sum of the ceilings of `d / q^i` for `0 ≤ i < k`, where
`q = Nat.card F`. For infinite `F`, `q = 0` and rational division by zero gives zero,
so all positive-index summands vanish.

Deleting the support of a word of minimum nonzero weight gives the residual code.
Shortening on that support has dimension one by the Singleton bound, so retaining
its complement reduces dimension by one. Over a finite field of order `q`, each
nonzero residual word has weight at least `⌈d / q⌉`. Some translate of a lift by a
scalar multiple of the deleted word vanishes on at least this many deleted coordinates.
The resulting distance bound lets us compare the tail of the sum with the sum for
the residual code and apply induction on dimension.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Exercise 4.18.
* J. H. Griesmer, *A bound for error-correcting codes*, IBM J. Res. Dev. 4 (1960).
-/

public section

namespace TauCeti

open Function Set Finset Module

variable {F ι : Type*} [DivisionRing F] [DecidableEq F] [Fintype ι]

/-- **The Griesmer bound.** The length of a linear code of dimension `k` and minimum
distance `d` over a division ring `F` is at least the sum of `⌈d / q^i⌉` for `0 ≤ i < k`,
where `q = Nat.card F`. For infinite `F`, `q = 0`, so rational division by zero makes
every positive-index summand zero. -/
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
      have hlen : Nat.card ↥sᶜ = Fintype.card ι - hammingNorm c := by
        rw [compl_support, Set.coe_ofPred, natCard_subtype_apply_eq_zero]
      have hdist (hk₀ : 0 < k) : (C : Set (ι → F)).hammingMinDist ≤
          Nat.card F * (D : Set (↥sᶜ → F)).hammingMinDist := by
        have hD : D ≠ ⊥ := Submodule.finrank_eq_zero.not.mp (by omega)
        exact hammingMinDist_le_natCard_mul_hammingMinDist_puncture_compl_support hc hw hD
      have hq : (0 : ℚ) < Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
      rw [sum_range_succ']
      simp only [pow_zero, div_one, Nat.ceil_natCast]
      have hle : ∑ i ∈ range k, ⌈((C : Set (ι → F)).hammingMinDist : ℚ) / Nat.card F ^ (i + 1)⌉₊
          ≤ ∑ i ∈ range k, ⌈((D : Set (↥sᶜ → F)).hammingMinDist : ℚ) / Nat.card F ^ i⌉₊ := by
        refine sum_le_sum fun i hi ↦ ?_
        have hd := hdist (Nat.zero_lt_of_lt (mem_range.mp hi))
        apply Nat.ceil_mono
        rw [pow_succ', ← div_div]
        exact div_le_div_of_nonneg_right ((div_le_iff₀ hq).2 (by
          rw [mul_comm]; exact_mod_cast hd)) (by positivity)
      rw [← Nat.card_eq_fintype_card, hlen, hw] at htail
      have := hammingMinDist_le_card (C := (C : Set (ι → F)))
      omega

end TauCeti
