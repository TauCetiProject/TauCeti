/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finsupp.SMulWithZero

/-!
# Decompositions into multiples of fixed exponents

For finitely many nonzero exponents `eₖ : σ →₀ ℕ`, the decompositions `t = ∑ₖ mₖ eₖ` with natural
numbers `mₖ` correspond, by `m ↦ (mₖ eₖ)ₖ`, to the elements of the finitely supported antidiagonal
of `t` whose `k`-th entry is a multiple of `eₖ`. Such decompositions are counted by the
coefficients of the inverse of `∏ₖ (1 - X^(eₖ))`.

## Main results

* `Finset.natCard_eq_card_filter_finsuppAntidiag`: the number of decompositions `t = ∑ₖ mₖ eₖ` is
  the number of elements of `univ.finsuppAntidiag t` whose entries are multiples of the `eₖ`.
-/

public section

namespace Finset

/-- **Decompositions into multiples**: for nonzero exponents `eₖ`, the decompositions
`t = ∑ₖ mₖ eₖ` match the families of multiples of the `eₖ` summing to `t`, by `m ↦ (mₖ eₖ)ₖ`. -/
theorem natCard_eq_card_filter_finsuppAntidiag {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] {e : ι → σ →₀ ℕ} (he : ∀ k, e k ≠ 0) (t : σ →₀ ℕ) :
    Nat.card {m : ι → ℕ // ∑ k, m k • e k = t} =
      #{l ∈ univ.finsuppAntidiag t | ∀ k, l k ∈ AddSubmonoid.multiples (e k)} := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective
    (fun m => ⟨Finsupp.equivFunOnFinite.symm fun k => m.val k • e k,
      by simp [mem_finsuppAntidiag, m.property, AddSubmonoid.mem_multiples_iff]⟩)
    ⟨fun m m' h => ?_, fun l => ?_⟩
  · ext k
    have := congrArg (fun l : ι →₀ σ →₀ ℕ => l k) (congrArg Subtype.val h)
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp (he k)
    have hks := DFunLike.congr_fun this s
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.smul_apply, smul_eq_mul] at hks
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs) hks
  · obtain ⟨l, hl⟩ := l
    simp only [mem_filter, mem_finsuppAntidiag, AddSubmonoid.mem_multiples_iff] at hl
    choose m hm using hl.2
    refine ⟨⟨m, ?_⟩, ?_⟩
    · rw [← hl.1.1]
      simp [hm]
    · ext k : 2
      simp [hm]

end Finset
