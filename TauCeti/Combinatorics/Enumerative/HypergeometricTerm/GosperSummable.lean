/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Gosper-summable sequences

A sequence `t : ℕ → K` is *Gosper-summable* if `t = Δz` for a hypergeometric term `z`, that is,
`z(k + 1) - z(k) = t(k)` for every `k` (Petkovšek–Wilf–Zeilberger, *A = B*, (5.1.3), p. 76).
Then the partial sums of `t` have the closed form `∑_{k<n} t(k) = z(n) - z(0)`
(Mathlib's `Finset.sum_range_sub`). Gosper's algorithm decides whether a hypergeometric term is
Gosper-summable and, if so, finds `z`.

This file gives the basic theory that the algorithm rests on:

* `IsGosperSummable`, with the eventual form `isGosperSummable_iff_eventually`: the telescoping
  equation `z(k + 1) - z(k) = t(k)` may be required for large `k` only, so Gosper-summability
  depends only on the values of `t` at large `k` (`IsGosperSummable.congr_eventually`);
* `IsGosperSummable.isHypergeometricTerm`: a Gosper-summable sequence is a hypergeometric term,
  since forward differences of hypergeometric terms are hypergeometric;
* `IsHypergeometricTerm.exists_eval_mul_eq_eval_mul`: an eventual antidifference `z` that is
  hypergeometric is a rational multiple of `t` if `t` has infinitely many nonzero values:
  `v(k) z(k) = u(k) t(k)` for every `k`, with `v ≠ 0` (Petkovšek–Wilf–Zeilberger, (5.2.1),
  p. 77). This is the first step of Gosper's algorithm: it reduces the search for `z` to
  the search for a rational function `u / v`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Section 5.1–5.2,
  pp. 75–79.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Section 5.4, p. 99.
-/

public section

open Filter Polynomial
open scoped fwdDiff

namespace TauCeti

variable {K : Type*} [Field K] {s t : ℕ → K}

/-- A sequence `t : ℕ → K` is *Gosper-summable* if `t = Δz`, that is, `z(k + 1) - z(k) = t(k)` for
every `k : ℕ`, for some hypergeometric term `z` (Petkovšek–Wilf–Zeilberger, *A = B*, (5.1.3),
p. 76). Then `∑_{k<n} t(k) = z(n) - z(0)`. -/
def IsGosperSummable (t : ℕ → K) : Prop :=
  ∃ z : ℕ → K, IsHypergeometricTerm z ∧ Δ_[1] z = t

/-- Unfolding `IsGosperSummable`. -/
theorem isGosperSummable_iff :
    IsGosperSummable t ↔ ∃ z : ℕ → K, IsHypergeometricTerm z ∧ Δ_[1] z = t :=
  Iff.rfl

/-- The forward difference of a hypergeometric term is Gosper-summable. -/
theorem IsHypergeometricTerm.isGosperSummable_fwdDiff {z : ℕ → K}
    (hz : IsHypergeometricTerm z) :
    IsGosperSummable (Δ_[1] z) :=
  ⟨z, hz, rfl⟩

/-- A sequence `t` is Gosper-summable if and only if its partial sums `∑_{i < k} t(i)` are, up to an
additive constant, a hypergeometric term. -/
theorem isGosperSummable_iff_exists_sum_range :
    IsGosperSummable t ↔
      ∃ c : K, IsHypergeometricTerm fun k ↦ c + ∑ i ∈ Finset.range k, t i := by
  refine ⟨fun ⟨z, hz, hzt⟩ ↦ ⟨z 0, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨_, hc, ?_⟩⟩
  · convert hz with k
    rw [← hzt]
    simp only [fwdDiff]
    rw [Finset.sum_range_sub, add_sub_cancel]
  · ext k
    rw [fwdDiff, Finset.sum_range_succ]
    ring

/-- The telescoping equation `z(k + 1) - z(k) = t(k)` of a Gosper-summable sequence may be
required for large `k` only. -/
theorem isGosperSummable_iff_eventually :
    IsGosperSummable t ↔
      ∃ z : ℕ → K, IsHypergeometricTerm z ∧ ∀ᶠ k : ℕ in atTop, z (k + 1) - z k = t k := by
  refine ⟨fun ⟨z, hz, hzt⟩ ↦ ⟨z, hz, .of_forall fun k ↦ by simp [← hzt, fwdDiff]⟩,
    fun ⟨z, hz, h⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  -- below `N`, redefine `z` by summing `t` back from `z N`
  refine ⟨fun k ↦ z (max k N) - ∑ j ∈ Finset.Ico k N, t j, hz.congr_eventually ?_,
    funext fun k ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop N] with k hk
    simp [max_eq_left hk, Finset.Ico_eq_empty_of_le hk]
  simp only [fwdDiff]
  rcases le_or_gt N k with hk | hk
  · simp [max_eq_left hk, max_eq_left (hk.trans k.le_succ), Finset.Ico_eq_empty_of_le hk,
      Finset.Ico_eq_empty_of_le (hk.trans k.le_succ), hN k hk]
  · rw [max_eq_right hk, max_eq_right hk.le, Finset.sum_eq_sum_Ico_succ_bot hk]
    ring

/-- A sequence that eventually agrees with a Gosper-summable sequence is Gosper-summable. -/
theorem IsGosperSummable.congr_eventually (ht : IsGosperSummable t)
    (hst : ∀ᶠ k : ℕ in atTop, s k = t k) : IsGosperSummable s := by
  obtain ⟨z, hz, rfl⟩ := ht
  exact isGosperSummable_iff_eventually.2 ⟨z, hz, hst.mono fun k hk ↦ by simp [hk, fwdDiff]⟩

/-- An eventually zero sequence is Gosper-summable, with the antidifference `z = 0`. -/
theorem isGosperSummable_of_eventually_eq_zero (ht : ∀ᶠ k : ℕ in atTop, t k = 0) :
    IsGosperSummable t :=
  isGosperSummable_iff_eventually.2 ⟨0, isHypergeometricTerm_of_eventually_eq_zero
    (.of_forall fun _ ↦ rfl), ht.mono fun k hk ↦ by simp [hk]⟩

/-- Over a field of prime characteristic every sequence is Gosper-summable, since every sequence is
a hypergeometric term (`isHypergeometricTerm_of_charP`). -/
theorem isGosperSummable_of_charP (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] (t : ℕ → K) :
    IsGosperSummable t :=
  isGosperSummable_iff_exists_sum_range.2 ⟨0, isHypergeometricTerm_of_charP ℓ _⟩

/-- Scalar multiples of Gosper-summable sequences are Gosper-summable. -/
theorem IsGosperSummable.const_smul (ht : IsGosperSummable t) (c : K) :
    IsGosperSummable (c • t) := by
  obtain ⟨z, hz, rfl⟩ := ht
  exact ⟨c • z, hz.const_smul c, fwdDiff_const_smul 1 c z⟩

/-- A Gosper-summable sequence is a hypergeometric term. -/
theorem IsGosperSummable.isHypergeometricTerm (ht : IsGosperSummable t) :
    IsHypergeometricTerm t := by
  obtain ⟨z, hz, rfl⟩ := ht
  exact hz.fwdDiff 1

/-- **Rationality of hypergeometric antidifferences** (Petkovšek–Wilf–Zeilberger, *A = B*, (5.2.1),
p. 77). Let `z` be a hypergeometric term with `z(k + 1) - z(k) = t(k)` for large `k`, where
`t(k) ≠ 0` for infinitely many `k`. Then `z` is a rational multiple of `t`: there are polynomials
`u` and `v ≠ 0` with `v(k) z(k) = u(k) t(k)` for every `k`. -/
theorem IsHypergeometricTerm.exists_eval_mul_eq_eval_mul {z : ℕ → K}
    (hz : IsHypergeometricTerm z)
    (hzt : ∀ᶠ k : ℕ in atTop, z (k + 1) - z k = t k) (ht : ∃ᶠ k : ℕ in atTop, t k ≠ 0) :
    ∃ u v : K[X], v ≠ 0 ∧ ∀ k : ℕ, v.eval (k : K) * z k = u.eval (k : K) * t k := by
  obtain _ | ⟨ℓ, _, _⟩ := CharP.exists' K
  swap
  · exact ⟨0, X ^ ℓ - X, X_pow_sub_X_ne_zero (Fact.out : ℓ.Prime).one_lt,
      fun k ↦ by rw [eval_natCast_X_pow_sub_X ℓ, eval_zero, zero_mul, zero_mul]⟩
  obtain ⟨p, q, hp, hpq⟩ := isHypergeometricTerm_iff.1 hz
  have key : ∀ᶠ k : ℕ in atTop, (q - p).eval (k : K) * z k = p.eval (k : K) * t k := by
    filter_upwards [hzt] with k hk
    rw [eval_sub]
    linear_combination p.eval (k : K) * hk - hpq k
  have hqp : q - p ≠ 0 := fun h0 ↦ hp <| eq_zero_of_eventually_eval_natCast_mul_eq_zero ht <|
    key.mono fun k hk ↦ by rw [← hk, h0, eval_zero, zero_mul]
  obtain ⟨N, hN⟩ := exists_forall_descPochhammer_mul_of_eventually key
  exact ⟨_, _, mul_ne_zero (monic_descPochhammer N).ne_zero hqp, hN⟩

end TauCeti
