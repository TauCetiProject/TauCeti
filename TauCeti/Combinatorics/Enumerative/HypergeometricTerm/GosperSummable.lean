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
import TauCeti.Algebra.Polynomial.Roots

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
* `IsHypergeometricTerm.exists_eval_mul_eq_eval_mul`: a hypergeometric antidifference `z` of a
  sequence `t` with infinitely many nonzero values is a rational multiple of `t`:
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

/-- A Gosper-summable sequence is a hypergeometric term. -/
theorem IsGosperSummable.isHypergeometricTerm (ht : IsGosperSummable t) :
    IsHypergeometricTerm t := by
  obtain ⟨z, hz, rfl⟩ := ht
  exact hz.fwdDiff 1

/-- A hypergeometric antidifference `z` of a sequence `t` with infinitely many nonzero values is a
rational multiple of `t`: there are polynomials `u` and `v ≠ 0` with `v(k) z(k) = u(k) t(k)` for
every `k` (Petkovšek–Wilf–Zeilberger, *A = B*, (5.2.1), p. 77). In characteristic zero, if
`p(k) z(k + 1) = q(k) z(k)`, one may take `u = p` and `v = q - p`; in prime characteristic `ℓ`
the polynomial `v = X ^ ℓ - X` vanishes at every natural number, and `u = 0`. -/
theorem IsHypergeometricTerm.exists_eval_mul_eq_eval_mul {z : ℕ → K}
    (hz : IsHypergeometricTerm z) (hzt : Δ_[1] z = t) (ht : ∃ᶠ k : ℕ in atTop, t k ≠ 0) :
    ∃ u v : K[X], v ≠ 0 ∧ ∀ k : ℕ, v.eval (k : K) * z k = u.eval (k : K) * t k := by
  obtain _ | ⟨ℓ, hℓ, _⟩ := CharP.exists' K
  swap
  · refine ⟨0, X ^ ℓ - X, X_pow_sub_X_ne_zero hℓ.out.one_lt, fun k ↦ ?_⟩
    rw [eval_sub, eval_pow, eval_X, ← frobenius_def, map_natCast, sub_self, eval_zero, zero_mul,
      zero_mul]
  obtain ⟨p, q, hp, h⟩ := isHypergeometricTerm_iff.1 hz
  -- `(q - p)(k) z(k) = p(k) (z(k + 1) - z(k)) = p(k) t(k)` for every `k`
  have key (k : ℕ) : (q - p).eval (k : K) * z k = p.eval (k : K) * t k := by
    simp only [← hzt, _root_.fwdDiff, eval_sub]
    linear_combination -h k
  refine ⟨p, q - p, fun hqp ↦ hp ?_, key⟩
  -- if `q = p`, then `p(k) t(k) = 0` for every `k`, and `t` is frequently nonzero
  exact eq_zero_of_eventually_eval_natCast_mul_eq_zero ht
    (.of_forall fun k ↦ by rw [← key, hqp, eval_zero, zero_mul])

end TauCeti
