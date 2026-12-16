/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Gosper-summable terms

A sequence `t : ℕ → K` over a field is *Gosper-summable* if it is the forward difference
`t(k) = z(k + 1) - z(k)` of a hypergeometric term `z`, so that `∑_{k < n} t(k) = z(n) - z(0)` is a
hypergeometric term up to a constant (Petkovšek–Wilf–Zeilberger, *A = B*, (5.1.3), p. 76). Gosper's
algorithm decides whether a given hypergeometric term is Gosper-summable. This file contains the
definition and the two facts with which the algorithm starts: a Gosper-summable sequence is itself
a hypergeometric term, and a hypergeometric antidifference `z` of a sequence `t` that is not
eventually zero is a rational multiple of `t`.

## Main definitions

* `TauCeti.IsGosperSummable t`: `t = Δ z` for a hypergeometric term `z`.

## Main results

* `TauCeti.isGosperSummable_iff_exists_sum_range`: `t` is Gosper-summable if and only if its partial
  sums are a hypergeometric term up to an additive constant.
* `TauCeti.isGosperSummable_iff_eventually`: the equation `z(k + 1) - z(k) = t(k)` may be required
  for large `k` only.
* `TauCeti.IsGosperSummable.isHypergeometricTerm`: a Gosper-summable sequence is a hypergeometric
  term.
* `TauCeti.IsHypergeometricTerm.exists_eval_mul_eq_eval_mul`: if `z` is a hypergeometric term,
  `z(k + 1) - z(k) = t(k)` for large `k`, and `t(k) ≠ 0` for infinitely many `k`, then
  `v(k) z(k) = u(k) t(k)` for all `k`, for polynomials `u` and `v ≠ 0`.

As for `TauCeti.IsHypergeometricTerm`, the notions are meant for fields of characteristic zero: in
positive characteristic every sequence is Gosper-summable (`TauCeti.isGosperSummable_of_charP`), and
the results hold there for the trivial reason that the nonzero polynomial `X ^ ℓ - X` vanishes at
every natural number.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, (5.1.3), p. 76, and (5.2.1),
  p. 77.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Section 5.4, pp. 99–101.
* `TauCeti.IsHypergeometricTerm.exists_eval_mul_eq_eval_mul` is adapted from B. Braams, `lean-COMB`
  (<https://github.com/bjbraams/lean-COMB>), `COMB/Hypergeometric/Gosper.lean`.
-/

public section

open Filter Polynomial

namespace TauCeti

variable {K : Type*} [Field K] {s t z : ℕ → K}

/-- A sequence `t : ℕ → K` is *Gosper-summable* if `t(k) = z(k + 1) - z(k)` for a hypergeometric
term `z` (Petkovšek–Wilf–Zeilberger, *A = B*, (5.1.3), p. 76). The notion is meant for fields of
characteristic zero, see `isGosperSummable_of_charP`. -/
def IsGosperSummable (t : ℕ → K) : Prop :=
  ∃ z : ℕ → K, IsHypergeometricTerm z ∧ fwdDiff 1 z = t

/-- Unfolding `IsGosperSummable`. -/
theorem isGosperSummable_iff :
    IsGosperSummable t ↔ ∃ z : ℕ → K, IsHypergeometricTerm z ∧ fwdDiff 1 z = t :=
  Iff.rfl

/-- The forward difference of a hypergeometric term is Gosper-summable. -/
theorem IsHypergeometricTerm.isGosperSummable_fwdDiff (hz : IsHypergeometricTerm z) :
    IsGosperSummable (fwdDiff 1 z) :=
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

/-- It suffices to require the telescoping equation `z(k + 1) - z(k) = t(k)` for large `k`. -/
theorem isGosperSummable_iff_eventually :
    IsGosperSummable t ↔
      ∃ z : ℕ → K, IsHypergeometricTerm z ∧ ∀ᶠ k : ℕ in atTop, z (k + 1) - z k = t k := by
  refine ⟨fun ⟨z, hz, hzt⟩ ↦ ⟨z, hz, .of_forall (congrFun hzt)⟩, fun ⟨z, hz, hzt⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hzt
  -- From `N` on, `z` is `∑_{i < k} t i` up to a constant.
  refine isGosperSummable_iff_exists_sum_range.2
    ⟨z N - ∑ i ∈ Finset.range N, t i, hz.congr_eventually (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩)⟩
  induction k, hk using Nat.le_induction with
  | base => rw [sub_add_cancel]
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih - hN k hk

/-- A sequence that eventually agrees with a Gosper-summable one is Gosper-summable. -/
theorem IsGosperSummable.congr_eventually (ht : IsGosperSummable t)
    (hst : ∀ᶠ k : ℕ in atTop, s k = t k) : IsGosperSummable s := by
  obtain ⟨z, hz, rfl⟩ := ht
  exact isGosperSummable_iff_eventually.2 ⟨z, hz, hst.mono fun _ ↦ Eq.symm⟩

/-- An eventually zero sequence is Gosper-summable. -/
theorem isGosperSummable_of_eventually_eq_zero (ht : ∀ᶠ k : ℕ in atTop, t k = 0) :
    IsGosperSummable t :=
  isGosperSummable_iff_eventually.2
    ⟨0, isHypergeometricTerm_of_eventually_eq_zero (.of_forall fun _ ↦ rfl),
      ht.mono fun k hk ↦ by simp [hk]⟩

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

/-- A Gosper-summable sequence is a hypergeometric term: if `p(k) z(k + 1) = q(k) z(k)`, then
`z(k + 1) - z(k) = ((q - p) / p)(k) z(k)` for large `k`. -/
theorem IsGosperSummable.isHypergeometricTerm (ht : IsGosperSummable t) :
    IsHypergeometricTerm t := by
  refine isHypergeometricTerm_of_charZero_imp fun _ ↦ ?_
  obtain ⟨z, hz, rfl⟩ := ht
  obtain ⟨p, q, hp, h⟩ := isHypergeometricTerm_iff.1 hz
  refine (((q - p).isHypergeometricTerm_eval.div p.isHypergeometricTerm_eval).mul
    hz).congr_eventually ?_
  filter_upwards [eventually_atTop_not_isRoot_natCast hp] with k hk
  simp only [Pi.mul_apply, Pi.div_apply, eval_sub, fwdDiff]
  rw [IsRoot.def] at hk
  field_simp
  linear_combination h k

/-- **Rationality of hypergeometric antidifferences** (Petkovšek–Wilf–Zeilberger, *A = B*, (5.2.1),
p. 77). Let `z` be a hypergeometric term with `z(k + 1) - z(k) = t(k)` for large `k`, where
`t(k) ≠ 0` for infinitely many `k`. Then `z` is a rational multiple of `t`: there are polynomials
`u` and `v ≠ 0` with `v(k) z(k) = u(k) t(k)` for every `k`. -/
theorem IsHypergeometricTerm.exists_eval_mul_eq_eval_mul (hz : IsHypergeometricTerm z)
    (hzt : ∀ᶠ k : ℕ in atTop, z (k + 1) - z k = t k) (ht : ∃ᶠ k : ℕ in atTop, t k ≠ 0) :
    ∃ u v : K[X], v ≠ 0 ∧ ∀ k : ℕ, v.eval (k : K) * z k = u.eval (k : K) * t k := by
  obtain _ | ⟨ℓ, _, _⟩ := CharP.exists' K
  swap
  · exact ⟨0, X ^ ℓ - X, X_pow_sub_X_ne_zero (Fact.out : ℓ.Prime).one_lt,
      fun k ↦ by rw [eval_natCast_X_pow_sub_X, eval_zero, zero_mul, zero_mul]⟩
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
