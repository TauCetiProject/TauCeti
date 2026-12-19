/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Gosper.Equation
public import TauCeti.Algebra.Polynomial.Gosper.Form
public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Gosper.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Gosper's theorem

Let `t : ℕ → K` satisfy `p(k) t(k + 1) = q(k) t(k)` for every `k`, with `p ≠ 0`, and let
`(a, b, c)` be a Gosper form of `q / p`, so that `q / p = (a / b) · c(X + 1) / c` with `a`, `b`
shift-coprime. Gosper's theorem (Petkovšek–Wilf–Zeilberger, Section 5.2) says that, over a field
of characteristic zero and when `t(k) ≠ 0` for infinitely many `k`, the sequence `t` has a
hypergeometric antidifference exactly when Gosper's equation
`a(X) x(X + 1) - b(X - 1) x(X) = c(X)` has a polynomial solution `x`. For such a solution, the
term `z(k) = b(k - 1) x(k) t(k) / c(k)` satisfies `z(k + 1) - z(k) = t(k)` at every `k` with
`p(k) ≠ 0`, `c(k) ≠ 0` and `c(k + 1) ≠ 0`; at the finitely many other `k` it need not, and the
antidifference is obtained from `z` by changing finitely many values.

## Main results

* `TauCeti.eval_mul_eval_mul_eq_of_mul_eq`: if `q b c = p a c(X + 1)` and
  `p(k) t(k + 1) = q(k) t(k)` with `p(k) ≠ 0`, then `b(k) c(k) t(k + 1) = a(k) c(k + 1) t(k)`.
* `TauCeti.IsGosperForm.sub_eq` (soundness): if `gosperOp a b x = c`, then
  `z(k) = b(k - 1) x(k) t(k) / c(k)` satisfies `z(k + 1) - z(k) = t(k)` at every `k` with
  `p(k) ≠ 0`, `c(k) ≠ 0` and `c(k + 1) ≠ 0`, over every field.
* `TauCeti.IsGosperForm.isGosperSummable_of_gosperOp_eq`: for `p ≠ 0`, a polynomial solution of
  Gosper's equation makes `t` Gosper-summable, over every field.
* `TauCeti.IsGosperForm.exists_gosperOp_eq_of_isGosperSummable`: conversely, in characteristic
  zero, for `p ≠ 0` and `t(k) ≠ 0` for infinitely many `k`, if `t` is Gosper-summable then Gosper's
  equation has a polynomial solution.
* `TauCeti.IsGosperForm.isGosperSummable_iff` (Gosper's theorem): under the hypotheses of the
  converse, `t` is Gosper-summable if and only if Gosper's equation has a polynomial solution.

The hypothesis that `t(k) ≠ 0` for infinitely many `k` cannot be dropped from the converse: the
indicator of `{0}` satisfies the relation with `p = X`, `q = X (X + 1)`, which has the Gosper form
`(X + 1, 1, 1)`; it is Gosper-summable, but `(X + 1) x(X + 1) - x(X) = 1` has no polynomial
solution.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Section 5.2, pp. 77–79.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Section 5.4, pp. 99–101.
* The proofs are adapted from B. Braams, `lean-COMB`, `COMB/Hypergeometric/Gosper.lean`
  (`sub_eq_of_eq`, `exists_polynomial_solution`), <https://github.com/bjbraams/lean-COMB>.
-/

public section

open Filter Polynomial
open scoped fwdDiff

namespace TauCeti

variable {K : Type*} [Field K] {p q a b c : K[X]} {t : ℕ → K}

/-- If `q b c = p a c(X + 1)`, as for a Gosper form `(a, b, c)` of `q / p`, and
`p(k) t(k + 1) = q(k) t(k)`, then `b(k) c(k) t(k + 1) = a(k) c(k + 1) t(k)` whenever `p(k) ≠ 0`. -/
theorem eval_mul_eval_mul_eq_of_mul_eq {R : Type*} [CommRing R] [IsDomain R] {p q a b c : R[X]}
    {t : ℕ → R} (hqp : q * b * c = p * a * c.comp (X + 1)) {k : ℕ}
    (ht : p.eval (k : R) * t (k + 1) = q.eval (k : R) * t k) (hpk : p.eval (k : R) ≠ 0) :
    b.eval (k : R) * c.eval (k : R) * t (k + 1) = a.eval (k : R) * c.eval ((k : R) + 1) * t k := by
  have hqp' := congrArg (eval (k : R)) hqp
  simp only [eval_mul, eval_comp, eval_add, eval_X, eval_one] at hqp'
  refine mul_left_cancel₀ hpk ?_
  linear_combination b.eval (k : R) * c.eval (k : R) * ht + t k * hqp'

/-- Soundness of Gosper's algorithm: if `(a, b, c)` is a Gosper form of `q / p`,
`p(k) t(k + 1) = q(k) t(k)` for every `k` and `x` solves Gosper's equation `gosperOp a b x = c`,
then `z(k) = b(k - 1) x(k) t(k) / c(k)` satisfies `z(k + 1) - z(k) = t(k)` at every `k` with
`p(k) ≠ 0`, `c(k) ≠ 0` and `c(k + 1) ≠ 0` (Petkovšek–Wilf–Zeilberger, p. 79). -/
theorem IsGosperForm.sub_eq {x : K[X]} (hG : IsGosperForm p q a b c)
    (ht : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (hx : gosperOp a b x = c) {k : ℕ} (hpk : p.eval (k : K) ≠ 0) (hck : c.eval (k : K) ≠ 0)
    (hck' : c.eval ((k : K) + 1) ≠ 0) :
    b.eval (k : K) * x.eval ((k : K) + 1) * t (k + 1) / c.eval ((k : K) + 1) -
        b.eval ((k : K) - 1) * x.eval (k : K) * t k / c.eval (k : K) = t k := by
  have hx' := congrArg (eval (k : K)) hx
  simp only [gosperOp_apply, eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_one] at hx'
  have hbc := eval_mul_eval_mul_eq_of_mul_eq (isGosperForm_iff.1 hG).2.1 (ht k) hpk
  field_simp
  linear_combination x.eval ((k : K) + 1) * hbc + c.eval ((k : K) + 1) * t k * hx'

/-- If `(a, b, c)` is a Gosper form of `q / p` with `p ≠ 0`, `p(k) t(k + 1) = q(k) t(k)` for
every `k`, and Gosper's equation `gosperOp a b x = c` has a polynomial solution, then `t` is
Gosper-summable. In characteristic zero, `z(k) = b(k - 1) x(k) t(k) / c(k)` is an
antidifference of `t` for large `k`; in positive characteristic every sequence is
Gosper-summable. -/
theorem IsGosperForm.isGosperSummable_of_gosperOp_eq {x : K[X]} (hp : p ≠ 0)
    (hG : IsGosperForm p q a b c)
    (ht : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (hx : gosperOp a b x = c) : IsGosperSummable t := by
  obtain _ | ⟨ℓ, hℓ, _⟩ := CharP.exists' K
  swap
  · -- every sequence, in particular the partial sums of `t`, is a hypergeometric term
    have := Fact.mk hℓ.out
    exact isGosperSummable_iff.2 ⟨fun n ↦ ∑ k ∈ Finset.range n, t k,
      isHypergeometricTerm_of_charP ℓ _, funext fun k ↦ by simp [fwdDiff, Finset.sum_range_succ]⟩
  have hc₀ := (isGosperForm_iff.1 hG).1
  have hc := eventually_atTop_not_isRoot_natCast hc₀
  refine isGosperSummable_iff_eventually.2 ⟨fun k ↦ b.eval ((k : K) - 1) * x.eval (k : K) * t k /
    c.eval (k : K), (isHypergeometricTerm_iff.2 ⟨p, q, hp, ht⟩).of_eval_mul_eq
    (Q := b.comp (X - 1) * x) hc₀ ?_, ?_⟩
  · filter_upwards [hc] with k hk
    rw [IsRoot.def] at hk
    simp only [eval_mul, eval_comp, eval_sub, eval_X, eval_one]
    field_simp
  · filter_upwards [eventually_atTop_not_isRoot_natCast hp, hc,
      (tendsto_add_atTop_nat 1).eventually hc] with k hpk hck hck'
    simp only [IsRoot.def, Nat.cast_add, Nat.cast_one] at hpk hck hck'
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      hG.sub_eq ht hx hpk hck hck'

/-- In characteristic zero, if `(a, b, c)` is a Gosper form of `q / p` with `p ≠ 0`,
`p(k) t(k + 1) = q(k) t(k)` for every `k`, `t(k) ≠ 0` for infinitely many `k` and `t` is
Gosper-summable, then Gosper's equation `gosperOp a b x = c` has a polynomial solution
(Petkovšek–Wilf–Zeilberger, pp. 77–78). -/
theorem IsGosperForm.exists_gosperOp_eq_of_isGosperSummable [CharZero K] (hp : p ≠ 0)
    (hG : IsGosperForm p q a b c)
    (ht : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (ht₀ : ∃ᶠ k : ℕ in atTop, t k ≠ 0) (hs : IsGosperSummable t) :
    ∃ x : K[X], gosperOp a b x = c := by
  obtain ⟨z, hz, hzt⟩ := isGosperSummable_iff.1 hs
  obtain ⟨hc₀, hqp, hab⟩ := isGosperForm_iff.1 hG
  -- `b ≠ 0`: otherwise `a` is a unit and `p a c(X + 1) = q b c = 0`
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_mul, eq_comm, comp_X_add_one_eq_taylor] at hqp
    simp [hp, hc₀, (isCoprime_zero_right.1 hG.isCoprime).ne_zero] at hqp
  -- `z = (u / v) t`, and the telescoping equation is a polynomial identity in `u`, `v`
  obtain ⟨u, v, hv, huv⟩ := hz.exists_eval_mul_eq_eval_mul hzt ht₀
  have hP : a * c.comp (X + 1) * v * u.comp (X + 1) - b * c * u * v.comp (X + 1) -
      b * c * v * v.comp (X + 1) = 0 := by
    refine eq_zero_of_eventually_eval_natCast_mul_eq_zero ht₀ ?_
    filter_upwards [eventually_atTop_not_isRoot_natCast hp] with k hk
    have h₁ := huv (k + 1)
    have hz₁ : z (k + 1) - z k = t k := by simp [← hzt, fwdDiff]
    push_cast at h₁
    simp only [eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_one]
    linear_combination -(v.eval (k : K) * u.eval ((k : K) + 1)) *
        eval_mul_eval_mul_eq_of_mul_eq hqp (ht k) (mt IsRoot.def.2 hk) -
      b.eval (k : K) * c.eval (k : K) * v.eval (k : K) * h₁ +
      b.eval (k : K) * c.eval (k : K) * v.eval ((k : K) + 1) * huv k +
      b.eval (k : K) * c.eval (k : K) * v.eval (k : K) * v.eval ((k : K) + 1) * hz₁
  -- so `x = c u / (b(X - 1) v)` solves Gosper's equation
  refine exists_gosperOp_eq_of_gosper_eq hab (g := b.comp (X - 1) * v) (f := c * u)
    (mul_ne_zero (by rwa [sub_eq_add_neg, ← C_1, ← C_neg, Ne, comp_X_add_C_eq_zero_iff]) hv) ?_
  have hbb : (b.comp (X - 1)).comp (X + 1) = b := by simp [comp_assoc]
  simp only [mul_comp, hbb]
  linear_combination b.comp (X - 1) * hP

/-- Gosper's theorem: in characteristic zero, if `(a, b, c)` is a Gosper form of `q / p` with
`p ≠ 0`, `p(k) t(k + 1) = q(k) t(k)` for every `k` and `t(k) ≠ 0` for infinitely many `k`, then
`t` is Gosper-summable if and only if Gosper's equation `gosperOp a b x = c` has a polynomial
solution (Petkovšek–Wilf–Zeilberger, Section 5.2, pp. 77–79; Kauers–Paule, Section 5.4). -/
theorem IsGosperForm.isGosperSummable_iff [CharZero K] (hp : p ≠ 0)
    (hG : IsGosperForm p q a b c)
    (ht : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (ht₀ : ∃ᶠ k : ℕ in atTop, t k ≠ 0) :
    IsGosperSummable t ↔ ∃ x : K[X], gosperOp a b x = c :=
  ⟨hG.exists_gosperOp_eq_of_isGosperSummable hp ht ht₀,
    fun ⟨_, hx⟩ ↦ hG.isGosperSummable_of_gosperOp_eq hp ht hx⟩

end TauCeti
