/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Gosper.Equation
public import TauCeti.Algebra.Polynomial.Gosper.Form
public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.PowChar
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
* `isGosperSummable_iff_exists_isHypergeometricTerm_sum`: `t` is Gosper-summable if and only if
  `n ↦ ∑_{k<n} t(k) + c` is a hypergeometric term for some constant `c`; and the shifts of a
  Gosper-summable sequence are Gosper-summable (`IsGosperSummable.comp_add`);
* `IsGosperSummable.isHypergeometricTerm`: a Gosper-summable sequence is a hypergeometric term,
  since forward differences of hypergeometric terms are hypergeometric;
* `IsHypergeometricTerm.exists_eval_mul_eq_eval_mul`: a hypergeometric antidifference `z` of a
  sequence `t` with infinitely many nonzero values is a rational multiple of `t`:
  `v(k) z(k) = u(k) t(k)` for every `k`, with `v ≠ 0` (Petkovšek–Wilf–Zeilberger, (5.2.1),
  p. 77). This is the first step of Gosper's algorithm: it reduces the search for `z` to
  the search for a rational function `u / v`.

It then proves the correctness of the algorithm. Let `p(k) t(k + 1) = q(k) t(k)` with `p ≠ 0`, and
let `(a, b, c)` be a Gosper form of `q / p` (`TauCeti.IsGosperForm`):

* `TauCeti.IsGosperForm.sub_eq` (soundness, over every field): if the polynomial `x` solves
  Gosper's equation `gosperOp a b x = c`, then `z(k) = b(k - 1) x(k) t(k) / c(k)` satisfies
  `z(k + 1) - z(k) = t(k)` at every `k` with `p(k) c(k) c(k + 1) ≠ 0`, and then `t` is
  Gosper-summable (`TauCeti.IsGosperForm.isGosperSummable_of_gosperOp_eq`);
* `TauCeti.IsGosperForm.isGosperSummable_iff` (*Gosper's theorem*, in characteristic zero): if
  `t` has infinitely many nonzero values, it is Gosper-summable if and only if Gosper's equation
  has a polynomial solution. For the converse, the rational multiple `z = (u / v) t` makes
  `x = c u / (b(X - 1) v)` a rational solution of Gosper's equation, and rational solutions are
  polynomials (`Polynomial.natDegree_eq_zero_of_gosper_eq`);
* `TauCeti.IsGosperForm.isGosperSummable_iff_exists_natDegree_le` (the decision theorem): the
  solution may be sought among the polynomials of degree at most
  `Polynomial.gosperDegreeBound a b c`, so Gosper-summability is decided by a finite linear
  system.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Sections 5.1–5.2,
  pp. 75–79, and Section 5.4, pp. 86–88.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Section 5.4, pp. 99–101.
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

/-- The shifts `k ↦ t (k + N)` of a Gosper-summable sequence are Gosper-summable. -/
theorem IsGosperSummable.comp_add (ht : IsGosperSummable t) (N : ℕ) :
    IsGosperSummable fun k ↦ t (k + N) := by
  obtain ⟨z, hz, rfl⟩ := ht
  refine ⟨fun k ↦ z (k + N), by simpa using hz.comp_mul_add 1 N, funext fun k ↦ ?_⟩
  simp only [fwdDiff, add_right_comm]

/-- A sequence `t` is Gosper-summable if and only if its partial sums, up to an additive constant,
are a hypergeometric term. The constant is needed: for `t(k) = k · k!` it is
`∑_{k<n} t(k) + 1 = n!` that is a hypergeometric term. -/
theorem isGosperSummable_iff_exists_isHypergeometricTerm_sum :
    IsGosperSummable t ↔
      ∃ c : K, IsHypergeometricTerm fun n ↦ ∑ k ∈ Finset.range n, t k + c := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z 0, ?_⟩
    simpa only [fwdDiff, Finset.sum_range_sub, sub_add_cancel] using hz
  · rintro ⟨c, hc⟩
    exact ⟨_, hc, funext fun k ↦ by simp [fwdDiff, Finset.sum_range_succ]⟩

/-- An eventually zero sequence `t` is Gosper-summable: `z = 0` satisfies `z(k + 1) - z(k) = t(k)`
for all large `k`, which is enough by `TauCeti.isGosperSummable_iff_eventually`. At every `k` the
sequence `z = 0` satisfies it only if `t = 0`. -/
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
    rw [eval_natCast_X_pow_sub_X ℓ, eval_zero, zero_mul, zero_mul]
  obtain ⟨p, q, hp, h⟩ := isHypergeometricTerm_iff.1 hz
  -- `(q - p)(k) z(k) = p(k) (z(k + 1) - z(k)) = p(k) t(k)` for every `k`
  have key (k : ℕ) : (q - p).eval (k : K) * z k = p.eval (k : K) * t k := by
    simp only [← hzt, _root_.fwdDiff, eval_sub]
    linear_combination -h k
  refine ⟨p, q - p, fun hqp ↦ hp ?_, key⟩
  -- if `q = p`, then `p(k) t(k) = 0` for every `k`, and `t` is frequently nonzero
  exact eq_zero_of_eventually_eval_natCast_mul_eq_zero ht
    (.of_forall fun k ↦ by rw [← key, hqp, eval_zero, zero_mul])

/-! ### Gosper's theorem -/

/-- *Soundness of Gosper's algorithm.* Let `(a, b, c)` be a Gosper form of `q / p`, let
`p(k) t(k + 1) = q(k) t(k)` for every `k`, and let the polynomial `x` solve Gosper's equation
`gosperOp a b x = c`. Then `z(k) = b(k - 1) x(k) t(k) / c(k)` satisfies `z(k + 1) - z(k) = t(k)`
at every `k` with `p(k) ≠ 0`, `c(k) ≠ 0` and `c(k + 1) ≠ 0`, over every field
(Petkovšek–Wilf–Zeilberger, *A = B*, p. 79). Of the Gosper form only the identity
`q b c = p a c(X + 1)` enters. -/
theorem IsGosperForm.sub_eq {p q a b c x : K[X]} (hG : IsGosperForm p q a b c)
    (ht : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (hx : gosperOp a b x = c) {k : ℕ} (hpk : p.eval (k : K) ≠ 0) (hck : c.eval (k : K) ≠ 0)
    (hck' : c.eval ((k : K) + 1) ≠ 0) :
    b.eval (k : K) * x.eval ((k : K) + 1) * t (k + 1) / c.eval ((k : K) + 1) -
        b.eval ((k : K) - 1) * x.eval (k : K) * t k / c.eval (k : K) = t k := by
  -- Gosper's equation and the Gosper identity, evaluated at `k`
  have hxk := congrArg (eval (k : K)) hx
  have hGk := congrArg (eval (k : K)) (isGosperForm_iff.1 hG).2.1
  simp only [gosperOp_apply, eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_one] at hxk hGk
  -- so `b(k) c(k) t(k + 1) = a(k) c(k + 1) t(k)`
  have key : b.eval (k : K) * c.eval (k : K) * t (k + 1) =
      a.eval (k : K) * c.eval ((k : K) + 1) * t k := by
    apply mul_left_cancel₀ hpk
    linear_combination b.eval (k : K) * c.eval (k : K) * ht k + t k * hGk
  rw [div_sub_div _ _ hck' hck, div_eq_iff (mul_ne_zero hck' hck)]
  linear_combination x.eval ((k : K) + 1) * key + c.eval ((k : K) + 1) * t k * hxk

/-- The rational solution `x = f / g` of Gosper's equation in the completeness proof. If
`b c v(X + 1) (u + v) = a c(X + 1) v u(X + 1)` with `b, v ≠ 0`, and `f / g` is
`c u / (b(X - 1) v)`, that is, `c u g = b(X - 1) v f`, then `x = f / g` solves Gosper's equation in
the cleared form. -/
private theorem gosper_eq_of_mul_eq {a b c u v f g : K[X]} (hb : b ≠ 0) (hv : v ≠ 0)
    (h : b * c * v.comp (X + 1) * (u + v) = a * c.comp (X + 1) * v * u.comp (X + 1))
    (hfg : c * u * g = b.comp (X - 1) * v * f) :
    a * f.comp (X + 1) * g - b.comp (X - 1) * f * g.comp (X + 1) = c * g * g.comp (X + 1) := by
  have hfg' := congrArg (·.comp (X + 1)) hfg
  simp only [mul_comp, comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X]
    at hfg'
  have hM : b * v.comp (X + 1) * b.comp (X - 1) * v ≠ 0 := by
    have hb' : b.comp (X - 1) ≠ 0 := by
      rw [sub_eq_add_neg, ← C_1, ← C_neg]
      exact comp_X_add_C_ne_zero_iff.2 hb
    have hv' : v.comp (X + 1) ≠ 0 := by
      rw [← C_1]
      exact comp_X_add_C_ne_zero_iff.2 hv
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb hv') hb') hv
  rw [← sub_eq_zero, ← mul_right_inj' hM, mul_zero]
  linear_combination (-(b.comp (X - 1) * g * g.comp (X + 1))) * h -
    a * g * b.comp (X - 1) * v * hfg' + b * v.comp (X + 1) * g.comp (X + 1) * b.comp (X - 1) * hfg

/-- *Completeness of Gosper's algorithm*, the converse half of Gosper's theorem: in characteristic
zero, if `t` has infinitely many nonzero values and is Gosper-summable, Gosper's equation for a
Gosper form of its shift quotient has a polynomial solution. -/
private theorem IsGosperForm.exists_gosperOp_eq_of_isGosperSummable [CharZero K]
    {p q a b c : K[X]} (hp : p ≠ 0) (hG : IsGosperForm p q a b c)
    (ht : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (ht₀ : ∃ᶠ k : ℕ in atTop, t k ≠ 0) (hs : IsGosperSummable t) :
    ∃ x : K[X], gosperOp a b x = c := by
  obtain ⟨hc, hqp, hab⟩ := isGosperForm_iff.1 hG
  -- `b ≠ 0`: otherwise `p a c(X + 1) = 0`, so `a = 0`, and `0` is not coprime to `0`
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at hqp
    have hc' : c.comp (X + 1) ≠ 0 := by
      rw [← C_1]
      exact comp_X_add_C_ne_zero_iff.2 hc
    have ha : a = 0 := (hqp.resolve_right hc').resolve_left hp
    exact not_isCoprime_zero_zero (by simpa [ha] using hG.isCoprime)
  -- `z = (u / v) t`, and `x = c u / (b(X - 1) v)` is a rational solution, hence a polynomial
  obtain ⟨z, hz, hzt⟩ := hs
  obtain ⟨u, v, hv, huv⟩ := hz.exists_eval_mul_eq_eval_mul hzt ht₀
  -- `t` also satisfies the shift relation `v(k) u(k + 1) t(k + 1) = v(k + 1) (u(k) + v(k)) t(k)`
  have h' : ∀ k : ℕ, (v * u.comp (X + 1)).eval (k : K) * t (k + 1) =
      (v.comp (X + 1) * (u + v)).eval (k : K) * t k := fun k ↦ by
    have hk : z (k + 1) - z k = t k := by simp [← hzt, fwdDiff]
    have h₁ := huv (k + 1)
    push_cast at h₁
    simp only [eval_mul, eval_add, eval_comp, eval_X, eval_one]
    linear_combination -v.eval (k : K) * h₁ + v.eval (k : K) * v.eval ((k : K) + 1) * hk +
      v.eval ((k : K) + 1) * huv k
  have hI : b * c * v.comp (X + 1) * (u + v) = a * c.comp (X + 1) * v * u.comp (X + 1) := by
    apply mul_left_cancel₀ hp
    linear_combination b * c * mul_eq_mul_of_shift_relation ht₀ (.of_forall ht) (.of_forall h') +
      v * u.comp (X + 1) * hqp
  have hD : b.comp (X - 1) * v ≠ 0 := by
    refine mul_ne_zero ?_ hv
    rw [sub_eq_add_neg, ← C_1, ← C_neg]
    exact comp_X_add_C_ne_zero_iff.2 hb
  -- write `c u / (b(X - 1) v)` in lowest terms as `f / g`
  obtain ⟨f, g, hcop, hg₀, hfg⟩ : ∃ f g : K[X], IsCoprime f g ∧ g ≠ 0 ∧
      c * u * g = b.comp (X - 1) * v * f := by
    obtain ⟨f, g, d, hrel, hf, hg⟩ :=
      UniqueFactorizationMonoid.exists_reduced_factors' (c * u) (b.comp (X - 1) * v) hD
    exact ⟨f, g, hrel.isCoprime, right_ne_zero_of_mul (hg ▸ hD), by rw [← hf, ← hg]; ring⟩
  have hgg := gosper_eq_of_mul_eq hb hv hI hfg
  -- `g = C g₀` with `g₀ ≠ 0`, and `x = g₀⁻¹ f` solves Gosper's equation
  obtain ⟨g₀, rfl⟩ := natDegree_eq_zero.1 (natDegree_eq_zero_of_gosper_eq hab hcop hgg)
  have hg₀0 : g₀ ≠ 0 := by rintro rfl; simp at hg₀
  refine ⟨C g₀⁻¹ * f, ?_⟩
  rw [C_comp] at hgg
  have hinv : C g₀⁻¹ * C g₀ = 1 := by rw [← C_mul, inv_mul_cancel₀ hg₀0, C_1]
  rw [gosperOp_apply, mul_comp, C_comp]
  linear_combination C g₀⁻¹ * C g₀⁻¹ * hgg + (-(a * f.comp (X + 1) * C g₀⁻¹) +
    b.comp (X - 1) * f * C g₀⁻¹ + c * (1 + C g₀⁻¹ * C g₀)) * hinv

/-- A polynomial solution of Gosper's equation makes `t` Gosper-summable: if `p ≠ 0`, `(a, b, c)`
is a Gosper form of `q / p`, `p(k) t(k + 1) = q(k) t(k)` for every `k` and
`gosperOp a b x = c`, then `t` is Gosper-summable. In characteristic zero the antidifference is
`z(k) = b(k - 1) x(k) t(k) / c(k)` at all large `k` (`TauCeti.IsGosperForm.sub_eq`). Over a field
of prime characteristic `p` or `c` may vanish at infinitely many `k`, but there every sequence is
Gosper-summable, with its partial sums as an antidifference. -/
theorem IsGosperForm.isGosperSummable_of_gosperOp_eq {p q a b c x : K[X]} (hp : p ≠ 0)
    (hG : IsGosperForm p q a b c)
    (ht : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (hx : gosperOp a b x = c) : IsGosperSummable t := by
  obtain _ | ⟨ℓ, _, _⟩ := CharP.exists' K
  swap
  · -- in characteristic `ℓ` the partial sums of `t` are a hypergeometric antidifference
    exact ⟨fun k ↦ ∑ j ∈ Finset.range k, t j, isHypergeometricTerm_of_charP ℓ _,
      funext fun k ↦ by simp [fwdDiff, Finset.sum_range_succ]⟩
  have hc := (isGosperForm_iff.1 hG).1
  -- the `z` of soundness is a rational multiple of `t` and an eventual antidifference
  refine isGosperSummable_iff_eventually.2 ⟨fun k ↦
    b.eval ((k : K) - 1) * x.eval (k : K) * t k / c.eval (k : K), ?_, ?_⟩
  · refine (isHypergeometricTerm_iff.2 ⟨p, q, hp, ht⟩).of_eval_mul_eq (P := c)
      (Q := b.comp (X - 1) * x) hc ?_
    filter_upwards [eventually_atTop_not_isRoot_natCast hc] with k hk
    rw [IsRoot.def] at hk
    simp only [eval_mul, eval_comp, eval_sub, eval_X, eval_one]
    field_simp
  · filter_upwards [eventually_atTop_not_isRoot_natCast hp,
      eventually_atTop_not_isRoot_natCast hc,
      (tendsto_add_atTop_nat 1).eventually (eventually_atTop_not_isRoot_natCast hc)]
      with k hpk hck hck'
    simp only [IsRoot.def, Nat.cast_add, Nat.cast_one] at hpk hck hck'
    have := hG.sub_eq ht hx hpk hck hck'
    push_cast
    rwa [add_sub_cancel_right]

/-- *Gosper's theorem.* Over a field of characteristic zero, let `p ≠ 0`, let `(a, b, c)` be a
Gosper form of `q / p`, and let `t` satisfy `p(k) t(k + 1) = q(k) t(k)` for every `k` and have
infinitely many nonzero values. Then `t` is Gosper-summable if and only if Gosper's equation
`gosperOp a b x = c` has a polynomial solution `x`; the antidifference is then
`z(k) = b(k - 1) x(k) t(k) / c(k)` at all large `k` (`TauCeti.IsGosperForm.sub_eq`)
(Petkovšek–Wilf–Zeilberger, *A = B*, Section 5.2, pp. 77–79; Kauers–Paule, Section 5.4,
pp. 99–101). -/
theorem IsGosperForm.isGosperSummable_iff [CharZero K] {p q a b c : K[X]} (hp : p ≠ 0)
    (hG : IsGosperForm p q a b c)
    (ht : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (ht₀ : ∃ᶠ k : ℕ in atTop, t k ≠ 0) :
    IsGosperSummable t ↔ ∃ x : K[X], gosperOp a b x = c :=
  ⟨hG.exists_gosperOp_eq_of_isGosperSummable hp ht ht₀, fun ⟨_, hx⟩ ↦
    hG.isGosperSummable_of_gosperOp_eq hp ht hx⟩

/-- *The decision theorem of Gosper's algorithm.* Under the hypotheses of Gosper's theorem
(`TauCeti.IsGosperForm.isGosperSummable_iff`), `t` is Gosper-summable if and only if Gosper's
equation `gosperOp a b x = c` has a solution of degree at most `gosperDegreeBound a b c`. The
polynomials of degree at most that bound form a finite-dimensional space, so the existence of a
solution, and hence Gosper-summability, is decided by a finite linear system
(Petkovšek–Wilf–Zeilberger, *A = B*, Section 5.4). -/
theorem IsGosperForm.isGosperSummable_iff_exists_natDegree_le [CharZero K] {p q a b c : K[X]}
    (hp : p ≠ 0) (hG : IsGosperForm p q a b c)
    (ht : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (ht₀ : ∃ᶠ k : ℕ in atTop, t k ≠ 0) :
    IsGosperSummable t ↔
      ∃ x : K[X], x.natDegree ≤ gosperDegreeBound a b c ∧ gosperOp a b x = c := by
  rw [hG.isGosperSummable_iff hp ht ht₀]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_, hx⟩, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
  refine natDegree_le_gosperDegreeBound (fun ha ↦ ?_) hx
  -- if `a = 0`, then `b` is a unit, so `q = 0`, and `t` would be eventually zero
  obtain ⟨hc, hqp, -⟩ := isGosperForm_iff.1 hG
  have hb : IsUnit b := isCoprime_zero_left.1 (by simpa [ha] using hG.isCoprime)
  have hq : q = 0 := by
    rw [ha, mul_zero, zero_mul, mul_assoc, mul_eq_zero, mul_eq_zero] at hqp
    exact hqp.resolve_right (not_or.2 ⟨hb.ne_zero, hc⟩)
  have h1 := eventually_eq_zero_of_eventually_eval_natCast_mul_eq_zero (t := fun k ↦ t (k + 1))
    hp (.of_forall fun k ↦ by simpa [hq] using ht k)
  have h2 : ∀ᶠ k in map (· + 1) atTop, t k = 0 := eventually_map.2 h1
  rw [map_add_atTop_eq_nat] at h2
  exact ht₀ (h2.mono fun _ h ↦ not_not.2 h)

end TauCeti
