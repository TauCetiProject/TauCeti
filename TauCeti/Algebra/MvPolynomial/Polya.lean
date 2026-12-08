/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Data.Nat.Choose.Vandermonde
import TauCeti.Data.Nat.Factorial.NatCast

/-!
# Pólya's theorem with the Powers–Reznick bound

Let `f` be a form of degree `d` in the variables `x_i`, `i ∈ σ`, over a linearly ordered field,
written `f = ∑_{|α| = d} a_α (d!/α!) x^α`, with `|a_α| ≤ L` and `f ≥ λ` on the standard simplex
`{x | x_i ≥ 0, ∑ x_i = 1}`. Over the reals, Pólya's theorem says that if `λ > 0` then for every
large `N` all the coefficients of `(∑ x_i)^N f` are positive, which certifies the positivity of `f`
on the simplex. Powers and Reznick made "large" explicit: over any linearly ordered field, all
these coefficients are positive as soon as `d (d - 1) / 2 · L < λ (N + d)`
(`MvPolynomial.IsHomogeneous.coeff_sum_X_pow_mul_pos`). Over an Archimedean field such as `ℝ`,
every large `N` satisfies this bound when `λ > 0`; over a non-Archimedean field it may have no
solution `N`, for instance when `λ` is infinitesimal compared with `L`.

The coefficient of `x^β` in `(∑ x_i)^N g`, for a form `g` of degree `d` and `|β| = N + d`, is
`N! / β!` times `∑_α g_α (β)_α`, where `(β)_α = ∏_i β_i (β_i - 1) ⋯ (β_i - α_i + 1)` is a product
of falling factorials (`MvPolynomial.IsHomogeneous.coeff_sum_X_pow_mul_mul_prod_factorial`). For
`g = f` the sum differs from `(N + d)^d f(β / (N + d))` by `∑_α f_α (β^α - (β)_α)`, and the
falling factorials undershoot the powers by an amount controlled through the case
`g = (∑ x_i)^d`, where the sum is the falling factorial `(N + d)(N + d - 1) ⋯ (N + 1)` by the
falling-factorial form of Vandermonde's identity
(`Finset.sum_piAntidiag_multinomial_mul_prod_descFactorial`).

## Main results

* `MvPolynomial.IsHomogeneous.coeff_sum_X_pow_mul_mul_prod_factorial`: the coefficients of
  `(∑ i, X i) ^ N * g` for a homogeneous `g`, scaled by `∏ i, (β i)!`, as sums of falling
  factorials.
* `MvPolynomial.IsHomogeneous.sum_pow_mul_le_eval`: a form at least `lam` on the standard simplex
  is at least `(∑ i, x i) ^ d * lam` at every nonzero point `x` with nonnegative coordinates.
* `MvPolynomial.IsHomogeneous.coeff_sum_X_pow_mul_pos`: Pólya's theorem with the Powers–Reznick
  bound.

## References

* G. Pólya, *Über positive Darstellung von Polynomen*, Vierteljschr. Naturforsch. Ges. Zürich 73
  (1928), 141–145.
* V. Powers and B. Reznick, *A new bound for Pólya's theorem with applications to polynomials
  positive on polyhedra*, J. Pure Appl. Algebra 164 (2001), 221–229.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §6.
-/

public section

open Finset
open scoped Nat

namespace MvPolynomial

variable {σ R : Type*} [Fintype σ]

/-- The coefficient of `X ^ β` in `(∑ i, X i) ^ N * g`, for `g` homogeneous of degree `d` and
`β` of degree `N + d`, scaled by `∏ i, (β i)!`, is `N!` times the sum over the exponents `α` of
`g` of `g.coeff α` times the product of the falling factorials `(β i).descFactorial (α i)`. -/
theorem IsHomogeneous.coeff_sum_X_pow_mul_mul_prod_factorial [CommSemiring R]
    {g : MvPolynomial σ R} {d : ℕ} (hg : g.IsHomogeneous d) (N : ℕ) {β : σ →₀ ℕ}
    (hβ : ∑ i, β i = N + d) :
    ((∑ i, X i) ^ N * g).coeff β * ∏ i, ((β i)! : R) =
      N ! * ∑ α ∈ g.support, g.coeff α * ∏ i, ((β i).descFactorial (α i) : R) := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [Finset.mul_sum, coeff_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα : ∑ i, β i = N + ∑ i, α i := by
    rw [hβ, hg.degree_eq_sum_deg_support hα, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  have hmon : monomial α (g.coeff α) = C (g.coeff α) * ∏ i, X i ^ α i := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rw [hmon, mul_left_comm, coeff_C_mul, mul_assoc,
    coeff_sum_X_pow_mul_prod_X_pow_mul_prod_factorial β α hα, mul_left_comm]

section LinearOrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For `|β| = N + d`, summing the coefficients of `(∑ i, X i) ^ d` against the products of
falling factorials `∏ i, (β i).descFactorial (α i)` gives the falling factorial
`(N + d).descFactorial d`: `Finset.sum_piAntidiag_multinomial_mul_prod_descFactorial`, indexed by
the support of `(∑ i, X i) ^ d`. -/
private theorem sum_coeff_sum_X_pow_mul_prod_descFactorial (N d : ℕ) {β : σ →₀ ℕ}
    (hβ : ∑ i, β i = N + d) :
    ∑ α ∈ ((∑ i, X i : MvPolynomial σ R) ^ d).support,
        ((∑ i, X i : MvPolynomial σ R) ^ d).coeff α * ∏ i, ((β i).descFactorial (α i) : R) =
      (N + d).descFactorial d := by
  classical
  have hQ (α : σ →₀ ℕ) : ((∑ i, X i : MvPolynomial σ R) ^ d).coeff α =
      if ∑ i, α i = d then (Nat.multinomial univ α : R) else 0 := by
    rw [coeff_sum_X_pow_of_fintype, Finsupp.sum_fintype _ _ fun _ ↦ rfl,
      Finsupp.multinomial_eq_of_support_subset (subset_univ _)]
    split_ifs <;> simp
  rw [← hβ, ← sum_piAntidiag_multinomial_mul_prod_descFactorial, Nat.cast_sum]
  refine sum_equiv Finsupp.equivFunOnFinite (fun α ↦ ?_) fun α hα ↦ ?_
  · simp [mem_support_iff, hQ, (Nat.multinomial_pos _ _).ne']
  · rw [mem_support_iff, hQ] at hα
    split_ifs at hα with h
    · rw [hQ, ite_eq_left h]
      push_cast
      rfl
    · exact absurd rfl hα

/-- The pairwise-collision bound, cast to an ordered field and multiplied by `n`:
`n (n ^ d - (n)_d) ≤ (d choose 2) n ^ d`. -/
private theorem mul_pow_sub_descFactorial_le (n d : ℕ) :
    (n : R) * ((n : R) ^ d - n.descFactorial d) ≤ (d.choose 2 : ℕ) * (n : R) ^ d := by
  cases d with
  | zero => simp
  | succ k =>
    calc (n : R) * ((n : R) ^ (k + 1) - n.descFactorial (k + 1))
        ≤ n * (((k + 1).choose 2 : ℕ) * (n : R) ^ k) :=
          mul_le_mul_of_nonneg_left (Nat.cast_pow_succ_sub_descFactorial_succ_le n k)
            n.cast_nonneg
      _ = ((k + 1).choose 2 : ℕ) * (n : R) ^ (k + 1) := by ring

/-- A form `f` of degree `d` that is at least `lam` on the standard simplex is at least
`(∑ i, β i) ^ d * lam` at a point `β` with nonnegative coordinates and positive coordinate sum,
by homogeneity. -/
theorem IsHomogeneous.sum_pow_mul_le_eval {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) {lam : R}
    (hmin : ∀ x : σ → R, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → lam ≤ eval x f) {β : σ → R}
    (hβ : ∀ i, 0 ≤ β i) (hD : 0 < ∑ i, β i) :
    (∑ i, β i) ^ d * lam ≤ eval β f := by
  have hx : β = (∑ i, β i) • fun i ↦ β i / ∑ i, β i := by
    ext i
    simp [mul_div_cancel₀ _ hD.ne']
  rw [hx, hf.eval_smul, ← hx]
  refine mul_le_mul_of_nonneg_left (hmin _ (fun i ↦ div_nonneg (hβ i) hD.le) ?_) (by positivity)
  rw [← Finset.sum_div, div_self hD.ne']

/-- For `f` of degree `d` with `|f.coeff α| ≤ L * (d! / α!)` and `|β| = N + d`, the total gap
`∑_α f_α (β ^ α - (β)_α)` between powers and falling factorials is at most
`L ((N + d) ^ d - (N + d)_d)`. The bound comes from the case `f = (∑ i, X i) ^ d`, whose
coefficients are the multinomial coefficients `d! / α!`. -/
private theorem sum_coeff_mul_prod_pow_sub_prod_descFactorial_le {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) {L : R} (hL0 : 0 ≤ L)
    (hL : ∀ α : σ →₀ ℕ, |f.coeff α| ≤ L * Nat.multinomial univ α) (N : ℕ) {β : σ →₀ ℕ}
    (hβ : ∑ i, β i = N + d) :
    ∑ α ∈ f.support, f.coeff α *
        (∏ i, (β i : R) ^ α i - ∏ i, ((β i).descFactorial (α i) : R)) ≤
      L * (((N + d : ℕ) : R) ^ d - (N + d).descFactorial d) := by
  set Q : MvPolynomial σ R := (∑ i, X i) ^ d
  have hQ (α : σ →₀ ℕ) : Q.coeff α =
      if α.sum (fun _ m ↦ m) = d then (Nat.multinomial univ α : R) else 0 := by
    rw [coeff_sum_X_pow_of_fintype, Finsupp.multinomial_eq_of_support_subset (subset_univ _)]
    split_ifs <;> simp
  have hQf {α : σ →₀ ℕ} (hα : α ∈ f.support) : Q.coeff α = Nat.multinomial univ α :=
    (hQ α).trans (ite_eq_left (hf.degree_eq_sum_deg_support hα).symm)
  have hgap (α : σ →₀ ℕ) :
      0 ≤ ∏ i, (β i : R) ^ α i - ∏ i, ((β i).descFactorial (α i) : R) :=
    sub_nonneg.2 <| prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun i _ ↦ mod_cast Nat.descFactorial_le_pow (β i) (α i)
  have hevalQ : eval (fun i ↦ (β i : R)) Q = ((N + d : ℕ) : R) ^ d := by
    simp [Q, ← hβ]
  calc ∑ α ∈ f.support, f.coeff α *
        (∏ i, (β i : R) ^ α i - ∏ i, ((β i).descFactorial (α i) : R))
      ≤ ∑ α ∈ f.support, L * Q.coeff α *
          (∏ i, (β i : R) ^ α i - ∏ i, ((β i).descFactorial (α i) : R)) :=
        sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_right
          (hQf hα ▸ (le_abs_self _).trans (hL α)) (hgap α)
    _ ≤ ∑ α ∈ Q.support, L * Q.coeff α *
          (∏ i, (β i : R) ^ α i - ∏ i, ((β i).descFactorial (α i) : R)) := by
        refine sum_le_sum_of_subset_of_nonneg (fun α hα ↦ ?_) fun α _ _ ↦ ?_
        · rw [mem_support_iff, hQf hα]
          exact_mod_cast (Nat.multinomial_pos _ _).ne'
        · refine mul_nonneg (mul_nonneg hL0 ?_) (hgap α)
          rw [hQ]
          split_ifs <;> positivity
    _ = L * (eval (fun i ↦ (β i : R)) Q -
          ∑ α ∈ Q.support, Q.coeff α * ∏ i, ((β i).descFactorial (α i) : R)) := by
        rw [eval_eq', mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun α _ ↦ by ring
    _ = L * (((N + d : ℕ) : R) ^ d - (N + d).descFactorial d) := by
        rw [hevalQ, sum_coeff_sum_X_pow_mul_prod_descFactorial N d hβ]

/-- **Pólya's theorem with the Powers–Reznick bound.** Let `f` be a form of degree `d` over a
linearly ordered field, at least `lam` on the standard simplex, whose coefficients satisfy
`|f.coeff α| ≤ L * (d! / α!)`, that is, `f = ∑_{|α| = d} a_α (d! / α!) X ^ α` with `|a_α| ≤ L`.
If `d (d - 1) / 2 * L < lam * (N + d)`, then every monomial of degree `N + d` has a positive
coefficient in `(∑ i, X i) ^ N * f`. -/
theorem IsHomogeneous.coeff_sum_X_pow_mul_pos {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) {lam L : R} {N : ℕ}
    (hmin : ∀ x : σ → R, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → lam ≤ eval x f)
    (hL : ∀ α : σ →₀ ℕ, |f.coeff α| ≤ L * Nat.multinomial univ α)
    (hN : (d * (d - 1) / 2 : R) * L < lam * (N + d)) {β : σ →₀ ℕ} (hβ : β.degree = N + d) :
    0 < ((∑ i, X i) ^ N * f).coeff β := by
  rw [Finsupp.degree_eq_sum] at hβ
  have hL0 : 0 ≤ L := by simpa [Nat.multinomial] using (abs_nonneg _).trans (hL 0)
  set D : R := ((N + d : ℕ) : R)
  have hND : (N + d : R) = D := by simp [D]
  rw [← Nat.cast_choose_two, hND] at hN
  have hD : 0 < D := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ ?_)
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
    simp [D] at hN
  have hβD : ∑ i, (β i : R) = D := by rw [← Nat.cast_sum, hβ]
  -- `f(β)` is at least `D ^ d * lam`, and the falling factorials fall short of the powers by
  -- at most `L (D ^ d - (D)_d) ≤ L (d choose 2) D ^ (d - 1)`.
  have hev := hf.sum_pow_mul_le_eval hmin (fun i ↦ (β i).cast_nonneg) (hβD ▸ hD)
  rw [hβD, eval_eq'] at hev
  have hgap := sum_coeff_mul_prod_pow_sub_prod_descFactorial_le hf hL0 hL N hβ
  have hkey := mul_pow_sub_descFactorial_le (R := R) (N + d) d
  have h1 := mul_le_mul_of_nonneg_left hkey hL0
  have h2 := mul_le_mul_of_nonneg_left hgap hD.le
  have h3 := mul_le_mul_of_nonneg_left hev hD.le
  have h4 := mul_lt_mul_of_pos_left hN (pow_pos hD d)
  have hG : 0 < ∑ α ∈ f.support, f.coeff α * ∏ i, ((β i).descFactorial (α i) : R) := by
    have hsplit : ∑ α ∈ f.support, f.coeff α * ∏ i, ((β i).descFactorial (α i) : R) =
        ∑ α ∈ f.support, f.coeff α * ∏ i, (β i : R) ^ α i - ∑ α ∈ f.support, f.coeff α *
          (∏ i, (β i : R) ^ α i - ∏ i, ((β i).descFactorial (α i) : R)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun α _ ↦ by ring
    rw [hsplit]
    refine pos_of_mul_pos_right (a := D) ?_ hD.le
    linarith
  have h := hf.coeff_sum_X_pow_mul_mul_prod_factorial N hβ
  refine pos_of_mul_pos_left (h ▸ mul_pos (by positivity) hG) ?_
  exact prod_nonneg fun i _ ↦ by positivity

end LinearOrderedField

end MvPolynomial
