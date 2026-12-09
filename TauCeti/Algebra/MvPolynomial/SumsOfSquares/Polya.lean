/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact
import TauCeti.Algebra.MvPolynomial.Expand
import TauCeti.Algebra.MvPolynomial.Polya

/-!
# Pólya's theorem and even positive definite forms

Let `f` be a real form of degree `d` in the variables `x_i`, `i ∈ σ`, that is positive on the
standard simplex `{x | x_i ≥ 0, ∑ x_i = 1}`. By compactness of the simplex `f` has a positive
minimum there, so the Powers–Reznick bound of Pólya's theorem
(`MvPolynomial.IsHomogeneous.coeff_sum_X_pow_mul_pos`) holds for every large `N`: for all large
`N`, every monomial of degree `N + d` has a positive coefficient in `(∑ x_i)^N f`
(`MvPolynomial.IsHomogeneous.eventually_coeff_sum_X_pow_mul_pos`).

Substituting `x_i²` for `x_i` turns this into Pólya's certificate for even forms. If the even
form `p(x) = f(x₁², …, xₙ²)` (`expand 2 f`, which is `aeval (fun i ↦ X i ^ 2) f`) is positive
away from the origin, then for every large `N` the form `(x₁² + ⋯ + xₙ²)^N p` is a sum of
squares (`MvPolynomial.IsHomogeneous.eventually_isSumSq_sum_X_sq_pow_mul_expand`).

Positivity of `p` away from the origin is what makes `f` positive on the simplex. The even
nonnegative Motzkin form `p = x⁴y² + x²y⁴ − 3x²y²z² + z⁶` vanishes at `(1, 1, 1)`, so
`f = u²v + uv² − 3uvw + w³` vanishes at the point `(1/3, 1/3, 1/3)` of the simplex, and no
`(u + v + w)^N f` has all its coefficients of degree `N + 3` positive.

## Main results

* `MvPolynomial.IsHomogeneous.eventually_coeff_sum_X_pow_mul_pos`: Pólya's theorem, for a real
  form positive on the standard simplex.
* `MvPolynomial.IsHomogeneous.eventually_isSumSq_sum_X_sq_pow_mul_expand`: if an even real form
  `f(x₁², …, xₙ²)` is positive away from the origin, then `(x₁² + ⋯ + xₙ²)^N f(x₁², …, xₙ²)` is a
  sum of squares for every large `N`.

## References

* G. Pólya, *Über positive Darstellung von Polynomen*, Vierteljschr. Naturforsch. Ges. Zürich 73
  (1928), 141–145.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §6.
-/

public section

open Filter Finset

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- **Pólya's theorem.** If a real form `f` of degree `d` is positive on the standard simplex,
then for every large `N` all the coefficients of the monomials of degree `N + d` in
`(∑ i, X i) ^ N * f` are positive. -/
theorem IsHomogeneous.eventually_coeff_sum_X_pow_mul_pos {f : MvPolynomial σ ℝ} {d : ℕ}
    (hf : f.IsHomogeneous d)
    (hpos : ∀ x : σ → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → 0 < eval x f) :
    ∀ᶠ N in atTop, ∀ β : σ →₀ ℕ, β.degree = N + d → 0 < ((∑ i, X i) ^ N * f).coeff β := by
  -- `f` has a positive minimum `lam` on the simplex, which is compact.
  have hS : IsCompact {x : σ → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
    refine (isCompact_Icc (a := (0 : σ → ℝ)) (b := 1)).of_isClosed_subset ?_ fun x hx ↦
      ⟨hx.1, fun i ↦ (single_le_sum (fun j _ ↦ hx.1 j) (mem_univ i)).trans_eq hx.2⟩
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨lam, hlam, hmin⟩ :=
    hS.exists_forall_le' (continuous_eval f).continuousOn fun x hx ↦ hpos x hx.1 hx.2
  -- The sum of the absolute values of the coefficients bounds each of them.
  have hL (α : σ →₀ ℕ) :
      |f.coeff α| ≤ (∑ γ ∈ f.support, |f.coeff γ|) * Nat.multinomial univ α := by
    have hL0 : 0 ≤ ∑ γ ∈ f.support, |f.coeff γ| := sum_nonneg fun _ _ ↦ abs_nonneg _
    refine le_trans ?_ (le_mul_of_one_le_right hL0 (mod_cast Nat.multinomial_pos _ _))
    by_cases hα : α ∈ f.support
    · exact single_le_sum (f := fun γ ↦ |f.coeff γ|) (fun _ _ ↦ abs_nonneg _) hα
    · rwa [notMem_support_iff.1 hα, abs_zero]
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_gt ((d * (d - 1) / 2 : ℝ) * (∑ γ ∈ f.support, |f.coeff γ|) / lam)
  rw [div_lt_iff₀ hlam] at hN₀
  filter_upwards [eventually_ge_atTop N₀] with N hN β hβ
  refine hf.coeff_sum_X_pow_mul_pos (fun x hx0 hx1 ↦ hmin x ⟨hx0, hx1⟩) hL ?_ hβ
  have hN' : (N₀ : ℝ) ≤ N := mod_cast hN
  nlinarith [d.cast_nonneg (α := ℝ)]

/-- **Pólya's certificate for even positive definite forms.** Let `f` be a real form. If the even
form `expand 2 f = f(X₁², …, Xₙ²)` is positive at every nonzero point, then for every large `N`
the form `(∑ i, X i ^ 2) ^ N * expand 2 f` is a sum of squares. -/
theorem IsHomogeneous.eventually_isSumSq_sum_X_sq_pow_mul_expand {f : MvPolynomial σ ℝ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hpos : ∀ x : σ → ℝ, x ≠ 0 → 0 < eval x (expand 2 f)) :
    ∀ᶠ N in atTop, IsSumSq ((∑ i, X i ^ 2) ^ N * expand 2 f) := by
  rw [forall_pos_eval_expand_iff even_two two_ne_zero] at hpos
  have hsimplex (x : σ → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) : 0 < eval x f :=
    hpos x hx0 fun h ↦ by simp [h] at hx1
  filter_upwards [hf.eventually_coeff_sum_X_pow_mul_pos hsimplex] with N hN
  have hexp : (∑ i, X i ^ 2 : MvPolynomial σ ℝ) ^ N * expand 2 f =
      expand 2 ((∑ i, X i) ^ N * f) := by
    simp [map_sum]
  rw [hexp]
  refine isSumSq_expand even_two fun β ↦ (IsSquare.of_nonneg ?_).isSumSq
  by_cases hβ : β.degree = N + d
  · exact (hN β hβ).le
  · have hhom : ((∑ i, X i : MvPolynomial σ ℝ) ^ N * f).IsHomogeneous (1 * N + d) :=
      ((IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_X ℝ i).pow N).mul hf
    rw [hhom.coeff_eq_zero (by rwa [one_mul])]

end MvPolynomial
