/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.Height.Arakelov.PolynomialValues
public import TauCeti.NumberTheory.Transcendental.Baker.Delta
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.LcmUpto

/-!
# The integer coefficients of Yu's auxiliary function

Yu's `p`-adic estimate for linear forms in logarithms starts, like Baker's method, from an
auxiliary function with rational integer coefficients `p(λ, d)` that vanishes to high order on a
grid. This file constructs these coefficients (Yu 1990, Lemma 2.1):
`TauCeti.Yu.exists_auxiliaryCoefficients` gives integers `p(λ, d)`, not all zero and of explicitly
bounded size, such that

`∑_λ ∑_d p(λ, d) ξ_d Λ₀(s, τ) ∏ j, (α j ^ N ζ ^ r j) ^ (λ j s) = 0`

for every grid point `s` and every order `τ` with `|τ| ≤ T`. Here `ξ_d` runs over `[K : ℚ]`
monomials in the `α j` and a root of unity `α₀`, `Λ₀(s, τ)` is a product of Baker's binomial
polynomials and their divided derivatives, and `ζ` is a root of unity of a field `E ⊇ K` with
`ζ ^ G₀ = α₀ ^ a`.

The roots of unity `ζ ^ (s ∑ j, r j λ j)` separate the unknowns into classes according to
`∑ j, r j λ j` modulo `G₀`. On the class `∑ j, r j λ j ≡ 0 (mod G₀)` they are powers of `α₀`, so the
equations restricted to it lie in `K`, and the class contains at least
`G₀⁻¹ (L₋₁ + 1) (L₀ + 1) ∏ j, (L j + 1 - G₀)` exponent vectors
(`TauCeti.prod_sub_le_mul_card_filter_sum_mul_modEq`). Multiplying `Λ₀(s, τ)` by
`lcm(1, …, L₋₁ + 1) ^ τ₀` makes it an integer, bounded through Yu's size bounds for Baker's
polynomials (`TauCeti.norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le` and
`TauCeti.prod_norm_aeval_multichoose_X_add_one_le`). Yu's Siegel lemma
`TauCeti.exists_ne_zero_int_sum_aeval_mul_eq_zero_abs_le` then solves the system on that class.

## Main results

* `TauCeti.Yu.exists_auxiliaryCoefficients`: Yu's Lemma 2.1.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.3,
  Lemma 2.1 and its proof, with the notation of §§2.1–2.2.
-/

public section

open Finset Module NumberField Polynomial

namespace TauCeti.Yu

section Coefficients

variable {ι : Type*} [Fintype ι]

/-- The constant `(n - 1) A` of Yu's coefficient bound is nonnegative. -/
theorem card_mul_nonneg {b : Option ι → ℤ} {L : Option ι → ℕ} {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A) :
    0 ≤ (Fintype.card ι : ℝ) * A := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _)
      ((add_nonneg (by positivity) (by positivity)).trans (hA j))

/-- The factor `e (2 + S / (L₋₁ + 1))` of Yu's coefficient bound is at least `1`. -/
private theorem one_le_exp_one_mul_two_add_div {S : ℝ} (hS : 0 ≤ S) (L₁ : ℕ) :
    1 ≤ Real.exp 1 * (2 + S / (L₁ + 1)) :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one)
    (by have : 0 ≤ S / (L₁ + 1) := by positivity
        linarith)

/-- Yu's bound for the first factor `Δ(x; L₋₁ + 1, λ₀ + 1, τ₀)` of `Λ₀`, at a rational point
`x` with `|x| ≤ S + L₋₁`. -/
theorem abs_ratCast_eval_hasseDeriv_multichoose_X_add_one_pow_le {L₁ L₀ l₀ : ℕ} (hl₀ : l₀ ≤ L₀)
    {S : ℝ} (hS : 0 ≤ S) {x : ℚ} (hx : |(x : ℝ)| ≤ S + L₁) (τ₀ : ℕ) :
    |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (l₀ + 1))).eval x : ℚ) : ℝ)| ≤
      (Real.exp 1 * (2 + S / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) := by
  rw [← aeval_ratCast_eq_ratCast_eval, ← Real.norm_eq_abs]
  refine (norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le _ _ _ _).trans
    ((pow_le_pow_left₀ (by positivity) ?_ _).trans
      (pow_le_pow_right₀ (one_le_exp_one_mul_two_add_div hS L₁)
        (Nat.mul_le_mul_left _ (by omega))))
  rw [mul_div_assoc, Real.norm_eq_abs]
  gcongr
  push_cast
  field_simp
  linarith

omit [Fintype ι] in
/-- The cross terms `b_n λ_j - b_j λ_n` of exponents `λ` in the box `L` are bounded by Yu's
constant `A`. -/
theorem abs_mul_natCast_sub_mul_natCast_le (b : Option ι → ℤ) {L l : Option ι → ℕ}
    (hl : ∀ j, l j ≤ L j) {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A) (j : ι) :
    |((b none * l (some j) - b (some j) * l none : ℤ) : ℝ)| ≤ A := by
  refine le_trans ?_ (hA j)
  push_cast
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
    rw [abs_mul, Nat.abs_cast] <;> gcongr <;> exact_mod_cast hl _

/-- Yu's bound for the product `∏ j, Δ(b_n λ j - b j λ_n; τ j)` in `Λ₀(s, τ)`, at total order
`∑ j, τ j ≤ T - τ₀`, combined with the factor `Θ ^ τ₀` of the denominators. -/
private theorem mul_prod_abs_le (b : Option ι → ℤ) {L l : Option ι → ℕ} (hl : ∀ j, l j ≤ L j)
    {A : ℝ} (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A)
    {Θ : ℝ} (hΘe : Real.exp 1 ≤ Θ) {T : ℕ} {τ : Option ι → ℕ} (hτ : ∑ o, τ o ≤ T) :
    Θ ^ τ none * ∏ j : ι, |(((Ring.multichoose (X + 1 : ℚ[X]) (τ (some j))).eval
      ((b none * l (some j) - b (some j) * l none : ℤ) : ℚ) : ℚ) : ℝ)| ≤
        Θ ^ T * (1 + Fintype.card ι * A / T) ^ T := by
  have hT : ∑ j : ι, τ (some j) ≤ T - τ none := by
    have := Fintype.sum_option τ
    omega
  have hz (j : ι) : ‖(((b none * l (some j) - b (some j) * l none : ℤ) : ℚ) : ℝ)‖ ≤ A := by
    rw [Rat.cast_intCast, Real.norm_eq_abs]
    exact abs_mul_natCast_sub_mul_natCast_le b hl hA j
  have hprod := prod_norm_aeval_multichoose_X_add_one_le _ (fun j ↦ τ (some j)) hz hT
  simp only [aeval_ratCast_eq_ratCast_eval, Real.norm_eq_abs] at hprod
  have hΘ : Real.exp (T - τ none : ℕ) ≤ Θ ^ (T - τ none) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hΘe _
  have hu : 0 ≤ 1 + Fintype.card ι * A / (T - τ none : ℕ) :=
    add_nonneg zero_le_one (div_nonneg (card_mul_nonneg hA) (Nat.cast_nonneg _))
  calc Θ ^ τ none * ∏ j : ι, _
      ≤ Θ ^ τ none * (Θ ^ (T - τ none) * (1 + Fintype.card ι * A / T) ^ T) :=
        mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul hΘ
          (one_add_div_pow_le_one_add_div_pow (card_mul_nonneg hA) (Nat.sub_le _ _))
          (pow_nonneg hu _)
          ((Real.exp_pos _).le.trans hΘ))) (pow_nonneg ((Real.exp_pos 1).le.trans hΘe) _)
    _ = _ := by
        rw [← mul_assoc, ← pow_add,
          Nat.add_sub_cancel' ((Fintype.sum_option τ ▸ le_self_add).trans hτ)]

/-- The value at the integer point `s` of the factor `Λ₀(s, τ)` of Yu's auxiliary function,
multiplied by `lcm(1, …, L₋₁ + 1) ^ τ₀`, is an integer of absolute value at most
`Θ ^ T (e (2 + S / (L₋₁ + 1))) ^ ((L₋₁ + 1) (L₀ + 1)) (1 + (n - 1) A / T) ^ T`. -/
private theorem exists_intCast_eq_lcmUpto_pow_mul_and_abs_le (b : Option ι → ℤ) {L₁ L₀ : ℕ}
    {L : Option ι → ℕ} {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A)
    {S T : ℕ} {Θ : ℝ} (hΘ : (Nat.lcmUpto (L₁ + 1) : ℝ) ≤ Θ) (hΘe : Real.exp 1 ≤ Θ)
    {l₁ l₀ s : ℕ} {l : Option ι → ℕ} (hl₁ : l₁ ≤ L₁) (hl₀ : l₀ ≤ L₀) (hl : ∀ j, l j ≤ L j)
    (hs : s ≤ S) {τ : Option ι → ℕ} (hτ : ∑ o, τ o ≤ T) :
    ∃ c : ℤ, (c : ℚ) = (Nat.lcmUpto (L₁ + 1) : ℚ) ^ τ none *
        ((hasseDeriv (τ none) (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (l₀ + 1))).eval
            ((s + l₁ : ℕ) : ℚ) *
          ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ (some j))).eval
            ((b none * l (some j) - b (some j) * l none : ℤ) : ℚ)) ∧
      |(c : ℝ)| ≤ Θ ^ T * (Real.exp 1 * (2 + S / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
        (1 + Fintype.card ι * A / T) ^ T := by
  -- Baker's denominator bound for the first factor, integer values for the others.
  have hdvd (k : ℕ) : ∀ j ∈ Icc 1 k, (j : ℤ) ∣ (Nat.lcmUpto k : ℤ) := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hj
    exact_mod_cast Nat.dvd_lcmUpto (by omega) h2
  obtain ⟨c₁, hc₁⟩ := pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast
    (hdvd (L₁ + 1)) (l₀ + 1) (τ none) (s + l₁ : ℕ)
  have hcj (j : ι) : ∃ c : ℤ, (c : ℚ) = (Ring.multichoose (X + 1 : ℚ[X]) (τ (some j))).eval
      ((b none * l (some j) - b (some j) * l none : ℤ) : ℚ) := by
    obtain ⟨c, hc⟩ := pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast
      (hdvd (τ (some j))) 1 0 (b none * l (some j) - b (some j) * l none)
    exact ⟨c, by simpa using hc⟩
  choose cj hcj using hcj
  refine ⟨c₁ * ∏ j, cj j, ?_, ?_⟩
  · rw [Int.cast_mul, Int.cast_prod, hc₁, mul_assoc]
    simp only [hcj, Int.cast_natCast]
  rw [Int.cast_mul, Int.cast_prod, abs_mul, abs_prod]
  have hc₁' : |(c₁ : ℝ)| ≤
      Θ ^ τ none * (Real.exp 1 * (2 + S / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) := by
    rw [← Rat.cast_intCast, hc₁]
    simp only [Rat.cast_mul, Rat.cast_pow, Int.cast_natCast, Rat.cast_natCast, abs_mul, abs_pow,
      Nat.abs_cast]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hΘ _)
      (abs_ratCast_eval_hasseDeriv_multichoose_X_add_one_pow_le hl₀ (Nat.cast_nonneg S)
        (by rw [Rat.cast_natCast, Nat.abs_cast]; exact_mod_cast Nat.add_le_add hs hl₁) _)
      (abs_nonneg _)
      (pow_nonneg ((Nat.cast_nonneg _).trans hΘ) _)
  have hrest := mul_prod_abs_le b hl hA hΘe hτ
  simp only [← hcj, Rat.cast_intCast] at hrest
  calc |(c₁ : ℝ)| * ∏ j, |(cj j : ℝ)|
      ≤ Θ ^ τ none * (Real.exp 1 * (2 + S / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
          ∏ j, |(cj j : ℝ)| :=
        mul_le_mul_of_nonneg_right hc₁' (prod_nonneg fun j _ ↦ abs_nonneg _)
    _ = (Real.exp 1 * (2 + S / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
          (Θ ^ τ none * ∏ j, |(cj j : ℝ)|) := by ring
    _ ≤ (Real.exp 1 * (2 + S / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
          (Θ ^ T * (1 + Fintype.card ι * A / T) ^ T) :=
        mul_le_mul_of_nonneg_left hrest (by positivity)
    _ = _ := by ring

/-- Yu's coefficient bound
`Θ ^ T (e (2 + S / (L₋₁ + 1))) ^ ((L₋₁ + 1) (L₀ + 1)) (1 + (n - 1) A / T) ^ T` is at least `1`. -/
private theorem one_le_coefficientBound {b : Option ι → ℤ} {L : Option ι → ℕ} {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A) {Θ : ℝ}
    (hΘe : Real.exp 1 ≤ Θ) (S T L₁ L₀ : ℕ) :
    1 ≤ Θ ^ T * (Real.exp 1 * (2 + S / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
      (1 + Fintype.card ι * A / T) ^ T :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ((Real.one_le_exp zero_le_one).trans hΘe))
      (one_le_pow₀ (one_le_exp_one_mul_two_add_div (Nat.cast_nonneg S) L₁)))
    (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (card_mul_nonneg hA) (Nat.cast_nonneg _))))

/-- Yu's row bound `X₀ = n C exp (∑ j, w j V j)` is at least `1`. -/
private theorem one_le_rowBound {K : Type*} [Field K] [NumberField K] {n : ℕ} (hn : 0 < n)
    {C : ℝ} (hC : 1 ≤ C) {α : Option ι → K} {V : Option ι → ℝ}
    (hV : ∀ j, absLogHeight₁ (α j) ≤ V j) (w : Option ι → ℕ) :
    1 ≤ (n : ℝ) * C * Real.exp (∑ j, (w j : ℝ) * V j) :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hn) hC)
    (Real.one_le_exp (sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) ((zero_le_absLogHeight₁ _).trans (hV j))))

/-- The sum of the lengths of a family of monomials with coefficients bounded by `C`. -/
private theorem sum_sum_abs_coeff_monomial_le {σ U : Type*} [Fintype U] (m : U → σ →₀ ℕ)
    (c : U → ℤ) {C : ℝ} (hc : ∀ i, |(c i : ℝ)| ≤ C) :
    ∑ i, ∑ t ∈ (MvPolynomial.monomial (m i) (c i)).support,
      |((MvPolynomial.monomial (m i) (c i)).coeff t : ℝ)| ≤ Fintype.card U * C := by
  simp only [← MvPolynomial.l1Norm_eq_sum_abs_coeff, MvPolynomial.l1Norm_monomial,
    Int.norm_eq_abs]
  simpa using sum_le_sum fun i (_ : i ∈ univ) ↦ hc i

/-- The exponent vector of the monomial of the unknown `p(λ, d)` in the equation at `s`: the
exponent of `α₀` absorbs the root of unity `ζ ^ (s ∑ j, r j λ j) = (α₀ ^ a) ^ (s κ)`, where
`∑ j, r j λ j = G₀ κ`, and that of `α j` is `N λ j s + k j`. -/
private def exponent (e₀ : ℕ) (k : Option ι → ℕ) (a G₀ N : ℕ) (r l : Option ι → ℕ) (s : ℕ) :
    Option (Option ι) → ℕ :=
  fun o ↦ o.elim (e₀ + a * ((∑ j, r j * l j) / G₀) * s) fun j ↦ N * l j * s + k j

/-- The partial degrees of the monomials of Yu's system. -/
private theorem degreeOf_monomial_exponent_le {e₀ E₀ : ℕ} (he₀ : e₀ ≤ E₀) {k : Option ι → ℕ}
    {M : ℕ} (hk : ∀ j, k j ≤ M) (a G₀ N : ℕ) (r : Option ι → ℕ) {l L : Option ι → ℕ}
    (hl : ∀ j, l j ≤ L j) {s S : ℕ} (hs : s ≤ S) (c : ℤ) (o : Option (Option ι)) :
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (exponent e₀ k a G₀ N r l s)) c).degreeOf
      o ≤ o.elim (E₀ + a * (∑ j, r j * L j) * S) fun j ↦ N * S * L j + M := by
  have hdeg (m : Option (Option ι) →₀ ℕ) : (MvPolynomial.monomial m c).degreeOf o ≤ m o := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [MvPolynomial.degreeOf_monomial_eq _ _ hc]
  refine (hdeg _).trans ?_
  rw [Finsupp.coe_equivFunOnFinite_symm]
  rcases o with _ | j
  · simp only [exponent, Option.elim]
    gcongr
    exact (Nat.div_le_self _ _).trans (sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hl j))
  · simp only [exponent, Option.elim]
    calc N * l j * s + k j ≤ N * L j * S + M :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hl j)) hs) (hk j)
      _ = N * S * L j + M := by ring

/-- The heights in Yu's row bound: the root of unity `α₀` has height one. -/
private theorem prod_absMulHeight₁_pow_le {K : Type*} [Field K] [NumberField K] {α₀ : K}
    (hα₀ : IsOfFinOrder α₀) (α : Option ι → K) {V : Option ι → ℝ}
    (hV : ∀ j, absLogHeight₁ (α j) ≤ V j) (N₀ : ℕ) (n : Option ι → ℕ) :
    ∏ o : Option (Option ι), absMulHeight₁ (o.elim α₀ α) ^ o.elim N₀ n ≤
      Real.exp (∑ j, (n j : ℝ) * V j) := by
  have h₀ : absMulHeight₁ α₀ = 1 :=
    (absMulHeight₁_eq_one_iff (Algebra.IsIntegral.isIntegral α₀)).2 (Or.inr hα₀)
  rw [Fintype.prod_option]
  simp only [Option.elim, h₀, one_pow, one_mul, Real.exp_sum]
  refine prod_le_prod₀ (fun j _ ↦ pow_nonneg (zero_le_one.trans (one_le_absMulHeight₁ _)) _)
    fun j _ ↦ ?_
  rw [Real.exp_natCast_mul]
  have h := hV j
  rw [absLogHeight₁, Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_absMulHeight₁ _))] at h
  exact pow_le_pow_left₀ (zero_le_one.trans (one_le_absMulHeight₁ _)) h _

/-- The exponent `D m / (D n - D m)` of Yu's Siegel lemma, for `m` equations and `n` unknowns in
each of `D` coordinates, is at most `1 / (c₀ - 1)` when `c₀ m ≤ n`. -/
private theorem div_sub_le_inv_sub_one {D m n c₀ : ℝ} (hD : 0 < D) (hc₀ : 1 < c₀)
    (hmn : m < n) (h : c₀ * m ≤ n) : D * m / (n * D - D * m) ≤ (c₀ - 1)⁻¹ := by
  rw [div_le_iff₀ (by nlinarith), inv_mul_eq_div, le_div_iff₀ (sub_pos.2 hc₀)]
  nlinarith

/-- On the class `∑ j, r j λ j ≡ 0 (mod G₀)`, where `ζ ^ G₀ = α₀ ^ a`, the roots of unity in the
coefficients of Yu's system combine into a power of `α₀`. -/
private theorem prod_pow_mul_pow_eq {F : Type*} [CommMonoid F] (x : Option ι → F) {ζ α₀ : F}
    {N a G₀ : ℕ} (hζ : ζ ^ G₀ = α₀ ^ a) (r l : Option ι → ℕ) (s : ℕ)
    (hdvd : G₀ ∣ ∑ j, r j * l j) :
    ∏ j, (x j ^ N * ζ ^ r j) ^ (l j * s) =
      α₀ ^ (a * ((∑ j, r j * l j) / G₀) * s) * ∏ j, x j ^ (N * l j * s) := by
  simp only [mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum]
  rw [mul_comm]
  congr 1
  · rw [show ∑ j, r j * (l j * s) = G₀ * ((∑ j, r j * l j) / G₀ * s) by
      rw [← mul_assoc, Nat.mul_div_cancel' hdvd, sum_mul]
      exact sum_congr rfl fun j _ ↦ by ring, pow_mul, hζ, ← pow_mul, mul_assoc]
  · exact prod_congr rfl fun j _ ↦ by rw [mul_assoc]

/-- A coefficient of Yu's system over `E` is `v⁻¹` times the value of the corresponding monomial
of the system over `K`, when its integer coefficient is `v Λ`. -/
private theorem coefficient_eq {K E : Type*} [Field K] [Field E] [Algebra K E] {α₀ : K}
    (α : Option ι → K) {ζ : E} {a G₀ : ℕ} (hζ : ζ ^ G₀ = algebraMap K E α₀ ^ a) (N : ℕ)
    (r l : Option ι → ℕ) (hdvd : G₀ ∣ ∑ j, r j * l j) (e₀ : ℕ) (k : Option ι → ℕ) (s : ℕ)
    {v : K} (hv : v ≠ 0) {Λ : K} {c : ℤ} (hc : (c : K) = v * Λ) (y : ℤ) :
    (y : E) * algebraMap K E (α₀ ^ e₀ * (∏ j, α j ^ k j) * Λ) *
        ∏ j, (algebraMap K E (α j) ^ N * ζ ^ r j) ^ (l j * s) =
      algebraMap K E (v⁻¹ * (MvPolynomial.aeval (fun o : Option (Option ι) ↦ o.elim α₀ α)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (exponent e₀ k a G₀ N r l s)) c) *
          y)) := by
  rw [prod_pow_mul_pow_eq _ hζ r l s hdvd, MvPolynomial.aeval_monomial, eq_intCast, hc,
    Finsupp.prod_fintype _ _ fun o ↦ pow_zero _]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.prod_option, Option.elim_none,
    Option.elim_some, exponent, map_mul, map_pow, map_prod, map_inv₀, map_intCast, pow_add,
    prod_mul_distrib]
  have hvE : algebraMap K E v ≠ 0 := (_root_.map_ne_zero _).2 hv
  rw [eq_inv_mul_iff_mul_eq₀ hvE]
  ring

end Coefficients

section System

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponent vectors `λ = (λ₋₁, λ₀, (λ j) j)` in the box `[0, L₋₁] × [0, L₀] × ∏ j, [0, L j]`
with `∑ j, r j λ j ≡ 0 (mod G₀)`: the unknowns on which Yu's system is defined over `K`. -/
private def unknowns (G₀ : ℕ) (r : Option ι → ℕ) (L₁ L₀ : ℕ) (L : Option ι → ℕ) :
    Finset (ℕ × ℕ × (Option ι → ℕ)) :=
  range (L₁ + 1) ×ˢ range (L₀ + 1) ×ˢ
    {x ∈ Fintype.piFinset fun j ↦ range (L j + 1) | ∑ j, (r j : ℤ) * x j ≡ 0 [ZMOD G₀]}

/-- The orders `τ ∈ ℕ ^ Option ι` with `∑ o, τ o ≤ T`. -/
private def orders (T : ℕ) : Finset (Option ι → ℕ) :=
  {τ ∈ Fintype.piFinset fun _ ↦ range (T + 1) | ∑ o, τ o ≤ T}

private theorem mem_unknowns {G₀ : ℕ} {r : Option ι → ℕ} {L₁ L₀ : ℕ} {L : Option ι → ℕ}
    {l : ℕ × ℕ × (Option ι → ℕ)} (hl : l ∈ unknowns G₀ r L₁ L₀ L) :
    l.1 ≤ L₁ ∧ l.2.1 ≤ L₀ ∧ (∀ j, l.2.2 j ≤ L j) ∧ G₀ ∣ ∑ j, r j * l.2.2 j := by
  simp only [unknowns, mem_product, mem_range, mem_filter, Fintype.mem_piFinset,
    Int.modEq_zero_iff_dvd] at hl
  refine ⟨by omega, by omega, fun j ↦ Nat.le_of_lt_succ (hl.2.2.1 j), ?_⟩
  exact_mod_cast hl.2.2.2

private theorem unknowns_subset {G₀ : ℕ} {r : Option ι → ℕ} {L₁ L₀ : ℕ} {L : Option ι → ℕ}
    {l : ℕ × ℕ × (Option ι → ℕ)} (hl : l ∈ unknowns G₀ r L₁ L₀ L) :
    l ∈ range (L₁ + 1) ×ˢ range (L₀ + 1) ×ˢ Fintype.piFinset (fun j ↦ range (L j + 1)) := by
  simp only [unknowns, mem_product, mem_filter] at hl ⊢
  exact ⟨hl.1, hl.2.1, hl.2.2.1⟩

private theorem mem_orders {T : ℕ} {τ : Option ι → ℕ} : τ ∈ orders T ↔ ∑ o, τ o ≤ T := by
  simp only [orders, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  exact fun h o ↦ Nat.lt_succ_of_le ((single_le_sum (fun o _ ↦ Nat.zero_le _) (mem_univ o)).trans h)

/-- There are `(T + n).choose n` orders, where `n = #(Option ι)`. -/
private theorem card_orders (T : ℕ) :
    #(orders (ι := ι) T) = (T + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) := by
  rw [← Fintype.card_option, ← ncard_setOf_sum_le, ← Set.ncard_coe_finset]
  congr 1
  ext τ
  exact mem_orders

/-- Under Yu's condition (2.32), the unknowns outnumber the equations by the factor `c₀`. -/
private theorem mul_card_le_card_unknowns {G₀ : ℕ} (hG₀ : 0 < G₀) (r : Option ι → ℕ)
    {L₁ L₀ : ℕ} {L : Option ι → ℕ} {𝒮 : Finset ℕ} {T : ℕ} {c₀ : ℝ}
    (hcount : c₀ * G₀ * #𝒮 * (T + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) ≤
      (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ)) :
    c₀ * ((#𝒮 * #(orders (ι := ι) T) : ℕ) : ℝ) ≤ #(unknowns G₀ r L₁ L₀ L) := by
  have h := prod_sub_le_mul_card_filter_sum_mul_modEq hG₀ (fun j ↦ (r j : ℤ)) (c := 0)
    ⟨0, by simp⟩ L
  have hcard : (L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1 - G₀) ≤ G₀ * #(unknowns G₀ r L₁ L₀ L) := by
    rw [unknowns, card_product, card_product, card_range, card_range]
    calc (L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1 - G₀) ≤ (L₁ + 1) * (L₀ + 1) * (G₀ * _) :=
          Nat.mul_le_mul_left _ h
      _ = _ := by ring
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.2 hG₀ : (0 : ℝ) < G₀)]
  calc (G₀ : ℝ) * (c₀ * ((#𝒮 * #(orders (ι := ι) T) : ℕ) : ℝ))
      = c₀ * G₀ * #𝒮 * (T + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) := by
        rw [card_orders]; push_cast; ring
    _ ≤ (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ) := hcount
    _ = (((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1 - G₀) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((G₀ * #(unknowns G₀ r L₁ L₀ L) : ℕ) : ℝ) := Nat.cast_le.2 hcard
    _ = G₀ * #(unknowns G₀ r L₁ L₀ L) := Nat.cast_mul _ _

/-- The unknowns lie in the box `[0, L₋₁] × [0, L₀] × ∏ j, [0, L j]`. -/
private theorem card_unknowns_le (G₀ : ℕ) (r : Option ι → ℕ) (L₁ L₀ : ℕ) (L : Option ι → ℕ) :
    #(unknowns G₀ r L₁ L₀ L) ≤ (L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1) := by
  simp only [unknowns, card_product, card_range, ← mul_assoc]
  refine Nat.mul_le_mul_left _ ((card_filter_le (Fintype.piFinset fun j ↦ range (L j + 1))
    fun x : Option ι → ℕ ↦ ∑ j, (r j : ℤ) * x j ≡ 0 [ZMOD G₀]).trans ?_)
  rw [Fintype.card_piFinset]
  simp

/-- Under Yu's condition (2.32) with `c₀ > 1` there are more unknowns than equations. -/
private theorem card_lt_card_unknowns {G₀ : ℕ} (hG₀ : 0 < G₀) (r : Option ι → ℕ)
    {L₁ L₀ : ℕ} {L : Option ι → ℕ} {𝒮 : Finset ℕ} {T : ℕ} {c₀ : ℝ} (hc₀ : 1 < c₀)
    (hcount : c₀ * G₀ * #𝒮 * (T + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) ≤
      (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ)) :
    #𝒮 * #(orders (ι := ι) T) < #(unknowns G₀ r L₁ L₀ L) := by
  rcases Nat.eq_zero_or_pos (#𝒮 * #(orders (ι := ι) T)) with h | h
  · rw [h, card_pos]
    exact ⟨(0, 0, 0), by simp [unknowns, Int.ModEq.refl]⟩
  · exact_mod_cast (lt_mul_of_one_lt_left (Nat.cast_pos.2 h) hc₀).trans_le
      (mul_card_le_card_unknowns hG₀ r hcount)

/-- A choice of the integer coefficients `lcm(1, …, L₋₁ + 1) ^ τ₀ Λ₀(s, τ)` of Yu's system on the
unknowns, the grid and the orders, with Yu's bound. -/
private theorem exists_coefficients (b : Option ι → ℤ) {G₀ : ℕ} (r : Option ι → ℕ) {L₁ L₀ : ℕ}
    {L : Option ι → ℕ} {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A)
    {𝒮 : Finset ℕ} {S : ℕ} (hS : ∀ s ∈ 𝒮, s ≤ S) (T : ℕ) {Θ : ℝ}
    (hΘ : (Nat.lcmUpto (L₁ + 1) : ℝ) ≤ Θ) (hΘe : Real.exp 1 ≤ Θ) :
    ∃ c : ℕ × ℕ × (Option ι → ℕ) → ℕ → (Option ι → ℕ) → ℤ,
      ∀ l ∈ unknowns G₀ r L₁ L₀ L, ∀ s ∈ 𝒮, ∀ τ ∈ orders T,
        (c l s τ : ℚ) = (Nat.lcmUpto (L₁ + 1) : ℚ) ^ τ none *
          ((hasseDeriv (τ none) (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (l.2.1 + 1))).eval
              ((s + l.1 : ℕ) : ℚ) *
            ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ (some j))).eval
              ((b none * l.2.2 (some j) - b (some j) * l.2.2 none : ℤ) : ℚ)) ∧
          |(c l s τ : ℝ)| ≤ Θ ^ T * (Real.exp 1 * (2 + S / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
            (1 + Fintype.card ι * A / T) ^ T := by
  classical
  refine ⟨fun l s τ ↦ if h : l ∈ unknowns G₀ r L₁ L₀ L ∧ s ∈ 𝒮 ∧ τ ∈ orders T then
    (exists_intCast_eq_lcmUpto_pow_mul_and_abs_le b hA hΘ hΘe (mem_unknowns h.1).1
      (mem_unknowns h.1).2.1 (mem_unknowns h.1).2.2.1 (hS s h.2.1)
      (mem_orders.1 h.2.2)).choose else 0, fun l hl s hs τ hτ ↦ ?_⟩
  simp only [hl, hs, hτ, and_self, ↓reduceDIte]
  exact (exists_intCast_eq_lcmUpto_pow_mul_and_abs_le b hA hΘ hΘe (mem_unknowns hl).1
    (mem_unknowns hl).2.1 (mem_unknowns hl).2.2.1 (hS s hs) (mem_orders.1 hτ)).choose_spec

/-- The Siegel step of Yu's construction: the system over `K` in the unknowns
`(λ, d) ∈ unknowns × J`, whose coefficient in the equation `(s, τ)` is the monomial of exponent
`exponent` with an integer coefficient `c(λ, s, τ)` bounded by `C ≥ 1`, has a nonzero integer
solution of size at most `X₀ ^ (1 / (c₀ - 1))` under Yu's condition (2.32). -/
private theorem exists_ne_zero_sum_aeval_monomial_mul_eq_zero {K J : Type*} [Field K]
    [NumberField K] [Fintype J] (hJ : Fintype.card J = finrank ℚ K) {α₀ : K}
    (hα₀ : IsOfFinOrder α₀) (α : Option ι → K) {V : Option ι → ℝ}
    (hV : ∀ j, absLogHeight₁ (α j) ≤ V j) (e₀ : J → ℕ) (k : J → Option ι → ℕ) {M : ℕ}
    (hk : ∀ d j, k d j ≤ M) {G₀ : ℕ} (hG₀ : 0 < G₀) (a N : ℕ) (r : Option ι → ℕ) (L₁ L₀ : ℕ)
    (L : Option ι → ℕ) {𝒮 : Finset ℕ} {S : ℕ} (hS : ∀ s ∈ 𝒮, s ≤ S) {T : ℕ} {c₀ : ℝ}
    (hc₀ : 1 < c₀)
    (hcount : c₀ * G₀ * #𝒮 * (T + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) ≤
      (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ))
    {C : ℝ} (hC : 1 ≤ C) (c : ℕ × ℕ × (Option ι → ℕ) → ℕ → (Option ι → ℕ) → ℤ)
    (hc : ∀ l ∈ unknowns G₀ r L₁ L₀ L, ∀ s ∈ 𝒮, ∀ τ ∈ orders T, |(c l s τ : ℝ)| ≤ C) :
    ∃ y : unknowns G₀ r L₁ L₀ L × J → ℤ, y ≠ 0 ∧
      (∀ s ∈ 𝒮, ∀ τ ∈ orders T, ∑ i, MvPolynomial.aeval (fun o ↦ o.elim α₀ α)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
          (exponent (e₀ i.2) (k i.2) a G₀ N r i.1.val.2.2 s)) (c i.1.val s τ)) * y i = 0) ∧
      ∀ i, |(y i : ℝ)| ≤ (((finrank ℚ K * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) * C *
        Real.exp (∑ j, ((N * S * L j + M : ℕ) : ℝ) * V j)) ^ (c₀ - 1)⁻¹ := by
  set 𝒞₀ := unknowns G₀ r L₁ L₀ L
  have hD : 0 < finrank ℚ K := finrank_pos
  set X₀ : ℝ := ((finrank ℚ K * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) * C *
    Real.exp (∑ j, ((N * S * L j + M : ℕ) : ℝ) * V j)
  have hX₀ : 1 ≤ X₀ := one_le_rowBound (Nat.mul_pos hD (by positivity)) hC hV _
  have hlt := card_lt_card_unknowns (L₀ := L₀) (L := L) hG₀ r hc₀ hcount
  set P : 𝒞₀ × J → ↥(𝒮 ×ˢ orders T) → MvPolynomial (Option (Option ι)) ℤ := fun i e ↦
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (exponent (e₀ i.2) (k i.2) a G₀ N r i.1.val.2.2 e.val.1))
      (c i.1.val e.val.1 e.val.2)
  -- The length of each row: `D · #𝒞₀` monomials with coefficients bounded by `C`.
  have hlen (e : ↥(𝒮 ×ˢ orders T)) : ∑ i, ∑ t ∈ (P i e).support, |((P i e).coeff t : ℝ)| ≤
      ((finrank ℚ K * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) * C := by
    obtain ⟨hs, hτ⟩ := mem_product.1 e.property
    refine (sum_sum_abs_coeff_monomial_le _ _ fun i ↦ hc _ i.1.property _ hs _ hτ).trans
      (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hC))
    rw [Fintype.card_prod, Fintype.card_coe, hJ, mul_comm]
    exact_mod_cast Nat.mul_le_mul_left _ (card_unknowns_le G₀ r L₁ L₀ L)
  -- The height factor of each row, where `α₀` contributes nothing.
  have hht (E₀ : ℕ) : ∏ o : Option (Option ι), absMulHeight₁ (o.elim α₀ α) ^
      o.elim E₀ (fun j ↦ N * S * L j + M) ≤ Real.exp (∑ j, ((N * S * L j + M : ℕ) : ℝ) * V j) :=
    prod_absMulHeight₁_pow_le hα₀ α hV _ _
  have hrow (e : ↥(𝒮 ×ˢ orders T)) :
      (∑ i, ∑ t ∈ (P i e).support, |((P i e).coeff t : ℝ)|) *
        ∏ o : Option (Option ι), absMulHeight₁ (o.elim α₀ α) ^
          o.elim (univ.sup e₀ + a * (∑ j, r j * L j) * S) (fun j ↦ N * S * L j + M) ≤ X₀ :=
    mul_le_mul (hlen e) (hht _)
      (prod_nonneg fun o _ ↦ pow_nonneg (zero_le_one.trans (one_le_absMulHeight₁ _)) _)
      (by positivity)
  obtain ⟨y, hy0, hyeq, hybd⟩ := exists_ne_zero_int_sum_aeval_mul_eq_zero_abs_le (X := X₀) P
    (fun i e ↦ degreeOf_monomial_exponent_le (le_sup (f := e₀) (mem_univ i.2)) (hk i.2) a G₀ N r
      (mem_unknowns i.1.property).2.2.1 (hS _ (mem_product.1 e.property).1) _)
    (fun o ↦ o.elim α₀ α) hX₀ hrow
    (by rw [Fintype.card_coe, card_product, Fintype.card_prod, Fintype.card_coe, hJ,
          mul_comm (finrank ℚ K)]
        exact Nat.mul_lt_mul_of_pos_right hlt hD)
  refine ⟨y, hy0, fun s hs τ hτ ↦ hyeq ⟨(s, τ), mem_product.2 ⟨hs, hτ⟩⟩, fun i ↦
    (hybd i).trans (Real.rpow_le_rpow_of_exponent_le hX₀ ?_)⟩
  -- The exponent of Yu's Siegel lemma is at most `1 / (c₀ - 1)`.
  rw [Fintype.card_coe, card_product, Fintype.card_prod, Fintype.card_coe, hJ]
  push_cast
  exact div_sub_le_inv_sub_one (m := (#𝒮 : ℝ) * #(orders (ι := ι) T)) (n := (#𝒞₀ : ℝ))
    (Nat.cast_pos.2 hD) hc₀ (by exact_mod_cast hlt)
    (by exact_mod_cast mul_card_le_card_unknowns (L₀ := L₀) (L := L) hG₀ r hcount)

variable {K E J : Type*} [Field K] [NumberField K] [Field E] [Algebra K E] [Fintype J]

/-- **Yu's auxiliary construction** (Yu 1990, Lemma 2.1). Let `K` be a number field of degree `D`
and `E ⊇ K` a field (in Yu's application, a completion of `K` at a prime above `p`). The index
`none : Option ι` plays the role of Yu's distinguished index `n` and `ι` that of `1, …, n - 1`.

* `α₀ ∈ K` is a root of unity and `α j ∈ K` has absolute logarithmic height at most `V j`.
* `ξ_d = α₀ ^ e₀ d ∏ j, α j ^ k d j`, `d ∈ J`, are `#J = D` monomials with `k d j ≤ M`; Yu fixes a
  basis of `K` over `ℚ` of this shape (his (2.52)), with `M = D`.
* `ζ ∈ E` satisfies `ζ ^ G₀ = α₀ ^ a`, `G₁ ∣ G₀`, the `r j` are natural numbers and `N` is Yu's
  `p ^ κ`.
* The unknowns `p(λ, d)` are indexed by `d ∈ J` and by `λ = (λ₋₁, λ₀, (λ j) j)` with
  `0 ≤ λ₋₁ ≤ L₋₁`, `0 ≤ λ₀ ≤ L₀`, `0 ≤ λ j ≤ L j` and `∑ j, r j λ j ≡ 0 (mod G₁)`: Yu's ranges
  (2.53) and (2.54).
* The equations are indexed by the points `s` of a finite set `𝒮 ⊆ [0, S]` (for Yu, the
  `1 ≤ s ≤ S` prime to `q`) and the `τ ∈ ℕ ^ Option ι` with `∑ o, τ o ≤ T`, where `τ none` is Yu's
  `τ₀`.

The coefficient of `p(λ, d)` in the equation `(s, τ)` is
`ξ_d Λ₀(s, τ) ∏ j, (α j ^ N ζ ^ r j) ^ (λ j s)`, with
`Λ₀(s, τ) = Δ(s + λ₋₁; L₋₁ + 1, λ₀ + 1, τ₀) ∏_{j ∈ ι} Δ(b_n λ j - b j λ_n; τ j)` a product of
Baker's binomial polynomials, where `b j ∈ ℤ`, `b_n = b none` and `λ_n = λ none`. Suppose that
`c₀ > 1` and that Yu's counting condition (2.32) holds:

`c₀ G₀ #𝒮 (T + n choose n) ≤ (L₋₁ + 1) (L₀ + 1) ∏ j, (L j + 1 - G₀)`,

where `n = #(Option ι)` and the differences are truncated at zero. Let `A ≥ |b_n| L j + |b j| L_n`
for every `j ∈ ι`, and `Θ ≥ max (lcm(1, …, L₋₁ + 1), e)`. Then there are rational integers
`p(λ, d)`, not all zero, with `|p(λ, d)| ≤ X₀ ^ (1 / (c₀ - 1))`, where

`X₀ = D (L₋₁ + 1) (L₀ + 1) ∏ j, (L j + 1) Θ ^ T (e (2 + S / (L₋₁ + 1))) ^ ((L₋₁ + 1) (L₀ + 1))`
`  (1 + (n - 1) A / T) ^ T exp (∑ j, (N S L j + M) V j)`,

such that `∑_λ ∑_d p(λ, d) ξ_d Λ₀(s, τ) ∏ j, (α j ^ N ζ ^ r j) ^ (λ j s) = 0` in `E` for every
equation `(s, τ)`. Yu's bound `X₀` in (2.31) is at least this one for `Θ = 3 ^ (L₋₁ + 1)`,
`A = B_n L₁ + B' L_n` and `M = D`, since `∑ j, D V j ≤ n D max_j V j`; the inequality
`lcm(1, …, k) ≤ 3 ^ k` that this choice of `Θ` needs is Yu's (1.13). -/
theorem exists_auxiliaryCoefficients (hJ : Fintype.card J = finrank ℚ K) {α₀ : K}
    (hα₀ : IsOfFinOrder α₀) (α : Option ι → K) {V : Option ι → ℝ}
    (hV : ∀ j, absLogHeight₁ (α j) ≤ V j) (e₀ : J → ℕ) (k : J → Option ι → ℕ) {M : ℕ}
    (hk : ∀ d j, k d j ≤ M) (ζ : E) {a G₀ G₁ : ℕ} (hG₀ : 0 < G₀) (hG₁ : G₁ ∣ G₀)
    (hζ : ζ ^ G₀ = algebraMap K E α₀ ^ a) (r : Option ι → ℕ) (N : ℕ) (b : Option ι → ℤ)
    (L₁ L₀ : ℕ) (L : Option ι → ℕ) {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A)
    (𝒮 : Finset ℕ) {S : ℕ} (hS : ∀ s ∈ 𝒮, s ≤ S) (T : ℕ) {c₀ : ℝ} (hc₀ : 1 < c₀)
    (hcount : c₀ * G₀ * #𝒮 * (T + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) ≤
      (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ))
    {Θ : ℝ} (hΘ : (Nat.lcmUpto (L₁ + 1) : ℝ) ≤ Θ) (hΘe : Real.exp 1 ≤ Θ) :
    ∃ p : ℕ × ℕ × (Option ι → ℕ) → J → ℤ,
      (∃ l ∈ range (L₁ + 1) ×ˢ range (L₀ + 1) ×ˢ Fintype.piFinset (fun j ↦ range (L j + 1)),
        G₁ ∣ ∑ j, r j * l.2.2 j ∧ ∃ d, p l d ≠ 0) ∧
      (∀ l d, |(p l d : ℝ)| ≤
        ((((finrank ℚ K * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) *
          (Θ ^ T * (Real.exp 1 * (2 + S / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
            (1 + Fintype.card ι * A / T) ^ T)) *
          Real.exp (∑ j, ((N * S * L j + M : ℕ) : ℝ) * V j)) ^ (c₀ - 1)⁻¹) ∧
      ∀ s ∈ 𝒮, ∀ τ : Option ι → ℕ, ∑ o, τ o ≤ T →
        ∑ l ∈ range (L₁ + 1) ×ˢ range (L₀ + 1) ×ˢ Fintype.piFinset (fun j ↦ range (L j + 1)) with
            G₁ ∣ ∑ j, r j * l.2.2 j,
          ∑ d, (p l d : E) * algebraMap K E (α₀ ^ e₀ d * (∏ j, α j ^ k d j) *
            (((hasseDeriv (τ none) (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (l.2.1 + 1))).eval
                ((s + l.1 : ℕ) : ℚ) *
              ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ (some j))).eval
                ((b none * l.2.2 (some j) - b (some j) * l.2.2 none : ℤ) : ℚ) : ℚ) : K)) *
            ∏ j, (algebraMap K E (α j) ^ N * ζ ^ r j) ^ (l.2.2 j * s) = 0 := by
  classical
  -- The rational factor `Λ₀(s, τ)` of the coefficients, kept opaque.
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ × ℕ × (Option ι → ℕ) → ℕ → (Option ι → ℕ) → ℚ, ∀ l s τ,
      Λ l s τ = (hasseDeriv (τ none) (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (l.2.1 + 1))).eval
          ((s + l.1 : ℕ) : ℚ) *
        ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ (some j))).eval
          ((b none * l.2.2 (some j) - b (some j) * l.2.2 none : ℤ) : ℚ) :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  simp only [← hΛ]
  set 𝒞₀ := unknowns G₀ r L₁ L₀ L
  set C : ℝ := Θ ^ T * (Real.exp 1 * (2 + S / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
    (1 + Fintype.card ι * A / T) ^ T
  -- The integer coefficients `lcm(1, …, L₋₁ + 1) ^ τ₀ Λ₀(s, τ)`, bounded by `C`.
  obtain ⟨cI, hcI⟩ := exists_coefficients b r hA hS T hΘ hΘe (G₀ := G₀) (L₀ := L₀)
  simp only [← hΛ] at hcI
  -- Yu's system over `K`, in the unknowns `(λ, d) ∈ 𝒞₀ × J`, with one monomial per unknown.
  have hC : 1 ≤ C := one_le_coefficientBound hA hΘe S T L₁ L₀
  obtain ⟨y, hy0, hyeq, hybd⟩ := exists_ne_zero_sum_aeval_monomial_mul_eq_zero hJ hα₀ α hV e₀ k
    hk hG₀ a N r L₁ L₀ L hS hc₀ hcount hC cI fun l hl s hs τ hτ ↦ (hcI l hl s hs τ hτ).2
  refine ⟨fun l d ↦ if h : l ∈ 𝒞₀ then y (⟨l, h⟩, d) else 0, ?_, fun l d ↦ ?_,
    fun s hs τ hτ ↦ ?_⟩
  · -- The coefficients are not all zero.
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
    exact ⟨i.1.val, unknowns_subset i.1.property, hG₁.trans (mem_unknowns i.1.property).2.2.2,
      i.2, by simpa [i.1.property] using hi⟩
  · by_cases hl : l ∈ 𝒞₀
    · simpa only [hl, ↓reduceDIte] using hybd _
    · simp only [hl, ↓reduceDIte, Int.cast_zero, abs_zero]
      exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hC))
        (Real.exp_pos _).le) _
  · -- Each equation is `v⁻¹` times an equation over `K`, with `v = lcm(1, …, L₋₁ + 1) ^ τ₀`.
    rw [← sum_subset (s₁ := 𝒞₀) (fun l hl ↦ mem_filter.2 ⟨unknowns_subset hl,
        hG₁.trans (mem_unknowns hl).2.2.2⟩) fun l _ hl ↦ by
          simp only [hl, ↓reduceDIte, Int.cast_zero, zero_mul, sum_const_zero],
      ← sum_coe_sort 𝒞₀, ← Fintype.sum_prod_type']
    calc _ = algebraMap K E (((Nat.lcmUpto (L₁ + 1) : K) ^ τ none)⁻¹ *
          ∑ i : 𝒞₀ × J, MvPolynomial.aeval (fun o ↦ o.elim α₀ α) (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (exponent (e₀ i.2) (k i.2) a G₀ N r i.1.val.2.2 s))
            (cI i.1.val s τ)) * y i) := by
          rw [mul_sum, map_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          have hc := congrArg (Rat.cast : ℚ → K) (hcI _ i.1.property s hs τ (mem_orders.2 hτ)).1
          push_cast at hc
          simp only [i.1.property, ↓reduceDIte, Subtype.coe_eta, Prod.mk.eta]
          exact coefficient_eq α hζ N r _ (mem_unknowns i.1.property).2.2.2 _ _ s
            (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.lcmUpto_pos _).ne')) hc _
      _ = 0 := by rw [hyeq s hs τ (mem_orders.2 hτ), mul_zero, map_zero]

end System

end TauCeti.Yu
