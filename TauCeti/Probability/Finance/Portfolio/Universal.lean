/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Support

/-!
# Constant rebalanced portfolios and Cover's universal portfolio

A market sequence on the assets `ι` is a sequence `x : ℕ → ι → ℝ` of price relatives: one unit
invested in asset `j` in period `i` becomes `x i j` units. A portfolio `b` is a point of the
probability simplex `TauCeti.simplex ι`. The *constant rebalanced portfolio* `b` invests the
fraction `b j` of its wealth in asset `j` in every period, so that from initial wealth `1` it
holds `crpWealth x n b = ∏ i < n, b ⬝ᵥ x i` after `n` periods.

Cover's *universal portfolio* averages over all constant rebalanced portfolios with respect to the
uniform law on the simplex, Tau Ceti's Dirichlet law `dirichletMeasure` with every parameter `1`.
Its wealth after `n` periods is `universalWealth x n`, the average of `crpWealth x n b`, and in
period `n` it holds the portfolio `universalPortfolio x n`, the average of the portfolios `b`
weighted by the wealth `crpWealth x n b` they earned in the first `n` periods.

## Main definitions

* `TauCeti.crpWealth x n b`: the wealth of the constant rebalanced portfolio `b` after `n`
  periods.
* `TauCeti.uniformSimplex ι`: the uniform law on the simplex, as a measure on
  `EuclideanSpace ℝ ι`; it is the zero measure for empty `ι`.
* `TauCeti.universalWealth x n`: the average of `crpWealth x n b` under `uniformSimplex ι`.
* `TauCeti.universalPortfolio x n`: the universal portfolio of period `n`; it is the junk vector
  `0` when `universalWealth x n = 0`.

## Main results

* `TauCeti.universalPortfolio_dotProduct`: the return of the universal portfolio in period `n`
  is `universalWealth x (n + 1) / universalWealth x n`, for every market sequence.
* `TauCeti.prod_universalPortfolio_eq`: for nonempty `ι` and price relatives that are
  nonnegative in the periods before `n`, the wealth obtained by investing in the universal
  portfolios of the periods `0, …, n - 1` is `universalWealth x n` (Cover, Lemma 1).
* `TauCeti.integrable_crpWealth`, `TauCeti.integrable_mul_crpWealth`: the wealths `crpWealth x n b`
  and the weighted weights `b j * crpWealth x n b` are integrable under `uniformSimplex ι`.
* `TauCeti.universalPortfolio_mem_simplex`: for price relatives that are nonnegative in the
  periods before `n` and positive universal wealth after `n` periods, the universal portfolio of
  period `n` is a portfolio.
* `TauCeti.integral_prod_pow_uniformSimplex`: the mixed moments of the uniform law on the simplex
  of `m` assets, `∫ ∏ j, b j ^ k j = (m - 1)! ∏ j, (k j)! / (∑ j, k j + m - 1)!`.
* `TauCeti.crpWealth_le_choose_mul_universalWealth`: **Cover's bound**. On a market sequence with
  nonnegative price relatives, every constant rebalanced portfolio earns after `n` periods at most
  `(n + m - 1 choose m - 1)` times the universal wealth (Blum–Kalai, Theorem 1).
* `TauCeti.crpWealth_le_pow_mul_universalWealth`: the same with the factor `(n + 1) ^ (m - 1)`, so
  the universal portfolio's growth rate per period falls short of that of every constant
  rebalanced portfolio with positive wealth by at most `(m - 1) log (n + 1) / n` (Cover,
  equation (7)).

## Implementation notes

Cover's bound is proved by expanding `crpWealth x n b` over the sequences of assets chosen in the
`n` periods, as a combination with nonnegative coefficients of the monomials `∏ j, b j ^ k j` with
`∑ j, k j = n`, and comparing monomial by monomial: since `∑ j, b j = 1`, the multinomial theorem
bounds such a monomial by `∏ j, (k j)! / n!`, which is `(n + m - 1 choose m - 1)` times its mean
under the uniform law. Blum and Kalai prove the bound instead by comparing the uniform law with
its restriction to the portfolios near `b`.

## References

* T. M. Cover, *Universal portfolios*, Mathematical Finance 1 (1991), 1–29, equation (3), p. 3,
  Lemma 1, p. 6, and equation (7), p. 3.
* A. Blum and A. Kalai, *Universal portfolios with and without transaction costs*, Machine
  Learning 35 (1999), 193–205, equation (1), p. 5, and Theorem 1, p. 5.
-/

public section

noncomputable section

open MeasureTheory Finset Matrix TauCeti.Probability
open scoped Nat

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The wealth after `n` periods of the constant rebalanced portfolio `b` on the market sequence
`x`, from initial wealth `1`: the product of the returns `b ⬝ᵥ x i` over the periods `i < n`. -/
def crpWealth (x : ℕ → ι → ℝ) (n : ℕ) (b : ι → ℝ) : ℝ :=
  ∏ i ∈ range n, b ⬝ᵥ x i

/-- The wealth of a constant rebalanced portfolio is the product of its returns. -/
theorem crpWealth_def (x : ℕ → ι → ℝ) (n : ℕ) (b : ι → ℝ) :
    crpWealth x n b = ∏ i ∈ range n, b ⬝ᵥ x i :=
  (rfl)

/-- Before the first period the wealth is the initial wealth `1`. -/
@[simp]
theorem crpWealth_zero (x : ℕ → ι → ℝ) (b : ι → ℝ) : crpWealth x 0 b = 1 := by
  rw [crpWealth_def, range_zero, prod_empty]

/-- In period `n` the wealth of a constant rebalanced portfolio is multiplied by its return. -/
theorem crpWealth_succ (x : ℕ → ι → ℝ) (n : ℕ) (b : ι → ℝ) :
    crpWealth x (n + 1) b = crpWealth x n b * (b ⬝ᵥ x n) := by
  rw [crpWealth_def, crpWealth_def, prod_range_succ]

/-- The wealth of a constant rebalanced portfolio is a continuous function of the portfolio. -/
@[fun_prop]
theorem continuous_crpWealth (x : ℕ → ι → ℝ) (n : ℕ) : Continuous (crpWealth x n) := by
  simp only [funext (crpWealth_def x n), dotProduct]
  fun_prop

/-- A portfolio with nonnegative weights earns nonnegative wealth after `n` periods on a market
sequence whose price relatives in these periods are nonnegative. -/
theorem crpWealth_nonneg {x : ℕ → ι → ℝ} {n : ℕ} (hx : ∀ i < n, ∀ j, 0 ≤ x i j) {b : ι → ℝ}
    (hb : ∀ j, 0 ≤ b j) : 0 ≤ crpWealth x n b :=
  prod_nonneg fun i hi ↦ sum_nonneg fun j _ ↦ mul_nonneg (hb j) (hx i (mem_range.mp hi) j)

variable (ι) in
/-- The uniform law on the portfolio simplex: the Dirichlet law with every parameter `1`, a
measure on `EuclideanSpace ℝ ι`. It is the zero measure for empty `ι`. -/
abbrev uniformSimplex : Measure (EuclideanSpace ℝ ι) :=
  dirichletMeasure fun _ ↦ (1 : ℝ)

/-- On a nonempty set of assets the uniform law on the simplex is a probability measure. -/
instance [Nonempty ι] : IsProbabilityMeasure (uniformSimplex ι) :=
  isProbabilityMeasure_dirichletMeasure fun _ ↦ one_pos

/-- The wealth after `n` periods of Cover's universal portfolio: the average of the wealths
`crpWealth x n b` of the constant rebalanced portfolios under the uniform law on the simplex. -/
def universalWealth (x : ℕ → ι → ℝ) (n : ℕ) : ℝ :=
  ∫ b, crpWealth x n (fun j ↦ b j) ∂uniformSimplex ι

/-- The universal wealth is the average constant rebalanced wealth. -/
theorem universalWealth_def (x : ℕ → ι → ℝ) (n : ℕ) :
    universalWealth x n = ∫ b, crpWealth x n (fun j ↦ b j) ∂uniformSimplex ι :=
  (rfl)

/-- Cover's universal portfolio for period `n` (counting from `0`): coordinate `j` is the
average of `b j` weighted by the wealth `crpWealth x n b` earned in the first `n` periods. When
`universalWealth x n = 0` it is the junk vector `0`. -/
def universalPortfolio (x : ℕ → ι → ℝ) (n : ℕ) (j : ι) : ℝ :=
  (∫ b, b j * crpWealth x n (fun k ↦ b k) ∂uniformSimplex ι) / universalWealth x n

/-- Coordinate `j` of the universal portfolio is the wealth-weighted mean of `b j`. -/
theorem universalPortfolio_def (x : ℕ → ι → ℝ) (n : ℕ) (j : ι) :
    universalPortfolio x n j =
      (∫ b, b j * crpWealth x n (fun k ↦ b k) ∂uniformSimplex ι) / universalWealth x n :=
  (rfl)

/-- Before the first period the universal wealth is the initial wealth `1`, on a nonempty set of
assets. -/
@[simp]
theorem universalWealth_zero [Nonempty ι] (x : ℕ → ι → ℝ) : universalWealth x 0 = 1 := by
  simp [universalWealth_def]

/-- Under the uniform law on the simplex, the constant rebalanced wealth after `n` periods is
almost surely nonnegative on a market sequence whose price relatives in these periods are
nonnegative. -/
theorem ae_crpWealth_nonneg {x : ℕ → ι → ℝ} {n : ℕ} (hx : ∀ i < n, ∀ j, 0 ≤ x i j) :
    ∀ᵐ b ∂uniformSimplex ι, 0 ≤ crpWealth x n (fun j ↦ b j) := by
  filter_upwards [ae_pos_dirichletMeasure] with b hb
  exact crpWealth_nonneg hx fun j ↦ (hb j).le

/-- The universal wealth after `n` periods is nonnegative on a market sequence whose price
relatives in these periods are nonnegative. -/
theorem universalWealth_nonneg {x : ℕ → ι → ℝ} {n : ℕ} (hx : ∀ i < n, ∀ j, 0 ≤ x i j) :
    0 ≤ universalWealth x n :=
  integral_nonneg_of_ae (ae_crpWealth_nonneg hx)

/-- The constant rebalanced wealth is integrable against the uniform law on the simplex. -/
theorem integrable_crpWealth (x : ℕ → ι → ℝ) (n : ℕ) :
    Integrable (fun b : EuclideanSpace ℝ ι ↦ crpWealth x n (fun k ↦ b k)) (uniformSimplex ι) :=
  integrable_dirichletMeasure_of_continuousOn (by fun_prop)

/-- The wealth-weighted weight `b j * crpWealth x n b` is integrable against the uniform law on
the simplex. -/
theorem integrable_mul_crpWealth (x : ℕ → ι → ℝ) (n : ℕ) (j : ι) :
    Integrable (fun b : EuclideanSpace ℝ ι ↦ b j * crpWealth x n (fun k ↦ b k))
      (uniformSimplex ι) :=
  integrable_dirichletMeasure_of_continuousOn (by fun_prop)

/-- Pairing the unnormalized universal portfolio with a vector `y` gives the average of
`crpWealth x n b * (b ⬝ᵥ y)`. -/
private theorem sum_integral_mul_crpWealth_mul (x : ℕ → ι → ℝ) (n : ℕ) (y : ι → ℝ) :
    ∑ j, (∫ b, b j * crpWealth x n (fun k ↦ b k) ∂uniformSimplex ι) * y j =
      ∫ b, crpWealth x n (fun k ↦ b k) * ((fun k ↦ b k) ⬝ᵥ y) ∂uniformSimplex ι := by
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ fun j _ ↦ (integrable_mul_crpWealth x n j).mul_const _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  simp only [dotProduct, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The return of the universal portfolio in period `n` is the ratio
`universalWealth x (n + 1) / universalWealth x n` of consecutive universal wealths, for every
market sequence; both sides are `0` when `universalWealth x n = 0`. -/
theorem universalPortfolio_dotProduct (x : ℕ → ι → ℝ) (n : ℕ) :
    universalPortfolio x n ⬝ᵥ x n = universalWealth x (n + 1) / universalWealth x n := by
  simp only [dotProduct, universalPortfolio_def, div_mul_eq_mul_div, ← sum_div,
    sum_integral_mul_crpWealth_mul, universalWealth_def x (n + 1), crpWealth_succ]

/-- On a market sequence whose price relatives before period `n` are nonnegative, a vanishing
universal wealth after `n` periods stays `0` in the next period. -/
private theorem universalWealth_succ_eq_zero {x : ℕ → ι → ℝ} {n : ℕ}
    (hx : ∀ i < n, ∀ j, 0 ≤ x i j) (h : universalWealth x n = 0) :
    universalWealth x (n + 1) = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_crpWealth_nonneg hx)
    (integrable_crpWealth x n)).mp h
  rw [universalWealth_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with b hb
  rw [crpWealth_succ, hb, Pi.zero_apply, zero_mul]

/-- **Cover's Lemma 1.** On a nonempty set of assets and a market sequence with nonnegative price
relatives in the periods before `n`, investing in the universal portfolios of the periods
`0, …, n - 1` turns the initial wealth `1` into `universalWealth x n`. -/
theorem prod_universalPortfolio_eq [Nonempty ι] (x : ℕ → ι → ℝ) (n : ℕ)
    (hx : ∀ i < n, ∀ j, 0 ≤ x i j) :
    ∏ i ∈ range n, universalPortfolio x i ⬝ᵥ x i = universalWealth x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx' : ∀ i < n, ∀ j, 0 ≤ x i j := fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)
    rw [prod_range_succ, ih hx', universalPortfolio_dotProduct]
    rcases eq_or_ne (universalWealth x n) 0 with h | h
    · rw [h, zero_mul, universalWealth_succ_eq_zero hx' h]
    · exact mul_div_cancel₀ _ h

/-- On a market sequence whose price relatives before period `n` are nonnegative, the universal
portfolio of period `n` lies in the probability simplex whenever the universal wealth after `n`
periods is positive. -/
theorem universalPortfolio_mem_simplex {x : ℕ → ι → ℝ} {n : ℕ} (hx : ∀ i < n, ∀ j, 0 ≤ x i j)
    (hpos : 0 < universalWealth x n) : universalPortfolio x n ∈ simplex ι := by
  rw [mem_simplex_iff]
  refine ⟨fun j ↦ div_nonneg (integral_nonneg_of_ae ?_) hpos.le, ?_⟩
  · filter_upwards [ae_pos_dirichletMeasure, ae_crpWealth_nonneg hx] with b hb hW
    exact mul_nonneg (hb j).le hW
  · simp only [universalPortfolio_def, ← sum_div]
    rw [div_eq_one_iff_eq hpos.ne', ← integral_finsetSum _ fun j _ ↦ integrable_mul_crpWealth x n j,
      universalWealth_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_sum_eq_one_dirichletMeasure] with b hb
    rw [← sum_mul, hb, one_mul]

/-! ### Cover's bound -/

/-- **The moments of the uniform law on the simplex.** For natural exponents `k j`, the mixed
moment of the uniform law on the simplex of a nonempty set `ι` of `m` assets is
`∫ ∏ j, b j ^ k j = (m - 1)! ∏ j, (k j)! / (∑ j, k j + m - 1)!`. -/
theorem integral_prod_pow_uniformSimplex [Nonempty ι] (k : ι → ℕ) :
    ∫ b, ∏ j, b j ^ k j ∂uniformSimplex ι =
      (Fintype.card ι - 1)! * (∏ j, ((k j)! : ℝ)) / (∑ j, k j + Fintype.card ι - 1)! := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have hsum : ∑ _j : ι, (1 : ℝ) = m + 1 := by simp [hm]
  have htotal : (m : ℝ) + 1 + ∑ j, (k j : ℝ) = ((∑ j, k j + m : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [integral_prod_pow_dirichletMeasure fun _ ↦ one_pos, hsum, htotal]
  simp only [Real.Gamma_nat_eq_factorial, add_comm (1 : ℝ), Real.Gamma_one, div_one, hm,
    Nat.add_sub_cancel, ← Nat.add_assoc]
  ring

/-- The constant rebalanced wealth expanded over the sequences `g` of assets, one for each period
`i < n`: the term of `g` is the product of the price relatives `x i (g i)` times the monomial
`∏ j, b j ^ #{i | g i = j}`. -/
private theorem crpWealth_eq_sum [DecidableEq ι] (x : ℕ → ι → ℝ) (n : ℕ) (b : ι → ℝ) :
    crpWealth x n b = ∑ g : Fin n → ι, (∏ i : Fin n, x i (g i)) * ∏ j, b j ^ #{i | g i = j} := by
  rw [crpWealth_def, prod_range fun i ↦ b ⬝ᵥ x i]
  simp only [dotProduct, Fintype.prod_sum, prod_mul_distrib]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [prod_pow_card_filter_eq_prod_comp (fun i _ ↦ mem_univ (g i)), mul_comm]

/-- The universal wealth expanded over the sequences `g` of assets: the term of `g` is the product
of the price relatives `x i (g i)` times the mean of the monomial `∏ j, b j ^ #{i | g i = j}`. -/
private theorem universalWealth_eq_sum [DecidableEq ι] (x : ℕ → ι → ℝ) (n : ℕ) :
    universalWealth x n = ∑ g : Fin n → ι,
      (∏ i : Fin n, x i (g i)) * ∫ b, ∏ j, b j ^ #{i | g i = j} ∂uniformSimplex ι := by
  simp_rw [universalWealth_def, crpWealth_eq_sum, ← integral_const_mul]
  exact integral_finsetSum _ fun g _ ↦ integrable_dirichletMeasure_of_continuousOn (by fun_prop)

/-- Cover's bound for a single monomial: at a portfolio `b`, the monomial `∏ j, b j ^ k j` of
degree `N = ∑ j, k j` is at most `(N + m - 1 choose m - 1)` times its mean under the uniform law.
That multiple of the mean is `∏ j, (k j)! / N!`, the reciprocal of a multinomial coefficient. -/
private theorem prod_pow_le_choose_mul_integral [Nonempty ι] {b : ι → ℝ} (hb : b ∈ simplex ι)
    (k : ι → ℕ) :
    ∏ j, b j ^ k j ≤ ((∑ j, k j + Fintype.card ι - 1).choose (Fintype.card ι - 1) : ℝ) *
      ∫ b', ∏ j, b' j ^ k j ∂uniformSimplex ι := by
  rw [mem_simplex_iff] at hb
  have hmul := multinomial_mul_prod_pow_le_sum_pow univ (fun j _ ↦ hb.1 j) k
  rw [hb.2, one_pow] at hmul
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have hspec : (∏ j, ((k j)! : ℝ)) * Nat.multinomial univ k = (∑ j, k j)! := by
    exact_mod_cast Nat.multinomial_spec univ k
  have hchoose : ((∑ j, k j + m).choose m : ℝ) * (∑ j, k j)! * m ! = (∑ j, k j + m)! := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (∑ j, k j) m
  rw [integral_prod_pow_uniformSimplex, hm, Nat.add_sub_cancel, ← Nat.add_assoc,
    Nat.add_sub_cancel, ← hchoose, ← hspec]
  have hC : ((∑ j, k j + m).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  have hF : ∏ j, ((k j)! : ℝ) ≠ 0 := by positivity
  have hM : (0 : ℝ) < Nat.multinomial univ k := by exact_mod_cast Nat.multinomial_pos univ k
  calc
    _ ≤ 1 / (Nat.multinomial univ k : ℝ) := (le_div_iff₀ hM).2 (by linarith)
    _ = _ := by field_simp

/-- **Cover's bound** (Blum–Kalai, Theorem 1). On a set `ι` of `m` assets and a market sequence
whose price relatives in the periods before `n` are nonnegative, every constant rebalanced
portfolio `b` earns after `n` periods at most `(n + m - 1 choose m - 1)` times the wealth of the
universal portfolio. -/
theorem crpWealth_le_choose_mul_universalWealth {x : ℕ → ι → ℝ} {n : ℕ}
    (hx : ∀ i < n, ∀ j, 0 ≤ x i j) {b : ι → ℝ} (hb : b ∈ simplex ι) :
    crpWealth x n b ≤
      ((n + Fintype.card ι - 1).choose (Fintype.card ι - 1) : ℝ) * universalWealth x n := by
  classical
  have := nonempty_of_mem_simplex hb
  rw [crpWealth_eq_sum, universalWealth_eq_sum, mul_sum]
  refine sum_le_sum fun g _ ↦ ?_
  have hc : 0 ≤ ∏ i : Fin n, x i (g i) := prod_nonneg fun i _ ↦ hx i i.isLt (g i)
  have hk : ∑ j, #{i | g i = j} = n := by
    rw [← card_eq_sum_card_fiberwise fun i _ ↦ mem_coe.2 (mem_univ (g i)), card_univ,
      Fintype.card_fin]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc
  simpa only [hk] using prod_pow_le_choose_mul_integral hb fun j ↦ #{i | g i = j}

/-- **Cover's universality** (Cover, equation (7)). On a set `ι` of `m` assets and a market
sequence whose price relatives in the periods before `n` are nonnegative, every constant
rebalanced portfolio earns after `n` periods at most `(n + 1) ^ (m - 1)` times the wealth of the
universal portfolio. So when both wealths are positive,
`(1 / n) log (crpWealth x n b / universalWealth x n) ≤ (m - 1) log (n + 1) / n`: the growth rate
per period of the universal portfolio falls short of that of `b` by at most a quantity that tends
to `0`. -/
theorem crpWealth_le_pow_mul_universalWealth {x : ℕ → ι → ℝ} {n : ℕ}
    (hx : ∀ i < n, ∀ j, 0 ≤ x i j) {b : ι → ℝ} (hb : b ∈ simplex ι) :
    crpWealth x n b ≤ ((n : ℝ) + 1) ^ (Fintype.card ι - 1) * universalWealth x n := by
  have := nonempty_of_mem_simplex hb
  refine (crpWealth_le_choose_mul_universalWealth hx hb).trans
    (mul_le_mul_of_nonneg_right ?_ (universalWealth_nonneg hx))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  rw [hm, Nat.add_sub_cancel, ← Nat.add_assoc, Nat.add_sub_cancel]
  exact_mod_cast Nat.choose_add_le_add_one_pow n m

end TauCeti
