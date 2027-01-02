/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.Subring.MulOpposite
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Topology.MetricSpace.Ultra.Basic

/-!
# The closed unit ball and products of elements close to one in ultrametric normed rings

An ultrametric seminormed ring is a nonarchimedean topological ring: its open balls about zero
are open additive subgroups. In an ultrametric seminormed ring with `‖1‖ = 1`, the closed unit
ball is an open subring. In an ultrametric seminormed ring, the product of two elements each
within `B` of `1` (`0 ≤ B ≤ 1`) or strictly within `ε` of `1` (`0 < ε ≤ 1`) satisfies the same
bound, and over a commutative ultrametric seminormed ring the same bound holds for finite
`Finset.prod` products (see `TauCeti.Analysis.Normed.Ring.InfiniteProd.Ultra` for infinite
products). For `‖q‖ ≤ 1` and `‖q w‖ < 1`, a series `∑_{n ≥ 1} f(qⁿ w)` of terms bounded by their
arguments is bounded by its first argument `q w`. When it converges and `f` is `1`-Lipschitz on the
open unit ball, it depends on such `w` in a `‖q‖`-Lipschitz way. The rational functions
`t / (1 - t)²`, `t / (1 - t)³` and `t² / (1 - t)³` are Lipschitz on the open unit ball of an
ultrametric field.

Integer casts have norm at most `‖1‖`, without requiring the seminorm to be normalized. For a
power-multiplicative seminorm, every element integral over `ℤ` has norm at most one. When
`‖1‖ = 1`, arbitrarily large natural numbers have norm exactly one, and if `‖n‖ < 1` then
multiplying by a natural number coprime to `n` does not change norms; in particular every natural
number coprime to `n` has norm one. For a prime `p` with `‖p‖ < 1`, the binomial coefficient
`(p ^ (k + 1)).choose (p ^ k)`, exactly divisible by `p`, thus has the norm of `p`. Since the
forward differences of a monomial are divisible by `k!`, their norms carry the factor `‖k!‖`.

If moreover the seminorm is power-multiplicative, the `p`-th power map raises a distance
`‖x‖ ≥ 1` from `1` to its `p`-th power, `‖(1 + x) ^ p - 1‖ = ‖x‖ ^ p`, because the intermediate
binomial coefficients are divisible by `p`. Hence an element whose `p`-power powers `y ^ p ^ n`
tend to `1` lies strictly within distance one of `1`.

In an ultrametric ring with multiplicative seminorm, if `‖x + y‖ ≤ 1` and `‖x y‖ > 1`, then
`‖x‖ = ‖y‖`, so a norm above one is the square root of `‖x y‖`.

For a multiplicative norm, `TauCeti.norm_mul_pow_le_norm_sum` bounds each term of an expansion
by the norm of the sum under the hypotheses of `TauCeti.pairwise_norm_mul_pow_ne` on its
nonzero terms.

## Main results

* `IsUltrametricDist.norm_le_one_of_isIntegral`: algebraic integers lie in the closed unit ball of
  an ultrametric seminormed ring whose seminorm is power-multiplicative.
* `RingHom.mem_integralScalarSubring_of_isIntegral`: for a ring homomorphism into such a ring with
  `‖1‖ = 1`, algebraic integers of the source are integral scalars.
* `IsUltrametricDist.exists_lt_norm_natCast_eq_one`: arbitrarily large natural numbers have norm
  one in an ultrametric seminormed ring with `‖1‖ = 1`.
* `IsUltrametricDist.norm_mul_natCast_eq_of_coprime`: if `‖n‖ < 1` with `‖1‖ = 1`, then
  `‖x * m‖ = ‖x‖` for every `x` and every natural number `m` coprime to `n`.
* `IsUltrametricDist.norm_natCast_eq_one_of_coprime`: if `‖n‖ < 1` with `‖1‖ = 1`, every natural
  number coprime to `n` has norm one.
* `IsUltrametricDist.norm_sq_eq_norm_mul_of_norm_add_le_one`: if `‖x + y‖ ≤ 1` and `1 < ‖x y‖`
  for a multiplicative seminorm, then `‖x‖² = ‖x y‖`.
* `IsUltrametricDist.norm_le_one_of_norm_pow_sub_le_one`: if `n ≠ 0`, `‖x ^ n - y‖ ≤ 1`, and
  `‖y‖ ≤ 1` for a multiplicative seminorm, then `‖x‖ ≤ 1`.
* `IsUltrametricDist.norm_choose_prime_pow_succ`: if a prime `p` has `‖p‖ < 1`, the binomial
  coefficient `(p ^ (k + 1)).choose (p ^ k)` has the norm of `p`.
* `TauCeti.norm_one_add_pow_prime_sub_one`, `TauCeti.norm_one_add_pow_prime_pow_sub_one`: for a
  power-multiplicative seminorm with `‖p‖ < 1` and `1 ≤ ‖x‖`, `‖(1 + x) ^ p ^ n - 1‖ = ‖x‖ ^ p ^ n`.
* `TauCeti.norm_sub_one_lt_one_of_tendsto_pow_prime_pow`: for such a seminorm, `y ^ p ^ n → 1`
  forces `‖y - 1‖ < 1`.
* `IsUltrametricDist.nonarchimedeanRing`: an ultrametric seminormed ring is a nonarchimedean
  ring.
* `Subring.unitClosedBall`: the closed unit ball of an ultrametric seminormed ring with
  `‖1‖ = 1`, an open subring.
* `RingHom.unitClosedBallMap`: a contractive ring homomorphism restricts to the closed unit balls.
* `Subring.leftContractive`: the subring of the elements of an ultrametric seminormed ring by which
  left multiplication does not increase norms, even if `‖1‖ ≠ 1`. It contains the elements of norm
  at most one (`Subring.mem_leftContractive_of_norm_le_one`), and it is `Subring.unitClosedBall` if
  `‖1‖ = 1` (`Subring.leftContractive_eq_unitClosedBall`).
* `TauCeti.norm_mul_le_of_mem_closure_left` and `TauCeti.norm_mul_le_of_mem_closure_right`: in an
  ultrametric seminormed ring, left and right multiplication by an element of the subring generated
  by elements of norm at most one do not increase norms, even if `‖1‖ ≠ 1`.
* `TauCeti.exists_mem_norm_sub_le_of_mem_closure`: in an ultrametric seminormed ring, let each
  element of a set `s` have norm at most one and be within `r ≥ 0` of an element of a subring `T`.
  Then every element of the subring generated by `s` is within `r` of an element of `T`.
* `TauCeti.norm_one_sub_of_norm_lt_one`: subtracting an element of norm less than one from one
  leaves the norm equal to one; `TauCeti.norm_eq_one_of_norm_one_sub_lt_one`: an element within
  less than one of one has norm one; `TauCeti.norm_div_one_sub_pow`: dividing by a power of such
  a `1 - w` does not change norms.
* `TauCeti.norm_div_one_sub_cube_sub_div_one_sub_cube_le` and
  `TauCeti.norm_sq_div_one_sub_cube_sub_sq_div_one_sub_cube_le_max_mul`: on the open unit ball,
  `t ↦ t / (1 - t)³` is `1`-Lipschitz and `t ↦ t² / (1 - t)³` is Lipschitz with constant the
  larger of the two norms.
* `TauCeti.norm_tsum_le_norm_mul`: for `‖q‖ ≤ 1` and `‖q w‖ < 1`, a one-sided series
  `∑_{n ≥ 1} f(qⁿ w)` whose terms are bounded by their arguments has norm at most `‖q w‖`;
  `TauCeti.norm_tsum_sub_tsum_le_norm_mul`: for `‖q‖ ≤ 1` and `‖q w‖, ‖q w'‖ < 1`, if the
  terms are `1`-Lipschitz on the open unit ball, two such convergent series differ by at most
  `‖q (w - w')‖`; `TauCeti.norm_tsum_sub_tsum_add_tsum_sub_tsum_le`: for `‖q‖ < 1`, a convergent
  series at `u` and one at `u⁻¹`, of terms `1`-Lipschitz on the open unit ball, together depend on
  `u` in a `‖q‖`-Lipschitz way on the unit circle.
* `TauCeti.norm_div_one_sub_sq_sub_div_one_sub_sq_le`: the map `t ↦ t / (1 - t)²` is
  `1`-Lipschitz on the open unit ball of an ultrametric field;
  `TauCeti.norm_sub_le_of_eq_mul_div` is the estimate behind it.
* `TauCeti.norm_one_sub_cube_div_sub_one_sub_cube_div_le`: the map `v ↦ (1 - v)³ / v` is
  `1`-Lipschitz on the unit circle of an ultrametric field.
* `TauCeti.one_le_norm_one_sub_of_norm_ne_one`: subtracting an element whose norm is not one
  from one gives norm at least one.
* `TauCeti.norm_one_add_pow_eq_one`: if `‖2‖ = 1` and `‖q‖ < 1`, then `‖1 + q ^ m‖ = 1` for
  every `m`; `TauCeti.one_le_norm_one_add_inv_pow_mul_pow`: if `‖q‖ < 1` and `n < k`, then
  `1 ≤ ‖1 + (q ^ k)⁻¹ * q ^ n‖`.
* `TauCeti.unitsBallSubgroup` and `TauCeti.mem_unitsBallSubgroup`: units near one.
* `TauCeti.wildAutomorphisms`: the subgroup preserving all leading terms in an ultrametric
  normed ring. Its elements preserve the norm and act by isometries.
  For a normed division ring, membership is equivalent to the strict bound on
  `‖b y / y - 1‖` for every `y ≠ 0`.
* `TauCeti.norm_mul_sub_one_le` and `TauCeti.norm_mul_sub_one_lt`: binary multiplication bounds
  near `1` (closed for `0 ≤ B ≤ 1`, strict for `0 < ε ≤ 1`) over any ultrametric seminormed ring
  (without commutativity).
* `TauCeti.norm_prod_sub_one_le` and `TauCeti.norm_prod_sub_one_lt`: over a commutative
  ultrametric seminormed ring, unordered `Finset.prod` products of elements within `B` of `1`
  (`0 ≤ B ≤ 1`) or strictly within `ε` of `1` (`0 < ε ≤ 1`) satisfy the same bound.
* `TauCeti.norm_add_add_mul_le`: the operation `(a, b) ↦ a + b + a b` keeps the closed ball of
  radius `ε ≤ 1` about `0`.
* `TauCeti.norm_zpow_sub_one_le_norm_sub_one`,
  `TauCeti.norm_eq_one_of_norm_sub_lt_norm_sub_one`, and `TauCeti.norm_one_sub_mul_eq`: integer
  powers of a unit-norm element satisfy `‖a ^ k - 1‖ ≤ ‖a - 1‖`, `‖a‖ = 1` and `‖a - b‖ < ‖b - 1‖`
  force `‖b‖ = 1`, and `‖1 - a * c‖ = ‖b - 1‖` whenever `‖a‖ ≤ 1` and `‖a - b‖, ‖c - 1‖ < ‖b - 1‖`
  (adapted from `New.Selmer.ellVal_sub_one_le_ellVal_zpow_sub_one` and
  `New.Selmer.ellVal_one_sub_mul_eq` in `src/New/Congruences/Selmer/StickelbergerLine.lean` of
  https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
* `TauCeti.norm_zpow_sub_zpow_le_norm_sub`: integer powers of elements of norm one are no farther
  apart than the elements.
* `TauCeti.norm_inv_sub_one_eq`: inversion preserves distance less than one from `1`;
  `TauCeti.one_le_norm_inv_sub_one`: it also preserves the region `1 ≤ ‖x - 1‖`.
* `TauCeti.norm_pow_sub_one_le_norm_sub_one`: a power of an element `x` of norm at most one is
  no farther from `1` than `x`.
* `TauCeti.norm_pow_sub_one_lt_one`: powers of principal units are principal units.
* `TauCeti.norm_pow_sub_one_eq_norm_natCast_mul_norm_sub_one`: for a multiplicative norm,
  `‖x - 1‖ < ‖n‖` gives `‖x ^ n - 1‖ = ‖n‖ ‖x - 1‖`; `TauCeti.norm_pow_sub_one_eq_norm_sub_one`
  is the case `‖n‖ = 1`, where `‖x - 1‖ < 1` gives `‖x ^ n - 1‖ = ‖x - 1‖`.
* `TauCeti.norm_pow_sub_pow_sub_mul_le_sq`: on the closed unit ball the first-order Taylor expansion
  of a power at a commuting point has a quadratic error bound independent of the exponent;
  `TauCeti.norm_mul_pow_sub_pow_sub_mul_le_sq` is the form multiplied by the base point.
* `TauCeti.norm_prod_sub_prod_le`, `TauCeti.norm_prod_sub_prod_le_mul_prod`, and
  `TauCeti.norm_pow_sub_pow_le_mul_pow`: uniform and weighted perturbation bounds for finite
  products and powers.
* `TauCeti.norm_prod_pow_sub_prod_pow_le`: monomials in two close families lying in a
  norm-bounded subring differ by a bound independent of their degree.
* `TauCeti.norm_fwdDiff_iter_pow_mul_pow_le`: for `‖x‖, ‖h‖ ≤ c`, the `k`-th forward difference
  of `y ↦ yᵐ` with step `h` at `x` satisfies `‖Δₕᵏ (y ↦ yᵐ)(x)‖ cᵏ ≤ ‖k!‖ ‖h‖ᵏ cᵐ`.
* `TendstoUniformly.tendsto_sum_mul_of_isUltrametricDist`: uniform convergence of weighted
  functionals transfers to weighted limits of invariants read out by ultrametric linear
  combinations with coefficients of norm at most `1` and a uniform denominator factor
  (adapted from `New.GaloisRep.IsTraceLimit.tendsto_jump` in
  `src/Lib/PadicHodge/Limit/TraceLimit.lean` of https://github.com/lsernau/grh-lean,
  commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
  Copyright 2026 Anthropic, PBC).
* `Finset.exists_le_card_forall_mem_one_le_norm_one_sub_pow_mul`: pigeonhole separation bound
  for a finite set `s` along geometric progressions `y ^ i` when `1 ≤ ‖y ^ j - 1‖` for all
  `1 ≤ j ≤ s.card` (adapted from `exists_one_le_nnnorm_one_sub_pow_mul_root` in
  `grh/src/New/Congruences/FirstOrder/HeckeStrings.lean` of https://github.com/lsernau/grh-lean,
  commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- Integer casts in an ultrametric seminormed ring have norm at most the norm of one. -/
theorem IsUltrametricDist.norm_intCast_le_norm_one {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] (z : ℤ) : ‖(z : R)‖ ≤ ‖(1 : R)‖ := by
  simpa using IsUltrametricDist.norm_zsmul_le (1 : R) z

/-- In a seminormed ring whose seminorm is power-multiplicative and ultrametric, every element
integral over `ℤ` has norm at most `1`. This is the norm analogue of
`AbsoluteValue.apply_le_one_of_isIntegral_int`, and like it a case of
`IsNonarchimedean.apply_le_one_of_isIntegral_of_isPowMul_of_mul_le`. -/
theorem IsUltrametricDist.norm_le_one_of_isIntegral {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] (hR : IsPowMul (‖·‖ : R → ℝ)) {x : R} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 :=
  isNonarchimedean_norm.apply_le_one_of_isIntegral_of_isPowMul_of_mul_le norm_nonneg norm_mul_le hR
    (fun z ↦ eq_intCast (algebraMap ℤ R) z ▸ (norm_intCast_le_norm_one z).trans hR.map_one_le_one)
    hx

/-- In an ultrametric seminormed ring with `‖1‖ = 1`, arbitrarily large natural numbers have norm
one: of two consecutive natural numbers, one has norm one, since their difference does. -/
theorem IsUltrametricDist.exists_lt_norm_natCast_eq_one (R : Type*) [SeminormedRing R]
    [NormOneClass R] [IsUltrametricDist R] (N : ℕ) : ∃ m, N < m ∧ ‖(m : R)‖ = 1 := by
  by_contra! h
  have h1 := (IsUltrametricDist.norm_natCast_le_one R (N + 1)).lt_of_ne (h _ (by omega))
  have h2 := (IsUltrametricDist.norm_natCast_le_one R (N + 2)).lt_of_ne (h _ (by omega))
  have h3 := IsUltrametricDist.norm_add_le_max ((N + 2 : ℕ) : R) (-((N + 1 : ℕ) : R))
  have hsum : ((N + 2 : ℕ) : R) + -((N + 1 : ℕ) : R) = 1 := by
    push_cast
    abel_nf
    norm_num
  rw [norm_neg, hsum, norm_one] at h3
  exact (h3.trans_lt (max_lt h2 h1)).false

/-- In an ultrametric seminormed ring with `‖1‖ = 1` in which a natural number `n` has norm less
than one, multiplying any element on the right by a natural number coprime to `n` does not change
its norm. -/
theorem IsUltrametricDist.norm_mul_natCast_eq_of_coprime {R : Type*} [SeminormedRing R]
    [NormOneClass R] [IsUltrametricDist R] {n m : ℕ} (hnR : ‖(n : R)‖ < 1) (hnm : n.Coprime m)
    (x : R) : ‖x * (m : R)‖ = ‖x‖ := by
  refine ((norm_mul_le _ _).trans ?_).antisymm (not_lt.mp fun hlt ↦ ?_)
  · exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one R m)
  -- Bézout: `n * a + m * b = 1`, hence `x = x * (n * a) + (x * m) * b`.
  have hsum : x = x * (n * (n.gcdA m : R)) + x * m * (n.gcdB m : R) := by
    have h : (n : ℤ) * n.gcdA m + m * n.gcdB m = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hnm.gcd_eq_one, Nat.cast_one]
    have h' : (n : R) * (n.gcdA m : R) + (m : R) * (n.gcdB m : R) = 1 := by
      exact_mod_cast congrArg (Int.cast (R := R)) h
    calc x = x * (n * (n.gcdA m : R) + m * (n.gcdB m : R)) := by rw [h', mul_one]
      _ = _ := by rw [mul_add, mul_assoc]
  have h1 : ‖x * (n * (n.gcdA m : R))‖ < ‖x‖ := by
    have hx0 : 0 < ‖x‖ := (norm_nonneg _).trans_lt hlt
    calc ‖x * (n * (n.gcdA m : R))‖ ≤ ‖x‖ * (‖(n : R)‖ * 1) := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact (norm_mul_le _ _).trans (by gcongr; exact norm_intCast_le_one R _)
      _ < ‖x‖ * 1 := by gcongr; rwa [mul_one]
      _ = ‖x‖ := mul_one _
  have h2 : ‖x * m * (n.gcdB m : R)‖ < ‖x‖ := by
    calc ‖x * m * (n.gcdB m : R)‖ ≤ ‖x * m‖ * 1 :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_intCast_le_one R _)
      _ < ‖x‖ := by rwa [mul_one]
  have h := IsUltrametricDist.norm_add_le_max (x * (n * (n.gcdA m : R))) (x * m * (n.gcdB m : R))
  rw [← hsum] at h
  exact (h.trans_lt (max_lt h1 h2)).false

/-- In an ultrametric seminormed ring with `‖1‖ = 1` in which a natural number `n` has norm less
than one, every natural number coprime to `n` has norm one. -/
theorem IsUltrametricDist.norm_natCast_eq_one_of_coprime {R : Type*} [SeminormedRing R]
    [NormOneClass R] [IsUltrametricDist R] {n m : ℕ} (hnR : ‖(n : R)‖ < 1) (hnm : n.Coprime m) :
    ‖(m : R)‖ = 1 := by
  simpa using norm_mul_natCast_eq_of_coprime hnR hnm (1 : R)

/-- In an ultrametric ring with multiplicative seminorm, if `‖x + y‖ ≤ 1` and `1 < ‖x y‖`, then
`‖x‖ = ‖y‖`, so `‖x‖² = ‖x y‖`. -/
theorem IsUltrametricDist.norm_sq_eq_norm_mul_of_norm_add_le_one {R : Type*} [SeminormedRing R]
    [NormMulClass R] [IsUltrametricDist R] {x y : R} (h_add : ‖x + y‖ ≤ 1)
    (h_mul : 1 < ‖x * y‖) : ‖x‖ ^ 2 = ‖x * y‖ := by
  -- one of the two norms exceeds `1`, so the sum is shorter than the longer side
  have h_max : ‖x + y‖ < max ‖x‖ ‖y‖ := by
    refine h_add.trans_lt (lt_max_iff.mpr ?_)
    by_contra! h
    rw [norm_mul] at h_mul
    nlinarith [norm_nonneg x, norm_nonneg y]
  have h_eq := norm_eq_of_add_norm_lt_max h_max
  rw [norm_mul, ← h_eq, sq]

/-- In an ultrametric seminormed ring with multiplicative seminorm, if `n ≠ 0`, `‖x ^ n - y‖ ≤ 1`,
and `‖y‖ ≤ 1`, then `‖x‖ ≤ 1`. -/
theorem IsUltrametricDist.norm_le_one_of_norm_pow_sub_le_one {R : Type*} [SeminormedRing R]
    [NormMulClass R] [IsUltrametricDist R] {x y : R} {n : ℕ} (hn : n ≠ 0)
    (hxy : ‖x ^ n - y‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  refine TauCeti.norm_le_one_of_normOneClass fun _ ↦ ?_
  have hn' : ‖x‖ ^ n ≤ 1 := by
    rw [← norm_pow, ← sub_add_cancel (x ^ n) y]
    exact (norm_add_le_max _ _).trans (max_le hxy hy)
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hn).mp hn'

/-- In an ultrametric seminormed ring with multiplicative seminorm, a root `x` of
`x ^ 2 + a * x = b` with `‖a‖ ≤ 1` and `‖b‖ ≤ 1` has `‖x‖ ≤ 1`. -/
theorem IsUltrametricDist.norm_le_one_of_sq_add_mul_eq {R : Type*} [SeminormedRing R]
    [NormMulClass R] [IsUltrametricDist R] {x a b : R} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : x ^ 2 + a * x = b) : ‖x‖ ≤ 1 := by
  refine TauCeti.norm_le_one_of_normOneClass fun _ ↦ ?_
  by_contra! hx
  have hle : ‖x‖ ^ 2 ≤ max ‖b‖ (‖a‖ * ‖x‖) :=
    calc ‖x‖ ^ 2 = ‖b + -(a * x)‖ := by rw [← norm_pow, eq_add_neg_of_add_eq h]
      _ ≤ max ‖b‖ ‖-(a * x)‖ := norm_add_le_max _ _
      _ = max ‖b‖ (‖a‖ * ‖x‖) := by rw [norm_neg, norm_mul]
  have hlt : max ‖b‖ (‖a‖ * ‖x‖) < ‖x‖ ^ 2 :=
    max_lt (hb.trans_lt (one_lt_pow₀ hx two_ne_zero))
      ((mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt (by nlinarith))
  exact hle.not_gt hlt

namespace TauCeti

/-- In an ultrametric seminormed ring with multiplicative seminorm and `‖1‖ = 1`, a prime `p` of
norm less than one determines the norm of every nonzero natural number `m`:
`‖m‖ = ‖p‖ ^ multiplicity p m`. -/
theorem norm_natCast_eq_pow_multiplicity {C : Type*} [SeminormedRing C]
    [NormOneClass C] [NormMulClass C] [IsUltrametricDist C] {p : ℕ}
    (hp : p.Prime) (hpC : ‖(p : C)‖ < 1)
    {m : ℕ} (hm : m ≠ 0) : ‖(m : C)‖ = ‖(p : C)‖ ^ multiplicity p m := by
  have hfin : FiniteMultiplicity p m :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.pos_of_ne_zero hm⟩
  obtain ⟨u, hu, hpu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  conv_lhs => rw [hu]
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
    IsUltrametricDist.norm_natCast_eq_one_of_coprime hpC (hp.coprime_iff_not_dvd.mpr hpu),
    mul_one]

end TauCeti

/-- In an ultrametric seminormed ring with `‖1‖ = 1` in which a prime `p` has norm less than one,
the binomial coefficient `(p ^ (k + 1)).choose (p ^ k)`, which is exactly divisible by `p`, has the
norm of `p`. -/
theorem IsUltrametricDist.norm_choose_prime_pow_succ {R : Type*} [SeminormedRing R]
    [NormOneClass R] [IsUltrametricDist R] {p : ℕ} (hp : p.Prime)
    (hpR : ‖(p : R)‖ < 1) (k : ℕ) : ‖((p ^ (k + 1)).choose (p ^ k) : R)‖ = ‖(p : R)‖ := by
  have hc : (p ^ (k + 1)).choose (p ^ k) ≠ 0 :=
    (Nat.choose_pos (Nat.pow_le_pow_right hp.pos (Nat.le_succ k))).ne'
  have hfact : ((p ^ (k + 1)).choose (p ^ k)).factorization p = 1 := by
    rw [Nat.factorization_choose_prime_pow hp (Nat.pow_le_pow_right hp.pos (Nat.le_succ k))
      (pow_ne_zero _ hp.ne_zero), Nat.factorization_pow_self hp]
    omega
  have h := Nat.ordProj_mul_ordCompl_eq_self ((p ^ (k + 1)).choose (p ^ k)) p
  have hu := Nat.not_dvd_ordCompl hp hc
  rw [hfact, pow_one] at h hu
  rw [← h, Nat.cast_mul, norm_mul_natCast_eq_of_coprime hpR (hp.coprime_iff_not_dvd.mpr hu)]

/-- **An ultrametric seminormed ring is a nonarchimedean ring.** This is the ring form of
Mathlib's `IsUltrametricDist.nonarchimedeanAddGroup`: every neighbourhood of zero contains an open
additive subgroup, namely a small open ball. -/
instance IsUltrametricDist.nonarchimedeanRing {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] : NonarchimedeanRing R where
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean

section UnitClosedBall

variable (R : Type*) [SeminormedRing R] [IsUltrametricDist R] [NormOneClass R]

/-- **The closed unit ball of an ultrametric seminormed ring with `‖1‖ = 1` is a subring**: it is
the submonoid `Submonoid.unitClosedBall` and the open additive subgroup
`IsUltrametricDist.closedBall_openAddSubgroup`. -/
def Subring.unitClosedBall : Subring R :=
  { Submonoid.unitClosedBall R,
    (IsUltrametricDist.closedBall_openAddSubgroup R one_pos : AddSubgroup R) with }

variable {R} in
/-- An element lies in the closed unit ball exactly when its norm is at most one. -/
@[simp]
theorem Subring.mem_unitClosedBall {x : R} : x ∈ Subring.unitClosedBall R ↔ ‖x‖ ≤ 1 :=
  Submonoid.mem_unitClosedBall

/-- The carrier of `Subring.unitClosedBall R` is `Metric.closedBall 0 1`. -/
@[simp]
theorem Subring.coe_unitClosedBall :
    (Subring.unitClosedBall R : Set R) = Metric.closedBall 0 1 := by
  ext
  simp

/-- The closed unit ball of an ultrametric seminormed ring is open. -/
theorem Subring.isOpen_unitClosedBall : IsOpen (Subring.unitClosedBall R : Set R) :=
  (IsUltrametricDist.closedBall_openAddSubgroup R one_pos).isOpen'

/-- The closed unit ball of a complete ultrametric seminormed ring is complete. -/
instance Subring.completeSpace_unitClosedBall [CompleteSpace R] :
    CompleteSpace (Subring.unitClosedBall R) := by
  have hclosed : IsClosed (Subring.unitClosedBall R : Set R) := by
    rw [Subring.coe_unitClosedBall]
    exact Metric.isClosed_closedBall
  exact hclosed.completeSpace_coe

end UnitClosedBall

section UnitClosedBallMap

variable {R S T : Type*} [SeminormedRing R] [IsUltrametricDist R] [NormOneClass R]
  [SeminormedRing S] [IsUltrametricDist S] [NormOneClass S]
  [SeminormedRing T] [IsUltrametricDist T] [NormOneClass T]

/-- The restriction of a contractive ring homomorphism to the closed unit balls. -/
def RingHom.unitClosedBallMap (f : R →+* S) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) :
    Subring.unitClosedBall R →+* Subring.unitClosedBall S :=
  f.restrict _ _ fun a ha ↦
    Subring.mem_unitClosedBall.mpr ((hf a).trans (Subring.mem_unitClosedBall.mp ha))

/-- The restriction of `f` to the closed unit balls takes the values of `f`. -/
@[simp]
theorem RingHom.coe_unitClosedBallMap (f : R →+* S) (hf : ∀ a, ‖f a‖ ≤ ‖a‖)
    (a : Subring.unitClosedBall R) : (f.unitClosedBallMap hf a : S) = f a :=
  (rfl)

/-- The identity restricts to the identity of the closed unit ball. -/
@[simp]
theorem RingHom.unitClosedBallMap_id :
    (RingHom.id R).unitClosedBallMap (fun _ ↦ le_rfl) = RingHom.id (Subring.unitClosedBall R) :=
  RingHom.ext fun _ ↦ Subtype.ext (by simp)

/-- Restriction to the closed unit balls commutes with composition. -/
theorem RingHom.unitClosedBallMap_comp (g : S →+* T) (hg : ∀ b, ‖g b‖ ≤ ‖b‖) (f : R →+* S)
    (hf : ∀ a, ‖f a‖ ≤ ‖a‖) :
    (g.comp f).unitClosedBallMap (fun a ↦ (hg (f a)).trans (hf a)) =
      (g.unitClosedBallMap hg).comp (f.unitClosedBallMap hf) :=
  RingHom.ext fun _ ↦ Subtype.ext (by simp)

end UnitClosedBallMap

/-- The subring of the elements of an ultrametric seminormed ring by which left multiplication does
not increase norms, even if `‖1‖ ≠ 1`. -/
def Subring.leftContractive (R : Type*) [SeminormedRing R] [IsUltrametricDist R] : Subring R where
  carrier := {a | ∀ x : R, ‖a * x‖ ≤ ‖x‖}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' ha hb x := by
    rw [add_mul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha x) (hb x))
  neg_mem' ha x := by simpa using ha x
  mul_mem' ha hb x := by
    rw [mul_assoc]
    exact (ha _).trans (hb x)

/-- An element `a` of an ultrametric seminormed ring lies in `Subring.leftContractive R` exactly
when `‖a * x‖ ≤ ‖x‖` for all `x`. -/
@[simp]
theorem Subring.mem_leftContractive {R : Type*} [SeminormedRing R] [IsUltrametricDist R] {a : R} :
    a ∈ Subring.leftContractive R ↔ ∀ x : R, ‖a * x‖ ≤ ‖x‖ :=
  Iff.rfl

/-- The elements of norm at most one of an ultrametric seminormed ring `R` lie in
`Subring.leftContractive R`. -/
theorem Subring.mem_leftContractive_of_norm_le_one {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] {a : R} (ha : ‖a‖ ≤ 1) : a ∈ Subring.leftContractive R :=
  Subring.mem_leftContractive.2 (TauCeti.norm_mul_le_of_norm_le_one_left ha)

/-- In an ultrametric seminormed ring with `‖1‖ = 1`, the elements by which left multiplication does
not increase norms are those of the closed unit ball. -/
theorem Subring.leftContractive_eq_unitClosedBall (R : Type*) [SeminormedRing R]
    [IsUltrametricDist R] [NormOneClass R] :
    Subring.leftContractive R = Subring.unitClosedBall R := by
  ext a
  rw [Subring.mem_unitClosedBall]
  exact ⟨fun ha ↦ by simpa using Subring.mem_leftContractive.1 ha 1,
    Subring.mem_leftContractive_of_norm_le_one⟩

namespace TauCeti

/-- Left multiplication by an element of the subring generated by elements of norm at most one of
an ultrametric seminormed ring does not increase norms, even if `‖1‖ ≠ 1`. -/
theorem norm_mul_le_of_mem_closure_left {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    {s : Set R} (hs : ∀ a ∈ s, ‖a‖ ≤ 1) {b : R} (hb : b ∈ Subring.closure s) (a : R) :
    ‖b * a‖ ≤ ‖a‖ :=
  have hle : Subring.closure s ≤ Subring.leftContractive R := Subring.closure_le.2 fun c hc ↦
    Subring.mem_leftContractive_of_norm_le_one (hs c hc)
  Subring.mem_leftContractive.1 (hle hb) a

/-- Right multiplication by an element of the subring generated by elements of norm at most one of
an ultrametric seminormed ring does not increase norms, even if `‖1‖ ≠ 1`. -/
theorem norm_mul_le_of_mem_closure_right {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    {s : Set R} (hs : ∀ a ∈ s, ‖a‖ ≤ 1) {b : R} (hb : b ∈ Subring.closure s) (a : R) :
    ‖a * b‖ ≤ ‖a‖ := by
  -- This is left multiplication by `b` in the opposite ring, which is ultrametric as well.
  have hs' : ∀ x ∈ MulOpposite.unop ⁻¹' s, ‖x‖ ≤ 1 := fun x hx ↦ by
    simpa only [MulOpposite.norm_unop] using hs x.unop hx
  have hb' : MulOpposite.op b ∈ Subring.closure (MulOpposite.unop ⁻¹' s) := by
    rwa [← Subring.op_closure, Subring.mem_op, MulOpposite.unop_op]
  simpa only [← MulOpposite.op_mul, MulOpposite.norm_op] using
    norm_mul_le_of_mem_closure_left hs' hb' (MulOpposite.op a)

/-- **Approximation of generators passes to the generated subring.** In an ultrametric seminormed
ring, let the elements of `s` have norm at most one, and let each of them be within `r ≥ 0` of an
element of a subring `T`. Then every element of the subring generated by `s` is within `r` of an
element of `T`. -/
theorem exists_mem_norm_sub_le_of_mem_closure {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    {s : Set R} {T : Subring R} {r : ℝ} (hs : ∀ a ∈ s, ‖a‖ ≤ 1) (hr : 0 ≤ r)
    (h : ∀ a ∈ s, ∃ c ∈ T, ‖a - c‖ ≤ r) {b : R} (hb : b ∈ Subring.closure s) :
    ∃ c ∈ T, ‖b - c‖ ≤ r := by
  -- The radius can be taken at most one, since zero is within one of every element of `s`.
  suffices hmin : ∃ c ∈ T, ‖b - c‖ ≤ min r 1 from
    hmin.imp fun _ hc ↦ ⟨hc.1, hc.2.trans (min_le_left r 1)⟩
  have h0 : 0 ≤ min r 1 := le_min hr zero_le_one
  induction hb using Subring.closure_induction with
  | mem b hb =>
    rcases le_total r 1 with hr1 | hr1
    · simpa only [min_eq_left hr1] using h b hb
    · exact ⟨0, zero_mem _, by simpa only [sub_zero, min_eq_right hr1] using hs b hb⟩
  | zero => exact ⟨0, zero_mem _, by simpa only [sub_zero, norm_zero] using h0⟩
  | one => exact ⟨1, one_mem _, by simpa only [sub_self, norm_zero] using h0⟩
  | add b b' _ _ hb hb' =>
    obtain ⟨⟨c, hc, hbc⟩, c', hc', hbc'⟩ := hb, hb'
    refine ⟨c + c', add_mem hc hc', ?_⟩
    rw [add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hbc hbc')
  | neg b _ hb =>
    obtain ⟨c, hc, hbc⟩ := hb
    exact ⟨-c, neg_mem hc, by rwa [← neg_sub', norm_neg]⟩
  | mul b b' hbs hbs' hb hb' =>
    obtain ⟨⟨c, hc, hbc⟩, c', hc', hbc'⟩ := hb, hb'
    refine ⟨c * c', mul_mem hc hc', ?_⟩
    have hsplit : b * b' - c * c' = b * (b' - c') + ((b - c) * b' - (b - c) * (b' - c')) := by
      simp only [mul_sub, sub_mul]
      abel
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le
      ((norm_mul_le_of_mem_closure_left hs hbs _).trans hbc') <|
      (IsUltrametricDist.norm_sub_le_max _ _).trans <| max_le
        ((norm_mul_le_of_mem_closure_right hs hbs' _).trans hbc) ?_
    exact (norm_mul_le_of_norm_le_one_right (hbc'.trans (min_le_right r 1)) _).trans hbc

end TauCeti

/-- The subring of scalars whose images under `place` lie in the closed unit ball. -/
def RingHom.integralScalarSubring {A : Type*} [Ring A] {K : Type*} [SeminormedRing K]
    [NormOneClass K] [IsUltrametricDist K] (place : A →+* K) : Subring A :=
  (Subring.unitClosedBall K).comap place

/-- Membership in the integral scalar subring means the image has norm at most one. -/
@[simp]
theorem RingHom.mem_integralScalarSubring {A : Type*} [Ring A] {K : Type*} [SeminormedRing K]
    [NormOneClass K] [IsUltrametricDist K] {place : A →+* K} {a : A} :
    a ∈ place.integralScalarSubring ↔ ‖place a‖ ≤ 1 :=
  Subring.mem_unitClosedBall

/-- If the seminorm of the target is power-multiplicative, every element of the source that is
integral over `ℤ` lies in the integral scalar subring. -/
theorem RingHom.mem_integralScalarSubring_of_isIntegral {A : Type*} [Ring A] {K : Type*}
    [SeminormedRing K] [NormOneClass K] [IsUltrametricDist K] (place : A →+* K)
    (hK : IsPowMul (‖·‖ : K → ℝ)) {a : A} (ha : _root_.IsIntegral ℤ a) :
    a ∈ place.integralScalarSubring :=
  mem_integralScalarSubring.mpr <|
    IsUltrametricDist.norm_le_one_of_isIntegral hK (ha.map place.toIntAlgHom)

namespace TauCeti

/-- For an ultrametric multiplicative norm and `0 < c`, `c ≠ 1`, if `‖π‖ ^ (d * e) = c⁻¹` and
the nonzero coefficients have `d`-th powers of their norms in `c ^ ℤ`, each term with `i < e`
is bounded by the sum over `j < e`. -/
theorem norm_mul_pow_le_norm_sum {L : Type*} [SeminormedRing L] [NormMulClass L]
    [NormOneClass L] [IsUltrametricDist L] {c : ℝ} (hc0 : 0 < c) (hc : c ≠ 1)
    {π : L} {d e : ℕ} (hπ : ‖π‖ ^ (d * e) = c⁻¹) {b : ℕ → L}
    (hb : ∀ j < e, b j = 0 ∨ ∃ k : ℤ, ‖b j‖ ^ d = c ^ k) {i : ℕ} (hi : i < e) :
    ‖b i * π ^ i‖ ≤ ‖∑ j ∈ Finset.range e, b j * π ^ j‖ := by
  classical
  by_cases h : b i * π ^ i = 0
  · simp [h]
  have hi' : i ∈ {j ∈ Finset.range e | b j * π ^ j ≠ 0} :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩
  rw [← Finset.sum_filter_ne_zero, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi'⟩
    (pairwise_norm_mul_pow_ne hc0 hc hπ fun j hj ↦ ?_)]
  · exact Finset.le_sup' (fun j ↦ ‖b j * π ^ j‖) hi'
  obtain ⟨hj, hj0⟩ := Finset.mem_filter.1 hj
  have hj' := Finset.mem_range.1 hj
  exact ⟨hj', (hb j hj').resolve_left fun h0 ↦ hj0 (by rw [h0, zero_mul])⟩

/-- An element strictly smaller than one does not change the norm of one when subtracted. -/
@[simp]
theorem norm_one_sub_of_norm_lt_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    [IsUltrametricDist R] {x : R} (hx : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
  · simp [hx.le]
  · exact ne_of_gt (by simpa using hx)

/-- In an ultrametric seminormed ring, multiplication by a perturbation `1 + a` of one with
`‖a‖ < 1` preserves norms. -/
@[simp]
theorem norm_one_add_mul_of_norm_lt_one {A : Type*} [SeminormedRing A] [IsUltrametricDist A]
    {a : A} (ha : ‖a‖ < 1) (x : A) : ‖(1 + a) * x‖ = ‖x‖ := by
  rw [add_mul, one_mul]
  have hax : ‖a * x‖ ≤ ‖a‖ * ‖x‖ := norm_mul_le _ _
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · have h0 : ‖a * x‖ = 0 := le_antisymm (by simpa [← hx] using hax) (norm_nonneg _)
    rw [← hx]
    refine le_antisymm ?_ (norm_nonneg _)
    simpa [← hx, h0] using IsUltrametricDist.norm_add_le_max x (a * x)
  · have hlt : ‖a * x‖ < ‖x‖ := hax.trans_lt (by simpa using mul_lt_mul_of_pos_right ha hx)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]

/-- If `‖2‖ = 1` and `‖q‖ < 1`, then `1 + q ^ m` has norm one for every `m`: for `m = 0` it is
`2`, and for `m ≠ 0` the power `q ^ m` is strictly smaller than one. -/
theorem norm_one_add_pow_eq_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    [IsUltrametricDist R] {q : R} (h₂ : ‖(2 : R)‖ = 1) (hq : ‖q‖ < 1) (m : ℕ) :
    ‖1 + q ^ m‖ = 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa only [pow_zero, one_add_one_eq_two] using h₂
  · simpa using norm_one_add_mul_of_norm_lt_one (norm_pow_lt_one hq hm) (1 : R)

/-- An element at distance less than one from one has norm one. -/
theorem norm_eq_one_of_norm_one_sub_lt_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    [IsUltrametricDist R] {x : R} (hx : ‖1 - x‖ < 1) : ‖x‖ = 1 := by
  simpa using norm_one_sub_of_norm_lt_one hx

/-- Subtracting an element whose norm is not one from one gives norm at least one. -/
theorem one_le_norm_one_sub_of_norm_ne_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    [IsUltrametricDist R] {x : R} (hx : ‖x‖ ≠ 1) : 1 ≤ ‖1 - x‖ := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hx.symm)]
  simp

/-- If `‖q‖ < 1` and `n < k`, then `1 + (q ^ k)⁻¹ * q ^ n` has norm at least one: for `q ≠ 0`
the second summand has norm `‖q‖ ^ n / ‖q‖ ^ k > 1`, and for `q = 0` it vanishes. -/
theorem one_le_norm_one_add_inv_pow_mul_pow {K : Type*} [NormedDivisionRing K]
    [IsUltrametricDist K] {q : K} (hq : ‖q‖ < 1) {n k : ℕ} (hnk : n < k) :
    1 ≤ ‖1 + (q ^ k)⁻¹ * q ^ n‖ := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · simp [zero_pow (Nat.ne_zero_of_lt hnk)]
  refine sub_neg_eq_add (1 : K) _ ▸ one_le_norm_one_sub_of_norm_ne_one ?_
  rw [norm_neg, norm_mul, norm_inv, norm_pow, norm_pow, inv_mul_eq_div]
  exact ((one_lt_div (by positivity)).2
    (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq₀) hq hnk)).ne'

/-- Dividing by a power of `1 - w` with `‖w‖ < 1` does not change norms in an ultrametric normed
division ring. -/
theorem norm_div_one_sub_pow {K : Type*} [NormedDivisionRing K] [IsUltrametricDist K] (z : K)
    {w : K} (hw : ‖w‖ < 1) (k : ℕ) : ‖z / (1 - w) ^ k‖ = ‖z‖ := by
  rw [norm_div, norm_pow, norm_one_sub_of_norm_lt_one hw, one_pow, div_one]

/-- The map `t ↦ t / (1 - t)³` is `1`-Lipschitz on the open unit ball of an ultrametric field. -/
theorem norm_div_one_sub_cube_sub_div_one_sub_cube_le {K : Type*} [NormedField K]
    [IsUltrametricDist K] {t t' : K} (ht : ‖t‖ < 1) (ht' : ‖t'‖ < 1) :
    ‖t / (1 - t) ^ 3 - t' / (1 - t') ^ 3‖ ≤ ‖t - t'‖ := by
  have h₁ : 1 - t ≠ 0 := norm_ne_zero_iff.mp (by simp [ht])
  have h₂ : 1 - t' ≠ 0 := norm_ne_zero_iff.mp (by simp [ht'])
  have e : t / (1 - t) ^ 3 - t' / (1 - t') ^ 3 =
      (t - t') * (1 - t * t' - t * t' - t * t' + t * t' * (t + t')) /
        ((1 - t) ^ 3 * (1 - t') ^ 3) := by
    field_simp
    ring
  have hP : 1 - t * t' - t * t' - t * t' + t * t' * (t + t') ∈ Subring.unitClosedBall K := by
    have h₃ : t ∈ Subring.unitClosedBall K := Subring.mem_unitClosedBall.mpr ht.le
    have h₄ : t' ∈ Subring.unitClosedBall K := Subring.mem_unitClosedBall.mpr ht'.le
    apply_rules [add_mem, sub_mem, mul_mem, one_mem]
  rw [e, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_one_sub_of_norm_lt_one ht,
    norm_one_sub_of_norm_lt_one ht', one_pow, mul_one, div_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (Subring.mem_unitClosedBall.mp hP)

/-- On the open unit ball of an ultrametric field, the map `t ↦ t² / (1 - t)³` is Lipschitz with
constant `max ‖t‖ ‖t'‖` between `t` and `t'`, so it contracts near zero. -/
theorem norm_sq_div_one_sub_cube_sub_sq_div_one_sub_cube_le_max_mul {K : Type*} [NormedField K]
    [IsUltrametricDist K] {t t' : K} (ht : ‖t‖ < 1) (ht' : ‖t'‖ < 1) :
    ‖t ^ 2 / (1 - t) ^ 3 - t' ^ 2 / (1 - t') ^ 3‖ ≤ max ‖t‖ ‖t'‖ * ‖t - t'‖ := by
  have h₁ : 1 - t ≠ 0 := norm_ne_zero_iff.mp (by simp [ht])
  have h₂ : 1 - t' ≠ 0 := norm_ne_zero_iff.mp (by simp [ht'])
  set A := 1 - t' - t' - t' + t * t' ^ 2
  have e : t ^ 2 / (1 - t) ^ 3 - t' ^ 2 / (1 - t') ^ 3 =
      (t - t') * (t * A + t') / ((1 - t) ^ 3 * (1 - t') ^ 3) := by
    field_simp
    ring
  have hA : ‖A‖ ≤ 1 := by
    have h₃ : t ∈ Subring.unitClosedBall K := Subring.mem_unitClosedBall.mpr ht.le
    have h₄ : t' ∈ Subring.unitClosedBall K := Subring.mem_unitClosedBall.mpr ht'.le
    refine Subring.mem_unitClosedBall.mp ?_
    apply_rules [add_mem, sub_mem, mul_mem, pow_mem, one_mem]
  have hQ : ‖t * A + t'‖ ≤ max ‖t‖ ‖t'‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ le_rfl)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hA
  rw [e, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_one_sub_of_norm_lt_one ht,
    norm_one_sub_of_norm_lt_one ht', one_pow, mul_one, div_one, mul_comm]
  exact mul_le_mul_of_nonneg_right hQ (norm_nonneg _)

/-- A one-sided series `∑_{n ≥ 1} f(qⁿ w)` with values in an ultrametric group, whose terms are
bounded by their arguments, has norm at most `‖q w‖` when `‖q‖ ≤ 1` and `‖q w‖ < 1`. -/
theorem norm_tsum_le_norm_mul {R E : Type*} [SeminormedRing R]
    [SeminormedAddCommGroup E] [IsUltrametricDist E] (f : R → E)
    (hf : ∀ w : R, ‖w‖ < 1 → ‖f w‖ ≤ ‖w‖) {q w : R} (hq : ‖q‖ ≤ 1) (hw : ‖q * w‖ < 1) :
    ‖∑' n : ℕ, f (q ^ (n + 1) * w)‖ ≤ ‖q * w‖ := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n ↦ ?_
  have h : ‖q ^ (n + 1) * w‖ ≤ ‖q * w‖ := by
    simpa only [pow_one] using norm_pow_mul_le_norm_pow_mul hq w (Nat.le_add_left 1 n)
  exact (hf _ (h.trans_lt hw)).trans h

/-- Two convergent one-sided series `∑_{n ≥ 1} f(qⁿ w)` and `∑_{n ≥ 1} f(qⁿ w')` with values in
an ultrametric group, whose terms are `1`-Lipschitz on the open unit ball, differ by at most
`‖q (w - w')‖` when `‖q‖ ≤ 1` and `‖q w‖, ‖q w'‖ < 1`. -/
theorem norm_tsum_sub_tsum_le_norm_mul {R E : Type*} [SeminormedRing R]
    [NormedAddCommGroup E] [IsUltrametricDist E] (f : R → E)
    (hf : ∀ t t' : R, ‖t‖ < 1 → ‖t'‖ < 1 → ‖f t - f t'‖ ≤ ‖t - t'‖) {q w w' : R}
    (hq : ‖q‖ ≤ 1) (hw : ‖q * w‖ < 1) (hw' : ‖q * w'‖ < 1)
    (hs : Summable fun n : ℕ ↦ f (q ^ (n + 1) * w))
    (hs' : Summable fun n : ℕ ↦ f (q ^ (n + 1) * w')) :
    ‖∑' n : ℕ, f (q ^ (n + 1) * w) - ∑' n : ℕ, f (q ^ (n + 1) * w')‖ ≤ ‖q * (w - w')‖ := by
  rw [← hs.tsum_sub hs']
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n ↦ ?_
  have h (x : R) : ‖q ^ (n + 1) * x‖ ≤ ‖q * x‖ := by
    simpa only [pow_one] using norm_pow_mul_le_norm_pow_mul hq x (Nat.le_add_left 1 n)
  refine (hf _ _ ((h w).trans_lt hw) ((h w').trans_lt hw')).trans ?_
  rw [← mul_sub]
  exact h _

/-- A one-sided series `∑_{n ≥ 1} f(qⁿ u)` at `u` and one `∑_{n ≥ 1} g(qⁿ u⁻¹)` at `u⁻¹`, with
values in an ultrametric group, together depend on `u` in a `‖q‖`-Lipschitz way on the unit
circle when their terms are `1`-Lipschitz on the open unit ball and `‖q‖ < 1`. Only the values
need to be ultrametric. -/
theorem norm_tsum_sub_tsum_add_tsum_sub_tsum_le {K E : Type*} [NormedField K]
    [NormedAddCommGroup E] [IsUltrametricDist E] {q u u' : K} (hq : ‖q‖ < 1) (hu : ‖u‖ = 1)
    (hu' : ‖u'‖ = 1) (f g : K → E) (hf : ∀ t t' : K, ‖t‖ < 1 → ‖t'‖ < 1 → ‖f t - f t'‖ ≤ ‖t - t'‖)
    (hg : ∀ t t' : K, ‖t‖ < 1 → ‖t'‖ < 1 → ‖g t - g t'‖ ≤ ‖t - t'‖)
    (hfs : Summable fun n : ℕ ↦ f (q ^ (n + 1) * u))
    (hfs' : Summable fun n : ℕ ↦ f (q ^ (n + 1) * u'))
    (hgs : Summable fun n : ℕ ↦ g (q ^ (n + 1) * u⁻¹))
    (hgs' : Summable fun n : ℕ ↦ g (q ^ (n + 1) * u'⁻¹)) :
    ‖(∑' n : ℕ, f (q ^ (n + 1) * u) - ∑' n : ℕ, f (q ^ (n + 1) * u')) +
        (∑' n : ℕ, g (q ^ (n + 1) * u⁻¹) - ∑' n : ℕ, g (q ^ (n + 1) * u'⁻¹))‖ ≤
      ‖q‖ * ‖u - u'‖ := by
  have hqw (w : K) (hw : ‖w‖ = 1) : ‖q * w‖ < 1 := by rwa [norm_mul, hw, mul_one]
  have hinv : ‖q * (u⁻¹ - u'⁻¹)‖ = ‖q‖ * ‖u - u'‖ := by
    have h₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    have h₀' : u' ≠ 0 := norm_ne_zero_iff.mp (by rw [hu']; exact one_ne_zero)
    rw [norm_mul, ← dist_eq_norm, dist_inv_inv₀ h₀ h₀', hu, hu', mul_one, div_one, dist_eq_norm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [← norm_mul]
    exact norm_tsum_sub_tsum_le_norm_mul f hf hq.le (hqw _ hu) (hqw _ hu') hfs hfs'
  · rw [← hinv]
    exact norm_tsum_sub_tsum_le_norm_mul g hg hq.le (hqw _ (by rw [norm_inv, hu, inv_one]))
      (hqw _ (by rw [norm_inv, hu', inv_one])) hgs hgs'

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- A difference of the form `(t - t') P / ((1 - t)ᵏ (1 - t')ᵏ)` with `‖t‖, ‖t'‖ < 1` and
`‖P‖ ≤ 1` has norm at most `‖t - t'‖`. -/
theorem norm_sub_le_of_eq_mul_div {t t' a a' P : K} (ht : ‖t‖ < 1) (ht' : ‖t'‖ < 1)
    {k : ℕ} (h : a - a' = (t - t') * P / ((1 - t) ^ k * (1 - t') ^ k)) (hP : ‖P‖ ≤ 1) :
    ‖a - a'‖ ≤ ‖t - t'‖ := by
  rw [h, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_one_sub_of_norm_lt_one ht,
    norm_one_sub_of_norm_lt_one ht', one_pow, mul_one, div_one]
  exact mul_le_of_le_one_right (norm_nonneg _) hP

/-- The map `t ↦ t / (1 - t)²` is `1`-Lipschitz on the open unit ball of an ultrametric
field. -/
theorem norm_div_one_sub_sq_sub_div_one_sub_sq_le {t t' : K} (ht : ‖t‖ < 1) (ht' : ‖t'‖ < 1) :
    ‖t / (1 - t) ^ 2 - t' / (1 - t') ^ 2‖ ≤ ‖t - t'‖ := by
  have h₁ : 1 - t ≠ 0 := norm_ne_zero_iff.mp (by simp [ht])
  have h₂ : 1 - t' ≠ 0 := norm_ne_zero_iff.mp (by simp [ht'])
  refine norm_sub_le_of_eq_mul_div ht ht' (P := 1 - t * t') (k := 2) (by field_simp; ring)
    (Subring.mem_unitClosedBall.mp ?_)
  have h₃ : t ∈ Subring.unitClosedBall K := Subring.mem_unitClosedBall.mpr ht.le
  have h₄ : t' ∈ Subring.unitClosedBall K := Subring.mem_unitClosedBall.mpr ht'.le
  apply_rules [sub_mem, mul_mem, one_mem]

/-- The map `v ↦ (1 - v)³ / v` is `1`-Lipschitz on the unit circle of an ultrametric field. -/
theorem norm_one_sub_cube_div_sub_one_sub_cube_div_le {v w : K} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖(1 - v) ^ 3 / v - (1 - w) ^ 3 / w‖ ≤ ‖v - w‖ := by
  have h₀ : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have h₀' : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have e : (1 - v) ^ 3 / v - (1 - w) ^ 3 / w =
      (w - v) * (1 - v * w - v * w - v * w + v * w * (v + w)) / (v * w) := by
    field_simp
    ring
  have h₃ : v ∈ Subring.unitClosedBall K := Subring.mem_unitClosedBall.mpr hv.le
  have h₄ : w ∈ Subring.unitClosedBall K := Subring.mem_unitClosedBall.mpr hw.le
  have hP : 1 - v * w - v * w - v * w + v * w * (v + w) ∈ Subring.unitClosedBall K := by
    apply_rules [add_mem, sub_mem, mul_mem, one_mem]
  rw [e, norm_div, norm_mul, norm_mul, hv, hw, mul_one, div_one, norm_sub_rev]
  exact mul_le_of_le_one_right (norm_nonneg _) (Subring.mem_unitClosedBall.mp hP)

end Field

/-- In an ultrametric seminormed ring, if `a` and `b` are within `B ≤ 1` of `1`, so is `a * b`. -/
theorem norm_mul_sub_one_le {R : Type*} [SeminormedRing R] [IsUltrametricDist R] {a b : R}
    {B : ℝ} (hB : B ≤ 1) (ha : ‖a - 1‖ ≤ B) (hb : ‖b - 1‖ ≤ B) : ‖a * b - 1‖ ≤ B := by
  calc ‖a * b - 1‖ = ‖(a - 1) * (b - 1) + (a - 1) + (b - 1)‖ := by
        congr 1
        simp only [mul_sub, sub_mul, mul_one, one_mul]
        abel
    _ ≤ max (max ‖(a - 1) * (b - 1)‖ ‖a - 1‖) ‖b - 1‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (IsUltrametricDist.norm_add_le_max _ _) le_rfl)
    _ ≤ B := max_le (max_le ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hb.trans hB)).trans ha)) ha) hb

/-- In an ultrametric seminormed ring, if `a` and `b` are both strictly within `ε ≤ 1` of `1`,
so is `a * b`. -/
theorem norm_mul_sub_one_lt {R : Type*} [SeminormedRing R] [IsUltrametricDist R] {a b : R}
    {ε : ℝ} (hε : ε ≤ 1) (ha : ‖a - 1‖ < ε) (hb : ‖b - 1‖ < ε) : ‖a * b - 1‖ < ε :=
  (norm_mul_sub_one_le ((max_le ha.le hb.le).trans hε) (le_max_left _ _)
    (le_max_right _ _)).trans_lt (max_lt ha hb)

/-- Units at distance less than `r` from one form a subgroup for `0 < r ≤ 1`. -/
def unitsBallSubgroup (K : Type*) [SeminormedRing K] [IsUltrametricDist K]
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) : Subgroup Kˣ where
  carrier := {u | ‖(u : K) - 1‖ < r}
  mul_mem' {u v} hu hv := by simpa using norm_mul_sub_one_lt hr₁ hu hv
  one_mem' := by simpa using hr₀
  inv_mem' {u} hu := by
    have he := norm_one_add_mul_of_norm_lt_one (hu.trans_le hr₁) ((↑u⁻¹ : K) - 1)
    simp only [add_comm 1 ((u : K) - 1), sub_add_cancel, mul_sub, Units.mul_inv, mul_one] at he
    exact he.symm.trans_lt ((norm_sub_rev _ _).trans_lt hu)

/-- Membership in the unit ball subgroup is the strict distance bound at one. -/
@[simp]
theorem mem_unitsBallSubgroup {K : Type*} [SeminormedRing K] [IsUltrametricDist K]
    {r : ℝ} {hr₀ : 0 < r} {hr₁ : r ≤ 1} {u : Kˣ} :
    u ∈ unitsBallSubgroup K hr₀ hr₁ ↔ ‖(u : K) - 1‖ < r :=
  Iff.rfl

/-- Ring automorphisms that preserve the leading term of every nonzero element. -/
def wildAutomorphisms (C : Type*) [NormedRing C] [IsUltrametricDist C] :
    Subgroup (C ≃+* C) where
  carrier := {b | ∀ y : C, y ≠ 0 → ‖b y - y‖ < ‖y‖}
  one_mem' := by
    intro y hy
    rw [RingAut.one_apply, sub_self, norm_zero]
    exact norm_pos_iff.mpr hy
  mul_mem' := by
    intro b c hb hc y hy
    rw [RingAut.mul_apply, ← dist_eq_norm]
    have hcy := hc y hy
    have he := AddMonoidHomClass.norm_apply_of_norm_sub_lt c hc y
    refine (dist_triangle_max (b (c y)) (c y) y).trans_lt ?_
    rw [max_lt_iff, dist_eq_norm, dist_eq_norm]
    refine ⟨?_, hcy⟩
    rw [← he]
    exact hb _ (c.map_ne_zero_iff.mpr hy)
  inv_mem' := by
    intro b hb y hy
    rw [RingAut.inv_apply]
    have hby := hb (b.symm y) (b.symm.map_ne_zero_iff.mpr hy)
    rw [RingEquiv.apply_symm_apply] at hby
    have he := AddMonoidHomClass.norm_apply_of_norm_sub_lt b hb (b.symm y)
    rw [RingEquiv.apply_symm_apply] at he
    rw [norm_sub_rev, he]
    exact hby

/-- The leading-term criterion for membership in the wild subgroup. -/
@[simp]
theorem mem_wildAutomorphisms_iff {C : Type*} [NormedRing C] [IsUltrametricDist C]
    {b : C ≃+* C} : b ∈ wildAutomorphisms C ↔ ∀ y : C, y ≠ 0 → ‖b y - y‖ < ‖y‖ :=
  Iff.rfl

/-- A wild automorphism preserves the norm of every element. -/
theorem norm_apply_of_mem_wildAutomorphisms {C : Type*} [NormedRing C] [IsUltrametricDist C]
    {b : C ≃+* C} (hb : b ∈ wildAutomorphisms C) (y : C) : ‖b y‖ = ‖y‖ :=
  AddMonoidHomClass.norm_apply_of_norm_sub_lt b (mem_wildAutomorphisms_iff.mp hb) y

/-- A wild automorphism of an ultrametric normed ring is an isometry. -/
theorem isometry_of_mem_wildAutomorphisms {C : Type*} [NormedRing C] [IsUltrametricDist C]
    {b : C ≃+* C} (hb : b ∈ wildAutomorphisms C) : Isometry b := by
  apply AddMonoidHomClass.isometry_of_norm
  exact norm_apply_of_mem_wildAutomorphisms hb

/-- The ratio criterion for membership in the wild subgroup. -/
theorem mem_wildAutomorphisms_iff_norm_div_sub_one_lt_one {C : Type*} [NormedDivisionRing C]
    [IsUltrametricDist C] {b : C ≃+* C} :
    b ∈ wildAutomorphisms C ↔ ∀ y : C, y ≠ 0 → ‖b y / y - 1‖ < 1 := by
  rw [mem_wildAutomorphisms_iff]
  refine forall_congr' fun y ↦ imp_congr_right fun hy ↦ ?_
  rw [div_sub_one hy, norm_div, div_lt_one (norm_pos_iff.mpr hy)]

/-- In an ultrametric seminormed ring, the operation `a ⊕ b = a + b + a b` of the multiplicative
formal group law keeps the closed ball of radius `ε ≤ 1` about `0`, since
`a ⊕ b = (1 + a) (1 + b) - 1`. For `ε = 1` this ball need not be a group: `-1` has no inverse. -/
theorem norm_add_add_mul_le {R : Type*} [SeminormedRing R] [IsUltrametricDist R] {a b : R}
    {ε : ℝ} (hε : ε ≤ 1) (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) : ‖a + b + a * b‖ ≤ ε := by
  have h := norm_mul_sub_one_le hε (a := 1 + a) (b := 1 + b) (by simpa using ha)
    (by simpa using hb)
  convert h using 2
  simp only [add_mul, mul_add, one_mul, mul_one]
  abel

/-- In an ultrametric normed division ring, an element `x` within distance less than one of `1`
has an inverse at the same distance from `1`: `‖x⁻¹ - 1‖ = ‖x - 1‖`. Unlike the Neumann estimate
`TauCeti.norm_inverse_one_sub_sub_one`, this needs no convergent geometric series, so it applies
over incomplete fields such as an algebraic closure of `ℚ_[p]`. -/
theorem norm_inv_sub_one_eq {K : Type*} [NormedDivisionRing K] [IsUltrametricDist K] {x : K}
    (hx : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ = ‖x - 1‖ :=
  norm_inv_sub_one_eq_of_norm_eq_one
    (norm_eq_one_of_norm_one_sub_lt_one ((norm_sub_rev _ _).trans_lt hx))

/-- In an ultrametric normed division ring, the region `1 ≤ ‖x - 1‖`, the complement of the open
unit ball about `1`, is stable under inversion. -/
theorem one_le_norm_inv_sub_one {K : Type*} [NormedDivisionRing K] [IsUltrametricDist K] {x : K}
    (hx : 1 ≤ ‖x - 1‖) : 1 ≤ ‖x⁻¹ - 1‖ := by
  by_contra! h
  have heq := norm_inv_sub_one_eq h
  rw [inv_inv] at heq
  exact (heq.trans_lt h).not_ge hx

/-- In an ultrametric seminormed ring, a power of an element `x` of norm at most
one is no farther from `1` than `x` is: `‖x ^ n - 1‖ ≤ ‖x - 1‖`. -/
theorem norm_pow_sub_one_le_norm_sub_one {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    {x : R} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖x ^ (n + 1) - 1‖ = ‖x * (x ^ n - 1) + (x - 1)‖ := by
          rw [mul_sub, mul_one, pow_succ', sub_add_sub_cancel]
      _ ≤ max ‖x * (x ^ n - 1)‖ ‖x - 1‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ‖x - 1‖ := max_le ((norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hx).trans ih)) le_rfl

/-- In an ultrametric seminormed ring with `‖1‖ = 1`, powers of a principal unit are principal
units: `‖x - 1‖ < 1` implies `‖x ^ n - 1‖ < 1`. -/
theorem norm_pow_sub_one_lt_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    [IsUltrametricDist R] {x : R} (hx : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ < 1 :=
  (norm_pow_sub_one_le_norm_sub_one
    (norm_eq_one_of_norm_one_sub_lt_one (by rwa [norm_sub_rev])).le n).trans_lt hx

/-- In an ultrametric ring with a multiplicative norm, if `‖x - 1‖ < ‖n‖`, then raising `x` to
the `n`-th power multiplies its distance from `1` by `‖n‖`: `‖x ^ n - 1‖ = ‖n‖ ‖x - 1‖`. This is
the norm form of `Valuation.map_one_add_pow_sub_one_of_lt`. -/
theorem norm_pow_sub_one_eq_norm_natCast_mul_norm_sub_one {R : Type*} [SeminormedRing R]
    [NormMulClass R] [IsUltrametricDist R] {x : R} {n : ℕ} (hx : ‖x - 1‖ < ‖(n : R)‖) :
    ‖x ^ n - 1‖ = ‖(n : R)‖ * ‖x - 1‖ := by
  -- `x ^ n - 1 = (n + ∑ i < n, (x ^ i - 1)) (x - 1)`, and the first factor has norm `‖n‖`.
  have hn1 : ‖(n : R)‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_intCast_le_norm_one (R := R) n).trans norm_one_le_one
  have hx1 : ‖x‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (x - 1) 1).trans
      (max_le (hx.le.trans hn1) norm_one_le_one)
  have hsum : ‖∑ i ∈ Finset.range n, (x ^ i - 1)‖ < ‖(n : R)‖ :=
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦
      norm_pow_sub_one_le_norm_sub_one hx1 i).trans_lt hx
  have hgeom : ∑ i ∈ Finset.range n, x ^ i = n + ∑ i ∈ Finset.range n, (x ^ i - 1) := by
    simp [Finset.sum_sub_distrib]
  rw [← geom_sum_mul, norm_mul, hgeom, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    hsum.ne', max_eq_left hsum.le]

/-- In an ultrametric ring with a multiplicative norm, raising a principal unit to a power `n`
with `‖n‖ = 1` preserves its distance from `1`: `‖x - 1‖ < 1` implies `‖x ^ n - 1‖ = ‖x - 1‖`.
Over `ℚ_[p]` this is the case of `n` prime to `p`. -/
theorem norm_pow_sub_one_eq_norm_sub_one {R : Type*} [SeminormedRing R] [NormMulClass R]
    [IsUltrametricDist R] {x : R} (hx : ‖x - 1‖ < 1) {n : ℕ}
    (hn : ‖(n : R)‖ = 1) : ‖x ^ n - 1‖ = ‖x - 1‖ := by
  rw [norm_pow_sub_one_eq_norm_natCast_mul_norm_sub_one (hx.trans_eq hn.symm), hn, one_mul]

/-- In an ultrametric seminormed ring with `‖1‖ = 1`, if `‖a‖ = 1` and `‖a - b‖ < ‖b - 1‖`, then
`‖b‖ = 1`. -/
theorem norm_eq_one_of_norm_sub_lt_norm_sub_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    [IsUltrametricDist R] {a b : R} (ha : ‖a‖ = 1) (hab : ‖a - b‖ < ‖b - 1‖) : ‖b‖ = 1 := by
  have hab_lt : ‖a - b‖ < max ‖b‖ 1 :=
    hab.trans_le (by simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max b (-1))
  simpa [norm_neg, ha] using
    (IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := a) (y := -b)
      (by simpa [sub_eq_add_neg, ha, max_comm] using hab_lt)).symm

/-- In an ultrametric seminormed ring, if `‖a‖ ≤ 1` and both `‖a - b‖` and `‖c - 1‖` are strictly
smaller than `‖b - 1‖`, then `‖1 - a * c‖ = ‖b - 1‖`. -/
theorem norm_one_sub_mul_eq {R : Type*} [SeminormedRing R] [IsUltrametricDist R] {a b c : R}
    (ha : ‖a‖ ≤ 1) (hab : ‖a - b‖ < ‖b - 1‖) (hc : ‖c - 1‖ < ‖b - 1‖) :
    ‖1 - a * c‖ = ‖b - 1‖ := by
  have herr : ‖a * (c - 1) + (a - b)‖ < ‖b - 1‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hab)
    exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hc)
  have hsplit : a * c - 1 = (a * (c - 1) + (a - b)) + (b - 1) := by
    rw [mul_sub, mul_one, add_assoc, sub_add_sub_cancel, sub_add_sub_cancel]
  rw [norm_sub_rev, hsplit]
  exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm herr.ne).trans (max_eq_right herr.le)

/-- In an ultrametric seminormed commutative ring, a finite product of elements within `B ≤ 1` of
`1` is again within `B` of `1` (for `0 ≤ B`). -/
theorem norm_prod_sub_one_le {ι R : Type*} [SeminormedCommRing R] [IsUltrametricDist R]
    (s : Finset ι) (f : ι → R) {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hf : ∀ i ∈ s, ‖f i - 1‖ ≤ B) : ‖∏ i ∈ s, f i - 1‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact norm_mul_sub_one_le hB1 (hf j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- In an ultrametric seminormed commutative ring, a finite product of elements each strictly within
`ε ≤ 1` of `1` is again strictly within `ε` of `1` (for `0 < ε`). -/
theorem norm_prod_sub_one_lt {ι R : Type*} [SeminormedCommRing R] [IsUltrametricDist R]
    (s : Finset ι) (f : ι → R) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1)
    (hf : ∀ i ∈ s, ‖f i - 1‖ < ε) : ‖∏ i ∈ s, f i - 1‖ < ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact norm_mul_sub_one_lt hε (hf j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Weighted perturbation bound for finite products in an ultrametric ring.** If two finite
families satisfy `‖f i‖ ≤ M i`, `‖g i‖ ≤ M i`, and `‖f i - g i‖ ≤ δ * M i` for every `i ∈ s`
with `0 ≤ δ`, then their products satisfy `‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ δ * ∏ i ∈ s, M i`. -/
theorem norm_prod_sub_prod_le_mul_prod {ι R : Type*} [SeminormedCommRing R]
    [IsUltrametricDist R] {s : Finset ι} {f g : ι → R} {M : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M i) (hg : ∀ i ∈ s, ‖g i‖ ≤ M i)
    (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ δ * M i) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ δ * ∏ i ∈ s, M i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hfg a (by simp)
    have hmem : ∀ i ∈ s, i ∈ insert a s := fun i hi ↦ Finset.mem_insert_of_mem hi
    have hprod : ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, M i :=
      (Finset.norm_prod_le' s hs f).trans
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ hf i (hmem i hi))
    have htail := ih (fun i hi ↦ hf i (hmem i hi)) (fun i hi ↦ hg i (hmem i hi))
      (fun i hi ↦ hfg i (hmem i hi))
    have hMa : 0 ≤ M a := (norm_nonneg (g a)).trans (hg a (Finset.mem_insert_self a s))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    calc ‖f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i‖ =
          ‖(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ := by
            congr 1
            ring
      _ ≤ max (‖f a - g a‖ * ‖∏ i ∈ s, f i‖)
          (‖g a‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖) :=
        (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le_max (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ max ((δ * M a) * ∏ i ∈ s, M i) (M a * (δ * ∏ i ∈ s, M i)) :=
        max_le_max
          (mul_le_mul (hfg a (Finset.mem_insert_self a s)) hprod (norm_nonneg _)
            (mul_nonneg hδ hMa))
          (mul_le_mul (hg a (Finset.mem_insert_self a s)) htail (norm_nonneg _) hMa)
      _ = δ * (M a * ∏ i ∈ s, M i) := by
        rw [mul_assoc, mul_left_comm (M a) δ, max_self]

/-- If two finite families are bounded by `M` and differ by at most `ε` in each coordinate (with
`0 ≤ ε`), their products differ by at most `ε * M ^ (s.card - 1)`. The exponent uses natural
subtraction, so the statement includes the empty product and `M = 0`. -/
theorem norm_prod_sub_prod_le {ι R : Type*} [SeminormedCommRing R]
    [IsUltrametricDist R] {s : Finset ι} {f g : ι → R} {M ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M)
    (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ε * M ^ (s.card - 1) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [hε]
  have ⟨i₀, hi₀⟩ := hs
  have hM0 : 0 ≤ M := (norm_nonneg (f i₀)).trans (hf i₀ hi₀)
  rcases eq_or_lt_of_le hM0 with rfl | hM
  · by_cases hcard : s.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      simpa using hfg a (Finset.mem_singleton_self a)
    · have hpos : 0 < s.card := Finset.card_pos.mpr hs
      have hcard2 : s.card - 1 ≠ 0 := by omega
      have hprod_le (h : ι → R) (hh : ∀ i ∈ s, ‖h i‖ ≤ 0) : ‖∏ i ∈ s, h i‖ ≤ 0 :=
        calc ‖∏ i ∈ s, h i‖ ≤ ∏ i ∈ s, ‖h i‖ := Finset.norm_prod_le' s hs h
          _ ≤ ∏ _i ∈ s, (0 : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hh
          _ = 0 := by simp [hs.ne_empty]
      have hsub : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ 0 :=
        (norm_sub_le _ _).trans (add_nonpos (hprod_le f hf) (hprod_le g hg))
      simpa [zero_pow hcard2] using hsub
  · have h := norm_prod_sub_prod_le_mul_prod (s := s) (f := f) (g := g) (M := fun _ ↦ M)
      (div_nonneg hε hM0) hf hg fun i hi ↦ by
        simpa only [div_mul_cancel₀ _ hM.ne'] using hfg i hi
    have hcard : s.card - 1 + 1 = s.card := Nat.sub_add_cancel (Finset.card_pos.mpr hs)
    rw [Finset.prod_const, ← hcard, pow_succ', ← mul_assoc, div_mul_cancel₀ _ hM.ne'] at h
    exact h

/-- **Ultrametric perturbation bound for powers.** If `‖x‖ ≤ r`, `‖y‖ ≤ r`, and `‖x - y‖ ≤ δ * r`
with `0 ≤ δ`, then `‖x ^ m - y ^ m‖ ≤ δ * r ^ m` for every `m : ℕ`. -/
theorem norm_pow_sub_pow_le_mul_pow {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    {x y : R} {r δ : ℝ} (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hxy : ‖x - y‖ ≤ δ * r) (m : ℕ) :
    ‖x ^ m - y ^ m‖ ≤ δ * r ^ m := by
  have hr : 0 ≤ r := (norm_nonneg x).trans hx
  induction m with
  | zero => simpa
  | succ m ih =>
    calc
      ‖x ^ (m + 1) - y ^ (m + 1)‖ = ‖x * (x ^ m - y ^ m) + (x - y) * y ^ m‖ := by
        rw [pow_succ', pow_succ', mul_sub, sub_mul, sub_add_sub_cancel]
      _ ≤ max (‖x‖ * ‖x ^ m - y ^ m‖) (‖x - y‖ * ‖y‖ ^ m) :=
        (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le_max (norm_mul_le _ _) (norm_mul_pow_le _ _ _))
      _ ≤ δ * r ^ (m + 1) := by
        rw [max_le_iff, pow_succ]
        constructor
        · calc
            ‖x‖ * ‖x ^ m - y ^ m‖ ≤ r * (δ * r ^ m) := by gcongr
            _ = δ * (r ^ m * r) := by ring
        · calc
            ‖x - y‖ * ‖y‖ ^ m ≤ (δ * r) * r ^ m := by gcongr
            _ = δ * (r ^ m * r) := by ring

/-- In an ultrametric seminormed ring, elements `x, y` in the closed unit ball satisfy
`‖x ^ n - y ^ n‖ ≤ ‖x - y‖` for every `n : ℕ`. Neither commutativity nor `‖1‖ = 1` is needed. -/
theorem norm_pow_sub_pow_le_norm_sub {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp only [pow_zero, sub_self, norm_zero, norm_nonneg]
  | succ n ih =>
    have hsplit : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul, sub_add_sub_cancel]
    rw [hsplit]
    have h1 : ‖x * (x ^ n - y ^ n)‖ ≤ ‖x - y‖ :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans ih)
    have h2 : ‖(x - y) * y ^ n‖ ≤ ‖x - y‖ := norm_mul_pow_le_of_norm_le_one (x - y) hy n
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

/-- In an ultrametric normed division ring, the `k`-th powers of two elements of norm one are no
farther apart than the elements themselves, for every `k : ℤ`. -/
theorem norm_zpow_sub_zpow_le_norm_sub {K : Type*} [NormedDivisionRing K] [IsUltrametricDist K]
    {a b : K} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (k : ℤ) :
    ‖a ^ k - b ^ k‖ ≤ ‖a - b‖ := by
  have hpow := norm_pow_sub_pow_le_norm_sub ha.le hb.le
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hpow n
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      norm_inv_sub_inv_of_norm_eq_one (by simp [ha]) (by simp [hb])]
    exact hpow n

/-- In an ultrametric normed division ring, `‖a‖ = 1` implies `‖a ^ k - 1‖ ≤ ‖a - 1‖` for every
`k : ℤ`. -/
theorem norm_zpow_sub_one_le_norm_sub_one {K : Type*} [NormedDivisionRing K]
    [IsUltrametricDist K] {a : K} (ha : ‖a‖ = 1) (k : ℤ) :
    ‖a ^ k - 1‖ ≤ ‖a - 1‖ := by
  simpa using norm_zpow_sub_zpow_le_norm_sub ha (norm_one : ‖(1 : K)‖ = 1) k

/-- In an ultrametric seminormed ring, the first-order Taylor expansion of `x ^ n` at a point `y`
commuting with `x` has error at most `‖x - y‖ ^ 2` on the closed unit ball, uniformly in `n`. -/
theorem norm_pow_sub_pow_sub_mul_le_sq {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    {x y : R} (hxy : Commute x y) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ (n + 1) - y ^ (n + 1) - (n + 1 : ℕ) * y ^ n * (x - y)‖ ≤ ‖x - y‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : y ^ n * (x - y) * y = y ^ (n + 1) * (x - y) := by
      rw [mul_assoc, (hxy.sub_left (Commute.refl y)).eq, ← mul_assoc, ← pow_succ]
    have hsplit : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) -
          (n + 1 + 1 : ℕ) * y ^ (n + 1) * (x - y) =
        (x ^ (n + 1) - y ^ (n + 1) - (n + 1 : ℕ) * y ^ n * (x - y)) * y +
          (x ^ (n + 1) - y ^ (n + 1)) * (x - y) := by
      rw [sub_mul _ _ y, mul_assoc ((n + 1 : ℕ) : R) (y ^ n) (x - y),
        mul_assoc ((n + 1 : ℕ) : R) (y ^ n * (x - y)) y, hd, ← mul_assoc ((n + 1 : ℕ) : R),
        Nat.cast_succ (n + 1), pow_succ x (n + 1), pow_succ y (n + 1)]
      simp only [mul_sub, sub_mul, add_mul, one_mul]
      abel
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ih)
    · rw [sq]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_pow_sub_pow_le_norm_sub hx hy _) (norm_nonneg _))

/-- In an ultrametric seminormed ring, `y * (x ^ n - y ^ n)` differs from `n * y ^ n * (x - y)` by
at most `‖x - y‖ ^ 2` on the closed unit ball, uniformly in `n`, when `x` and `y` commute. This is
`TauCeti.norm_pow_sub_pow_sub_mul_le_sq` multiplied by `y`, which avoids the exponent `n - 1`. -/
theorem norm_mul_pow_sub_pow_sub_mul_le_sq {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] {x y : R} (hxy : Commute x y) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖y * (x ^ n - y ^ n) - n * y ^ n * (x - y)‖ ≤ ‖x - y‖ ^ 2 := by
  obtain _ | n := n
  · simp
  have heq : y * (x ^ (n + 1) - y ^ (n + 1)) - (n + 1 : ℕ) * y ^ (n + 1) * (x - y) =
      y * (x ^ (n + 1) - y ^ (n + 1) - (n + 1 : ℕ) * y ^ n * (x - y)) := by
    rw [mul_sub y (x ^ (n + 1) - y ^ (n + 1)), ← mul_assoc y, ← mul_assoc y,
      ← (Nat.cast_commute (n + 1) y).eq, mul_assoc _ y,
      ← pow_succ']
  rw [heq]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hy).trans
    (norm_pow_sub_pow_sub_mul_le_sq hxy hx hy n))

/-- **Monomials in close families of a bounded subring are close.** In an ultrametric seminormed
commutative ring, let `b` and `y` be families whose members indexed by a finset `s` lie in a
subring `R₀` with elements of norm at most `N`, and satisfy `‖bᵢ - yᵢ‖ ≤ δ`. Then the monomials
`∏ bᵢ ^ dᵢ` and `∏ yᵢ ^ dᵢ` over `s` differ by at most `N * δ`, whatever the degree: their
difference lies in the ideal of `R₀` generated by the `bᵢ - yᵢ`. Compare
`norm_prod_sub_prod_le`, whose bound grows with the number of factors. -/
theorem norm_prod_pow_sub_prod_pow_le {ι R : Type*} [SeminormedCommRing R] [IsUltrametricDist R]
    {R₀ : Subring R} {N δ : ℝ} (hN : ∀ x ∈ R₀, ‖x‖ ≤ N) (hδ : 0 ≤ δ) (s : Finset ι)
    {b y : ι → R} (hb : ∀ i ∈ s, b i ∈ R₀) (hy : ∀ i ∈ s, y i ∈ R₀)
    (hby : ∀ i ∈ s, ‖b i - y i‖ ≤ δ) (d : ι → ℕ) :
    ‖∏ i ∈ s, b i ^ d i - ∏ i ∈ s, y i ^ d i‖ ≤ N * δ := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 R₀.zero_mem)
  -- work in `R₀`, indexing by the finite type `s`
  let x : s → R₀ := fun i ↦ ⟨b i, hb i i.property⟩
  let z : s → R₀ := fun i ↦ ⟨y i, hy i i.property⟩
  have hmem : ∏ i, x i ^ d i - ∏ i, z i ^ d i ∈ Ideal.span (Set.range fun i ↦ x i - z i) := by
    rw [← Ideal.Quotient.eq, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ x i - z i)) (x i) =
        Ideal.Quotient.mk _ (z i) :=
      Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
    rw [map_pow, map_pow, hi]
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  have hsum : ∏ i ∈ s, b i ^ d i - ∏ i ∈ s, y i ^ d i = ∑ i, (c i : R) * (b i - y i) := by
    rw [← Finset.prod_coe_sort s, ← Finset.prod_coe_sort s fun i ↦ y i ^ d i]
    simpa [x, z] using congrArg (R₀.subtype) hc.symm
  rw [hsum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hN0 hδ) fun i _ ↦ ?_
  calc ‖(c i : R) * (b i - y i)‖ ≤ ‖(c i : R)‖ * ‖b i - y i‖ := norm_mul_le _ _
    _ ≤ N * δ := mul_le_mul (hN _ (c i).property) (hby i i.property) (norm_nonneg _) hN0

section PrimePower

open Filter Topology

variable {R : Type*} [SeminormedRing R] [NormOneClass R] [IsUltrametricDist R] {p : ℕ}

/-- In an ultrametric seminormed ring with `‖1‖ = 1` and power-multiplicative seminorm in which the
prime `p` has norm less than one, the `p`-th power map raises the distance to `1` to the `p`-th
power once that distance is at least one: if `1 ≤ ‖x‖`, then `‖(1 + x) ^ p - 1‖ = ‖x‖ ^ p`. The
intermediate binomial coefficients are divisible by `p`, so their terms are strictly smaller than
`x ^ p`. -/
theorem norm_one_add_pow_prime_sub_one (hR : IsPowMul (‖·‖ : R → ℝ)) (hp : p.Prime)
    (hpR : ‖(p : R)‖ < 1) {x : R} (hx : 1 ≤ ‖x‖) : ‖(1 + x) ^ p - 1‖ = ‖x‖ ^ p := by
  have hx0 : 0 < ‖x‖ := one_pos.trans_le hx
  have hxp : ‖x ^ p‖ = ‖x‖ ^ p := hR x hp.one_le
  have hS : ‖(p : R) * ∑ k ∈ Finset.Ioo 0 p, 1 ^ k * x ^ (p - k) * ((p.choose k / p : ℕ) : R)‖ <
      ‖x‖ ^ p := by
    refine (norm_mul_le _ _).trans_lt ?_
    rcases (Finset.Ioo 0 p).eq_empty_or_nonempty with h | h
    · simpa [h] using pow_pos hx0 p
    obtain ⟨k, hk, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h
      fun k ↦ 1 ^ k * x ^ (p - k) * ((p.choose k / p : ℕ) : R)
    have hk' := Finset.mem_Ioo.mp hk
    calc ‖(p : R)‖ * ‖∑ k ∈ Finset.Ioo 0 p, 1 ^ k * x ^ (p - k) * ((p.choose k / p : ℕ) : R)‖
        ≤ ‖(p : R)‖ * ‖x‖ ^ (p - 1) := by
          refine mul_le_mul_of_nonneg_left (hle.trans ?_) (norm_nonneg _)
          rw [one_pow, one_mul]
          refine (norm_mul_le _ _).trans ?_
          refine (mul_le_of_le_one_right (norm_nonneg _)
            (IsUltrametricDist.norm_natCast_le_one R _)).trans ?_
          exact (norm_pow_le _ _).trans (pow_le_pow_right₀ hx (by omega))
      _ < ‖x‖ ^ (p - 1) := mul_lt_of_lt_one_left (pow_pos hx0 _) hpR
      _ ≤ ‖x‖ ^ p := pow_le_pow_right₀ hx (Nat.sub_le _ _)
  rw [(Commute.one_left x).add_pow_prime_eq' hp, one_pow, add_sub_right_comm, add_sub_cancel_left,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hxp]; exact hS.ne'), hxp,
    max_eq_left hS.le]

/-- Iterating `TauCeti.norm_one_add_pow_prime_sub_one`: if `1 ≤ ‖x‖`, then
`‖(1 + x) ^ p ^ n - 1‖ = ‖x‖ ^ p ^ n` for every `n`. -/
theorem norm_one_add_pow_prime_pow_sub_one (hR : IsPowMul (‖·‖ : R → ℝ)) (hp : p.Prime)
    (hpR : ‖(p : R)‖ < 1) {x : R} (hx : 1 ≤ ‖x‖) (n : ℕ) :
    ‖(1 + x) ^ p ^ n - 1‖ = ‖x‖ ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := norm_one_add_pow_prime_sub_one hR hp hpR (x := (1 + x) ^ p ^ n - 1)
      (ih ▸ one_le_pow₀ hx)
    rw [add_sub_cancel, ← pow_mul, ← pow_succ, ih, ← pow_mul, ← pow_succ] at h
    exact h

/-- In an ultrametric seminormed ring with `‖1‖ = 1` and power-multiplicative seminorm in which the
prime `p` has norm less than one, an element whose `p`-power powers tend to `1` lies strictly within
distance one of `1`. -/
theorem norm_sub_one_lt_one_of_tendsto_pow_prime_pow (hR : IsPowMul (‖·‖ : R → ℝ))
    (hp : p.Prime) (hpR : ‖(p : R)‖ < 1) {y : R} (hy : Tendsto (fun n ↦ y ^ p ^ n) atTop (𝓝 1)) :
    ‖y - 1‖ < 1 := by
  by_contra! h
  have hge (n : ℕ) : 1 ≤ ‖y ^ p ^ n - 1‖ := by
    have := norm_one_add_pow_prime_pow_sub_one hR hp hpR h n
    rw [add_sub_cancel] at this
    exact this ▸ one_le_pow₀ h
  have h0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' (tendsto_iff_norm_sub_tendsto_zero.mp hy) hge
  exact absurd h0 (by norm_num)

end PrimePower

section FwdDiff

open Finset
open scoped fwdDiff

variable {A : Type*} [SeminormedCommRing A] [NormOneClass A] [IsUltrametricDist A] {c : ℝ}
  {h x : A}

/-- **Forward differences of powers.** In an ultrametric seminormed commutative ring with
`‖1‖ = 1`,
for a point `x` and a step `h` with `‖x‖ ≤ c` and `‖h‖ ≤ c`,
`‖Δₕᵏ (y ↦ yᵐ)(x)‖ cᵏ ≤ ‖k!‖ ‖h‖ᵏ cᵐ`. -/
theorem norm_fwdDiff_iter_pow_mul_pow_le (hh : ‖h‖ ≤ c) (hx : ‖x‖ ≤ c) (k m : ℕ) :
    ‖Δ_[h]^[k] (fun y : A ↦ y ^ m) x‖ * c ^ k ≤ ‖(k.factorial : A)‖ * ‖h‖ ^ k * c ^ m := by
  have hc : 0 ≤ c := (norm_nonneg h).trans hh
  rw [fwdDiff_iter_pow_eq_sum]
  rcases lt_or_ge m k with hmk | hkm
  · rw [sum_eq_zero fun l hl ↦ by
      rw [Nat.stirlingSecond_eq_zero_of_lt (by grind), Nat.cast_zero, mul_zero, mul_zero]]
    simp only [norm_zero, zero_mul]
    positivity
  rw [← pow_sub_mul_pow c hkm, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l hl ↦ ?_)
    (by positivity)
  rcases lt_or_ge l k with hlk | hkl
  · rw [Nat.stirlingSecond_eq_zero_of_lt hlk, Nat.cast_zero, mul_zero, mul_zero, norm_zero]
    positivity
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
  calc ‖x ^ (m - l) * h ^ l * (m.choose l : A) * ((k.factorial : A) * l.stirlingSecond k)‖
      ≤ ‖x‖ ^ (m - l) * ‖h‖ ^ l * 1 * (‖(k.factorial : A)‖ * 1) := by
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ ((norm_mul_le _ _).trans ?_)
          (norm_nonneg _) (by positivity))
        · refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_)
            (IsUltrametricDist.norm_natCast_le_one A _) (norm_nonneg _) (by positivity))
          exact mul_le_mul (norm_pow_le _ _) (norm_pow_le _ _) (norm_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one A _)
            (norm_nonneg _)
    _ ≤ c ^ (m - l) * (‖h‖ ^ k * c ^ (l - k)) * 1 * (‖(k.factorial : A)‖ * 1) := by
        rw [← pow_mul_pow_sub ‖h‖ hkl]
        gcongr
    _ = ‖(k.factorial : A)‖ * ‖h‖ ^ k * c ^ (m - k) := by
        rw [← Nat.sub_add_sub_cancel hlm hkl, pow_add]
        ring

end FwdDiff

end TauCeti

/-- If `c` and `c_approx η i` are read out along an isometric ring homomorphism `γ : K →+* E` into
an ultrametric seminormed commutative ring `E` by `t * ∑ s, z η s * γ (tr (y η s))` with a uniform
factor `t : E` and `‖z η s‖ ≤ 1`, then uniform convergence `∑ i, a η i * tr_approx η i → tr` along
`F` implies `∑ i, a η i * c_approx η i → c` along `F`. -/
theorem TendstoUniformly.tendsto_sum_mul_of_isUltrametricDist
    {K E A I : Type*} [SeminormedCommRing K] [SeminormedCommRing E] [IsUltrametricDist E]
    {ι S : I → Type*} [∀ η, Fintype (ι η)] [∀ η, Fintype (S η)]
    {F : Filter I} {γ : K →+* E} (hγ : ∀ x : K, ‖γ x‖ = ‖x‖)
    {a : (η : I) → ι η → K} {tr : A → K} {tr_approx : (η : I) → ι η → A → K}
    (h_conv : TendstoUniformly (fun η y ↦ ∑ i : ι η, a η i * tr_approx η i y) tr F)
    {c : K} {c_approx : (η : I) → ι η → K}
    (t : E) (y : (η : I) → S η → A) (z : (η : I) → S η → E)
    (hz : ∀ᶠ η in F, ∀ s : S η, ‖z η s‖ ≤ 1)
    (hc : ∀ᶠ η in F, γ c = t * ∑ s : S η, z η s * γ (tr (y η s)))
    (hc_approx : ∀ᶠ η in F, ∀ i : ι η,
      γ (c_approx η i) = t * ∑ s : S η, z η s * γ (tr_approx η i (y η s))) :
    Filter.Tendsto (fun η : I ↦ ∑ i : ι η, a η i * c_approx η i) F (nhds c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε ‖t‖
  filter_upwards [Metric.tendstoUniformly_iff.mp h_conv δ hδ, hz, hc, hc_approx]
    with η hη hζη hcη hc_approxη
  have hdiff : dist (∑ i : ι η, a η i * c_approx η i) c =
      ‖t * ∑ s : S η, z η s * γ (tr (y η s) - ∑ i : ι η, a η i * tr_approx η i (y η s))‖ := by
    rw [dist_eq_norm', ← hγ, map_sub, map_sum, hcη]
    congr 1
    simp only [map_mul, hc_approxη, Finset.mul_sum, map_sub, map_sum, mul_sub, ← mul_assoc,
      mul_left_comm (γ (a η _)) t]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  refine (norm_mul_le t _).trans_lt ((mul_le_mul_of_nonneg_left
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun s _ ↦ ?_)
    (norm_nonneg t)).trans_lt hδε)
  refine (norm_mul_le (z η s) _).trans ?_
  rw [hγ, ← dist_eq_norm]
  exact (mul_le_mul (hζη s) (hη (y η s)).le dist_nonneg zero_le_one).trans_eq (one_mul δ)

namespace Finset

/-- In an ultrametric seminormed ring, if `y : E` satisfies `1 ≤ ‖y ^ j - 1‖` for all
`1 ≤ j ≤ s.card`, then there exists `i ≤ s.card` such that `1 ≤ ‖1 - y ^ i * μ‖` for every
`μ ∈ s`. -/
theorem exists_le_card_forall_mem_one_le_norm_one_sub_pow_mul {E : Type*} [SeminormedRing E]
    [IsUltrametricDist E] (s : Finset E) {y : E}
    (hy : ∀ j, 1 ≤ j → j ≤ s.card → 1 ≤ ‖y ^ j - 1‖) :
    ∃ i ≤ s.card, ∀ μ ∈ s, 1 ≤ ‖1 - y ^ i * μ‖ := by
  by_contra! h_all
  choose μ hmem hlt using fun i : Fin (s.card + 1) ↦ h_all i.val (Nat.lt_succ_iff.1 i.isLt)
  have hne : Function.Injective μ := by
    refine Function.Injective.of_lt_imp_ne fun i j hij hEq ↦ ?_
    have hstep : 1 ≤ ‖y ^ ((j : ℕ) - (i : ℕ)) - 1‖ :=
      hy ((j : ℕ) - (i : ℕ)) (Nat.sub_pos_of_lt hij) (by omega)
    have hdiff_sub : (y ^ ((j : ℕ) - (i : ℕ)) - 1) -
        ((1 - y ^ (i : ℕ) * μ i) - (1 - y ^ (j : ℕ) * μ j)) =
        (y ^ ((j : ℕ) - (i : ℕ)) - 1) * (1 - y ^ (i : ℕ) * μ i) := by
      rw [← hEq, sub_mul, mul_sub, mul_one, one_mul, ← mul_assoc,
        pow_sub_mul_pow y (Nat.le_of_lt hij)]
      abel
    have hsmall : ‖(y ^ ((j : ℕ) - (i : ℕ)) - 1) -
        ((1 - y ^ (i : ℕ) * μ i) - (1 - y ^ (j : ℕ) * μ j))‖ <
        ‖y ^ ((j : ℕ) - (i : ℕ)) - 1‖ := by
      rw [hdiff_sub]
      exact (norm_mul_le _ _).trans_lt (mul_lt_of_lt_one_right (zero_lt_one.trans_le hstep) (hlt i))
    have hlt_diff : ‖(1 - y ^ (i : ℕ) * μ i) - (1 - y ^ (j : ℕ) * μ j)‖ < 1 :=
      (IsUltrametricDist.norm_sub_le_max _ _).trans_lt (max_lt (hlt i) (hlt j))
    rw [← IsUltrametricDist.norm_eq_of_norm_sub_lt_left hsmall] at hlt_diff
    exact hlt_diff.not_ge hstep
  have hcard : Fintype.card (Fin (s.card + 1)) ≤ s.card := by
    simpa using Finset.card_le_card_of_injOn μ (fun i _ ↦ hmem i)
      (fun i _ j _ h ↦ hne h) (s := Finset.univ) (t := s)
  simp at hcard

end Finset
