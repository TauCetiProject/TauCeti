/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.QuadraticForm.MaxIsotropic.IntersectionLaw
public import TauCeti.Probability.Distributions.PoonenRains
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# The Poonen–Rains limit of quadratic intersection laws

In a weakly metabolic space of dimension `2n` over a finite field of order `q`, fix a maximal
isotropic subspace `W` and draw `Z` uniformly from all such subspaces. The law of `dim (Z ∩ W)`
converges to the Poonen–Rains distribution with parameter `q`. No compatibility between the spaces
or the chosen subspaces at different dimensions is needed.

* `QuadraticMap.norm_tsum_intersectionWeight_mul_pow_sub_tprod_le` bounds the error of the
  generating function for `‖z‖ ≤ ρ` by the sum of the absolute differences between the finite
  weights and their limiting masses, multiplied by `ρ ^ d`.
* `TauCeti.Probability.tendsto_intersectionWeight` gives convergence at each dimension.
* `TauCeti.Probability.tendsto_tsum_abs_intersectionWeight_sub_mul_pow` gives convergence of the
  sum of absolute errors with any exponential weight `ρ ^ d` for `ρ ≥ 0`. At `ρ = 1` this sum is
  twice the usual total variation distance. The prime-field theorem
  `TauCeti.Probability.intersectionLaw_tendsto_poonenRains` also records normalization.
* `TauCeti.Probability.tendstoUniformlyOn_tsum_intersectionWeight_mul_pow` gives convergence of the
  generating polynomials on every closed disk, including at zeros of the limiting product.

`TauCeti.Probability.hasProd_poonenRainsFactor` identifies the limiting series with the product of
`(1 + z q⁻ⁱ) / (1 + q⁻ⁱ)`. The series is absolutely summable by
`TauCeti.Probability.hasSum_poonenRainsWeight_mul_pow` and the product converges absolutely
in the sense that the deviations from one have summable norms.

## Reference

Bjorn Poonen and Eric Rains, *Random maximal isotropic subspaces and Selmer groups*,
[arXiv:1009.0287v2](https://arxiv.org/abs/1009.0287v2), Proposition 2.6(d)–(f), pp. 6–7,
and Remark 2.7, p. 7, for finite fields.

Poonen and Rains describe the limiting distribution using independent Bernoulli variables.
Here we take limits directly in the finite coefficient formula
`QuadraticMap.IsWeaklyMetabolic.natCard_finrank_inf_div_ncard_eq_prod`. For the stronger
weighted convergence we use the independently normalized series
`TauCeti.Probability.hasSum_poonenRainsWeight_mul_pow_real` as a summable bound. This lets us
control all coefficients at once without constructing a coupling of the finite laws.
-/

public section

open Finset Filter Module TauCeti TauCeti.Probability
open scoped Topology

namespace QuadraticMap

/-! ### The generating series of a single intersection law -/

section GeneratingSeries

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V) (W : Submodule K V) {𝕜 : Type*} [RCLike 𝕜]

/-- The generating series of intersection weights is summable everywhere. Even for an
infinite ambient space there are only finitely many nonzero coefficients, since an
infinite sample space gives zero weights by the convention for `Nat.card`. -/
theorem summable_intersectionWeight_mul_pow (z : 𝕜) :
    Summable fun d ↦ (Q.intersectionWeight W d : 𝕜) * z ^ d := by
  have h := (Q.hasFiniteSupport_intersectionWeight W).fun_comp (RCLike.ofReal_zero (K := 𝕜))
  exact summable_of_hasFiniteSupport (h.fun_mul_left fun d ↦ z ^ d)

/-- For every real `ρ`, the series of absolute differences between the intersection weights and
the Poonen–Rains weights at the cardinality of the field, multiplied by `ρ ^ d`, is summable. -/
theorem summable_abs_intersectionWeight_sub_mul_pow (ρ : ℝ) :
    Summable fun d ↦ |Q.intersectionWeight W d - poonenRainsWeight (Nat.card K) d| * ρ ^ d := by
  have h := (Q.summable_intersectionWeight_mul_pow W ρ).sub
    (summable_poonenRainsWeight_mul_pow (Nat.card K) ρ)
  apply Summable.of_abs
  simpa [← sub_mul, abs_mul] using h.abs

variable [Finite K]

/-- Over a finite field, for `‖z‖ ≤ ρ` the generating series of the intersection weights differs
from the normalized Poonen–Rains product by at most the sum of the absolute differences between
the intersection weights and the Poonen–Rains weights, multiplied by `ρ ^ d`. -/
theorem norm_tsum_intersectionWeight_mul_pow_sub_tprod_le {ρ : ℝ} {z : 𝕜} (hz : ‖z‖ ≤ ρ) :
    ‖(∑' d, (Q.intersectionWeight W d : 𝕜) * z ^ d) -
      ∏' i, poonenRainsFactor (Nat.card K) z i‖ ≤
        ∑' d, |Q.intersectionWeight W d - poonenRainsWeight (Nat.card K) d| * ρ ^ d := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rw [(hasProd_poonenRainsFactor hq z).tprod_eq]
  have h := (Q.summable_intersectionWeight_mul_pow W z).hasSum.sub
    (summable_poonenRainsWeight_mul_pow (Nat.card K) z).hasSum
  refine h.norm_le_of_bounded (Q.summable_abs_intersectionWeight_sub_mul_pow W ρ).hasSum
    fun d ↦ ?_
  rw [← sub_mul, ← RCLike.ofReal_sub, norm_mul, RCLike.norm_ofReal, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz d) (abs_nonneg _)

end GeneratingSeries

end QuadraticMap

namespace TauCeti.Probability

/-! ### Growing ambient dimension -/

-- Both finite products surrounding the unnormalized weight are at most one.
-- Truncated subtraction makes the correction zero also when d > n.
private theorem prod_mul_poonenRainsWeight_mul_prod_le (q n d : ℕ) :
    (∏ i ∈ range n, (1 + (q : ℝ)⁻¹ ^ i)⁻¹) *
      ((poonenRainsConstant q)⁻¹ * poonenRainsWeight q d) *
      ∏ j ∈ range d, (1 - (q : ℝ)⁻¹ ^ (n - j)) ≤
        (poonenRainsConstant q)⁻¹ * poonenRainsWeight q d := by
  have ht : (q : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one q
  have ha : 0 ≤ (poonenRainsConstant q)⁻¹ * poonenRainsWeight q d :=
    mul_nonneg (inv_nonneg.mpr (poonenRainsConstant_nonneg q)) (poonenRainsWeight_nonneg q d)
  refine (mul_le_of_le_one_right (by positivity) ?_).trans (mul_le_of_le_one_left ha ?_)
  · exact prod_le_one₀ (fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ (by positivity) ht))
      (fun _ _ ↦ sub_le_self _ (by positivity))
  · rw [prod_inv_distrib]
    exact inv_le_one_of_one_le₀ (one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity))

section Limit

variable {K : Type*} [Field K] [Finite K]
  {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
  {Q : ∀ n, QuadraticForm K (V n)} {W : ∀ n, Submodule K (V n)}
  (hQ : ∀ n, (Q n).IsWeaklyMetabolic) (hdim : ∀ n, finrank K (V n) = 2 * n)
  (hW : ∀ n, (Q n).IsMaxIsotropic (W n))

include hQ hdim hW

-- Positive finrank suffices. At index zero the finrank equation alone would also allow
-- an infinite-dimensional space, so we only identify the coefficients eventually.
private theorem eventually_intersectionWeight_eq :
    ∀ᶠ n in atTop, ∀ d, (Q n).intersectionWeight (W n) d =
      (∏ i ∈ range n, (1 + (Nat.card K : ℝ)⁻¹ ^ i)⁻¹) *
        ((poonenRainsConstant (Nat.card K))⁻¹ * poonenRainsWeight (Nat.card K) d) *
        ∏ j ∈ range d, (1 - (Nat.card K : ℝ)⁻¹ ^ (n - j)) := by
  filter_upwards [eventually_gt_atTop 0] with n hn d
  have : FiniteDimensional K (V n) := Module.finite_of_finrank_pos (by rw [hdim]; positivity)
  rw [QuadraticMap.intersectionWeight_def, Nat.card_coe_set_eq,
    (hQ n).natCard_finrank_inf_div_ncard_eq_prod (hdim n) (hW n), poonenRainsWeight_def,
    inv_mul_cancel_left₀ (poonenRainsConstant_pos Finite.one_lt_card).ne']

/-- The probability of any fixed intersection dimension tends to its Poonen–Rains mass
as the ambient dimensions grow through the even numbers. -/
theorem tendsto_intersectionWeight (d : ℕ) :
    Tendsto (fun n ↦ (Q n).intersectionWeight (W n) d) atTop
      (𝓝 (poonenRainsWeight (Nat.card K) d)) := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hc := (hasProd_poonenRainsConstant (Nat.card K)).tendsto_prod_nat
  have he := tendsto_prod_one_sub_pow (e := fun n i : ℕ ↦ n - i)
    (RCLike.norm_natCast_inv_lt_one (K := ℝ) hq) (range d) (fun i _ ↦ tendsto_sub_atTop_nat i)
  have h := (hc.mul_const
    ((poonenRainsConstant (Nat.card K))⁻¹ * poonenRainsWeight (Nat.card K) d)).mul he
  rw [mul_one, mul_inv_cancel_left₀ (poonenRainsConstant_pos hq).ne'] at h
  exact h.congr' ((eventually_intersectionWeight_eq hQ hdim hW).mono fun _ hn ↦ (hn d).symm)

/-- **Weighted convergence of the intersection laws.** For every nonnegative radius `ρ`,
the absolute errors weighted by `ρ ^ d` have sum tending to zero. The same limit holds
with alternating signs when `ρ < 0`. -/
theorem tendsto_tsum_abs_intersectionWeight_sub_mul_pow (ρ : ℝ) :
    Tendsto (fun n ↦ ∑' d, |(Q n).intersectionWeight (W n) d - poonenRainsWeight (Nat.card K) d| *
      ρ ^ d) atTop (𝓝 0) := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hlim := tendsto_intersectionWeight hQ hdim hW
  have hbound := (eventually_intersectionWeight_eq hQ hdim hW).mono fun n hn d ↦
    (hn d).trans_le (prod_mul_poonenRainsWeight_mul_prod_le _ n d)
  -- The same bound holds at the limit, hence also for the absolute difference.
  have hsum := (hasSum_poonenRainsWeight_mul_pow_real hq |ρ|).summable.mul_left
    (poonenRainsConstant (Nat.card K))⁻¹
  have h := tendsto_tsum_of_dominated_convergence hsum
    (fun d ↦ ((hlim d).sub_const (poonenRainsWeight (Nat.card K) d)).abs.mul_const (ρ ^ d))
    (hbound.mono fun n hn d ↦ ?_)
  · simpa only [sub_self, abs_zero, zero_mul, tsum_zero] using h
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_sub_le_of_nonneg_of_le
    QuadraticMap.intersectionWeight_nonneg (hn d) (poonenRainsWeight_nonneg _ d)
    (le_of_tendsto (hlim d) (hbound.mono fun _ hm ↦ hm d))) (by positivity)

/-- Total variation convergence over a finite field, with the full sum of absolute errors. -/
theorem tendsto_tsum_abs_intersectionWeight_sub :
    Tendsto (fun n ↦ ∑' d, |(Q n).intersectionWeight (W n) d - poonenRainsWeight (Nat.card K) d|)
      atTop (𝓝 0) := by
  simpa only [one_pow, mul_one] using
    tendsto_tsum_abs_intersectionWeight_sub_mul_pow hQ hdim hW 1

/-- The finite intersection generating polynomials converge uniformly on every closed
disk to the normalized Poonen–Rains product. -/
theorem tendstoUniformlyOn_tsum_intersectionWeight_mul_pow {𝕜 : Type*} [RCLike 𝕜] (ρ : ℝ) :
    TendstoUniformlyOn (fun n (z : 𝕜) ↦ ∑' d, ((Q n).intersectionWeight (W n) d : 𝕜) * z ^ d)
      (fun z ↦ ∏' i, poonenRainsFactor (Nat.card K) z i) atTop (Metric.closedBall 0 ρ) := by
  refine tendstoUniformlyOn_of_dist_le
    (tendsto_tsum_abs_intersectionWeight_sub_mul_pow hQ hdim hW ρ) (.of_forall fun n z hz ↦ ?_)
  rw [dist_eq_norm]
  exact (Q n).norm_tsum_intersectionWeight_mul_pow_sub_tprod_le (W n)
    (mem_closedBall_zero_iff.mp hz)

end Limit

/-- Over the prime field the limiting weights sum to one and the finite intersection laws
converge to them in total variation. -/
theorem intersectionLaw_tendsto_poonenRains (p : ℕ) [Fact p.Prime]
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module (ZMod p) (V n)]
    {Q : ∀ n, QuadraticForm (ZMod p) (V n)} {W : ∀ n, Submodule (ZMod p) (V n)}
    (hQ : ∀ n, (Q n).IsWeaklyMetabolic) (hdim : ∀ n, finrank (ZMod p) (V n) = 2 * n)
    (hW : ∀ n, (Q n).IsMaxIsotropic (W n)) :
    HasSum (poonenRainsWeight p) 1 ∧
      Tendsto (fun n ↦ ∑' d, |(Q n).intersectionWeight (W n) d - poonenRainsWeight p d|)
        atTop (𝓝 0) := by
  refine ⟨hasSum_poonenRainsWeight (Fact.out : p.Prime).one_lt, ?_⟩
  simpa only [Nat.card_zmod] using tendsto_tsum_abs_intersectionWeight_sub hQ hdim hW

end TauCeti.Probability
