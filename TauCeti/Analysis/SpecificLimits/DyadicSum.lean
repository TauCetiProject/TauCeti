/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.Int.Interval
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Sums over dyadic scales

For a base `b > 1` and an exponent `δ > 0`, the sum of `min (b ^ j u) ((b ^ j u) ^ (-δ))` over
any finite set of integers `j` is at most `(1 - b⁻¹)⁻¹ + (1 - b ^ (-δ))⁻¹`, for every real `u`.
For `u > 0`, the terms with `b ^ j u ≤ 1` are at most `b ^ j u`, a geometric series of ratio
`b⁻¹` whose largest term is at most `1`, and the terms with `b ^ j u > 1` are `(b ^ j u) ^ (-δ)`,
a geometric series of ratio `b ^ (-δ)` whose largest term is below `1`. For `u ≤ 0` every term is
nonpositive.

With `b = 2` this is how per-scale estimates of the shape "at most `2 ^ j ‖h‖` for small scales and
at most `(2 ^ j ‖h‖) ^ (-δ)` for large ones" are summed into a bound uniform in `h`, as in the
verification of Hörmander's condition for the kernel of a Fourier multiplier cut into
Littlewood–Paley pieces.

Similarly, for `0 < α < 1`, a nonnegative sequence with `2^{jα} gⱼ ≤ a` and `2^{jα} gⱼ ≤ b 2^j d`
sums to at most `C (a + b) d^α`: the second bound is the better one while `2^j d ≤ 1`, and the
first beyond. Applied to the increments `gⱼ = |fⱼ(x) - fⱼ(y)|` at distance `d = |x - y|` of
pieces with `‖fⱼ‖_∞ ≲ 2^{-jα}` and Lipschitz constants `≲ 2^{j(1-α)}`, this shows that `∑ⱼ fⱼ` is
`α`-Hölder.

For `0 < s < t` the same bound sums `(2^j)^s (1 + 2^j r)^(-t)` over `j ∈ ℕ` to at most
`C r^(-s)`, uniformly in `r > 0`: with `u = 2^j r`, the term is `r^(-s)` times
`u^s (1 + u)^(-t) ≤ min (u^s) ((u^s)^(-(t - s)/s))`. These are the sums of the dyadic pieces of a
kernel with the size `(2^j)^s` at scale `2^{-j}` and rapid decay beyond it, evaluated at
distance `r`: they give the bound `C r^(-s)` of the whole kernel. The sum over all `j ∈ ℤ` has the
same bound, by the same comparison, since `sum_min_zpow_mul_rpow_neg_le` bounds the sums over any
finite set of integers `j`; the sum over `j ∈ ℕ` is its restriction along `ℕ ↪ ℤ`.
For `r` bounded below by `ρ > 0`
and `t > s` a natural number, the terms are moreover at most `ρ^(-t) (2^(s - t))^j`, a geometric
sequence.

When a series `∑ⱼ fⱼ` has terms bounded both by `D (2^j)^(s + 1) d` and by
`C (2^j)^s (1 + 2^j r)^(-N)`, each term is at most the interpolation `A^δ B^(1 - δ)` of the two
bounds `A` and `B`, for `0 ≤ δ ≤ 1`. The interpolated bounds are of the previous shape with
exponents `s + δ` and `N (1 - δ)`, so the series sums to at most
`E D^δ C^(1 - δ) d^δ r^(-(s + δ))` when `0 < s + δ < N (1 - δ)`. This is how increments of a
kernel at distance `d`, cut into dyadic pieces, are bounded by `d^δ`.

If `2^{s tₖ} aₖ ≤ M` and `‖gₖ‖ ≤ C 2^{(s - 1) tₖ} aₖ` with exponents `tₖ ≥ k`, the terms
`gₖ` are at most `C M 2^{-k}`, so in a complete group `∑ₖ gₖ` converges with norm at most
`2 C M`. This is how the blocks of a Besov element of regularity `s` are summed after the
Bessel potential `J^{s-1}`, which gains a factor `2^{-tₖ}` over the weights `2^{s tₖ}`.

For `Q ≥ 1`, at most `2Q + 1` dyadic scales `2^k` are comparable to a given `2^j` up to the factor
`Q`, that is, satisfy `2^j ≤ Q 2^k` and `2^k ≤ Q 2^j`, and for these `2^{σ (j - k)} ≤ Q ^ |σ|`.
These count and weigh the Littlewood–Paley pieces met by a translated piece.

For `u > 0` and an integer `k`, the weights `2^{u(j-k)}` of the integers `j < k` sum to at most
`1 / (2^u - 1)`: they form a geometric series of ratio `2^{-u}` starting at `2^{-u}`. This sums
lower-frequency contributions with a gain over the Littlewood–Paley decomposition.

For `ε > 0`, the two-sided series `∑_{m ∈ ℤ} 2^{-ε |m|}` in `ℝ≥0∞` is finite, being the
bilateral geometric series of ratio `2^{-ε}`. For `σ ≥ 1` the shifted sums
`∑_{j ∈ ℤ} 2^{-ε |x - σ j|}` are at most `2^ε ∑_{m ∈ ℤ} 2^{-ε |m|}`, uniformly in `x`, since the
points `σ j` are `1`-separated. These sum per-scale bounds over the dyadic time shells
`|s - t| ≈ 2^j` in the endpoint Strichartz estimate.

For a term `y ∈ ℝ≥0∞` with the dyadic weight `2^{lσ}`, shifting the index of the weight by each
`d` in a finite set `S` and summing multiplies the weighted term by `∑_{d ∈ S} 2^{dσ}`. This
collects the estimates of a block by its neighbouring blocks in the Littlewood–Paley
decomposition.
Underlying this, for `b > 0` the weight `(b^{j+k})^s` of a shifted index is the product
`(b^j)^s (b^k)^s` in `ℝ≥0∞`.
A series in `ℝ≥0∞` over `ℕ` is its first term plus the sum of its dyadic blocks
`2^k ≤ n < 2^{k+1}`.

For `r > 0` and `c > 0`, the bilateral dyadic sum `∑_{j ∈ ℤ} 2^{rj} exp (-c 4^j t)` converges for
every `t > 0` and is at most a constant times `t^{-r/2}`. This is the discrete analogue of
`∫₀^∞ λ^{r-1} exp (-c λ² t) dλ = C t^{-r/2}`, at the dyadic frequencies `λ = 2^j`. It sums the
bounds `2^{rj} exp (-c 4^j t)` for `r` derivatives of the heat flow on a Littlewood–Paley block.

For a family of extended nonnegative coefficients bounded by one, a bilateral sum weighted by
powers of two is controlled by a root of another such sum with a faster growing weight. This is
Lemme 4 of Gérard–Meyer–Oru and is used to interpolate between Lebesgue norms of square functions.

Finally, for a base `b > 1`, a function `R` antitone on `(0, ∞)` is bounded by step functions
built from its values at the left endpoints of the scales `b ^ n s`: on `(0, s]` by the values
`R (b⁻¹ ^ (n + 1) s)` on `(b⁻¹ ^ (n + 1) s, b⁻¹ ^ n s]`, and on `[s, ∞)` by the values `R (b ^ n s)`
on `[b ^ n s, b ^ (n + 1) s)`. Taking `Lᵖ` norms of these step functions bounds that of `R` by
dyadic series.

## Main declarations

* `TauCeti.tsum_dyadic_rpow_le_of_le_mul_rpow`: a power bound on `f (2^k)` gives a geometric
  bound on its weighted dyadic sum in `ℝ≥0∞`, allowing an infinite constant.
* `TauCeti.sum_min_zpow_mul_rpow_neg_le`: the uniform bound over any finite set of scales, and
  `TauCeti.tsum_ofReal_min_zpow_mul_rpow_neg_le`: the same bound for the series over `ℤ` in `ℝ≥0∞`.
* `TauCeti.exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le`: for `0 < s < t`,
  `∑ⱼ (2^j)^s (1 + 2^j r)^(-t) ≤ C r^(-s)` for every `r > 0`, summed over `j ∈ ℤ`.
* `TauCeti.exists_tsum_rpow_mul_one_add_rpow_neg_le`: the same bound for the sum over `j ∈ ℕ`.
* `TauCeti.exists_tsum_le_mul_rpow_of_rpow_mul_le`: for `0 < α < 1`, a nonnegative sequence with
  `2^{jα} gⱼ ≤ a` and `2^{jα} gⱼ ≤ b 2^j d` sums to at most `C (a + b) d^α`.
* `TauCeti.rpow_mul_one_add_rpow_neg_le`: `(2^j)^s (1 + 2^j r)^(-N) ≤ ρ^(-N) (2^(s - N))^j` for
  `r ≥ ρ > 0`.
* `TauCeti.exists_norm_le_of_hasSum_of_le_of_le`: a series whose terms are bounded by
  `D (2^j)^(s + 1) d` and by `C (2^j)^s (1 + 2^j r)^(-N)` sums to at most
  `E D^δ C^(1 - δ) d^δ r^(-(s + δ))`.
* `TauCeti.exists_hasSum_and_norm_le_of_two_rpow_mul_le`: if `2^{s tₖ} aₖ ≤ M` and
  `‖gₖ‖ ≤ C 2^{(s - 1) tₖ} aₖ` with `tₖ ≥ k`, then `∑ₖ gₖ` converges with norm at most `2 C M`.
* `TauCeti.card_filter_two_pow_le_mul_two_pow_le`: for `Q ≥ 1`, at most `2Q + 1` indices `k` have
  `2^j ≤ Q 2^k` and `2^k ≤ Q 2^j`, and for these `2^{σ (j - k)} ≤ Q ^ |σ|`
  (`TauCeti.two_rpow_mul_sub_le_rpow_abs`).
* `TauCeti.sum_ite_two_rpow_le`: `∑_{j ∈ F, j < k} 2^{u(j-k)} ≤ 1 / (2^u - 1)` for `u > 0`.
* `TauCeti.summable_two_rpow_neg_mul_abs`: `m ↦ 2^{-r|m|}` is summable over `ℤ` for `r > 0`.
* `TauCeti.tsum_two_rpow_neg_mul_abs_ne_top`, `TauCeti.tsum_two_rpow_neg_mul_abs_sub_le`: the
  two-sided series `∑_{m ∈ ℤ} 2^{-ε |m|}` is finite and bounds its shifts by `σ`-separated points.
* `TauCeti.tsum_two_rpow_neg_mul_abs_natCast_sub_le`: the weights `2^{-c |k - j|}` of the natural
  numbers `j` sum to at most `∑_{m ∈ ℤ} 2^{-c |m|}`, for every `k`.
* `TauCeti.ofReal_zpow_add_rpow`: the weight `(b^{j+k})^s` is the product of `(b^j)^s` and
  `(b^k)^s`.
* `TauCeti.sum_ofReal_two_zpow_add_rpow_mul`: shifting the dyadic weight `2^{lσ}` of a term by
  each element of a finite set `S` and summing multiplies it by `∑_{d ∈ S} 2^{dσ}`.
* `TauCeti.tsum_ofReal_two_zpow_rpow_mul_le_of_eq_zero`: a dyadically weighted series whose terms
  vanish outside a window `j - L < k < j + L` is at most `(∑_{-L < d < L} 2^{dσ}) 2^{jσ}` times a
  bound on its terms.
* `TauCeti.exists_tsum_ofReal_two_zpow_rpow_mul_rpow_le_of_le_sum_Ico`: if each term of a sequence
  over `ℤ` is at most a constant times a window sum of a second sequence, the dyadically weighted
  `ℓ^b` norm of the first is at most a constant times that of the second, `1 ≤ b < ∞`.
* `TauCeti.sum_range_sub_le_tsum`: a sum over the truncation `-N ≤ k < N` of `ℤ` is at most the
  sum over all of `ℤ`.
* `TauCeti.tsum_eq_add_tsum_sum_Ico_two_pow`: a series over `ℕ` is its first term plus the sum
  of its dyadic blocks `[2^k, 2^{k+1})`.
* `TauCeti.two_rpow_mul_norm_sum_Ico_le`: the weighted window-sum estimate
  `2^{ks} ‖∑_{k - L ≤ j < k + L} gⱼ‖ ≤ max C 0 2^{|s| L} ∑_{k - L ≤ j < k + L} 2^{js} ‖xⱼ‖` when
  `‖gⱼ‖ ≤ C ‖xⱼ‖`.
  Over `ℤ`, with the window written as the shifts `j + i` of its centre, this is
  `TauCeti.two_rpow_mul_norm_sum_Ico_add_le`.
* `TauCeti.two_rpow_mul_mul_sum_Icc_le`: moving the weight `2^{βj}` of a product
  `xⱼ ∑_{|k - j| ≤ N} yₖ` onto the indices `k` costs a factor `2^{|β| (N + 1)}`.
* `TauCeti.norm_sum_Ico_le_of_norm_le_mul_rpow`: the window-sum estimate
  `‖∑_{k - L ≤ j < k + L} gⱼ‖ ≤ 2L 2^{|s| L} 2^{ks} C` over `ℤ` when `‖gⱼ‖ ≤ C 2^{js}`.
* `TauCeti.two_rpow_mul_norm_tsum_le`: the weighted tail-sum estimate
  `2^{ks} ‖∑ⱼ gⱼ‖ ≤ K 2^{|s| N} ∑_{k - N ≤ j < k + N} aⱼ + K ∑_{d ≥ 0} (2^{-s})^d a_{d + k}` when
  `gⱼ = 0` for `j + N ≤ k`, `‖gⱼ‖ ≤ K xⱼ`, and `2^{js} xⱼ ≤ aⱼ`.
* `TauCeti.exists_summable_and_tsum_two_rpow_mul_exp_neg_le`: for `r > 0` and `c > 0`,
  `∑_{j ∈ ℤ} 2^{rj} exp (-c 4^j t) ≤ A t^{-r/2}` for every `t > 0`.
* `AntitoneOn.le_tsum_indicator_Ioc`, `AntitoneOn.le_tsum_indicator_Ico`: a function antitone on
  `(0, ∞)` is bounded on `(0, s]` and on `[s, ∞)` by its values at the left endpoints of the
  intervals between consecutive scales `b ^ n s`.
* `ENNReal.tsum_two_rpow_mul_div_mul_two_rpow` combines dyadic weights across a constant divisor.
* `ENNReal.tsum_mul_two_rpow_eq_zero_iff`: a dyadic weight preserves whether a sum vanishes.
* `ENNReal.tsum_ite_le_mul_two_rpow_le` bounds the lower part of a dyadic sum with coefficients
  at most one by a geometric series.
* `ENNReal.tsum_ite_not_le_mul_two_rpow_le` bounds the upper part by a fractional power of the
  sum with a faster growing dyadic weight.
* `ENNReal.tsum_mul_two_rpow_le` combines these bounds with a constant uniform in the ratio of
  the two exponents.
* `ENNReal.inv_one_sub_two_rpow_add_one_ne_top_iff`: the constant is finite exactly for `β > 0`.
* `ENNReal.ofReal_two_zpow_rpow`: the `ℝ≥0∞` image of an integer power of two raised to a real
  exponent is the dyadic weight with the product exponent.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., proof of Theorem 6.2.7.

* P. Gérard, Y. Meyer, F. Oru, *Inégalités de Sobolev précisées*, Séminaire EDP (Polytechnique)
  1996–1997, exp. no. 4, Lemme 4 ((3.3), p. IV-4).
-/

public section

namespace TauCeti

open Finset

/-- For `b > 1` and `δ > 0`, summing `min (b ^ j u) ((b ^ j u) ^ (-δ))` over any finite set of
integers `j` gives at most `(1 - b⁻¹)⁻¹ + (1 - b ^ (-δ))⁻¹`, independently of `u`. For `b = 2` the
first summand is `2`. -/
theorem sum_min_zpow_mul_rpow_neg_le {b δ : ℝ} (hb : 1 < b) (hδ : 0 < δ) (u : ℝ) (s : Finset ℤ) :
    ∑ j ∈ s, min (b ^ j * u) ((b ^ j * u) ^ (-δ)) ≤ (1 - b⁻¹)⁻¹ + (1 - b ^ (-δ))⁻¹ := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  set q : ℝ := b ^ (-δ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  -- For `u ≤ 0` every term is nonpositive.
  obtain hu | hu := le_or_gt u 0
  · exact (sum_nonpos fun j _ ↦ (min_le_left _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu)).trans
      (add_nonneg (inv_nonneg.2 (sub_nonneg.2 hb1.le)) (inv_nonneg.2 (sub_nonneg.2 hq1.le)))
  obtain ⟨m, hlo, hhi⟩ := exists_mem_Ico_zpow hu hb
  -- The comparison function on `ℤ`: `b ^ (i + 1)` for `i < 0` and `q ^ i` for `i ≥ 0`.
  set f : ℤ → ℝ := fun i ↦ if i < 0 then b ^ (i + 1) else q ^ i
  have hf : HasSum f ((1 - q)⁻¹ + (1 - b⁻¹)⁻¹) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · convert hasSum_geometric_of_lt_one hq0 hq1 using 2 with n
      simp [f]
    · convert hasSum_geometric_of_lt_one (inv_nonneg.2 hb0.le) hb1 using 2 with n
      have hn : (-((n : ℤ) + 1)) < 0 := by omega
      simp only [f, hn, ite_true]
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, zpow_neg, zpow_natCast, inv_pow]
  -- Since `b ^ m ≤ u < b ^ (m + 1)`, the term of index `j` is at most `f (j + m)`.
  have hterm (j : ℤ) : min (b ^ j * u) ((b ^ j * u) ^ (-δ)) ≤ f (j + m) := by
    by_cases hj : j + m < 0
    · simp only [f, hj, ite_true]
      refine (min_le_left _ _).trans ?_
      rw [add_assoc, zpow_add₀ hb0.ne']
      gcongr
    · simp only [f, hj, ite_false]
      refine (min_le_right _ _).trans ?_
      rw [Real.rpow_zpow_comm hb0.le, zpow_add₀ hb0.ne']
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
  calc ∑ j ∈ s, min (b ^ j * u) ((b ^ j * u) ^ (-δ)) ≤ ∑ j ∈ s, f (j + m) :=
        sum_le_sum fun j _ ↦ hterm j
    _ = ∑ i ∈ s.map (addRightEmbedding m), f i := by simp
    _ ≤ (1 - q)⁻¹ + (1 - b⁻¹)⁻¹ := sum_le_hasSum _ (fun i _ ↦ by positivity) hf
    _ = (1 - b⁻¹)⁻¹ + (1 - q)⁻¹ := add_comm _ _

/-- For `b > 1` and `δ > 0`, the series of `min (b ^ j u) ((b ^ j u) ^ (-δ))` over `j ∈ ℤ`, in
`ℝ≥0∞`, is at most `(1 - b⁻¹)⁻¹ + (1 - b ^ (-δ))⁻¹`, independently of `u`. This is the series form
of `sum_min_zpow_mul_rpow_neg_le`. -/
theorem tsum_ofReal_min_zpow_mul_rpow_neg_le {b δ : ℝ} (hb : 1 < b) (hδ : 0 < δ) (u : ℝ) :
    ∑' j : ℤ, ENNReal.ofReal (min (b ^ j * u) ((b ^ j * u) ^ (-δ))) ≤
      ENNReal.ofReal ((1 - b⁻¹)⁻¹ + (1 - b ^ (-δ))⁻¹) := by
  obtain hu | hu := le_or_gt u 0
  · -- Every term is nonpositive.
    have h0 (j : ℤ) : ENNReal.ofReal (min (b ^ j * u) ((b ^ j * u) ^ (-δ))) = 0 :=
      ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu))
    simp [h0]
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    exact ENNReal.ofReal_le_ofReal (sum_min_zpow_mul_rpow_neg_le hb hδ u s)

/-- With `u = 2^j r`, the term `(2^j)^s (1 + 2^j r)^(-t)` is `r^(-s)` times
`u^s (1 + u)^(-t) ≤ min (u^s) ((u^s)^(-δ))`, where `u^s = b^j r^s` for `b = 2^s` and
`δ = (t - s) / s`. -/
private theorem rpow_mul_one_add_rpow_neg_le_mul_min {s t r : ℝ} (hs : 0 < s) (hst : s < t)
    (hr : 0 < r) (j : ℤ) :
    ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t) ≤ r ^ (-s) *
      min ((2 ^ s) ^ j * r ^ s) (((2 ^ s) ^ j * r ^ s) ^ (-((t - s) / s))) := by
  set u : ℝ := 2 ^ j * r
  have hu : 0 < u := by positivity
  have hbj : ((2 : ℝ) ^ s) ^ j * r ^ s = u ^ s := by
    simp only [u]
    rw [Real.rpow_zpow_comm zero_le_two, Real.mul_rpow (by positivity) hr.le]
  have hj : ((2 : ℝ) ^ j) ^ s = r ^ (-s) * u ^ s := by
    simp only [u]
    rw [Real.mul_rpow (by positivity) hr.le, Real.rpow_neg hr.le, mul_left_comm,
      inv_mul_cancel₀ (by positivity), mul_one]
  rw [hbj, hj, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
  · exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  · have hsδ : s * -((t - s) / s) = s + -t := by
      field_simp
      ring
    rw [← Real.rpow_mul hu.le, hsδ, Real.rpow_add hu]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hu (le_add_of_nonneg_left zero_le_one) (by linarith))
      (by positivity)

/-- **Two-sided dyadic sums with polynomial decay.** For `0 < s < t` there is `C ≥ 0` such that
for every `r > 0` the series `∑ⱼ (2^j)^s (1 + 2^j r)^(-t)` over `j ∈ ℤ` converges, with sum
at most
`C r^(-s)`. -/
theorem exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      Summable (fun j : ℤ ↦ ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t)) ∧
        ∑' j : ℤ, ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t) ≤ C * r ^ (-s) := by
  -- The terms are bounded by `r^(-s) min (b^j r^s) ((b^j r^s)^(-δ))`, whose finite sums are
  -- bounded uniformly in `r` by `sum_min_zpow_mul_rpow_neg_le`.
  set b : ℝ := 2 ^ s
  set δ : ℝ := (t - s) / s
  have hb : 1 < b := Real.one_lt_rpow one_lt_two hs
  have hδ : 0 < δ := div_pos (by linarith) hs
  set C : ℝ := (1 - b⁻¹)⁻¹ + (1 - b ^ (-δ))⁻¹
  have hC : 0 ≤ C := by
    have := sub_pos.2 (inv_lt_one_of_one_lt₀ hb)
    have := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith : -δ < 0))
    positivity
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  set f : ℤ → ℝ := fun j ↦ ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t)
  have hf0 : ∀ j, 0 ≤ f j := fun j ↦ by positivity
  have hsum (T : Finset ℤ) : ∑ j ∈ T, f j ≤ C * r ^ (-s) := by
    calc ∑ j ∈ T, f j
        ≤ ∑ j ∈ T, r ^ (-s) * min (b ^ j * r ^ s) ((b ^ j * r ^ s) ^ (-δ)) :=
          sum_le_sum fun j _ ↦ rpow_mul_one_add_rpow_neg_le_mul_min hs hst hr j
      _ = r ^ (-s) * ∑ j ∈ T, min (b ^ j * r ^ s) ((b ^ j * r ^ s) ^ (-δ)) :=
          (mul_sum _ _ _).symm
      _ ≤ r ^ (-s) * C :=
          mul_le_mul_of_nonneg_left (sum_min_zpow_mul_rpow_neg_le hb hδ _ T) (by positivity)
      _ = C * r ^ (-s) := mul_comm _ _
  exact ⟨summable_of_sum_le hf0 hsum, Real.tsum_le_of_sum_le hf0 hsum⟩

/-- **Dyadic sums with polynomial decay.** For `0 < s < t` there is `C ≥ 0` such that for every
`r > 0` the series `∑ⱼ (2^j)^s (1 + 2^j r)^(-t)` over `j ∈ ℕ` converges, with sum at most
`C r^(-s)`. -/
theorem exists_tsum_rpow_mul_one_add_rpow_neg_le {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      Summable (fun j : ℕ ↦ ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t)) ∧
        ∑' j : ℕ, ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t) ≤ C * r ^ (-s) := by
  -- The sum over `ℕ` is the sum over `ℤ` restricted along `ℕ ↪ ℤ`.
  obtain ⟨C, hC, h⟩ := exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le hs hst
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := h r hr
  have he : (fun j : ℕ ↦ ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t)) =
      (fun j : ℤ ↦ ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-t)) ∘ ((↑) : ℕ → ℤ) := by
    funext j
    simp only [Function.comp_apply, zpow_natCast]
  rw [he]
  exact ⟨hsum.comp_injective Nat.cast_injective,
    (tsum_comp_le_tsum_of_inj hsum (fun j ↦ by positivity) Nat.cast_injective).trans hle⟩

/-- **Summing two dyadic bounds.** For `0 < α < 1` there is `C ≥ 0` such that every nonnegative
sequence with `2^{jα} gⱼ ≤ a` and `2^{jα} gⱼ ≤ b 2^j d` for all `j`, where `a, b, d ≥ 0`, is
summable with `∑ⱼ gⱼ ≤ C (a + b) d^α`. -/
theorem exists_tsum_le_mul_rpow_of_rpow_mul_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℕ → ℝ) {a b d : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ d → (∀ j, 0 ≤ g j) →
      (∀ j : ℕ, 2 ^ (α * j) * g j ≤ a) → (∀ j : ℕ, 2 ^ (α * j) * g j ≤ b * 2 ^ j * d) →
      Summable g ∧ ∑' j, g j ≤ C * (a + b) * d ^ α := by
  -- The ratios `q = 2^{-α} < 1` of the first bounds and `2 q = 2^{1-α} > 1` of the second.
  set q : ℝ := ((2 : ℝ) ^ α)⁻¹ with hq_def
  have h2α : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα0
  have h2α' : (2 : ℝ) ^ α < 2 := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα1
  have hq0 : 0 < q := inv_pos.2 (by positivity)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ h2α
  have h2q : 1 < 2 * q := by
    rw [hq_def, ← div_eq_mul_inv, one_lt_div (by positivity)]
    exact h2α'
  have hpow : ∀ j : ℕ, (2 : ℝ) ^ (α * j) = (q ^ j)⁻¹ := fun j ↦ by
    rw [hq_def, inv_pow, inv_inv, Real.rpow_mul_natCast zero_le_two]
  set C₁ : ℝ := (1 - q)⁻¹
  set C₂ : ℝ := 2 * q * (2 * q - 1)⁻¹
  have hC₁ : 0 ≤ C₁ := by have := sub_pos.2 hq1; positivity
  have hC₂ : 0 ≤ C₂ := by have := sub_pos.2 h2q; positivity
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g a b d ha0 hb0 hd0 hg0 ha hb ↦ ?_⟩
  have hga : ∀ j, g j ≤ a * q ^ j := fun j ↦ by
    have h := ha j
    rw [hpow, inv_mul_le_iff₀ (by positivity)] at h
    linarith
  have hgb : ∀ j, g j ≤ b * d * (2 * q) ^ j := fun j ↦ by
    have h := hb j
    rw [hpow, inv_mul_le_iff₀ (by positivity)] at h
    calc g j ≤ q ^ j * (b * 2 ^ j * d) := h
      _ = b * d * (2 * q) ^ j := by ring
  have hgeo := summable_geometric_of_lt_one hq0.le hq1
  have hgs : Summable g := Summable.of_nonneg_of_le hg0 hga (hgeo.mul_left a)
  refine ⟨hgs, ?_⟩
  rcases le_or_gt 1 d with hd | hd
  · -- For `d ≥ 1` the first bounds suffice.
    calc ∑' j, g j ≤ ∑' j, a * q ^ j := hgs.tsum_le_tsum hga (hgeo.mul_left a)
      _ = a * C₁ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
      _ ≤ (C₁ + C₂) * (a + b) * 1 := by nlinarith
      _ ≤ (C₁ + C₂) * (a + b) * d ^ α := by
          gcongr
          exact Real.one_le_rpow hd hα0.le
  rcases hd0.eq_or_lt with hd0 | hd0
  · -- For `d = 0` the second bounds vanish.
    have hg : ∀ j, g j = 0 := fun j ↦ le_antisymm ((hgb j).trans_eq (by simp [← hd0])) (hg0 j)
    simp only [hg, tsum_zero]
    positivity
  -- For `0 < d < 1` split the sum at the scale `J` with `1 < 2^J d ≤ 2`: the second bounds sum
  -- to `b C₂ d^α` below it, and the first bounds to `a C₁ d^α` above it.
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (one_le_inv₀ hd0 |>.2 hd.le) one_lt_two
  set J := n + 1
  set t := (2 : ℝ) ^ J * d
  have ht1 : 1 < t := by
    have h := mul_lt_mul_of_pos_right hn2 hd0
    rwa [inv_mul_cancel₀ hd0.ne'] at h
  have ht2 : t ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hn1 hd0.le
    rw [inv_mul_cancel₀ hd0.ne'] at h
    calc t = 2 * (2 ^ n * d) := by simp only [t, J, pow_succ]; ring
      _ ≤ 2 := by linarith
  -- `q^J t^α = d^α`, since `t = 2^J d`.
  have hqJ : q ^ J * t ^ α = d ^ α := by
    have h2J : ((2 : ℝ) ^ J) ^ α = ((2 : ℝ) ^ α) ^ J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two,
        Real.rpow_natCast]
    rw [Real.mul_rpow (by positivity) hd0.le, h2J, hq_def, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  have hqd : q ^ J ≤ d ^ α := by
    rw [← hqJ]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ht1.le hα0.le)
  have hdq : d * (2 * q) ^ J ≤ 2 * q * d ^ α := by
    have ht : t ^ (1 - α) * t ^ α = t := by
      rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
    have h2 : (2 : ℝ) ^ (1 - α) = 2 * q := by
      rw [Real.rpow_sub two_pos, Real.rpow_one, hq_def, div_eq_mul_inv]
    calc d * (2 * q) ^ J = t ^ (1 - α) * (q ^ J * t ^ α) := by
          rw [← mul_assoc, mul_comm _ (q ^ J), mul_assoc, ht]
          simp only [t]
          ring
      _ ≤ 2 ^ (1 - α) * d ^ α := by
          rw [hqJ]
          gcongr
      _ = 2 * q * d ^ α := by rw [h2]
  have hlow : ∑ j ∈ range J, g j ≤ b * C₂ * d ^ α := by
    have := sub_pos.2 h2q
    calc ∑ j ∈ range J, g j ≤ ∑ j ∈ range J, b * d * (2 * q) ^ j := sum_le_sum fun j _ ↦ hgb j
      _ = b * d * (((2 * q) ^ J - 1) / (2 * q - 1)) := by rw [← mul_sum, geom_sum_eq h2q.ne']
      _ ≤ b * (d * (2 * q) ^ J) * (2 * q - 1)⁻¹ := by
          rw [div_eq_mul_inv, ← mul_assoc, mul_assoc b]
          gcongr
          linarith
      _ ≤ b * (2 * q * d ^ α) * (2 * q - 1)⁻¹ := by gcongr
      _ = b * C₂ * d ^ α := by ring
  have hhigh : ∑' j, g (j + J) ≤ a * C₁ * d ^ α := by
    calc ∑' j, g (j + J) ≤ ∑' j, a * q ^ J * q ^ j :=
          ((summable_nat_add_iff J).2 hgs).tsum_le_tsum
            (fun j ↦ (hga (j + J)).trans_eq (by ring)) (hgeo.mul_left _)
      _ = a * C₁ * q ^ J := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
          ring
      _ ≤ a * C₁ * d ^ α := by gcongr
  rw [← hgs.sum_add_tsum_nat_add J]
  have : 0 ≤ d ^ α := by positivity
  nlinarith [mul_nonneg ha0 hC₂, mul_nonneg hb0 hC₁]

/-- For `r ≥ ρ > 0`, the term `(2^j)^s (1 + 2^j r)^(-N)` is at most `ρ^(-N) q^j` with
`q = 2^(s - N)`: a geometric sequence, of ratio `q < 1` when `s < N`. -/
theorem rpow_mul_one_add_rpow_neg_le {s ρ r : ℝ} {N : ℕ} (hρ : 0 < ρ) (hr : ρ ≤ r) (j : ℕ) :
    ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-(N : ℝ)) ≤
      ρ ^ (-(N : ℝ)) * ((2 : ℝ) ^ (s - N)) ^ j := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hle : (1 + 2 ^ j * r) ^ (-(N : ℝ)) ≤ (2 ^ j * ρ) ^ (-(N : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by simp)
  calc ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-(N : ℝ))
      ≤ ((2 : ℝ) ^ j) ^ s * (2 ^ j * ρ) ^ (-(N : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ρ ^ (-(N : ℝ)) * ((2 : ℝ) ^ j) ^ (s + -(N : ℝ)) := by
        rw [Real.mul_rpow h2.le hρ.le, Real.rpow_add h2]
        ring
    _ = ρ ^ (-(N : ℝ)) * ((2 : ℝ) ^ (s - N)) ^ j := by
        rw [← sub_eq_add_neg, Real.rpow_pow_comm zero_le_two]

/-- **Summing interpolated dyadic bounds.** For `0 < δ < 1` and `0 < s + δ < N (1 - δ)` there is
`E ≥ 0` such that, if `L = ∑ⱼ fⱼ` in a normed group with `‖fⱼ‖ ≤ D (2^j)^(s + 1) d` and
`‖fⱼ‖ ≤ C (2^j)^s (1 + 2^j r)^(-N)` for all `j`, where `C, D, d ≥ 0` and `r > 0`, then
`‖L‖ ≤ E D^δ C^(1 - δ) d^δ r^(-(s + δ))`. -/
theorem exists_norm_le_of_hasSum_of_le_of_le {s δ : ℝ} {N : ℕ} (hsδ : 0 < s + δ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN : s + δ < N * (1 - δ)) :
    ∃ E, 0 ≤ E ∧ ∀ {F : Type*} [NormedAddCommGroup F] {f : ℕ → F} {L : F} {C D d r : ℝ},
      HasSum f L → 0 ≤ C → 0 ≤ D → 0 ≤ d → 0 < r →
      (∀ j, ‖f j‖ ≤ D * ((2 : ℝ) ^ j) ^ (s + 1) * d) →
      (∀ j, ‖f j‖ ≤ C * ((2 : ℝ) ^ j) ^ s * (1 + 2 ^ j * r) ^ (-(N : ℝ))) →
      ‖L‖ ≤ E * D ^ δ * C ^ (1 - δ) * d ^ δ * r ^ (-(s + δ)) := by
  obtain ⟨E, hE0, hE⟩ := exists_tsum_rpow_mul_one_add_rpow_neg_le hsδ hN
  refine ⟨E, hE0, fun {F} _ {f L C D d r} hf hC hD hd hr hA hB ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hE r hr
  set c := D ^ δ * C ^ (1 - δ) * d ^ δ with hc
  -- The interpolated bound of the `j`-th term.
  have hterm (j : ℕ) : ‖f j‖ ≤ c * (((2 : ℝ) ^ j) ^ (s + δ) *
      (1 + 2 ^ j * r) ^ (-(N * (1 - δ)))) := by
    refine (Real.le_rpow_mul_rpow_of_le_of_le (norm_nonneg _) (hA j) (hB j) hδ0.le
      hδ1.le).trans_eq ?_
    have hexp : ((2 : ℝ) ^ j) ^ (s + δ) = ((2 : ℝ) ^ j) ^ ((s + 1) * δ) *
        ((2 : ℝ) ^ j) ^ (s * (1 - δ)) := by
      rw [← Real.rpow_add (by positivity)]
      ring_nf
    rw [hexp, show -(N * (1 - δ)) = -(N : ℝ) * (1 - δ) by ring, hc]
    simp (disch := positivity) only [Real.mul_rpow, ← Real.rpow_mul]
    ring
  calc ‖L‖ ≤ c * ∑' j : ℕ, ((2 : ℝ) ^ j) ^ (s + δ) * (1 + 2 ^ j * r) ^ (-(N * (1 - δ))) :=
        tsum_of_norm_bounded (hsum.mul_left c).hasSum hterm |>.trans_eq' (by rw [hf.tsum_eq])
          |>.trans_eq (tsum_mul_left)
    _ ≤ c * (E * r ^ (-(s + δ))) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = E * D ^ δ * C ^ (1 - δ) * d ^ δ * r ^ (-(s + δ)) := by ring

/-- **Summing blocks with a dyadic gain.** In a complete seminormed group, let `C ≥ 0` and let
the exponents satisfy `tₖ ≥ k`. If `2^{s tₖ} aₖ ≤ M` and `‖gₖ‖ ≤ C 2^{(s - 1) tₖ} aₖ` for all
`k`, then each `‖gₖ‖` is at most `C M 2^{-k}`, so `∑ₖ gₖ` converges to some `w` with
`‖w‖ ≤ 2 C M`. This sums the Littlewood–Paley blocks of a Besov element of regularity `s` after
the Bessel potential `J^{s-1}`, which gains a factor `2^{-tₖ}` over the weights `2^{s tₖ}`. -/
theorem exists_hasSum_and_norm_le_of_two_rpow_mul_le {X : Type*} [SeminormedAddCommGroup X]
    [CompleteSpace X] {g : ℕ → X} {a t : ℕ → ℝ} {s C M : ℝ} (hC : 0 ≤ C)
    (ht : ∀ k : ℕ, (k : ℝ) ≤ t k) (ha : ∀ k, 2 ^ (s * t k) * a k ≤ M)
    (hg : ∀ k, ‖g k‖ ≤ C * 2 ^ ((s - 1) * t k) * a k) :
    ∃ w, HasSum g w ∧ ‖w‖ ≤ 2 * C * M := by
  have hterm (k : ℕ) : ‖g k‖ ≤ C * M * (1 / 2) ^ k := by
    have h1 : ‖g k‖ ≤ C * M * 2 ^ (-t k) :=
      calc ‖g k‖ ≤ C * 2 ^ ((s - 1) * t k) * a k := hg k
        _ = C * (2 ^ (-t k) * 2 ^ (s * t k)) * a k := by
          rw [← Real.rpow_add two_pos]
          ring_nf
        _ = C * 2 ^ (-t k) * (2 ^ (s * t k) * a k) := by ring
        _ ≤ C * 2 ^ (-t k) * M := mul_le_mul_of_nonneg_left (ha k) (by positivity)
        _ = C * M * 2 ^ (-t k) := by ring
    have hCM : 0 ≤ C * M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (by positivity)
    have hpow : (2 : ℝ) ^ (-t k) ≤ (1 / 2) ^ k := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (ht k))
    exact h1.trans (mul_le_mul_of_nonneg_left hpow hCM)
  have hgeom := hasSum_geometric_two.mul_left (C * M)
  obtain ⟨w, hw⟩ := hgeom.summable.of_norm_bounded hterm
  exact ⟨w, hw, (hw.norm_le_of_bounded hgeom hterm).trans_eq (by ring)⟩

/-- **Counting comparable dyadic scales.** If `Q ≥ 1`, at most `2Q + 1` indices `k` satisfy both
`2^j ≤ Q 2^k` and `2^k ≤ Q 2^j`. -/
theorem card_filter_two_pow_le_mul_two_pow_le (s : Finset ℕ) (j : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    ((s.filter fun k ↦ (2 : ℝ) ^ j ≤ Q * 2 ^ k ∧ (2 : ℝ) ^ k ≤ Q * 2 ^ j).card : ℝ) ≤
      2 * Q + 1 := by
  set d := ⌊Q⌋₊
  -- A power `2^i ≤ Q` has `i < 2^i ≤ Q`, so `i ≤ d`.
  have hd {i l : ℕ} (h : (2 : ℝ) ^ i ≤ Q * 2 ^ l) : i - l ≤ d := by
    refine Nat.le_floor ((Nat.cast_le.2 (Nat.lt_two_pow_self).le).trans ?_)
    rcases le_total l i with hli | hil
    · rw [Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ^ (i - l) * 2 ^ l ≤ Q * 2 ^ l := by rwa [← pow_add, Nat.sub_add_cancel hli]
      exact le_of_mul_le_mul_right h2 (by positivity)
    · simpa [Nat.sub_eq_zero_of_le hil] using hQ
  have hsub : (s.filter fun k ↦ (2 : ℝ) ^ j ≤ Q * 2 ^ k ∧ (2 : ℝ) ^ k ≤ Q * 2 ^ j) ⊆
      Finset.Icc (j - d) (j + d) := fun k hk ↦ by
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hk).2
    have := hd h₁
    have := hd h₂
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  calc ((s.filter fun k ↦ (2 : ℝ) ^ j ≤ Q * 2 ^ k ∧ (2 : ℝ) ^ k ≤ Q * 2 ^ j).card : ℝ)
      ≤ (Finset.Icc (j - d) (j + d)).card := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ 2 * d + 1 := by
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : j + d + 1 - (j - d) ≤ 2 * d + 1)
    _ ≤ 2 * Q + 1 := by gcongr; exact Nat.floor_le (by linarith)

/-- If `2^j ≤ Q 2^k` and `2^k ≤ Q 2^j`, then `2^{σ (j - k)} ≤ Q ^ |σ|` for every real `σ`. -/
theorem two_rpow_mul_sub_le_rpow_abs {j k : ℕ} {Q : ℝ} (h₁ : (2 : ℝ) ^ j ≤ Q * 2 ^ k)
    (h₂ : (2 : ℝ) ^ k ≤ Q * 2 ^ j) (σ : ℝ) :
    (2 : ℝ) ^ (σ * ((j : ℝ) - k)) ≤ Q ^ |σ| := by
  have hle {i l : ℕ} (h : (2 : ℝ) ^ i ≤ Q * 2 ^ l) : (2 : ℝ) ^ ((i : ℝ) - l) ≤ Q := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, div_le_iff₀ (by positivity)]
    exact h
  rcases le_total 0 σ with hσ | hσ
  · rw [abs_of_nonneg hσ, mul_comm, Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow (by positivity) (hle h₁) hσ
  · rw [abs_of_nonpos hσ, show σ * ((j : ℝ) - k) = ((k : ℝ) - j) * -σ by ring,
      Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow (by positivity) (hle h₂) (by linarith)

/-- For `u > 0`, the weights `2^{u(j-k)}` of the indices `j < k` in any finite set of integers sum
to at most `1 / (2^u - 1)`, the sum of the geometric series of ratio `2^{-u}` without its first
term. -/
theorem sum_ite_two_rpow_le {u : ℝ} (hu : 0 < u) (F : Finset ℤ) (k : ℤ) :
    ∑ j ∈ F, (if j < k then (2 : ℝ) ^ (u * (j - k : ℝ)) else 0) ≤ 1 / (2 ^ u - 1) := by
  set q : ℝ := (2 : ℝ) ^ (-u)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have key : ∀ j ∈ F.filter (· < k), (2 : ℝ) ^ (u * (j - k : ℝ)) = q * q ^ (k - j - 1).toNat := by
    intro j hj
    have hjk : j < k := (Finset.mem_filter.1 hj).2
    have hcast : (((k - j - 1).toNat : ℕ) : ℝ) = k - j - 1 := by
      have : ((k - j - 1).toNat : ℤ) = k - j - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [← Real.rpow_natCast, hcast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    congr 1
    ring
  rw [← Finset.sum_filter, Finset.sum_congr rfl key, ← Finset.mul_sum,
    ← Finset.sum_image (g := fun j : ℤ ↦ (k - j - 1).toNat) (f := fun n : ℕ ↦ q ^ n)]
  · calc q * ∑ n ∈ (F.filter (· < k)).image fun j : ℤ ↦ (k - j - 1).toNat, q ^ n
        ≤ q * ∑' n : ℕ, q ^ n :=
          mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
            (summable_geometric_of_lt_one hq0 hq1)) hq0
      _ = 1 / (2 ^ u - 1) := by
          have h2 : (1 : ℝ) < 2 ^ u := Real.one_lt_rpow one_lt_two hu
          rw [tsum_geometric_of_lt_one hq0 hq1, show q = (2 ^ u)⁻¹ from Real.rpow_neg zero_le_two u]
          field_simp
  · intro x hx y hy hxy
    have := (Finset.mem_filter.1 hx).2
    have := (Finset.mem_filter.1 hy).2
    simp only at hxy
    omega

open scoped ENNReal NNReal

/-- A power bound on a sequence bounds its weighted dyadic sum by a geometric series.
The constant may be infinite, and no convergence assumption is required. -/
theorem tsum_dyadic_rpow_le_of_le_mul_rpow {f : ℕ → ℝ≥0∞} {C : ℝ≥0∞} {a c b : ℝ}
    (hb : 0 ≤ b) (h : ∀ k : ℕ, f (2 ^ k) ≤ C * ((2 : ℝ≥0∞) ^ k) ^ c) :
    (∑' k : ℕ, (((2 : ℝ≥0∞) ^ k) ^ a * f (2 ^ k)) ^ b) ≤
      C ^ b * (1 - (2 : ℝ≥0∞) ^ ((a + c) * b))⁻¹ := by
  calc
    _ ≤ ∑' k : ℕ, C ^ b * ((2 : ℝ≥0∞) ^ ((a + c) * b)) ^ k := by
      apply tsum_le_tsum
      intro k
      calc
        _ ≤ (((2 : ℝ≥0∞) ^ k) ^ a * (C * ((2 : ℝ≥0∞) ^ k) ^ c)) ^ b := by
          exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (h k)) hb
        _ = (C * ((2 : ℝ≥0∞) ^ k) ^ (a + c)) ^ b := by
          rw [ENNReal.rpow_add _ _ (by positivity) (by finiteness)]
          ac_rfl
        _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hb, ← ENNReal.rpow_mul, ENNReal.pow_rpow_comm]
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- `m ↦ 2^{-r|m|}` is summable over `ℤ` for `r > 0`: it is the bilateral geometric series of ratio
`2^{-r} < 1`. -/
theorem summable_two_rpow_neg_mul_abs {r : ℝ} (hr : 0 < r) :
    Summable fun m : ℤ ↦ (2 : ℝ) ^ (-r * |(m : ℝ)|) := by
  refine (summable_pow_natAbs (r := (2 : ℝ) ^ (-r)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).congr fun m ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_natAbs, Int.cast_abs]

/-- `∑_{m ∈ ℤ} 2^{-ε |m|}` is finite for `ε > 0`: it is the bilateral geometric series of ratio
`2^{-ε} < 1`. -/
theorem tsum_two_rpow_neg_mul_abs_ne_top {ε : ℝ} (hε : 0 < ε) :
    ∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(ε * |(m : ℝ)|)) ≠ ∞ := by
  have hterm (m : ℤ) :
      (2 : ℝ≥0∞) ^ (-(ε * |(m : ℝ)|)) = ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(m : ℝ)|)) := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat, neg_mul]
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (summable_two_rpow_neg_mul_abs hε)]
  exact ENNReal.ofReal_ne_top

/-- The weights `j ↦ 2^{-c|k - j|}` over `ℕ` sum to at most the bilateral geometric series
`∑_{m ∈ ℤ} 2^{-c|m|}`, for every `k`: the map `j ↦ j - k` embeds `ℕ` into `ℤ`. -/
theorem tsum_two_rpow_neg_mul_abs_natCast_sub_le (c : ℝ) (k : ℕ) :
    ∑' j : ℕ, (2 : ℝ≥0∞) ^ (-(c * |(k : ℝ) - j|)) ≤
      ∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(c * |(m : ℝ)|)) := by
  have hinj : Function.Injective fun j : ℕ ↦ (j : ℤ) - k := fun i j h ↦ by simpa using h
  refine (tsum_congr fun j : ℕ ↦ ?_).trans_le (tsum_comp_le_tsum_of_injective hinj
    fun m : ℤ ↦ (2 : ℝ≥0∞) ^ (-(c * |(m : ℝ)|)))
  push_cast
  rw [abs_sub_comm]

/-- For `σ ≥ 1` and `ε > 0`, `∑_{j ∈ ℤ} 2^{-ε |x - σ j|}` is bounded uniformly in `x`: the points
`σ j` are `1`-separated, so the sum is at most `2^ε ∑_{m ∈ ℤ} 2^{-ε |m|}`. -/
theorem tsum_two_rpow_neg_mul_abs_sub_le {σ ε : ℝ} (hσ : 1 ≤ σ) (hε : 0 < ε) (x : ℝ) :
    ∑' j : ℤ, (2 : ℝ≥0∞) ^ (-(ε * |x - σ * j|)) ≤
      2 ^ ε * ∑' m : ℤ, (2 : ℝ≥0∞) ^ (-(ε * |(m : ℝ)|)) := by
  have hσ0 : 0 < σ := one_pos.trans_le hσ
  have hfl := Int.floor_le (x / σ)
  have hlt := Int.lt_floor_add_one (x / σ)
  set n : ℤ := ⌊x / σ⌋
  have hj (j : ℤ) : (2 : ℝ≥0∞) ^ (-(ε * |x - σ * j|)) ≤
      2 ^ ε * (2 : ℝ≥0∞) ^ (-(ε * |((j - n : ℤ) : ℝ)|)) := by
    rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
    refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    -- `|x - σ j| ≥ |x / σ - j| ≥ |j - n| - 1`.
    have h1 : |x / σ - j| ≤ |x - σ * j| := by
      rw [show x - σ * j = σ * (x / σ - j) by field_simp, abs_mul, abs_of_pos hσ0]
      exact le_mul_of_one_le_left (abs_nonneg _) hσ
    have h2 : |((j - n : ℤ) : ℝ)| - 1 ≤ |x / σ - j| := by
      have h := abs_sub_le (j : ℝ) (x / σ) (n : ℝ)
      rw [abs_sub_comm (j : ℝ) (x / σ), abs_of_nonneg (by linarith : 0 ≤ x / σ - n)] at h
      push_cast
      linarith
    nlinarith
  calc _ ≤ ∑' j : ℤ, 2 ^ ε * (2 : ℝ≥0∞) ^ (-(ε * |((j - n : ℤ) : ℝ)|)) := tsum_le_tsum hj
    _ = 2 ^ ε * ∑' j : ℤ, (2 : ℝ≥0∞) ^ (-(ε * |((j - n : ℤ) : ℝ)|)) := ENNReal.tsum_mul_left
    _ = _ := by
        congr 1
        exact (Equiv.subRight n).tsum_eq fun m : ℤ ↦ (2 : ℝ≥0∞) ^ (-(ε * |(m : ℝ)|))

/-- **Splitting a shifted weight.** For `b > 0`, the weight `(b^{j+k})^s` of the index `j + k` is
the product of the weights `(b^j)^s` and `(b^k)^s`. -/
theorem ofReal_zpow_add_rpow {b : ℝ} (hb : 0 < b) (s : ℝ) (j k : ℤ) :
    ENNReal.ofReal ((b ^ (j + k)) ^ s) =
      ENNReal.ofReal ((b ^ j) ^ s) * ENNReal.ofReal ((b ^ k) ^ s) := by
  rw [zpow_add₀ hb.ne', Real.mul_rpow (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity)]

/-- Express the extended nonnegative value of a real dyadic weight as an extended power of two. -/
theorem _root_.ENNReal.ofReal_two_zpow_rpow (j : ℤ) (a : ℝ) :
    ENNReal.ofReal (((2 : ℝ) ^ j) ^ a) = (2 : ℝ≥0∞) ^ ((j : ℝ) * a) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
    ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
  norm_num

/-- **Shifting a dyadic weight.** Shifting the index of the weight `2^{lσ}` of a term `y` by `d`
costs the factor `2^{dσ}`: `∑_{d ∈ S} 2^{(d + l)σ} y = (∑_{d ∈ S} 2^{dσ}) 2^{lσ} y`. -/
theorem sum_ofReal_two_zpow_add_rpow_mul (σ : ℝ) (S : Finset ℤ) (l : ℤ) (y : ℝ≥0∞) :
    ∑ d ∈ S, ENNReal.ofReal (((2 : ℝ) ^ (d + l)) ^ σ) * y =
      ((∑ d ∈ S, (((2 : ℝ) ^ d) ^ σ).toNNReal : ℝ≥0) : ℝ≥0∞) *
        (ENNReal.ofReal (((2 : ℝ) ^ l) ^ σ) * y) := by
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [ENNReal.ofNNReal_toNNReal, ofReal_zpow_add_rpow two_pos]
  ring

/-- **Dyadic weights over a window.** If `w k` vanishes for `k` outside the window
`j - L < k < j + L` and is at most `B` inside it, then
`∑ₖ 2^{kσ} w k ≤ (∑_{-L < d < L} 2^{dσ}) 2^{jσ} B`. -/
theorem tsum_ofReal_two_zpow_rpow_mul_le_of_eq_zero (σ : ℝ) {L : ℕ} {j : ℤ} {w : ℤ → ℝ≥0∞}
    {B : ℝ≥0∞} (hfar : ∀ k ∉ Finset.Ioo (j - L) (j + L), w k = 0)
    (hnear : ∀ k ∈ Finset.Ioo (j - L) (j + L), w k ≤ B) :
    ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * w k ≤
      ((∑ d ∈ Finset.Ioo (-(L : ℤ)) L, (((2 : ℝ) ^ d) ^ σ).toNNReal : ℝ≥0) : ℝ≥0∞) *
        (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * B) := by
  rw [tsum_eq_sum (s := Finset.Ioo (j - L) (j + L)) fun k hk ↦ by rw [hfar k hk, mul_zero],
    show Finset.Ioo (j - L) (j + L) = (Finset.Ioo (-(L : ℤ)) L).map (addRightEmbedding j) by
      rw [Finset.map_add_right_Ioo, neg_add_eq_sub, add_comm (L : ℤ)],
    Finset.sum_map, ← sum_ofReal_two_zpow_add_rpow_mul]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [addRightEmbedding_apply]
  gcongr
  refine hnear _ ?_
  rw [Finset.mem_Ioo] at hd ⊢
  omega

/-- **Window sums in weighted dyadic `ℓ^b` norms.** Let `1 ≤ b < ∞`. If each `a j` is at most `K`
times the window sum `∑_{j - L ≤ k < j + L} c k`, then
`(∑ⱼ (2^{jσ} a j)^b)^{1/b} ≤ C (∑ⱼ (2^{jσ} c j)^b)^{1/b}`, with `C` depending only on `σ`, `b`, `K`
and `L`. -/
theorem exists_tsum_ofReal_two_zpow_rpow_mul_rpow_le_of_le_sum_Ico (σ : ℝ) {b : ℝ} (hb : 1 ≤ b)
    (K : ℝ≥0) (L : ℕ) :
    ∃ C : ℝ≥0, ∀ {a c : ℤ → ℝ≥0∞}, (∀ j, a j ≤ K * ∑ k ∈ Finset.Ico (j - L) (j + L), c k) →
      (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * a j) ^ b) ^ b⁻¹ ≤
        C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * c j) ^ b) ^ b⁻¹ := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  set I := Finset.Ico (-(L : ℤ)) L
  set w : ℤ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ)
  -- `M` bounds the cost of moving the weight within the window.
  set M : ℝ≥0 := ∑ i ∈ I, (((2 : ℝ) ^ (-i)) ^ σ).toNNReal
  set A : ℝ≥0 := (K * M) ^ b * ((I.card : ℝ≥0) ^ (b - 1) * I.card)
  refine ⟨A ^ b⁻¹, fun {a c} h ↦ ?_⟩
  have hshift (j : ℤ) : w j * a j ≤ (K * M : ℝ≥0) * ∑ i ∈ I, w (i + j) * c (i + j) := by
    have hwin : Finset.Ico (j - L) (j + L) = I.map (addRightEmbedding j) := by
      rw [Finset.map_add_right_Ico, neg_add_eq_sub, add_comm (L : ℤ)]
    grw [h j, hwin, Finset.sum_map, mul_left_comm, ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← mul_assoc, addRightEmbedding_apply]
    gcongr
    calc w j = w (-i) * w (i + j) := by
          simp only [w]
          rw [← ofReal_zpow_add_rpow two_pos, neg_add_cancel_left]
      _ ≤ M * w (i + j) := by
          gcongr
          exact ENNReal.coe_le_coe.2 (Finset.single_le_sum
            (f := fun i : ℤ ↦ (((2 : ℝ) ^ (-i)) ^ σ).toNNReal) (fun _ _ ↦ zero_le) hi)
  have hpow (j : ℤ) : (w j * a j) ^ b ≤
      (((K * M) ^ b * (I.card : ℝ≥0) ^ (b - 1) : ℝ≥0) : ℝ≥0∞) *
        ∑ i ∈ I, (w (i + j) * c (i + j)) ^ b := by
    grw [hshift j, ENNReal.mul_rpow_of_nonneg _ _ hb0.le,
      ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hb]
    simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hb0.le,
      ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hb), ENNReal.coe_natCast, mul_assoc, le_refl]
  have hsum : ∑' j, (w j * a j) ^ b ≤ A * ∑' j, (w j * c j) ^ b := by
    have hi (i : ℤ) : ∑' j, (w (i + j) * c (i + j)) ^ b = ∑' j, (w j * c j) ^ b :=
      (Equiv.addLeft i).tsum_eq fun j ↦ (w j * c j) ^ b
    grw [tsum_le_tsum hpow, ENNReal.tsum_mul_left,
      Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    simp_rw [hi, A, Finset.sum_const, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  grw [hsum, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hb0.le),
    ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 hb0.le)]

/-- A sum over the truncation `-N ≤ k < N` is at most the sum over all of `ℤ`. -/
theorem sum_range_sub_le_tsum (f : ℤ → ℝ≥0∞) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), f ((i : ℤ) - N) ≤ ∑' k, f k := by
  rw [← Finset.sum_image (g := fun i : ℕ ↦ (i : ℤ) - N) (f := f)
    fun i _ i' _ h ↦ by simpa using h]
  exact sum_le_tsum _

/-- A series of extended nonnegative reals over `ℕ` is its first term plus the sum of its dyadic
blocks `2^k ≤ n < 2^{k+1}`. -/
theorem tsum_eq_add_tsum_sum_Ico_two_pow (u : ℕ → ℝ≥0∞) :
    ∑' n, u n = u 0 + ∑' k, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), u n := by
  have hfin (K : ℕ) : ∑ n ∈ Finset.range (2 ^ K), u n =
      u 0 + ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), u n := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right two_pos K.le_succ), ih,
        Finset.sum_range_succ, add_assoc]
  rw [ENNReal.tsum_eq_iSup_nat' (tendsto_pow_atTop_atTop_of_one_lt one_lt_two),
    ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  simp only [hfin]

/-- **Weighted window sums.** If `‖gⱼ‖ ≤ C ‖xⱼ‖` for every `j`, then
`2^{ks} ‖∑_{k - L ≤ j < k + L} gⱼ‖ ≤ max C 0 2^{|s| L} ∑_{k - L ≤ j < k + L} 2^{js} ‖xⱼ‖`. -/
theorem two_rpow_mul_norm_sum_Ico_le {G H : Type*} [SeminormedAddCommGroup G]
    [SeminormedAddCommGroup H] (s : ℝ) {C : ℝ} {g : ℕ → G} {x : ℕ → H}
    (hg : ∀ j, ‖g j‖ ≤ C * ‖x j‖) (k L : ℕ) :
    (2 : ℝ) ^ (s * k) * ‖∑ j ∈ Finset.Ico (k - L) (k + L), g j‖ ≤
      max C 0 * 2 ^ (|s| * L) * ∑ j ∈ Finset.Ico (k - L) (k + L), 2 ^ (s * j) * ‖x j‖ := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  calc 2 ^ (s * k) * ‖g j‖ ≤ 2 ^ (|s| * L) * 2 ^ (s * j) * (max C 0 * ‖x j‖) := by
        gcongr
        · exact Real.rpow_mul_natCast_le_of_mem_Ico' one_le_two s hj
        · exact (hg j).trans (by gcongr; exact le_max_left C 0)
    _ = _ := by ring

/-- **Weighted window sums over `ℤ`.** If `‖gⱼ‖ ≤ C ‖xⱼ‖` for every `j : ℤ`, then
`2^{js} ‖∑_{-L ≤ i < L} g_{j + i}‖ ≤ max C 0 2^{|s| L} ∑_{-L ≤ i < L} 2^{(j + i)s} ‖x_{j + i}‖`.
This is the `ℤ`-indexed form of `TauCeti.two_rpow_mul_norm_sum_Ico_le`, with the window written as
the shifts `j + i` of its centre. -/
theorem two_rpow_mul_norm_sum_Ico_add_le {G H : Type*} [SeminormedAddCommGroup G]
    [SeminormedAddCommGroup H] (s : ℝ) {C : ℝ} {g : ℤ → G} {x : ℤ → H}
    (hg : ∀ j, ‖g j‖ ≤ C * ‖x j‖) (j : ℤ) (L : ℕ) :
    (2 : ℝ) ^ (s * j) * ‖∑ i ∈ Finset.Ico (-(L : ℤ)) L, g (j + i)‖ ≤
      max C 0 * 2 ^ (|s| * L) *
        ∑ i ∈ Finset.Ico (-(L : ℤ)) L, 2 ^ (s * (j + i : ℤ)) * ‖x (j + i)‖ := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  have hji : |(j : ℝ) - ((j + i : ℤ) : ℝ)| ≤ L := by
    push_cast
    rw [sub_add_cancel_left, abs_neg]
    exact abs_le.2 ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2.le⟩
  calc 2 ^ (s * j) * ‖g (j + i)‖
      ≤ 2 ^ (|s| * L) * 2 ^ (s * (j + i : ℤ)) * (max C 0 * ‖x (j + i)‖) := by
        gcongr
        · exact Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two s hji
        · exact (hg (j + i)).trans (by gcongr; exact le_max_left C 0)
    _ = _ := by ring

/-- **Moving a dyadic weight onto a window.** If `xⱼ ≥ 0` and `yₖ ≥ 0` for
`j - N - 1 ≤ k < j + N + 1`, the weighted product `2^{(α + β) j} xⱼ ∑_{|k - j| ≤ N} yₖ` is at most
`2^{|β| (N + 1)} 2^{α j} xⱼ ∑_{j - N - 1 ≤ k < j + N + 1} 2^{β k} yₖ`: moving the weight `2^{β j}`
onto the indices `k` with `|k - j| ≤ N` costs a factor `2^{|β| (N + 1)}`. -/
theorem two_rpow_mul_mul_sum_Icc_le (α β : ℝ) (N j : ℕ) {x y : ℕ → ℝ} (hx : 0 ≤ x j)
    (hy : ∀ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)), 0 ≤ y k) :
    2 ^ ((α + β) * j) * (x j * ∑ k ∈ Finset.Icc (j - N) (j + N), y k) ≤
      2 ^ (|β| * (N + 1 : ℕ)) * (2 ^ (α * j) * x j *
        ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)), 2 ^ (β * k) * y k) := by
  have hsub : Finset.Icc (j - N) (j + N) ⊆ Finset.Ico (j - (N + 1)) (j + (N + 1)) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ico]
    omega
  have h := two_rpow_mul_norm_sum_Ico_le β (C := 1)
    (g := fun k ↦ if k ∈ Finset.Icc (j - N) (j + N) then y k else 0) (x := y)
    (fun k ↦ by split_ifs <;> simp) j (N + 1)
  have hnorm : ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)), (2 : ℝ) ^ (β * k) * ‖y k‖ =
      ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)), 2 ^ (β * k) * y k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Real.norm_of_nonneg (hy k hk)]
  simp only [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, hnorm,
    Real.norm_of_nonneg (Finset.sum_nonneg fun k hk ↦ hy k (hsub hk)), max_eq_left zero_le_one,
    one_mul] at h
  calc _ = 2 ^ (α * j) * x j * (2 ^ (β * j) * ∑ k ∈ Finset.Icc (j - N) (j + N), y k) := by
        rw [add_mul, Real.rpow_add two_pos]
        ring
    _ ≤ 2 ^ (α * j) * x j * (2 ^ (|β| * (N + 1 : ℕ)) *
          ∑ k ∈ Finset.Ico (j - (N + 1)) (j + (N + 1)), 2 ^ (β * k) * y k) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) hx)
    _ = _ := by ring

/-- **Window sums of dyadically weighted terms.** If `‖gⱼ‖ ≤ C 2^{js}` with `C ≥ 0` for every
integer `j` with `k - L ≤ j < k + L`, then `‖∑_{k - L ≤ j < k + L} gⱼ‖ ≤ 2L 2^{|s| L} 2^{ks} C`:
the window has `2L` terms, each at most `2^{|s| L}` times the weight at its centre `k`. -/
theorem norm_sum_Ico_le_of_norm_le_mul_rpow {G : Type*} [SeminormedAddCommGroup G] {s C : ℝ}
    (hC : 0 ≤ C) {k : ℤ} {L : ℕ} {g : ℤ → G}
    (hg : ∀ j ∈ Finset.Ico (k - L) (k + L), ‖g j‖ ≤ C * 2 ^ (s * j)) :
    ‖∑ j ∈ Finset.Ico (k - L) (k + L), g j‖ ≤ 2 * L * 2 ^ (|s| * L) * 2 ^ (s * k) * C := by
  calc ‖∑ j ∈ Finset.Ico (k - L) (k + L), g j‖
      ≤ ∑ _j ∈ Finset.Ico (k - L) (k + L), 2 ^ (|s| * L) * 2 ^ (s * k) * C := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ (hg j hj).trans ?_)
        rw [mul_comm C]
        gcongr
        exact Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two s
          (by exact_mod_cast Int.abs_sub_le_of_mem_Ico hj)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico_sub_add]
        push_cast
        ring

/-- **Weighted tail sums.** Let `gⱼ` be vectors that vanish for `j + N ≤ k`, with `‖gⱼ‖ ≤ K xⱼ`
and `2^{js} xⱼ ≤ aⱼ`. Splitting `∑ⱼ gⱼ` at `j = k`, the contributing terms below `k` lie within
`N` of `k`, and each term above `k` carries the weight `2^{(k - j)s} = (2^{-s})^{j - k}`, so
`2^{ks} ‖∑ⱼ gⱼ‖ ≤ K 2^{|s| N} ∑_{k - N ≤ j < k + N} aⱼ + K ∑_{d ≥ 0} (2^{-s})^d a_{d + k}`. -/
theorem two_rpow_mul_norm_tsum_le {G : Type*} [NormedAddCommGroup G]
    {s K T : ℝ} (hK : 0 ≤ K) {k N : ℕ} {g : ℕ → G} {x a : ℕ → ℝ}
    (hg0 : ∀ j, j + N ≤ k → g j = 0) (hgx : ∀ j, ‖g j‖ ≤ K * x j)
    (hxa : ∀ j : ℕ, 2 ^ (s * j) * x j ≤ a j)
    (hT : HasSum (fun d ↦ ((2 : ℝ) ^ (-s)) ^ d • a (d + k)) T) :
    2 ^ (s * k) * ‖∑' j, g j‖ ≤
      K * 2 ^ (|s| * N) * ∑ j ∈ Finset.Ico (k - N) (k + N), a j + K * T := by
  rcases hK.eq_or_lt with rfl | hKpos
  · -- `K = 0` forces `g = 0`.
    have hg : ∀ j, g j = 0 := fun j ↦ norm_le_zero_iff.1 (by simpa using hgx j)
    simp [hg]
  have hx0 (j : ℕ) : 0 ≤ x j :=
    (mul_nonneg_iff_of_pos_left hKpos).1 ((norm_nonneg _).trans (hgx j))
  by_cases hgs : Summable g
  swap
  · -- A non-summable family has `tsum` zero, and the right-hand side is nonnegative.
    have ha0 (j : ℕ) : 0 ≤ a j := (mul_nonneg (by positivity) (hx0 j)).trans (hxa j)
    have hT0 : 0 ≤ T := hT.nonneg fun d ↦ by
      rw [smul_eq_mul]
      exact mul_nonneg (by positivity) (ha0 _)
    rw [tsum_eq_zero_of_not_summable hgs, norm_zero, mul_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg hK (by positivity))
      (Finset.sum_nonneg fun j _ ↦ ha0 j)) (mul_nonneg hK hT0)
  -- The terms below `k`, a window sum around `k`.
  have hlow : 2 ^ (s * k) * ‖∑ j ∈ Finset.range k, g j‖ ≤
      K * 2 ^ (|s| * N) * ∑ j ∈ Finset.Ico (k - N) (k + N), a j := by
    have hwin : ∑ j ∈ Finset.range k, g j =
        ∑ j ∈ Finset.Ico (k - N) (k + N), if j < k then g j else 0 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hj' ↦ hg0 j ?_).symm
      · simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        exact Finset.mem_range.2 hj.2
      · simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hj hj'
        omega
    have hg' (j : ℕ) : ‖if j < k then g j else 0‖ ≤ K * ‖x j‖ := by
      rw [Real.norm_of_nonneg (hx0 j)]
      split_ifs
      · exact hgx j
      · rw [norm_zero]
        exact mul_nonneg hK (hx0 j)
    rw [hwin]
    refine (two_rpow_mul_norm_sum_Ico_le s hg' k N).trans ?_
    rw [max_eq_left hK]
    gcongr with j
    rw [Real.norm_of_nonneg (hx0 j)]
    exact hxa j
  -- The terms above `k`.
  have hhigh : 2 ^ (s * k) * ‖∑' d, g (d + k)‖ ≤ K * T := by
    have hterm (d : ℕ) : 2 ^ (s * k) * ‖g (d + k)‖ ≤ K * (((2 : ℝ) ^ (-s)) ^ d • a (d + k)) :=
      calc 2 ^ (s * k) * ‖g (d + k)‖
          ≤ ((2 : ℝ) ^ (-s)) ^ d * 2 ^ (s * (d + k : ℕ)) * (K * x (d + k)) := by
            rw [Real.rpow_neg_pow_mul_rpow_mul_natCast_add two_pos]
            exact mul_le_mul_of_nonneg_left (hgx _) (by positivity)
        _ = K * (((2 : ℝ) ^ (-s)) ^ d * (2 ^ (s * (d + k : ℕ)) * x (d + k))) := by ring
        _ ≤ K * (((2 : ℝ) ^ (-s)) ^ d • a (d + k)) := by rw [smul_eq_mul]; gcongr; exact hxa _
    have hsum' : Summable fun d ↦ ‖g (d + k)‖ :=
      Summable.of_nonneg_of_le (fun d ↦ norm_nonneg _)
        (fun d ↦ (le_inv_mul_iff₀ (by positivity)).2 (hterm d))
        ((hT.summable.mul_left K).mul_left (2 ^ (s * k) : ℝ)⁻¹)
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum') (by positivity)).trans ?_
    exact hasSum_le hterm (hsum'.hasSum.mul_left _) (hT.mul_left K)
  calc 2 ^ (s * k) * ‖∑' j, g j‖
      = 2 ^ (s * k) * ‖∑ j ∈ Finset.range k, g j + ∑' d, g (d + k)‖ := by
        rw [hgs.sum_add_tsum_nat_add k]
    _ ≤ 2 ^ (s * k) * ‖∑ j ∈ Finset.range k, g j‖ + 2 ^ (s * k) * ‖∑' d, g (d + k)‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := add_le_add hlow hhigh

section DyadicExp

open Real

/-- At time one, the terms of the dyadic exponential sum decay geometrically in both directions:
`2^{rk} exp (-c 4^k) ≤ B 2^{-r|k|}`. -/
private theorem exists_two_rpow_mul_exp_neg_le_mul_two_rpow_neg_abs {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) :
    ∃ B, 0 ≤ B ∧ ∀ k : ℤ, (2 : ℝ) ^ (r * k) * exp (-(c * 4 ^ k)) ≤ B * 2 ^ (-r * |(k : ℝ)|) := by
  obtain ⟨M, -, hM⟩ := exists_rpow_mul_exp_neg_mul_le hr.le hc
  refine ⟨max 1 M, by positivity, fun k ↦ ?_⟩
  rcases le_total 0 k with hk | hk
  · -- For `k ≥ 0`, write `2^{rk} = 2^{-rk} (4^k)^r` and use the bound on `x^r exp (-c x)`.
    have h4 : (2 : ℝ) ^ (r * k) = 2 ^ (-r * k) * ((4 : ℝ) ^ k) ^ r := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_intCast, ← rpow_mul zero_le_two,
        ← rpow_mul zero_le_two, ← rpow_add two_pos]
      ring_nf
    rw [abs_of_nonneg (by exact_mod_cast hk), h4, mul_assoc, mul_comm (max 1 M)]
    gcongr
    exact (hM _ (by positivity)).trans (le_max_right _ _)
  · rw [abs_of_nonpos (by exact_mod_cast hk), neg_mul_neg, mul_comm]
    gcongr
    exact (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))).trans (le_max_left _ _)

/-- **Dyadic exponential sums.** For `r > 0` and `c > 0` there is `A ≥ 0` such that, for every
`t > 0`, the series `∑_{j ∈ ℤ} 2^{rj} exp (-c 4^j t)` converges and is at most `A t^{-r/2}`. -/
theorem exists_summable_and_tsum_two_rpow_mul_exp_neg_le {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ A, 0 ≤ A ∧ ∀ t : ℝ, 0 < t →
      Summable (fun j : ℤ ↦ (2 : ℝ) ^ (r * j) * exp (-(c * (4 ^ j * t)))) ∧
        ∑' j : ℤ, (2 : ℝ) ^ (r * j) * exp (-(c * (4 ^ j * t))) ≤ A * t ^ (-(r / 2)) := by
  obtain ⟨B, hB0, hB⟩ := exists_two_rpow_mul_exp_neg_le_mul_two_rpow_neg_abs hr hc
  have hS := summable_two_rpow_neg_mul_abs hr
  refine ⟨2 ^ r * (B * ∑' m : ℤ, (2 : ℝ) ^ (-r * |(m : ℝ)|)), by positivity, fun t ht ↦ ?_⟩
  -- Choose `m` with `2^m ≤ √t < 2^{m+1}`, and shift the index by `m`.
  obtain ⟨m, hm₁, hm₂⟩ := exists_mem_Ico_zpow (sqrt_pos.2 ht) one_lt_two
  have hmt : (4 : ℝ) ^ m ≤ t := by
    calc (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
      _ ≤ √t ^ 2 := by gcongr
      _ = t := sq_sqrt ht.le
  have hw : (2 : ℝ) ^ (-r * m) ≤ 2 ^ r * t ^ (-(r / 2)) := by
    calc (2 : ℝ) ^ (-r * m) = 2 ^ r * ((2 : ℝ) ^ (m + 1)) ^ (-r) := by
          rw [← rpow_intCast, ← rpow_mul zero_le_two, ← rpow_add two_pos]
          push_cast
          ring_nf
      _ ≤ 2 ^ r * √t ^ (-r) := by
          gcongr ?_ * ?_
          exact rpow_le_rpow_of_nonpos (sqrt_pos.2 ht) hm₂.le (by linarith)
      _ = 2 ^ r * t ^ (-(r / 2)) := by
          rw [sqrt_eq_rpow, ← rpow_mul ht.le]
          ring_nf
  have hle (j : ℤ) : (2 : ℝ) ^ (r * j) * exp (-(c * (4 ^ j * t))) ≤
      2 ^ (-r * m) * (B * 2 ^ (-r * |((j + m : ℤ) : ℝ)|)) := by
    calc (2 : ℝ) ^ (r * j) * exp (-(c * (4 ^ j * t)))
        ≤ 2 ^ (r * j) * exp (-(c * 4 ^ (j + m))) := by
          rw [zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
          gcongr
      _ = 2 ^ (-r * m) * (2 ^ (r * (j + m : ℤ)) * exp (-(c * 4 ^ (j + m)))) := by
          rw [← mul_assoc, ← rpow_add two_pos]
          push_cast
          ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have hshift : HasSum (fun j : ℤ ↦ (2 : ℝ) ^ (-r * m) * (B * 2 ^ (-r * |((j + m : ℤ) : ℝ)|)))
      (2 ^ (-r * m) * (B * ∑' m : ℤ, (2 : ℝ) ^ (-r * |(m : ℝ)|))) :=
    (((Equiv.addRight m).hasSum_iff.2 hS.hasSum).mul_left B).mul_left _
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hshift.summable
  refine ⟨hsum, (hsum.tsum_le_tsum hle hshift.summable).trans ?_⟩
  rw [hshift.tsum_eq]
  calc _ ≤ 2 ^ r * t ^ (-(r / 2)) * (B * ∑' m : ℤ, (2 : ℝ) ^ (-r * |(m : ℝ)|)) := by gcongr
    _ = _ := by ring

end DyadicExp

end TauCeti

namespace AntitoneOn

open Set
open scoped ENNReal

/-- For a base `b > 1`, a function antitone on `(0, ∞)` is bounded on `(0, s]` by the step function
taking, on each interval `(b⁻¹ ^ (n + 1) s, b⁻¹ ^ n s]`, its value at the left endpoint. -/
theorem le_tsum_indicator_Ioc {R : ℝ → ℝ≥0∞} (hR : AntitoneOn R (Ioi 0)) {b : ℝ} (hb : 1 < b)
    {s u : ℝ} (hu : 0 < u) (hus : u ≤ s) :
    R u ≤ ∑' n : ℕ, (Ioc (b⁻¹ ^ (n + 1) * s) (b⁻¹ ^ n * s)).indicator
      (fun _ ↦ R (b⁻¹ ^ (n + 1) * s)) u := by
  have hs : 0 < s := hu.trans_le hus
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near ((one_le_div hu).2 hus) hb
  have hmem : u ∈ Ioc (b⁻¹ ^ (n + 1) * s) (b⁻¹ ^ n * s) := by
    rw [inv_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul]
    rw [div_lt_iff₀ hu, mul_comm] at hn₂
    rw [le_div_iff₀ hu, mul_comm] at hn₁
    exact ⟨(div_lt_iff₀ (by positivity)).2 hn₂, (le_div_iff₀ (by positivity)).2 hn₁⟩
  refine le_trans ?_ (le_tsum _ n)
  rw [indicator_of_mem hmem]
  exact hR (show 0 < b⁻¹ ^ (n + 1) * s by positivity) hu hmem.1.le

/-- For a base `b > 1`, a function antitone on `(0, ∞)` is bounded on `[s, ∞)`, `s > 0`, by the
step function taking, on each interval `[b ^ n s, b ^ (n + 1) s)`, its value at the left
endpoint. -/
theorem le_tsum_indicator_Ico {R : ℝ → ℝ≥0∞} (hR : AntitoneOn R (Ioi 0)) {b : ℝ} (hb : 1 < b)
    {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) :
    R u ≤ ∑' n : ℕ, (Ico (b ^ n * s) (b ^ (n + 1) * s)).indicator (fun _ ↦ R (b ^ n * s)) u := by
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near ((one_le_div hs).2 hsu) hb
  have hmem : u ∈ Ico (b ^ n * s) (b ^ (n + 1) * s) :=
    ⟨(le_div_iff₀ hs).1 hn₁, (div_lt_iff₀ hs).1 hn₂⟩
  refine le_trans ?_ (le_tsum _ n)
  rw [indicator_of_mem hmem]
  exact hR (show 0 < b ^ n * s by positivity) (hs.trans_le hsu) hmem.1

end AntitoneOn

noncomputable section

open scoped ENNReal NNReal

namespace ENNReal

/-- Two dyadic weights on a sequence divided by a constant combine by adding their exponents. -/
theorem tsum_two_rpow_mul_div_mul_two_rpow (β γ : ℝ) (u : ℤ → ℝ≥0∞) (C : ℝ≥0∞) :
    (∑' j : ℤ, ((2 : ℝ≥0∞) ^ ((j : ℝ) * β) * u j / C) *
      (2 : ℝ≥0∞) ^ ((j : ℝ) * γ)) =
      (∑' j : ℤ, (2 : ℝ≥0∞) ^ ((j : ℝ) * (β + γ)) * u j) / C := by
  simp only [div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  congr 1
  funext j
  rw [mul_add, ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  ac_rfl

/-- A dyadic weight does not change whether an extended nonnegative sum vanishes. -/
theorem tsum_mul_two_rpow_eq_zero_iff (β : ℝ) (u : ℤ → ℝ≥0∞) :
    (∑' j : ℤ, u j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) = 0 ↔ (∑' j : ℤ, u j) = 0 := by
  simp only [tsum_eq_zero_iff]
  exact forall_congr' fun j ↦ by simp [(ENNReal.rpow_pos (by norm_num) (by norm_num) :
    0 < (2 : ℝ≥0∞) ^ ((j : ℝ) * β)).ne']

/-- The dyadic sum up to `k` with coefficients at most one on that range is bounded by the
corresponding geometric series. -/
theorem tsum_ite_le_mul_two_rpow_le {β : ℝ} (a : ℤ → ℝ≥0∞) (k : ℤ)
    (ha : ∀ j ≤ k, a j ≤ 1) :
    (∑' j : ℤ, if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0) ≤
      (2 : ℝ≥0∞) ^ ((k : ℝ) * β) * (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ := by
  have hsum : (∑' j : ℤ, if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0) =
      ∑' j : ℤ, (Set.Iic k).indicator (fun i ↦ a i * (2 : ℝ≥0∞) ^ ((i : ℝ) * β)) j := by
    simp only [Set.indicator_apply, Set.mem_Iic]
  -- The subtype of `Set.Iic k` is the domain of the reindexing lemma.
  have hreindex :
      (∑' j : Set.Iic k, a j * (2 : ℝ≥0∞) ^ (((j : ℤ) : ℝ) * β)) =
        ∑' l : ℕ, a (k - (l : ℤ)) * (2 : ℝ≥0∞) ^ (((k - (l : ℤ) : ℤ) : ℝ) * β) :=
    TauCeti.tsum_subtype_int_le (fun j : ℤ ↦ a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) k
  rw [hsum, ← tsum_subtype, hreindex, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l ↦ ?_
  calc a (k - (l : ℤ)) * (2 : ℝ≥0∞) ^ (((k - (l : ℤ) : ℤ) : ℝ) * β)
      ≤ 1 * (2 : ℝ≥0∞) ^ (((k - (l : ℤ) : ℤ) : ℝ) * β) := by
        gcongr
        exact ha _ (by omega)
    _ = (2 : ℝ≥0∞) ^ ((k : ℝ) * β) * ((2 : ℝ≥0∞) ^ (-β)) ^ l := by
        rw [one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
        congr 1
        push_cast
        ring

/-- For `0 ≤ β` and `1 ≤ θ`, if the sum with weight `2 ^ (j * (β * θ))` is at most
`2 ^ ((k + 1) * (β * θ))`, its `1 / θ`-th power bounds the sum with weight `2 ^ (j * β)`
over `j > k`. -/
theorem tsum_ite_not_le_mul_two_rpow_le {β θ : ℝ} (hβ : 0 ≤ β) (hθ : 1 ≤ θ)
    (a : ℤ → ℝ≥0∞) (k : ℤ)
    (hk : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ≤
      (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * (β * θ))) :
    (∑' j : ℤ, if j ≤ k then 0 else a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) ≤
      (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ^ θ⁻¹ := by
  set E := ∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  by_cases hE0 : E = 0
  · simp [tsum_eq_zero_iff.1 ((tsum_mul_two_rpow_eq_zero_iff (β * θ) a).1 hE0)]
  have hEt : E ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)) hk
  let r : ℝ := (θ - 1) / θ
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.2 hθ) hθ0.le
  have hweight := ENNReal.inv_le_inv' (ENNReal.rpow_le_rpow hk hr)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg] at hweight
  have hscale : (((k : ℝ) + 1) * (β * θ)) * r = ((k : ℝ) + 1) * (β * (θ - 1)) := by
    dsimp [r]
    field_simp
  rw [hscale] at hweight
  calc (∑' j : ℤ, if j ≤ k then 0 else a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β))
      ≤ ∑' j : ℤ, E ^ (-r) * (a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) := by
        refine tsum_le_tsum fun j ↦ ?_
        split_ifs with hj
        · exact zero_le
        · have hjkInt : k + 1 ≤ j := by omega
          have hjk : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjkInt
          have hmono : (2 : ℝ≥0∞) ^ (-((j : ℝ) * (β * (θ - 1)))) ≤
              (2 : ℝ≥0∞) ^ (-(((k : ℝ) + 1) * (β * (θ - 1)))) := by
            apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
            have hc : 0 ≤ β * (θ - 1) := mul_nonneg hβ (sub_nonneg.2 hθ)
            exact neg_le_neg (mul_le_mul_of_nonneg_right hjk hc)
          have hsplit : (2 : ℝ≥0∞) ^ ((j : ℝ) * β) =
              (2 : ℝ≥0∞) ^ (-((j : ℝ) * (β * (θ - 1)))) *
                (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ)) := by
            rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
            congr 1
            ring
          rw [hsplit, ← mul_assoc, mul_comm (a j), mul_assoc]
          gcongr
          exact hmono.trans hweight
    _ = E ^ (-r) * E := ENNReal.tsum_mul_left
    _ = E ^ θ⁻¹ := by
        nth_rw 2 [← ENNReal.rpow_one E]
        rw [← ENNReal.rpow_add _ _ hE0 hEt]
        congr 1
        dsimp [r]
        field_simp
        ring

/-- The interpolation constant is finite exactly when the dyadic exponent `β` is positive. -/
theorem inv_one_sub_two_rpow_add_one_ne_top_iff {β : ℝ} :
    (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + 1 ≠ ∞ ↔ 0 < β := by
  constructor
  · intro h
    by_contra! hβ
    have hw : 1 ≤ (2 : ℝ≥0∞) ^ (-β) := by
      simpa only [ENNReal.rpow_zero] using ENNReal.rpow_le_rpow_of_exponent_le
        (x := (2 : ℝ≥0∞)) (by norm_num) (neg_nonneg.mpr hβ)
    exact h (by simp [tsub_eq_zero_of_le hw])
  · intro hβ
    refine ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 ?_, ENNReal.one_ne_top⟩
    have hlt : (2 : ℝ≥0∞) ^ (-β) < 1 := by
      simpa using ENNReal.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num) (neg_lt_zero.mpr hβ)
    exact (tsub_pos_iff_lt.2 hlt).ne'

/-- For `θ ≥ 1` and coefficients bounded by one, the bilateral sum with exponent `β` is
bounded by a factor independent of `θ` times the `1 / θ`-th power of the sum with exponent
`β * θ`. The factor is finite for `β > 0` and infinite for `β ≤ 0`.
See Gérard–Meyer–Oru, Lemme 4 ((3.3), p. IV-4). -/
theorem tsum_mul_two_rpow_le {β θ : ℝ} (hθ : 1 ≤ θ)
    (a : ℤ → ℝ≥0∞) (ha : ∀ j, a j ≤ 1) :
    (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) ≤
      ((1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + 1) *
        (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ^ θ⁻¹ := by
  set E := ∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  have hK : (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + 1 ≠ 0 := by positivity
  by_cases hEt : E = ∞
  · rw [hEt, ENNReal.top_rpow_of_pos (inv_pos.2 hθ0), ENNReal.mul_top hK]
    exact le_top
  by_cases hE0 : E = 0
  · simp [tsum_eq_zero_iff.1 ((tsum_mul_two_rpow_eq_zero_iff (β * θ) a).1 hE0)]
  by_cases hKt : (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + 1 = ∞
  · rw [hKt, ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hE0) hEt).ne']
    exact le_top
  have hβ : 0 < β := inv_one_sub_two_rpow_add_one_ne_top_iff.1 hKt
  have hbase : 1 < (2 : ℝ≥0∞) ^ (β * θ) := by
    simpa using ENNReal.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) (_root_.mul_pos hβ hθ0)
  obtain ⟨k, hk1, hk2⟩ := ENNReal.exists_mem_Ico_zpow hE0 hEt hbase
  have hconv (n : ℤ) : ((2 : ℝ≥0∞) ^ (β * θ)) ^ n =
      (2 : ℝ≥0∞) ^ ((n : ℝ) * (β * θ)) := by
    rw [← ENNReal.rpow_intCast, ← ENNReal.rpow_mul, mul_comm]
  rw [hconv] at hk1
  have hk2 : E ≤ (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * (β * θ)) := by
    have h := hk2.le
    rw [hconv] at h
    simpa using h
  have hlowk : (2 : ℝ≥0∞) ^ ((k : ℝ) * β) ≤ E ^ θ⁻¹ := by
    have h := ENNReal.rpow_le_rpow hk1 (inv_nonneg.2 hθ0.le)
    rw [← ENNReal.rpow_mul] at h
    convert h using 2
    field_simp
  have hsplit : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) =
      (∑' j : ℤ, if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0) +
      (∑' j : ℤ, if j ≤ k then 0 else a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) := by
    rw [← tsum_add]
    congr 1
    funext j
    split_ifs <;> simp
  rw [hsplit, add_mul]
  apply add_le_add
  · refine (tsum_ite_le_mul_two_rpow_le a k (fun j _ ↦ ha j)).trans ?_
    rw [mul_comm]
    gcongr
  · simpa only [one_mul] using tsum_ite_not_le_mul_two_rpow_le hβ.le hθ a k hk2

end ENNReal

end
