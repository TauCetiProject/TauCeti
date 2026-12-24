/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Tail
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.OrderStatistic.Ranks
import TauCeti.Probability.Distributions.Relations

/-!
# The expected maximum of independent Gaussians

Let `g₁, …, gₘ` be independent standard Gaussian random variables. Their largest absolute value
grows like `√(log m)` in expectation. This file proves the lower bound

`√(log m) / 32 ≤ 𝔼 max_j |g_j|`

(`TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_abs`), and in particular the bound
`(1 / 100) √(log m)`. The constant is not optimal.

Lower bounds of this kind measure the average norm on the Euclidean sphere of a finite-dimensional
normed space that has many unit vectors of large norm, which is the input to the logarithmic
dimension bound in Dvoretzky's theorem.

The proof uses a single level `s = √(log m) / 4`. Each `|g_j|` exceeds `s` with probability at
least `p = φ(s + 1)`, where `φ` is the standard Gaussian density
(`TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal`), and
`m p ≥ 1 / 7` by the choice of `s`. By independence the maximum is at most `s` with probability
`(1 - p) ^ m ≤ exp (-m p) ≤ 7 / 8`
(`ProbabilityTheory.iIndepFun.measureReal_setOf_max_le_iid_le_exp`), so Markov's inequality
(`TauCeti.MeasureTheory.mul_one_sub_le_integral_of_measureReal_le`) gives `𝔼 max_j |g_j| ≥ s / 8`.

For the coordinates of the standard Gaussian on `EuclideanSpace ℝ ι`, the file also bounds the
expected maximum without absolute values: it is at least `1 / √π` for two or more coordinates
(`TauCeti.Probability.inv_sqrt_pi_le_integral_sup'_stdGaussian`, an equality for two), and at least
`√(log m) / 110` (`TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_stdGaussian`). The latter
combines `√(log m) / 32 ≤ 𝔼 max_j |g_j|` with `𝔼 max_j |g_j| ≤ 2 𝔼 max_j g_j + 𝔼 |g_1|`, which
holds because `max_j (-g_j)` has the same law as `max_j g_j`.

The location of the maximum is uniform: each coordinate of the standard Gaussian on
`EuclideanSpace ℝ ι` is the strict maximum with probability `1 / m`
(`TauCeti.Probability.measureReal_stdGaussian_forall_ne_lt`), because the coordinates are an
i.i.d. sample with null singletons, for which this holds by
`MeasureTheory.Measure.measureReal_pi_forall_ne_lt`.

Products of two independent Gaussians have heavier tails, and their maxima grow like `log N`
rather than `√(log N)`. For `N` independent pairs of independent standard Gaussians,
`log N / (2e) ≤ 𝔼 maxᵢ |gᵢ g'ᵢ|`
(`ProbabilityTheory.iIndepFun.log_card_div_le_integral_sup'_abs_mul_gaussianReal`). This
logarithmic growth is the scalar obstruction to dominating diagonal products of two independent
Gaussian families by a single Gaussian sum on finite supremum spaces. The circular complex
counterpart is
`ProbabilityTheory.iIndepFun.log_card_div_le_integral_sup'_norm_mul_properComplexGaussianScalar`.
The input is the tail bound `exp (-√2 t) / 2 ≤ P(|g g'| > t)` for `t ≥ 0`
(`TauCeti.Probability.exp_neg_sqrt_two_mul_div_two_le_measureReal_abs_mul_gt_gaussianReal`).
To prove it, write `(g, g') = √2 (Re z, Im z)` for a standard circular Gaussian `z`, so that
`g g' = Im (z²)`. Since `(Re w)² + (Im w)² = |w|²` for `w = z²`, one of `|Re (z²)|` and
`|Im (z²)|` exceeds `t` as soon as `|z|² > √2 t`, an event of probability `exp (-√2 t)`.
Multiplying `z` by `exp (iπ/4)` preserves its law and exchanges these two parts, so each exceeds
`t` with probability at least half of `exp (-√2 t)`. The tail bound gives
`P(maxᵢ |gᵢ g'ᵢ| ≤ t) ≤ exp (-N exp (-√2 t) / 2)` by independence, and Markov's inequality at
`t = log N / √2` gives the expectation bound.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Lemma 13.3.6.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι] {P : Measure Ω}
  {g : ι → Ω → ℝ}

/-- At the level `s = √(log m) / 4`, the standard Gaussian density at `s + 1` is at least
`1 / (7 m)`. -/
private theorem one_div_seven_le_mul_gaussianPDFReal {m : ℝ} (hm : 1 ≤ m) :
    1 / 7 ≤ m * gaussianPDFReal 0 1 (√(Real.log m) / 4 + 1) := by
  set s := √(Real.log m) / 4 with hs
  have hs2 : s ^ 2 = Real.log m / 16 := by
    rw [hs, div_pow, Real.sq_sqrt (Real.log_nonneg hm)]
    norm_num
  -- `(s + 1) ^ 2 / 2 ≤ s ^ 2 + 1 ≤ log m + 1`, so the density is at least `e⁻¹ / (√(2π) m)`.
  have hexp : rexp (-1) / m ≤ rexp (-((s + 1) ^ 2 / 2)) := by
    rw [div_eq_mul_inv, ← Real.exp_log (zero_lt_one.trans_le hm), ← Real.exp_neg,
      ← Real.exp_add, Real.exp_le_exp]
    nlinarith [Real.log_nonneg hm, sq_nonneg (s - 1)]
  have hπ : √(2 * π) ≤ 2.51 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hc : 1 / 7 ≤ (√(2 * π))⁻¹ * rexp (-1) := by
    rw [Real.exp_neg, ← mul_inv, one_div]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.sqrt_nonneg (2 * π)]
  calc 1 / 7 ≤ (√(2 * π))⁻¹ * rexp (-1) := hc
    _ = m * ((√(2 * π))⁻¹ * (rexp (-1) / m)) := by field_simp
    _ ≤ m * gaussianPDFReal 0 1 (s + 1) := by
      rw [gaussianPDFReal_zero_one]
      gcongr

/-- The maximum of the absolute values of `m` independent standard Gaussian random variables is
at most `√(log m) / 4` with probability at most `7 / 8`. -/
theorem measureReal_sup'_abs_le_sqrt_log_card_div_four_le (hindep : iIndepFun g P)
    (hlaw : ∀ i, HasLaw (g i) (gaussianReal 0 1) P) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i => |g i ω|) ≤
      √(Real.log (Fintype.card ι)) / 4} ≤ 7 / 8 := by
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  set s : ℝ := √(Real.log m) / 4
  set p : ℝ := gaussianPDFReal 0 1 (s + 1)
  have hmp : 1 / 7 ≤ m * p :=
    one_div_seven_le_mul_gaussianPDFReal (by rw [hm]; exact_mod_cast Fintype.card_pos)
  have hp : p ≤ ((gaussianReal 0 1).map fun x => |x|).real (Ioi s) :=
    gaussianPDFReal_add_one_le_measureReal_map_abs_Ioi (by positivity)
  have h7 : rexp (-(1 / 7)) ≤ 7 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1 / 7 : ℝ)]
  -- The absolute values `|g i|` are independent with a common law, so the maximum is at most `s`
  -- with probability at most `exp (-m p)`.
  calc _ ≤ rexp (-(m * ((gaussianReal 0 1).map fun x => |x|).real (Ioi s))) :=
        (hindep.comp (fun _ => abs) fun _ => measurable_abs).measureReal_setOf_max_le_iid_le_exp
          (fun i => (hasLaw_map measurable_abs.aemeasurable).comp (hlaw i)) s
    _ ≤ rexp (-(m * p)) := by gcongr
    _ ≤ 7 / 8 := (Real.exp_le_exp.2 (neg_le_neg hmp)).trans h7

/-- The expected maximum of the absolute values of `m` independent standard Gaussian random
variables is at least `√(log m) / 32`. -/
theorem sqrt_log_card_div_le_integral_sup'_abs (hindep : iIndepFun g P)
    (hlaw : ∀ i, HasLaw (g i) (gaussianReal 0 1) P) :
    √(Real.log (Fintype.card ι)) / 32 ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => |g i ω|) ∂P := by
  have _ : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  set s : ℝ := √(Real.log (Fintype.card ι)) / 4 with hs
  set M : Ω → ℝ := fun ω => Finset.univ.sup' Finset.univ_nonempty fun i => |g i ω|
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω => (abs_nonneg _).trans
    (Finset.le_sup' (fun i => |g i ω|) (Finset.mem_univ (Classical.arbitrary ι)))
  -- Markov's inequality for the integrable, nonnegative maximum.
  have hint : Integrable M P := integrable_finset_sup' _ fun i _ =>
    ((hlaw i).integrable IsGaussian.integrable_id).abs
  calc √(Real.log (Fintype.card ι)) / 32 = s * (1 - 7 / 8) := by rw [hs]; ring
    _ ≤ ∫ ω, M ω ∂P := MeasureTheory.mul_one_sub_le_integral_of_measureReal_le (ae_of_all _ hM0)
      hint (by positivity) (measureReal_sup'_abs_le_sqrt_log_card_div_four_le hindep hlaw)

end TauCeti.Probability

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The expected maximum of the coordinates is at least the mean of one coordinate, `0`. -/
private theorem integral_sup'_stdGaussian_nonneg [Nonempty ι] :
    0 ≤ ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
      ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  -- The coordinate `x i` has mean zero: the case `m = 0`, `S = 1` of the multivariate mean.
  have h := integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ ι) 1 i
  rw [multivariateGaussian_zero_one, PiLp.zero_apply] at h
  rw [← h]
  exact integral_mono (IsGaussian.integrable_id.eval_piLp i)
    IsGaussian.integrable_id.sup'_eval_piLp fun x ↦ Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)

/-- Under the standard Gaussian, the expected maximum of the absolute values of the coordinates is
at most twice the expected maximum of the coordinates plus `E |g| = √(2 / π)`. -/
private theorem integral_sup'_abs_le_stdGaussian [Nonempty ι] :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      2 * ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
          ∂stdGaussian (EuclideanSpace ℝ ι) + √(2 / π) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let M (x : EuclideanSpace ℝ ι) := Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i
  let N (x : EuclideanSpace ℝ ι) := Finset.univ.sup' Finset.univ_nonempty fun i ↦ -x i
  have hM : Integrable M μ := IsGaussian.integrable_id.sup'_eval_piLp
  have hN : Integrable N μ :=
    integrable_finset_sup' _ fun i _ ↦ (IsGaussian.integrable_id.eval_piLp (f := id) i).neg
  have hA : Integrable (fun x : EuclideanSpace ℝ ι ↦ |x i₀|) μ :=
    (IsGaussian.integrable_id.eval_piLp i₀).abs
  -- The maximum of `-x i` has the law of the maximum of `x i`, since `-x` is standard Gaussian.
  have hNM : ∫ x, N x ∂μ = ∫ x, M x ∂μ := by
    simpa [M, N] using (LinearIsometryEquiv.neg ℝ).integral_comp_stdGaussian M
  -- The coordinate `x i₀` is standard normal, of mean absolute value `√(2 / π)`.
  have habs : ∫ x, |x i₀| ∂μ = √(2 / π) := by
    simpa [EuclideanSpace.inner_single_left] using
      integral_abs_inner_stdGaussian (EuclideanSpace.single i₀ (1 : ℝ))
  have hsum : ∫ x, M x + N x + |x i₀| ∂μ = 2 * ∫ x, M x ∂μ + √(2 / π) := by
    rw [integral_add (hM.fun_add hN) hA, integral_add hM hN, hNM, habs]
    ring
  -- Pointwise, `|x i| ≤ M x + N x + |x i₀|`, because `M x + |x i₀|` and `N x + |x i₀|` are
  -- nonnegative.
  have hpt (x : EuclideanSpace ℝ ι) :
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) ≤ M x + N x + |x i₀| := by
    have hM (i : ι) : x i ≤ M x := Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)
    have hN (i : ι) : -x i ≤ N x := Finset.le_sup' (fun j ↦ -x j) (Finset.mem_univ i)
    refine Finset.sup'_le _ _ fun i _ ↦ abs_le'.2 ⟨?_, ?_⟩
    · linarith [hM i, hN i₀, le_abs_self (x i₀)]
    · linarith [hN i, hM i₀, neg_le_abs (x i₀)]
  rw [← hsum]
  exact integral_mono
    (integrable_finset_sup' _ fun i _ ↦ (IsGaussian.integrable_id.eval_piLp i).abs)
    ((hM.add hN).add hA) hpt

/-- **The expected maximum of two or more independent standard Gaussians** is at least `1 / √π`,
the expected maximum of two of them. -/
theorem inv_sqrt_pi_le_integral_sup'_stdGaussian [Nontrivial ι] :
    (√π)⁻¹ ≤ ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
      ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single i 1 - EuclideanSpace.single j 1
  have hv : ‖v‖ = √2 := by
    rw [← sqrt_sq (norm_nonneg v), ← real_inner_self_eq_norm_sq]
    simp only [v, inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left, map_one,
      one_mul, PiLp.single_apply, hij, hij.symm]
    norm_num
  -- The increment `x i - x j` has law `N(0, 2)`, of mean absolute value `√(2 / π) * √2 = 2 / √π`.
  have habs : ∫ x, |x i - x j| ∂μ = 2 * (√π)⁻¹ := by
    have h := integral_abs_inner_stdGaussian v
    simp only [v, inner_sub_left, EuclideanSpace.inner_single_left, map_one, one_mul] at h
    rw [h, hv, sqrt_div' 2 pi_pos.le]
    -- Clearing denominators leaves `√2 ^ 2 = 2`.
    field_simp
    exact sq_sqrt zero_le_two
  have hi : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) μ := IsGaussian.integrable_id.eval_piLp i
  have hj : Integrable (fun x : EuclideanSpace ℝ ι ↦ x j) μ := IsGaussian.integrable_id.eval_piLp j
  have hd : Integrable (fun x : EuclideanSpace ℝ ι ↦ |x i - x j|) μ := (hi.sub hj).abs
  -- Since `x i` and `x j` have mean zero, `𝔼 (x i + x j + |x i - x j|) = 2 / √π`.
  have hmean (k : ι) : ∫ x, x k ∂μ = 0 := by
    simpa [μ] using integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ ι) 1 k
  have hsum : ∫ x, x i + x j + |x i - x j| ∂μ = 2 * (√π)⁻¹ := by
    rw [integral_add (hi.fun_add hj) hd, integral_add hi hj, hmean, hmean, habs, zero_add,
      zero_add]
  -- Pointwise, `x i + x j + |x i - x j| = 2 max (x i) (x j)` is at most twice the maximum.
  have hpt (x : EuclideanSpace ℝ ι) :
      x i + x j + |x i - x j| ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) := by
    have hi : x i ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) :=
      Finset.le_sup' (fun k ↦ x k) (Finset.mem_univ i)
    have hj : x j ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) :=
      Finset.le_sup' (fun k ↦ x k) (Finset.mem_univ j)
    rcases abs_cases (x i - x j) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hmono : 2 * (√π)⁻¹ ≤
      2 * ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) ∂μ := by
    rw [← hsum, ← integral_const_mul]
    exact integral_mono ((hi.add hj).add hd)
      (IsGaussian.integrable_id.sup'_eval_piLp.const_mul 2) hpt
  linarith

/-- **The expected maximum of independent standard Gaussians.** For `n ≥ 1` coordinates, the
expected maximum under the standard Gaussian is at least `√(log n) / 110`. -/
theorem sqrt_log_card_div_le_integral_sup'_stdGaussian [Nonempty ι] :
    √(Real.log (Fintype.card ι)) / 110 ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have hcard : Fintype.card ι = 1 := le_antisymm (Fintype.card_le_one_iff_subsingleton.2 hι)
      Fintype.card_pos
    simpa [hcard] using integral_sup'_stdGaussian_nonneg (ι := ι)
  -- The coordinates are independent standard Gaussians, so `√(log n) / 32 ≤ E maxᵢ |xᵢ|`.
  have habs : √(Real.log (Fintype.card ι)) / 32 ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
      (Continuous.aestronglyMeasurable (by fun_prop))]
    exact sqrt_log_card_div_le_integral_sup'_abs
      (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
      (fun i ↦ (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw)
  have hle := integral_sup'_abs_le_stdGaussian (ι := ι)
  have hpi := inv_sqrt_pi_le_integral_sup'_stdGaussian (ι := ι)
  set M := ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
    ∂stdGaussian (EuclideanSpace ℝ ι)
  have hM : 0 ≤ M := (inv_nonneg.2 (sqrt_nonneg π)).trans hpi
  have hsqrt2 : √2 ≤ 23 / 16 := by
    rw [sqrt_le_left (by norm_num)]
    norm_num
  -- With `M = E maxᵢ xᵢ ≥ 1 / √π`, the summand `√(2 / π) = √2 / √π` is at most `(23 / 16) M`, so
  -- `√(log n) / 32 ≤ E maxᵢ |xᵢ| ≤ 2 M + √(2 / π) ≤ (55 / 16) M`, and `32 * 55 / 16 = 110`.
  have h2 : √(2 / π) ≤ 23 / 16 * M := by
    rw [sqrt_div' _ pi_pos.le, div_eq_mul_inv]
    calc √2 * (√π)⁻¹ ≤ √2 * M := mul_le_mul_of_nonneg_left hpi (sqrt_nonneg 2)
      _ ≤ 23 / 16 * M := mul_le_mul_of_nonneg_right hsqrt2 hM
  linarith


/-- **Each coordinate is the strict maximum with equal probability.** For a standard Gaussian
vector indexed by a finite type `ι`, the coordinate `j` exceeds every other coordinate with
probability `1 / card ι`. -/
theorem measureReal_stdGaussian_forall_ne_lt (j : ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {z | ∀ i ≠ j, z i < z j} =
      (Fintype.card ι : ℝ)⁻¹ := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  let S := {y : ι → ℝ | ∀ i ≠ j, y i < y j}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop)
  -- The event is the preimage of `S` under `WithLp.ofLp`, since `z i` is `WithLp.ofLp z i`;
  -- read the standard Gaussian as the product of its coordinate laws.
  have hpre : {z : EuclideanSpace ℝ ι | ∀ i ≠ j, z i < z j} = WithLp.ofLp ⁻¹' S := rfl
  rw [hpre, ← map_pi_eq_stdGaussian,
    map_measureReal_apply (by fun_prop) (hS.preimage (by fun_prop)),
    Function.LeftInverse.preimage_preimage (WithLp.ofLp_toLp (p := 2)) S]
  exact (gaussianReal 0 1).measureReal_pi_forall_ne_lt j

/-- The square of a standard circular Gaussian has imaginary part of modulus greater than
`t ≥ 0` with probability at least `exp (-√2 t) / 2`. -/
private theorem exp_neg_sqrt_two_mul_div_two_le_measureReal_abs_im_sq_gt {t : ℝ} (ht : 0 ≤ t) :
    rexp (-(√2 * t)) / 2 ≤ properComplexGaussianScalar.real {z | t < |(z ^ 2).im|} := by
  set ν := properComplexGaussianScalar
  let A : Set ℂ := {z | t < |(z ^ 2).im|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  -- Rotating by `u = exp (iπ/4)`, with `u² = i`, exchanges the real and imaginary parts of `z²`.
  -- The rotation invariance of the scalar law is read off from that of the one-dimensional
  -- proper complex Gaussian, whose coordinate it is.
  set u : ℂ := Complex.exp (↑(π / 4) * Complex.I)
  have hu2 : u ^ 2 = Complex.I := by
    rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (↑(π / 4) * Complex.I) =
      π / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hrot : ν.map (u * ·) = ν := by
    have h := properComplexGaussianMeasure_centered_rotation (1 : Matrix Unit Unit ℂ)
      (Complex.norm_exp_ofReal_mul_I (π / 4))
    have hcomm : (u * ·) ∘ (fun z : Unit → ℂ ↦ z ()) = (fun z ↦ z ()) ∘ (u • ·) := by
      funext z
      simp
    rw [show ν = _ from properComplexGaussianScalar_def, ← Pi.zero_def,
      Measure.map_map (by fun_prop) (by fun_prop), hcomm,
      ← Measure.map_map (by fun_prop) (by fun_prop), h]
  have hre : ν.real {z | t < |(z ^ 2).re|} = ν.real A := by
    conv_rhs => rw [← hrot]
    rw [map_measureReal_apply (by fun_prop) hA]
    congr 1
    ext z
    simp [A, mul_pow, hu2]
  -- If both parts of `w = z²` are at most `t` in modulus, then `|z|⁴ = |w|² ≤ 2t²`.
  have hcover : {z : ℂ | √(√2 * t) < ‖z‖} ⊆ A ∪ {z | t < |(z ^ 2).re|} := by
    intro z hz
    by_contra h
    simp only [A, mem_union, mem_ofPred_eq, not_or, not_lt, abs_le] at h hz
    have hsq : 2 * t ^ 2 < ‖z ^ 2‖ ^ 2 := by
      have := pow_lt_pow_left₀ (norm_pow z 2 ▸ lt_sq_of_sqrt_lt hz) (by positivity) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at this
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    nlinarith [mul_nonneg (sub_nonneg.2 h.2.2) (neg_le_iff_add_nonneg.1 h.2.1),
      mul_nonneg (sub_nonneg.2 h.1.2) (neg_le_iff_add_nonneg.1 h.1.1)]
  -- The modulus squared of `z` has the rate-one exponential law.
  calc rexp (-(√2 * t)) / 2 = ν.real {z | √(√2 * t) < ‖z‖} / 2 := by
        rw [measureReal_norm_gt_properComplexGaussianScalar (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity)]
    _ ≤ (ν.real A + ν.real {z | t < |(z ^ 2).re|}) / 2 := by
        gcongr
        exact (measureReal_mono hcover).trans (measureReal_union_le _ _)
    _ = ν.real A := by rw [hre]; ring

/-- **Product tail of two independent standard Gaussians.** For independent standard real
Gaussians `g` and `g'`, the product `g g'` has modulus greater than `t ≥ 0` with probability at
least `exp (-√2 t) / 2`. -/
theorem exp_neg_sqrt_two_mul_div_two_le_measureReal_abs_mul_gt_gaussianReal {t : ℝ}
    (ht : 0 ≤ t) :
    rexp (-(√2 * t)) / 2 ≤
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real {x : ℝ × ℝ | t < |x.1 * x.2|} := by
  -- The pair `√2 (Re z, Im z)` has the product law, and its product is `Im (z²)`.
  have hlaw : properComplexGaussianScalar.map (fun z ↦ (√2 * z.re, √2 * z.im)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
      ← map_finTwo_sqrt_two_re_im_properComplexGaussianScalar,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [← hlaw, map_measureReal_apply (by fun_prop)
    (measurableSet_lt measurable_const (by fun_prop))]
  convert exp_neg_sqrt_two_mul_div_two_le_measureReal_abs_im_sq_gt ht using 2
  refine Set.ext fun z ↦ ?_
  have hz : √2 * z.re * (√2 * z.im) = z.re * z.im + z.im * z.re := by
    linear_combination z.re * z.im * hs2
  simp only [mem_preimage, mem_ofPred_eq, pow_two, Complex.mul_im, hz]

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
  {P : Measure Ω} {Z : ι → Ω → ℝ × ℝ}

/-- The maximum of `N` independent moduli of products of two independent standard Gaussians is
at most `t` with probability at most `exp (-N exp (-√2 t) / 2)`. -/
theorem measureReal_sup'_abs_mul_le_le_exp_gaussianReal (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P) (t : ℝ) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ |(Z i ω).1 * (Z i ω).2|) ≤ t} ≤
      rexp (-(Fintype.card ι * rexp (-(√2 * t)) / 2)) := by
  rcases lt_or_ge t 0 with ht | ht
  · -- A maximum of absolute values is nonnegative, so it is never at most a negative `t`.
    have hempty : {ω | Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |(Z i ω).1 * (Z i ω).2|) ≤ t} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ (((abs_nonneg _).trans
        (Finset.le_sup' (fun i ↦ |(Z i ω).1 * (Z i ω).2|)
          (Finset.mem_univ (Classical.arbitrary ι)))).trans hω).not_gt ht
    rw [hempty, measureReal_empty]
    positivity
  let ν := ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun x : ℝ × ℝ ↦ |x.1 * x.2|)
  have hmap : HasLaw (fun x : ℝ × ℝ ↦ |x.1 * x.2|) ν
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hasLaw_map (by fun_prop)
  have htail : rexp (-(√2 * t)) / 2 ≤ ν.real (Ioi t) := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    exact exp_neg_sqrt_two_mul_div_two_le_measureReal_abs_mul_gt_gaussianReal ht
  calc _ ≤ rexp (-(Fintype.card ι * ν.real (Ioi t))) :=
        (hindep.comp (fun _ x ↦ |x.1 * x.2|) (fun _ ↦ by fun_prop))
          |>.measureReal_setOf_max_le_iid_le_exp (fun i ↦ hmap.fun_comp (hlaw i)) t
    _ ≤ _ := by
        rw [mul_div_assoc]
        gcongr

/-- **Maxima of products of real Gaussians.** The expected largest modulus of `N` independent
products of two independent standard real Gaussians is at least `log N / (2e)`. -/
theorem log_card_div_le_integral_sup'_abs_mul_gaussianReal (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P) :
    Real.log (Fintype.card ι) / (2 * rexp 1) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |(Z i ω).1 * (Z i ω).2|) ∂P := by
  have : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  let t := Real.log (Fintype.card ι) / √2
  let M := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ |(Z i ω).1 * (Z i ω).2|)
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hlog : 0 ≤ Real.log (Fintype.card ι) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hs2 : 0 < √2 := by positivity
  have ht : 0 ≤ t := div_nonneg hlog hs2.le
  have hsmall : P.real {ω | M ω ≤ t} ≤ rexp (-(1 / 2)) := by
    have hc : (Fintype.card ι : ℝ) * rexp (-(√2 * t)) / 2 = 1 / 2 := by
      rw [show √2 * t = Real.log (Fintype.card ι) by simp only [t]; field_simp, Real.exp_neg,
        Real.exp_log hN, mul_inv_cancel₀ hN.ne']
    simpa only [hc] using hindep.measureReal_sup'_abs_mul_le_le_exp_gaussianReal hlaw t
  have hi := ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  have hpair : Integrable (fun x : ℝ × ℝ ↦ |x.1 * x.2|)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa only [abs_mul, id_eq] using hi.mul_prod hi
  have hint : Integrable M P := integrable_finset_sup' (s := Finset.univ)
    (f := fun i ω ↦ |(Z i ω).1 * (Z i ω).2|) Finset.univ_nonempty
    (fun i _ ↦ (hlaw i).integrable_fun_comp hpair)
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω ↦
    (abs_nonneg ((Z (Classical.arbitrary ι) ω).1 * (Z (Classical.arbitrary ι) ω).2)).trans
      (Finset.le_sup' (fun i ↦ |(Z i ω).1 * (Z i ω).2|)
        (Finset.mem_univ (Classical.arbitrary ι)))
  -- `exp (-1/2) ≤ 2/3`, `√2 ≤ 3/2` and `e ≥ 9/4` give `√2 / (2e) ≤ 1/3 ≤ 1 - exp (-1/2)`.
  have he : √2 / (2 * rexp 1) ≤ 1 - rexp (-(1 / 2)) := by
    have h1 : 3 / 2 ≤ rexp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h2 : rexp (-(1 / 2)) ≤ 2 / 3 := by
      rw [Real.exp_neg]
      calc (rexp (1 / 2))⁻¹ ≤ (3 / 2)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 2 / 3 := by norm_num
    have h3 : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h4 : √2 / (2 * rexp 1) ≤ 1 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_one_gt_d9]
    linarith
  calc _ = t * (√2 / (2 * rexp 1)) := by
        simp only [t]
        field_simp
    _ ≤ t * (1 - rexp (-(1 / 2))) := mul_le_mul_of_nonneg_left he ht
    _ ≤ ∫ ω, M ω ∂P :=
      TauCeti.MeasureTheory.mul_one_sub_le_integral_of_measureReal_le (.of_forall hM0) hint ht
        hsmall

end ProbabilityTheory.iIndepFun
