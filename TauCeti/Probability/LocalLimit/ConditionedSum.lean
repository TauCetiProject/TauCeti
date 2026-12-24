/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.LocalLimit.MaximalSpan.One
import TauCeti.Analysis.SpecificLimits.NatSub
import TauCeti.MeasureTheory.Integral.Bochner.Domination
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Independence.ConditionedSum
import TauCeti.Probability.LocalLimit.Lattice

/-!
# The Gaussian limit of the likelihood ratio of a conditioned walk

Let `S n` be the sum of `n` independent identically distributed integer steps, whose common law has
maximal span one, a finite second moment, mean `m` and variance `σ²`. Condition the walk on
`S n = b n`, where `(b n - n m) / √n → y`, and look at its first `k n` steps, where
`k n / n → a < 1`. Their law under the conditioning has with respect to their free law the density
`P(S (n - k n) = b n - z) / P(S n = b n)` at a word of sum `z`
(`MeasureTheory.Measure.integral_cond_pi_sum_eq_of_dependsOn`). This file shows that this ratio is
close, uniformly in `z`, to

`p_{(1 - a) σ²}(w, y) / p_{σ²}(0, y)`, with `w = (z - k n m) / √n`,

where `p_t(x, y)` is Mathlib's `gaussianPDFReal x t y`, the Gaussian density of mean `x` and
variance `t` at `y`. It is the likelihood ratio, at time `a` and position `w`, of a Brownian motion
of variance `σ²` conditioned to be at `y` at time `1`. Consequently the conditioned mean of a
function of the first `k n` steps, almost everywhere measurable and bounded by `1` almost everywhere
for the free law, is close to its free mean weighted by this ratio, uniformly in the function.

The hypothesis `a < 1` cannot be dropped: at `k n = n` and `z = b n` the ratio is
`1 / P(S n = b n)`, which tends to infinity, while the limit density has variance `0` and is `0`.
Nor can the span condition: for steps `± 1` the ratio is `0` for every other `z`.

## Proof

Gnedenko's local limit theorem applies to the last `n - k n` steps, whose number is of order
`(1 - a) n`, and to all `n` steps. A change of scale turns the density for the last steps into the
density of mean `(b n - n m) / √n` and variance `((n - k n) / n) σ²`, which tends uniformly to the
one of mean `y` and variance `(1 - a) σ²`.

## Main results

* `TauCeti.Probability.localLimit_lattice_convolutionPower_sub`: the limit of the numerator.
* `TauCeti.Probability.localLimit_lattice_likelihoodRatio`: the limit of the likelihood ratio.
* `TauCeti.Probability.eventually_abs_integral_cond_sum_eq_sub_le`: the comparison of the
  conditioned and the weighted free mean of a function of the first `k n` steps.

## References

* T. M. Liggett, *An invariance principle for conditioned sums of independent random variables*,
  J. Math. Mech. **18** (1968), 559–570.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal Topology

namespace TauCeti.Probability

section IntegerLaw

variable {μ : Measure ℤ} [IsProbabilityMeasure μ] {k : ℕ → ℕ} {b : ℕ → ℤ} {a y : ℝ}

/-- The Gaussian density of the local limit theorem for the last `n - k` of `n` steps, at the scale
`√n`. By the symmetry of the density the endpoint `b` enters through the mean and the position `z`
after `k` steps through the argument. For `k ≥ n` both sides are `0`. -/
private theorem inv_sqrt_mul_gaussianPDFReal_eq (n k : ℕ) (v m : ℝ) (b z : ℤ) :
    (√(((n - k : ℕ) : ℝ) / n))⁻¹ * gaussianPDFReal 0 v.toNNReal
        (((b - z : ℤ) - (n - k : ℕ) * m) / √((n - k : ℕ) : ℝ)) =
      gaussianPDFReal ((b - n * m) / √n) (((n - k : ℕ) : ℝ) / n * v).toNNReal
        ((z - k * m) / √n) := by
  rcases le_or_gt n k with hk | hk
  · simp [Nat.sub_eq_zero_of_le hk, gaussianPDFReal_zero_var]
  have hN : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hk)
  have hr : (0 : ℝ) < ((n - k : ℕ) : ℝ) / n :=
    div_pos hN (Nat.cast_pos.2 ((Nat.zero_le k).trans_lt hk))
  have hnum : ((b - z : ℤ) : ℝ) - (n - k : ℕ) * m = (b - n * m) - (z - k * m) := by
    rw [Nat.cast_sub hk.le, Int.cast_sub]
    ring
  have harg : √(((n - k : ℕ) : ℝ) / n) * (((b - z : ℤ) - (n - k : ℕ) * m) / √((n - k : ℕ) : ℝ)) =
      (b - n * m) / √n - (z - k * m) / √n := by
    rw [sqrt_div hN.le, div_mul_div_comm, mul_comm √(n : ℝ),
      mul_div_mul_left _ _ (sqrt_pos.2 hN).ne', hnum, sub_div]
  rw [← gaussianPDFReal_zero_toNNReal_sq_mul_mul (sqrt_pos.2 hr), sq_sqrt hr.le, harg,
    gaussianPDFReal_sub, zero_add, gaussianPDFReal_comm]

/-- **The local limit theorem for the last steps of a walk.** Let `μ` be a probability measure on
`ℤ` of maximal span one, with mean `m` and variance `σ²`. If `k n / n → a < 1` and
`(b n - n m) / √n → y`, then the probability `μ^{*(n - k n)} {b n - z}` that the last `n - k n` of
`n` steps lead from `z` to `b n`, multiplied by `√n`, is close to the Gaussian density of mean
`(z - k n m) / √n` and variance `(1 - a) σ²` at `y`, uniformly in `z : ℤ`. If `μ` has an infinite
second moment, its variance is `0` by convention, and the theorem says that `√n` times this
probability tends to `0` uniformly in `z`. -/
theorem localLimit_lattice_convolutionPower_sub (hspan : μ.HasMaximalSpanOne)
    (ha : a < 1) (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ ↦ (b n - n * ∫ z : ℤ, (z : ℝ) ∂μ) / √(n : ℝ)) atTop (𝓝 y)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℤ,
      |√(n : ℝ) * (μ.convolutionPower (n - k n)).real {b n - z} -
        gaussianPDFReal ((z - k n * ∫ z : ℤ, (z : ℝ) ∂μ) / √(n : ℝ))
          ((1 - a) * Var[fun z : ℤ ↦ (z : ℝ); μ]).toNNReal y| ≤ ε := by
  have hv : 0 ≤ Var[fun z : ℤ ↦ (z : ℝ); μ] := variance_nonneg _ _
  set m := ∫ z : ℤ, (z : ℝ) ∂μ
  set v := Var[fun z : ℤ ↦ (z : ℝ); μ]
  have ha' : 0 < 1 - a := sub_pos.2 ha
  set r : ℕ → ℝ := fun n ↦ (n - k n : ℕ) / (n : ℝ)
  have hr : Tendsto r atTop (𝓝 (1 - a)) := hk.natCast_sub_div ha.le
  have hr1 : Tendsto (fun n ↦ (√(r n))⁻¹) atTop (𝓝 (√(1 - a))⁻¹) :=
    hr.sqrt.inv₀ (sqrt_pos.2 ha').ne'
  have hvar : Tendsto (fun n ↦ (r n * v).toNNReal) atTop (𝓝 ((1 - a) * v).toNNReal) :=
    (continuous_real_toNNReal.tendsto _).comp (hr.mul_const v)
  intro ε hε
  -- The Gaussian densities converge uniformly; for variance `0` they all vanish.
  have hunif : ∀ᶠ n : ℕ in atTop, ∀ x, |gaussianPDFReal ((b n - n * m) / √n) (r n * v).toNNReal x -
      gaussianPDFReal y ((1 - a) * v).toNNReal x| ≤ ε / 2 := by
    rcases hv.eq_or_lt with hv0 | hv0
    · simp [← hv0, gaussianPDFReal_zero_var, (half_pos hε).le]
    filter_upwards [(hb.prodMk_nhds hvar).eventually (Metric.tendstoUniformly_iff.1
      (tendstoUniformly_gaussianPDFReal (by simpa using mul_pos ha' hv0)) (ε / 2) (half_pos hε))]
      with n hn x
    rw [abs_sub_comm]
    exact (hn x).le
  set C := (√(1 - a))⁻¹ + 1
  have hC : 0 < C := by positivity
  filter_upwards [hk.eventually_lt_of_natCast_div ha, (hk.sub_atTop_of_natCast_div ha).eventually
      (localLimit_lattice_convolutionPower hspan (ε / 2 / C) (by positivity)),
    hr1.eventually_le_const (lt_add_one _), hunif] with n hn hloc hrC hunif z
  -- The local limit theorem for the last `n - k n` steps, at the scale `√n`.
  have h1 : |√(n : ℝ) * (μ.convolutionPower (n - k n)).real {b n - z} -
      (√(r n))⁻¹ * gaussianPDFReal 0 v.toNNReal
        (((b n - z : ℤ) - (n - k n : ℕ) * m) / √((n - k n : ℕ) : ℝ))| ≤ ε / 2 := by
    have hN : √((n - k n : ℕ) : ℝ) ≠ 0 :=
      (sqrt_pos.2 (Nat.cast_pos.2 (Nat.sub_pos_of_lt hn))).ne'
    have hscale : (√(r n))⁻¹ * √((n - k n : ℕ) : ℝ) = √(n : ℝ) := by
      rw [sqrt_div (Nat.cast_nonneg _), inv_div, div_mul_cancel₀ _ hN]
    rw [← hscale, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ C * (ε / 2 / C) := mul_le_mul hrC (hloc _) (abs_nonneg _) hC.le
      _ = ε / 2 := by field_simp
  rw [inv_sqrt_mul_gaussianPDFReal_eq] at h1
  rw [gaussianPDFReal_comm]
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 (hunif _)).trans_eq (add_halves ε))

/-- **The likelihood ratio of a conditioned walk has a Gaussian limit.** Let `μ` be a square
integrable probability measure on `ℤ` of maximal span one, with mean `m` and variance `σ²`. If
`k n / n → a < 1` and `(b n - n m) / √n → y`, then `μ^{*(n - k n)} {b n - z} / μ^{*n} {b n}` is
close to `p_{(1 - a) σ²}((z - k n m) / √n, y) / p_{σ²}(0, y)`, uniformly in `z : ℤ`, where
`p_t(x, y)` is `gaussianPDFReal x t y`. -/
theorem localLimit_lattice_likelihoodRatio (hspan : μ.HasMaximalSpanOne)
    (hμ : MemLp (fun z : ℤ ↦ (z : ℝ)) 2 μ) (ha : a < 1)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ ↦ (b n - n * ∫ z : ℤ, (z : ℝ) ∂μ) / √(n : ℝ)) atTop (𝓝 y)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℤ,
      |(μ.convolutionPower (n - k n)).real {b n - z} / (μ.convolutionPower n).real {b n} -
        gaussianPDFReal ((z - k n * ∫ z : ℤ, (z : ℝ) ∂μ) / √(n : ℝ))
            ((1 - a) * Var[fun z : ℤ ↦ (z : ℝ); μ]).toNNReal y /
          gaussianPDFReal 0 (Var[fun z : ℤ ↦ (z : ℝ); μ]).toNNReal y| ≤ ε := by
  have hv := ((Measure.hasMaximalSpan_one_iff (c := 0)).2
    (by rwa [Measure.map_id])).variance_pos (X := id) hμ
  simp only [id_eq] at hv
  have hnum := localLimit_lattice_convolutionPower_sub hspan ha hk hb
  have hden₀ := localLimit_lattice_convolutionPower_sub hspan (k := 0) zero_lt_one (by simp) hb
  set v := Var[fun z : ℤ ↦ (z : ℝ); μ]
  set m := ∫ z : ℤ, (z : ℝ) ∂μ
  set V := ((1 - a) * v).toNNReal
  set d := gaussianPDFReal 0 v.toNNReal y
  have hd : d ≠ 0 := (gaussianPDFReal_pos _ _ _ (by simpa using hv)).ne'
  -- The denominator is the case `k = 0`, `z = 0` of the numerator.
  have hden : Tendsto (fun n : ℕ ↦ (√(n : ℝ) * (μ.convolutionPower n).real {b n})⁻¹) atTop
      (𝓝 d⁻¹) := by
    refine (Metric.tendsto_nhds.2 fun ε hε ↦ ?_).inv₀ hd
    filter_upwards [hden₀ (ε / 2) (half_pos hε)] with n hn
    have h := hn 0
    simp only [Pi.zero_apply, Nat.sub_zero, sub_zero, Int.cast_zero, Nat.cast_zero, zero_mul,
      zero_div, one_mul] at h
    exact h.trans_lt (half_lt_self hε)
  intro ε hε
  have hdiff : Tendsto (fun n : ℕ ↦ (√(2 * π * V))⁻¹ *
      |(√(n : ℝ) * (μ.convolutionPower n).real {b n})⁻¹ - d⁻¹|) atTop (𝓝 0) := by
    simpa using ((hden.sub_const d⁻¹).abs).const_mul (√(2 * π * V))⁻¹
  have hC : 0 < |d⁻¹| + 1 := by positivity
  filter_upwards [hnum (ε / 2 / (|d⁻¹| + 1)) (by positivity),
    hden.abs.eventually_le_const (lt_add_one _), hdiff.eventually_le_const (half_pos hε),
    eventually_gt_atTop 0] with n hu hw hdiffn hn0 z
  have hs : √(n : ℝ) ≠ 0 := (sqrt_pos.2 (Nat.cast_pos.2 hn0)).ne'
  set N := gaussianPDFReal ((z - k n * m) / √(n : ℝ)) V y
  have hN : |N| ≤ (√(2 * π * V))⁻¹ :=
    (abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)).trans_le (gaussianPDFReal_le _ _ _)
  rw [← mul_div_mul_left _ _ hs]
  set u := √(n : ℝ) * (μ.convolutionPower (n - k n)).real {b n - z}
  set w := √(n : ℝ) * (μ.convolutionPower n).real {b n}
  calc |u / w - N / d| = |(u - N) * w⁻¹ + N * (w⁻¹ - d⁻¹)| := by congr 1; ring
    _ ≤ |u - N| * |w⁻¹| + |N| * |w⁻¹ - d⁻¹| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ ε / 2 / (|d⁻¹| + 1) * (|d⁻¹| + 1) + (√(2 * π * V))⁻¹ * |w⁻¹ - d⁻¹| := by
        gcongr
        exact hu z
    _ ≤ ε / 2 + ε / 2 := add_le_add (div_mul_cancel₀ _ hC.ne').le hdiffn
    _ = ε := add_halves ε

end IntegerLaw

/-- **The first steps of a conditioned walk, compared with a weighted free walk.** Let `μ` be a
probability measure and `f` an integer function of a letter, square integrable with mean `m` and
variance `σ²`, whose law has maximal span one. Let `k n / n → a < 1` and `(b n - n m) / √n → y`. For
large `n`, for every function `G` of `n` independent letters `x i` of law `μ` that is almost
everywhere measurable, satisfies `|G| ≤ 1` almost everywhere, both for the law of the independent
letters, and depends only on the first `k n` of them, the mean of `G` conditioned on
`∑ i, f (x i) = b n` differs by at most `ε` from the free mean of `G` weighted by
`p_{(1 - a) σ²}(w, y) / p_{σ²}(0, y)`, where `w = (∑ i < k n, f (x i) - k n m) / √n` and `p_t(x, y)`
is `gaussianPDFReal x t y`. -/
theorem eventually_abs_integral_cond_sum_eq_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℤ} (hspan : (μ.map f).HasMaximalSpanOne)
    (hμ : MemLp (fun x ↦ (f x : ℝ)) 2 μ) {k : ℕ → ℕ} {b : ℕ → ℤ} {a y : ℝ} (ha : a < 1)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ ↦ (b n - n * ∫ x, (f x : ℝ) ∂μ) / √(n : ℝ)) atTop (𝓝 y)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ G : (Fin n → α) → ℝ,
      AEMeasurable G (Measure.pi fun _ ↦ μ) →
      (∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ μ, |G x| ≤ 1) →
      DependsOn G {i | (i : ℕ) < k n} →
      |∫ x, G x ∂(Measure.pi fun _ : Fin n ↦ μ)[|{x | ∑ i, f (x i) = b n}] -
        ∫ x, G x * (gaussianPDFReal
            ((∑ i : Fin n with i.val < k n, (f (x i) : ℝ) - k n * ∫ x, (f x : ℝ) ∂μ) /
              √(n : ℝ))
            ((1 - a) * Var[fun x ↦ (f x : ℝ); μ]).toNNReal y /
          gaussianPDFReal 0 (Var[fun x ↦ (f x : ℝ); μ]).toNNReal y)
          ∂Measure.pi fun _ : Fin n ↦ μ| ≤ ε := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  -- Otherwise `μ.map f` is a point mass by convention, which does not have maximal span one.
  have hf : AEMeasurable f μ := by
    by_contra hf
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hf (NeZero.ne μ)] at hspan
    exact Measure.not_hasMaximalSpanOne_dirac _ hspan
  have := (Measure.isProbabilityMeasure_map_iff hf).2 ‹IsProbabilityMeasure μ›
  have hmean : ∫ z : ℤ, (z : ℝ) ∂μ.map f = ∫ x, (f x : ℝ) ∂μ :=
    integral_map hf hcast.aestronglyMeasurable
  have hvar : Var[fun z : ℤ ↦ (z : ℝ); μ.map f] = Var[fun x ↦ (f x : ℝ); μ] :=
    variance_map hcast.aemeasurable hf
  have hL := localLimit_lattice_likelihoodRatio hspan
    ((memLp_map_measure_iff hcast.aestronglyMeasurable hf).2 hμ) ha hk
    (by simpa only [hmean] using hb)
  rw [hmean, hvar] at hL
  intro ε hε
  filter_upwards [hL ε hε] with n hn G hG hG1 hdep
  set m := ∫ x, (f x : ℝ) ∂μ
  set v := Var[fun x ↦ (f x : ℝ); μ]
  -- `S x` is the sum of the first `k n` steps, `R` the likelihood ratio and `D` its limit.
  set S : (Fin n → α) → ℤ := fun x ↦ ∑ i : Fin n with i.val < k n, f (x i)
  set R : ℤ → ℝ := fun z ↦ ((μ.map f).convolutionPower (n - k n)).real {b n - z} /
    ((μ.map f).convolutionPower n).real {b n}
  set D : ℤ → ℝ := fun z ↦ gaussianPDFReal ((z - k n * m) / √(n : ℝ)) ((1 - a) * v).toNNReal y /
    gaussianPDFReal 0 v.toNNReal y
  have hS : AEMeasurable S (Measure.pi fun _ : Fin n ↦ μ) :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦
      hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hmeas (H : ℤ → ℝ) :
      AEStronglyMeasurable (fun x ↦ G x * H (S x)) (Measure.pi fun _ : Fin n ↦ μ) :=
    (hG.mul ((measurable_of_countable H).comp_aemeasurable hS)).aestronglyMeasurable
  have hcond : ∫ x, G x ∂(Measure.pi fun _ : Fin n ↦ μ)[|{x | ∑ i, f (x i) = b n}] =
      ∫ x, G x * R (S x) ∂Measure.pi fun _ : Fin n ↦ μ := by
    simp only [μ.integral_cond_pi_sum_eq_of_dependsOn hf (b n) hG.aestronglyMeasurable hdep,
      smul_eq_mul, R, S, mul_comm]
  have hcastS (x : Fin n → α) :
      ∑ i : Fin n with i.val < k n, (f (x i) : ℝ) = (S x : ℝ) := by simp [S]
  simp only [hcastS]
  rw [hcond, ← Real.norm_eq_abs]
  refine ((hmeas R).norm_integral_sub_integral_le_of_norm_sub_le (hmeas D) (integrable_const ε)
    (hG1.mono fun x hx ↦ ?_)).trans_eq (by simp)
  rw [← mul_sub, norm_mul]
  exact (mul_le_mul hx (hn _) (abs_nonneg _) zero_le_one).trans_eq (one_mul ε)

end TauCeti.Probability
