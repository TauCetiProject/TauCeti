/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.InfinitelyDivisible.Root
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
import TauCeti.MeasureTheory.Measure.LevyConvergence

/-!
# Every Lévy–Khintchine triplet is the triplet of an infinitely divisible law

Let `T = (b, σ², ν)` be a Lévy–Khintchine triplet with exponent `ψ`. We construct a law `μ` on
`ℝ` with `charFun μ = exp ∘ ψ`, and show that every law with a triplet is infinitely divisible.

*Finite Lévy measure.* When `ν` is finite, `ψ(t)` splits as
`i (b - ∫ truncOne x dν) t - σ² t² / 2 + ∫ (e^{itx} - 1) dν`, which is the sum of the exponent of
the Gaussian law `N(b - ∫ truncOne x dν, σ²)` and of the compound Poisson law with jump intensity
`ν`. Their convolution has triplet `T`.

*General Lévy measure.* `ν` is finite on `{x | ε < |x|}` for every `ε > 0`, because
`min 1 x² ≥ min 1 ε²` there. Restricting `ν` to `{x | 1 / (k + 1) < |x|}` gives triplets with
finite Lévy measures whose exponents converge pointwise to `ψ` by dominated convergence, with the
`ν`-integrable bound `‖e^{itx} - 1 - i t x 1_{|x| ≤ 1}‖`. Since `exp ∘ ψ` is continuous, Lévy's
continuity theorem (`TauCeti.exists_probabilityMeasure_of_tendsto_charFun`) supplies a law with
characteristic function `exp ∘ ψ`.

*Infinite divisibility.* If `μ` has triplet `T`, then `iidSumLaw μ n` has triplet `n • T`, since
its characteristic function is `(exp ∘ ψ)ⁿ = exp ∘ (n ψ)`. A law with triplet `n⁻¹ • T`, which
exists by the construction above, is therefore an `n`-th root of `μ`, and by uniqueness of roots
it is the only one.

## Main results

* `TauCeti.measure_setOf_lt_abs_lt_top`: a measure integrating `min 1 x²`, such as the Lévy
  measure of a triplet, is finite on `{x | ε < |x|}` for every `ε > 0`.
* `TauCeti.hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure`: for a triplet with finite
  Lévy measure `ν`, the convolution of `N(b - ∫ truncOne x dν, σ²)` with the compound Poisson law
  of jump intensity `ν` has triplet `T`.
* `TauCeti.LevyTriplet.exists_hasLevyTriplet`: every triplet is the triplet of an infinitely
  divisible law.
* `TauCeti.hasLevyTriplet_iidSumLaw`: if `μ` has triplet `T`, then `iidSumLaw μ n` has triplet
  `n • T`.
* `TauCeti.HasLevyTriplet.isInfinitelyDivisible`: a law with a triplet is infinitely divisible.
* `TauCeti.HasLevyTriplet.of_iidSumLaw_eq`: the `n`-th root of a law with triplet `T` has triplet
  `n⁻¹ • T`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, Corollary 7.6, p. 151.
* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Theorem 16.17 and Lemma 16.24.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex Filter Topology Set
open scoped ENNReal NNReal

namespace TauCeti

open Probability

/-- A measure `ν` with `∫⁻ min 1 x² dν < ∞`, such as the Lévy measure of a triplet, is finite
away from the origin: it gives finite mass to `{x | ε < |x|}` for every `ε > 0`, since
`min 1 x² ≥ min 1 ε² > 0` there. -/
theorem measure_setOf_lt_abs_lt_top {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) {ε : ℝ} (hε : 0 < ε) :
    ν {x | ε < |x|} < ∞ := by
  set c := ENNReal.ofReal (min 1 (ε ^ 2))
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hle : c * ν {x | ε < |x|} ≤ ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono (by fun_prop) fun x (hx : ε < |x|) ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    refine ENNReal.ofReal_le_ofReal (min_le_min_left _ ?_)
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hε.le hx.le 2
  exact ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt hν).ne hc

namespace LevyTriplet

/-- The triplet `T` with its Lévy measure restricted to the jumps `{x | ε < |x|}`. -/
private def restrictJumps (T : LevyTriplet) (ε : ℝ) : LevyTriplet where
  drift := T.drift
  gaussVar := T.gaussVar
  levyMeasure := T.levyMeasure.restrict {x | ε < |x|}
  measure_zero := nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq T.measure_zero)
  lintegral_min_lt_top := (setLIntegral_le_lintegral _ _).trans_lt T.lintegral_min_lt_top

private theorem exponent_restrictJumps (T : LevyTriplet) (ε t : ℝ) :
    (T.restrictJumps ε).exponent t = T.drift * t * I - (T.gaussVar : ℂ) * t ^ 2 / 2 +
      ∫ x in {x | ε < |x|}, levyIntegrand t x ∂T.levyMeasure :=
  exponent_def _ t

/-- As the cutoff `1 / (k + 1)` tends to `0`, the exponents of the triplets with the small jumps
removed tend to the exponent of `T`. -/
private theorem tendsto_exponent_restrictJumps (T : LevyTriplet) (t : ℝ) :
    Tendsto (fun k : ℕ ↦ (T.restrictJumps (1 / ((k : ℝ) + 1))).exponent t) atTop
      (𝓝 (T.exponent t)) := by
  have hs (ε : ℝ) : MeasurableSet {x : ℝ | ε < |x|} := measurableSet_lt (by fun_prop) (by fun_prop)
  simp_rw [exponent_restrictJumps, exponent_def, ← integral_indicator (hs _)]
  refine tendsto_const_nhds.add <| tendsto_integral_of_dominated_convergence
    (fun x ↦ ‖levyIntegrand t x‖)
    (fun k ↦ ((measurable_levyIntegrand t).indicator (hs _)).aestronglyMeasurable)
    (T.integrable_levyIntegrand t).norm
    (fun k ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _) (ae_of_all _ fun x ↦ ?_)
  -- At `x = 0` both sides vanish; at `x ≠ 0` the indicator is eventually `1`.
  rcases eq_or_ne x 0 with rfl | hx
  · simp [indicator_apply]
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with j hj
  refine (indicator_of_mem (lt_of_le_of_lt ?_ hk) _).symm
  gcongr

end LevyTriplet

/-- **Triplets with finite Lévy measure.** If the Lévy measure `ν` of `T = (b, σ², ν)` is finite,
then the convolution of the Gaussian law `N(b - ∫ truncOne x dν, σ²)` with the compound Poisson
law with jump intensity `ν` has triplet `T`. -/
theorem hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure (T : LevyTriplet)
    [IsFiniteMeasure T.levyMeasure] :
    HasLevyTriplet
      (gaussianReal (T.drift - ∫ x, Real.truncOne x ∂T.levyMeasure) T.gaussVar ∗
        compoundPoissonMeasure (T.levyMeasure univ).toNNReal (cond T.levyMeasure univ)) T := by
  refine hasLevyTriplet_iff.2 fun t ↦ ?_
  have hexp : Integrable (fun x : ℝ ↦ cexp (t * x * I) - 1) T.levyMeasure :=
    ((integrable_exp_inner_mul_I t).sub (integrable_const (1 : ℂ))).congr <|
      ae_of_all _ fun x ↦ by simp [mul_comm]
  have htrunc : Integrable Real.truncOne T.levyMeasure :=
    .of_bound Real.measurable_truncOne.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (Real.abs_truncOne_le_one x))
  have hint : ∫ x, levyIntegrand t x ∂T.levyMeasure =
      ∫ x, cexp (t * x * I) - 1 ∂T.levyMeasure - t * (∫ x, Real.truncOne x ∂T.levyMeasure) * I := by
    have htr : Integrable (fun x : ℝ ↦ (t : ℂ) * (Real.truncOne x : ℂ) * I) T.levyMeasure :=
      (htrunc.ofReal.const_mul _).mul_const _
    simp_rw [levyIntegrand_def]
    rw [integral_sub hexp htr, integral_mul_const, integral_const_mul, integral_complex_ofReal]
  rw [charFun_conv, charFun_gaussianReal, charFun_compoundPoissonMeasure_cond, ← Complex.exp_add,
    LevyTriplet.exponent_def, hint]
  have hinner (x : ℝ) : (inner ℝ x t : ℂ) = t * x := by simp
  simp_rw [hinner]
  congr 1
  push_cast
  ring

/-- Every triplet is the triplet of some law: the laws of the triplets with the jumps smaller
than `1 / (k + 1)` removed converge, by Lévy's continuity theorem. -/
private theorem LevyTriplet.exists_hasLevyTriplet_aux (T : LevyTriplet) :
    ∃ μ : Measure ℝ, HasLevyTriplet μ T := by
  set S : ℕ → LevyTriplet := fun k ↦ T.restrictJumps (1 / ((k : ℝ) + 1))
  have hfin (k : ℕ) : IsFiniteMeasure (S k).levyMeasure := by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨by simpa [S, LevyTriplet.restrictJumps] using
      measure_setOf_lt_abs_lt_top T.lintegral_min_lt_top hk⟩
  have hS (k : ℕ) := hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure (S k)
  let μ (k : ℕ) : ProbabilityMeasure ℝ := ⟨_, (hS k).isProbabilityMeasure⟩
  obtain ⟨μ₀, ⟨hμ₀, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun (μ := μ)
    (f := fun t ↦ cexp (T.exponent t)) (by fun_prop) fun t ↦ by
      simpa only [μ, ProbabilityMeasure.coe_mk, (hS _).charFun_eq] using
        (T.tendsto_exponent_restrictJumps t).cexp
  exact ⟨μ₀, hasLevyTriplet_iff.2 (congrFun hμ₀)⟩

/-- **The convolution powers of a law with a triplet.** If `μ` has triplet `T`, then the law
`iidSumLaw μ n` of the sum of `n` independent draws from `μ` has triplet `n • T`. -/
theorem hasLevyTriplet_iidSumLaw {μ : Measure ℝ} {T : LevyTriplet} (h : HasLevyTriplet μ T)
    (n : ℕ) : HasLevyTriplet (iidSumLaw μ n) ((n : ℝ≥0) • T) := by
  have := h.isProbabilityMeasure
  refine hasLevyTriplet_iff.2 fun t ↦ ?_
  rw [charFun_iidSumLaw, h.charFun_eq, LevyTriplet.exponent_smul, ← Complex.exp_natCast_mul]
  norm_cast

/-- A law with triplet `T` has an `n`-th root with triplet `n⁻¹ • T`, for every `n ≥ 1`. -/
private theorem HasLevyTriplet.exists_iidSumLaw_eq {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) {n : ℕ} (hn : 0 < n) :
    ∃ ν : Measure ℝ, HasLevyTriplet ν ((n : ℝ≥0)⁻¹ • T) ∧ iidSumLaw ν n = μ := by
  obtain ⟨ν, hν⟩ := ((n : ℝ≥0)⁻¹ • T).exists_hasLevyTriplet_aux
  refine ⟨ν, hν, (hasLevyTriplet_iidSumLaw hν n).measure_eq ?_⟩
  rwa [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]

/-- **A law with a triplet is infinitely divisible**: if `μ` has triplet `T`, a law with triplet
`n⁻¹ • T` is an `n`-th root of `μ`. -/
theorem HasLevyTriplet.isInfinitelyDivisible {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) : IsInfinitelyDivisible μ := by
  have := h.isProbabilityMeasure
  refine isInfinitelyDivisible_iff.2 ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨ν, hν, hroot⟩ := h.exists_iidSumLaw_eq hn
  exact ⟨ν, hν.isProbabilityMeasure, hroot⟩

/-- **Existence of the law of a triplet.** Every Lévy–Khintchine triplet is the triplet of an
infinitely divisible law. -/
theorem LevyTriplet.exists_hasLevyTriplet (T : LevyTriplet) :
    ∃ μ : Measure ℝ, IsInfinitelyDivisible μ ∧ HasLevyTriplet μ T :=
  let ⟨μ, h⟩ := T.exists_hasLevyTriplet_aux
  ⟨μ, h.isInfinitelyDivisible, h⟩

/-- **The triplet of a root.** If `μ` has triplet `T` and `ν` is an `n`-th root of `μ`, `n ≥ 1`,
then `ν` has triplet `n⁻¹ • T`. -/
theorem HasLevyTriplet.of_iidSumLaw_eq {μ ν : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    (hν : iidSumLaw ν n = μ) : HasLevyTriplet ν ((n : ℝ≥0)⁻¹ • T) := by
  obtain ⟨ν', hν', hroot⟩ := h.exists_iidSumLaw_eq hn
  have := hν'.isProbabilityMeasure
  rwa [h.isInfinitelyDivisible.eq_of_iidSumLaw_eq hn hν hroot]

end TauCeti
