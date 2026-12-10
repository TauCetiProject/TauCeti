/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.InfinitelyDivisible.Exponent
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.CompoundPoisson.Intensity

/-!
# Existence of the law of a Lévy–Khintchine triplet

Every Lévy–Khintchine triplet `T = (b, σ², ν)` is the triplet of a law on `ℝ`, and that law is
infinitely divisible.

A Lévy measure gives finite mass to `{x | r ≤ |x|}` for every `r > 0`. When `ν` is finite, the
law with triplet `T` is the convolution of the Gaussian law `N(b - ∫ x 1_{|x| ≤ 1} dν, σ²)` with
the compound Poisson law with intensity `ν`. For a general `ν`, the triplets `T_k` with Lévy
measure `ν` restricted to `{x | 1 / (k + 1) ≤ |x|}` have finite Lévy measures, their exponents
converge pointwise to the exponent `ψ` of `T`, and Lévy's continuity theorem produces a law with
characteristic function `exp ∘ ψ`. The law with triplet `n⁻¹ • T` is an `n`-th root of the law
with triplet `T`, so that law is infinitely divisible.

## Main definitions

* `TauCeti.LevyTriplet.restrict T s`: the triplet `(b, σ², ν|_s)`.

## Main results

* `TauCeti.LevyTriplet.measure_abs_ge_lt_top`: `ν {x | r ≤ |x|} < ∞` for `r > 0`.
* `TauCeti.hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure`: for a finite Lévy measure,
  the Gaussian law convolved with the compound Poisson law of the jumps has triplet `T`.
* `TauCeti.HasLevyTriplet.iidSumLaw`: the sum of `n` independent draws from a law with triplet
  `T` has triplet `n • T`.
* `TauCeti.HasLevyTriplet.isInfinitelyDivisible`: a law with a triplet is infinitely divisible.
* `TauCeti.LevyTriplet.exists_hasLevyTriplet`: every triplet is the triplet of an infinitely
  divisible law.

The truncation argument is adapted from B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>), file `CKMA/Probability/InfinitelyDivisible/Law.lean`
(`exists_charFun_eq_exp_exponent`, `isInfinitelyDivisible_of_forall_charFun_eq_exp`).

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Corollary 7.6,
  p. 151.
* A. Klenke, *Probability Theory*, 2nd ed., Springer, 2014, Theorem 16.17, p. 376.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex Filter Topology Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

namespace LevyTriplet

/-- A Lévy measure gives finite mass to `{x | r ≤ |x|}` for every `r > 0`, since `min 1 x²` is
at least `min 1 r² > 0` there. -/
theorem measure_abs_ge_lt_top (T : LevyTriplet) {r : ℝ} (hr : 0 < r) :
    T.levyMeasure {x | r ≤ |x|} < ∞ := by
  have hpos : ENNReal.ofReal (min 1 (r ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lt_min one_pos (by positivity))).ne'
  have hsub : {x : ℝ | r ≤ |x|} ⊆
      {x | ENNReal.ofReal (min 1 (r ^ 2)) ≤ ENNReal.ofReal (min 1 (x ^ 2))} := by
    intro x hx
    rw [mem_ofPred_eq] at hx ⊢
    rw [← sq_abs x]
    gcongr
  refine ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top T.lintegral_min_lt_top.ne
    ((mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral₀ (by fun_prop) _))) hpos

/-- The triplet `(b, σ², ν|_s)`: the Lévy measure of `T` restricted to `s`, with the same drift
and Gaussian variance. -/
def restrict (T : LevyTriplet) (s : Set ℝ) : LevyTriplet where
  drift := T.drift
  gaussVar := T.gaussVar
  levyMeasure := T.levyMeasure.restrict s
  measure_zero := nonpos_iff_eq_zero.1 (T.measure_zero ▸ Measure.restrict_apply_le s {0})
  lintegral_min_lt_top :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt T.lintegral_min_lt_top

variable (T : LevyTriplet) (s : Set ℝ)

/-- The drift of `T.restrict s` is the drift of `T`. -/
@[simp]
theorem restrict_drift : (T.restrict s).drift = T.drift :=
  (rfl)

/-- The Gaussian variance of `T.restrict s` is the Gaussian variance of `T`. -/
@[simp]
theorem restrict_gaussVar : (T.restrict s).gaussVar = T.gaussVar :=
  (rfl)

/-- The Lévy measure of `T.restrict s` is the restriction of the Lévy measure of `T`. -/
@[simp]
theorem restrict_levyMeasure : (T.restrict s).levyMeasure = T.levyMeasure.restrict s :=
  (rfl)

end LevyTriplet

/-- **Finite Lévy measures.** If the Lévy measure `ν` of `T = (b, σ², ν)` is finite, the Gaussian
law `N(b - ∫ x 1_{|x| ≤ 1} dν, σ²)` convolved with the compound Poisson law with intensity `ν`
(rate `ν ℝ` and jump law `ν / ν ℝ`) has triplet `T`. -/
theorem hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure (T : LevyTriplet)
    [IsFiniteMeasure T.levyMeasure] :
    HasLevyTriplet (gaussianReal (T.drift - ∫ x, Real.truncOne x ∂T.levyMeasure) T.gaussVar ∗
      compoundPoissonMeasure (T.levyMeasure univ).toNNReal (cond T.levyMeasure univ)) T := by
  refine hasLevyTriplet_iff.2 fun t => ?_
  have hint : Integrable (fun x => (Real.truncOne x : ℂ)) T.levyMeasure :=
    (Integrable.of_bound Real.measurable_truncOne.aestronglyMeasurable 1
      (ae_of_all _ fun x => by simp [Real.abs_truncOne_le_one x])).ofReal
  have hsplit : (fun x : ℝ => cexp (inner ℝ x t * I) - 1) =
      fun x => levyIntegrand t x + t * I * (Real.truncOne x : ℂ) := by
    ext x
    rw [levyIntegrand_def]
    simp only [RCLike.inner_apply, conj_trivial, ofReal_mul]
    ring
  rw [charFun_conv, charFun_gaussianReal, charFun_compoundPoissonMeasure_cond,
    ← Complex.exp_add, hsplit, integral_add (T.integrable_levyIntegrand t) (hint.const_mul _),
    integral_const_mul, integral_complex_ofReal, LevyTriplet.exponent_def]
  congr 1
  push_cast
  ring

/-- The exponents of the triplets `(b, σ², ν|_{|x| ≥ 1 / (k + 1)})` converge to the exponent of
`(b, σ², ν)`. -/
private theorem tendsto_exponent_restrict (T : LevyTriplet) (t : ℝ) :
    Tendsto (fun k : ℕ => (T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|}).exponent t) atTop
      (𝓝 (T.exponent t)) := by
  simp only [LevyTriplet.exponent_def, LevyTriplet.restrict_drift,
    LevyTriplet.restrict_gaussVar, LevyTriplet.restrict_levyMeasure]
  refine tendsto_const_nhds.add ?_
  have hmono : Monotone fun k : ℕ => {x : ℝ | ((k : ℝ) + 1)⁻¹ ≤ |x|} :=
    fun k l hkl x hx => by
      rw [mem_ofPred_eq] at hx ⊢
      exact le_trans (by gcongr) hx
  have hU : ⋃ k : ℕ, {x : ℝ | ((k : ℝ) + 1)⁻¹ ≤ |x|} = {0}ᶜ := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    refine ⟨fun ⟨k, hk⟩ hx => ?_, fun hx => ?_⟩
    · subst hx
      simp only [abs_zero] at hk
      exact (inv_pos.2 (Nat.cast_add_one_pos k)).not_ge hk
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
      exact ⟨k, by simpa [one_div] using hk.le⟩
  have h := tendsto_setIntegral_of_monotone (μ := T.levyMeasure) (f := levyIntegrand t)
    (fun k => measurableSet_le measurable_const continuous_abs.measurable) hmono
    (T.integrable_levyIntegrand t).integrableOn
  rwa [hU, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp_all] at h

/-- Every triplet is the triplet of some law. -/
private theorem exists_hasLevyTriplet_aux (T : LevyTriplet) :
    ∃ μ : Measure ℝ, HasLevyTriplet μ T := by
  have hfin (k : ℕ) :
      IsFiniteMeasure (T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|}).levyMeasure :=
    ⟨by
      rw [LevyTriplet.restrict_levyMeasure, Measure.restrict_apply_univ]
      exact T.measure_abs_ge_lt_top (by positivity)⟩
  let μ : ℕ → ProbabilityMeasure ℝ := fun k =>
    have := hfin k
    ⟨_, (hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure
      (T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|})).isProbabilityMeasure⟩
  obtain ⟨μ₀, ⟨hμ₀, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun (μ := μ)
    T.continuous_exponent.cexp.continuousAt fun t => by
      simp only [μ, ProbabilityMeasure.coe_mk,
        (hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure _).charFun_eq]
      exact (Complex.continuous_exp.tendsto _).comp (tendsto_exponent_restrict T t)
  exact ⟨μ₀, hasLevyTriplet_iff.2 fun t => congrFun hμ₀ t⟩

/-- The law of the sum of `n` independent draws from a law with triplet `T` has triplet
`n • T`. -/
theorem HasLevyTriplet.iidSumLaw {μ : Measure ℝ} {T : LevyTriplet} (h : HasLevyTriplet μ T)
    (n : ℕ) : HasLevyTriplet (TauCeti.iidSumLaw μ n) ((n : ℝ≥0) • T) := by
  have := h.isProbabilityMeasure
  refine hasLevyTriplet_iff.2 fun t => ?_
  rw [charFun_iidSumLaw, h.charFun_eq, LevyTriplet.exponent_smul, ← Complex.exp_natCast_mul]
  norm_cast

/-- **Triplets give infinite divisibility.** A law with a Lévy–Khintchine triplet `T` is
infinitely divisible: for `n ≥ 1`, a law with triplet `n⁻¹ • T` is an `n`-th root. -/
theorem HasLevyTriplet.isInfinitelyDivisible {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) : IsInfinitelyDivisible μ := by
  refine isInfinitelyDivisible_iff.2 ⟨h.isProbabilityMeasure, fun n hn => ?_⟩
  obtain ⟨ν, hν⟩ := exists_hasLevyTriplet_aux ((n : ℝ≥0)⁻¹ • T)
  refine ⟨ν, hν.isProbabilityMeasure, (hν.iidSumLaw n).measure_eq ?_⟩
  rwa [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

/-- **Existence.** Every Lévy–Khintchine triplet is the triplet of an infinitely divisible
law. -/
theorem LevyTriplet.exists_hasLevyTriplet (T : LevyTriplet) :
    ∃ μ : Measure ℝ, IsInfinitelyDivisible μ ∧ HasLevyTriplet μ T :=
  let ⟨μ, hμ⟩ := exists_hasLevyTriplet_aux T
  ⟨μ, hμ.isInfinitelyDivisible, hμ⟩

end TauCeti
