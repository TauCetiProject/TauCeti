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
import TauCeti.Probability.InfinitelyDivisible.Root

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

## Main results

* `TauCeti.hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure`: for a finite Lévy measure,
  the Gaussian law convolved with the compound Poisson law of the jumps has triplet `T`.
* `TauCeti.LevyTriplet.tendsto_exponent_restrict`: the exponents of the truncated triplets
  converge to that of `T`, as do the integrals against their Lévy measures
  (`TauCeti.LevyTriplet.tendsto_integral_restrict_levyMeasure`).
* `TauCeti.HasLevyTriplet.iidSumLaw`: the sum of `n` independent draws from a law with triplet
  `T` has triplet `n • T`.
* `TauCeti.HasLevyTriplet.isInfinitelyDivisible`: a law with a triplet is infinitely divisible.
* `TauCeti.LevyTriplet.exists_hasLevyTriplet`: every triplet is the triplet of an infinitely
  divisible law.
* `TauCeti.HasLevyTriplet.of_iidSumLaw_eq`: the `n`-th root of a law with triplet `T` has triplet
  `n⁻¹ • T`.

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

/-- **Finite Lévy measures.** If the Lévy measure `ν` of `T = (b, σ², ν)` is finite, the Gaussian
law `N(b - ∫ x 1_{|x| ≤ 1} dν, σ²)` convolved with the compound Poisson law with intensity `ν`
(rate `ν ℝ` and jump law `ν / ν ℝ`) has triplet `T`. -/
theorem hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure (T : LevyTriplet)
    [IsFiniteMeasure T.levyMeasure] :
    HasLevyTriplet (gaussianReal (T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure) T.gaussVar ∗
      compoundPoissonMeasure (T.levyMeasure univ).toNNReal (cond T.levyMeasure univ)) T := by
  refine hasLevyTriplet_iff.2 fun t => ?_
  rw [charFun_conv, charFun_gaussianReal, charFun_compoundPoissonMeasure_cond,
    ← Complex.exp_add, T.exponent_eq_of_isFiniteMeasure]
  simp only [RCLike.inner_apply, conj_trivial, ofReal_mul]
  congr 1
  ring

/-- Integrals against the Lévy measures of the truncated triplets
`T.restrict {x | (k + 1)⁻¹ ≤ |x|}` converge to the integral against the Lévy measure of `T`, for
every integrable `f`: the sets increase to `{0}ᶜ`, which carries the Lévy measure. -/
theorem LevyTriplet.tendsto_integral_restrict_levyMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : LevyTriplet) {f : ℝ → E} (hf : Integrable f T.levyMeasure) :
    Tendsto (fun k : ℕ => ∫ x, f x ∂(T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|}).levyMeasure)
      atTop (𝓝 (∫ x, f x ∂T.levyMeasure)) := by
  simp only [LevyTriplet.restrict_levyMeasure]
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
  have h := tendsto_setIntegral_of_monotone (μ := T.levyMeasure) (f := f)
    (fun k => measurableSet_le measurable_const continuous_abs.measurable) hmono hf.integrableOn
  rwa [hU, Measure.restrict_eq_self_of_ae_mem
    (measure_eq_zero_iff_ae_notMem.1 T.measure_zero)] at h

/-- The exponents of the triplets `(b, σ², ν|_{|x| ≥ 1 / (k + 1)})` converge to the exponent of
`(b, σ², ν)`. -/
theorem LevyTriplet.tendsto_exponent_restrict (T : LevyTriplet) (t : ℝ) :
    Tendsto (fun k : ℕ => (T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|}).exponent t) atTop
      (𝓝 (T.exponent t)) := by
  simp only [LevyTriplet.exponent_def, LevyTriplet.restrict_drift,
    LevyTriplet.restrict_gaussVar]
  exact tendsto_const_nhds.add
    (T.tendsto_integral_restrict_levyMeasure (T.integrable_levyIntegrand t))

/-- Every triplet is the triplet of some law. -/
private theorem exists_hasLevyTriplet_aux (T : LevyTriplet) :
    ∃ μ : Measure ℝ, HasLevyTriplet μ T := by
  have hfin (k : ℕ) :
      IsFiniteMeasure (T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|}).levyMeasure :=
    T.isFiniteMeasure_restrict_levyMeasure (by positivity)
  let μ : ℕ → ProbabilityMeasure ℝ := fun k =>
    have := hfin k
    ⟨_, (hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure
      (T.restrict {x | ((k : ℝ) + 1)⁻¹ ≤ |x|})).isProbabilityMeasure⟩
  obtain ⟨μ₀, ⟨hμ₀, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun (μ := μ)
    T.continuous_exponent.cexp.continuousAt fun t => by
      simp only [μ, ProbabilityMeasure.coe_mk,
        (hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure _).charFun_eq]
      exact (Complex.continuous_exp.tendsto _).comp (T.tendsto_exponent_restrict t)
  exact ⟨μ₀, hasLevyTriplet_iff.2 fun t => congrFun hμ₀ t⟩

/-- The law of the sum of `n` independent draws from a law with triplet `T` has triplet
`n • T`. -/
theorem HasLevyTriplet.iidSumLaw {μ : Measure ℝ} {T : LevyTriplet} (h : HasLevyTriplet μ T)
    (n : ℕ) : HasLevyTriplet (TauCeti.iidSumLaw μ n) ((n : ℝ≥0) • T) := by
  have := h.isProbabilityMeasure
  refine hasLevyTriplet_iff.2 fun t => ?_
  rw [charFun_iidSumLaw, h.charFun_eq, LevyTriplet.exponent_smul, ← Complex.exp_natCast_mul]
  norm_cast

/-- A law with triplet `T` has an `n`-th root with triplet `n⁻¹ • T`, for every `n ≥ 1`. -/
private theorem HasLevyTriplet.exists_iidSumLaw_eq {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) {n : ℕ} (hn : 0 < n) :
    ∃ ν : Measure ℝ, HasLevyTriplet ν ((n : ℝ≥0)⁻¹ • T) ∧ TauCeti.iidSumLaw ν n = μ := by
  obtain ⟨ν, hν⟩ := exists_hasLevyTriplet_aux ((n : ℝ≥0)⁻¹ • T)
  refine ⟨ν, hν, (hν.iidSumLaw n).measure_eq ?_⟩
  rwa [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

/-- **Triplets give infinite divisibility.** A law with a Lévy–Khintchine triplet `T` is
infinitely divisible: for `n ≥ 1`, a law with triplet `n⁻¹ • T` is an `n`-th root. -/
theorem HasLevyTriplet.isInfinitelyDivisible {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) : IsInfinitelyDivisible μ := by
  refine isInfinitelyDivisible_iff.2 ⟨h.isProbabilityMeasure, fun n hn => ?_⟩
  obtain ⟨ν, hν, hroot⟩ := h.exists_iidSumLaw_eq hn
  exact ⟨ν, hν.isProbabilityMeasure, hroot⟩

/-- **Existence.** Every Lévy–Khintchine triplet is the triplet of an infinitely divisible
law. -/
theorem LevyTriplet.exists_hasLevyTriplet (T : LevyTriplet) :
    ∃ μ : Measure ℝ, IsInfinitelyDivisible μ ∧ HasLevyTriplet μ T :=
  let ⟨μ, hμ⟩ := exists_hasLevyTriplet_aux T
  ⟨μ, hμ.isInfinitelyDivisible, hμ⟩

/-- **The triplet of a root.** If `μ` has triplet `T` and `ν` is an `n`-th root of `μ`, `n ≥ 1`,
then `ν` has triplet `n⁻¹ • T`. -/
theorem HasLevyTriplet.of_iidSumLaw_eq {μ ν : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    (hν : TauCeti.iidSumLaw ν n = μ) : HasLevyTriplet ν ((n : ℝ≥0)⁻¹ • T) := by
  obtain ⟨ν', hν', hroot⟩ := h.exists_iidSumLaw_eq hn
  have := hν'.isProbabilityMeasure
  rwa [h.isInfinitelyDivisible.eq_of_iidSumLaw_eq hn hν hroot]

end TauCeti
