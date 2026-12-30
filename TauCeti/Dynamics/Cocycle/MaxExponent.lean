/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import TauCeti.Analysis.Normed.Operator.VectorExponent
public import TauCeti.Dynamics.Cocycle.LyapunovExponent
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.PosLog
import TauCeti.Dynamics.Cocycle.NormedRing
import TauCeti.Dynamics.Cocycle.VectorExponent
import TauCeti.Probability.Ergodic.InfiniteMeasure
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# The integrated maximal exponent of a linear cocycle

Let `T` preserve a measure `μ` and let `A` be a generator with values in the bounded operators of a
normed space. The maximal exponent `χ(x) = limsup (1/n) log ‖A_n(x)‖ ∈ [-∞, ∞]` of the cocycle
`A_n(x) = A(T^(n-1) x) ⋯ A(x)` is defined at every point, for generators that need not be
invertible (`TauCeti.maxExponent`). If `A` is almost everywhere strongly measurable, then `χ` is
almost everywhere measurable. If `log⁺ ‖A‖` is integrable, then the positive part of `χ` has
integral at most `∫ log⁺ ‖A‖`, so that `χ` has an integral in `[-∞, ∞)`. This is the integrated
maximal exponent `TauCeti.integratedMaxExponent`. It can be `-∞`: over a nonzero finite measure
this is its value for a nilpotent constant generator.

## Main definitions

* `TauCeti.integratedMaxExponent μ A T`: the integral `χ(μ) = ∫ χ(x) dμ(x)` of the maximal
  exponent, in `[-∞, ∞]`.

## Main results

* `MeasureTheory.AEStronglyMeasurable.aemeasurable_vectorExponent_cocycle`,
  `MeasureTheory.AEStronglyMeasurable.aemeasurable_maxExponent_cocycle`: the exponent of a vector
  and the maximal exponent are almost everywhere measurable in `x`.
* `TauCeti.maxExponent_cocycle_le_limsup_birkhoffAverage`: at every point, `χ(x)` is at most the
  upper limit of the Birkhoff averages of `log⁺ ‖A‖`.
* `TauCeti.maxExponent_cocycle_le_log`: if `‖A‖` is eventually at most `C` along the orbit of `x`,
  then `χ(x) ≤ log C`.
* `MeasureTheory.MeasurePreserving.ae_maxExponent_cocycle_le_condExp`: for a finite measure and
  integrable `log⁺ ‖A‖`, almost everywhere `χ` is at most the conditional expectation of
  `log⁺ ‖A‖` on the invariant σ-algebra.
* `MeasureTheory.MeasurePreserving.lintegral_toENNReal_maxExponent_cocycle_le`: the integral of
  the positive part of `χ` is at most `∫ log⁺ ‖A‖`, if `log⁺ ‖A‖` is integrable.
* `MeasureTheory.MeasurePreserving.integratedMaxExponent_le`: under the same hypothesis,
  `χ(μ) ≤ ∫ log⁺ ‖A‖`.
* `MeasureTheory.MeasurePreserving.integratedMaxExponent_eq_integral_lyapunovExponent`: under the
  integrability hypotheses of the Furstenberg–Kesten theorem, on a nonzero space, `χ(μ)` is the
  integral of the top Lyapunov exponent.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Theorem 3.12, p. 28.
* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Theorem 10.1.8, pp. 207–208.
-/

public section

open Filter MeasureTheory Topology ExpGrowth
open scoped ENNReal

namespace TauCeti

variable {Ω 𝕜 V : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- At every point, the maximal exponent of a cocycle is at most the upper limit of the Birkhoff
averages of `log⁺ ‖A‖`. -/
theorem maxExponent_cocycle_le_limsup_birkhoffAverage (A : Ω → V →L[𝕜] V) (T : Ω → Ω) (x : Ω) :
    maxExponent (fun n ↦ cocycle A T n x) ≤
      limsup (fun n ↦ ((birkhoffAverage ℝ T (fun y ↦ Real.posLog ‖A y‖) n x : ℝ) : EReal))
        atTop := by
  rw [maxExponent_def]
  refine limsup_le_limsup (.of_forall fun n ↦ ?_)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  calc ENNReal.log ‖cocycle A T n x‖ₑ / n
      ≤ ((birkhoffSum T (fun y ↦ Real.posLog ‖A y‖) n x : ℝ) : EReal) / n :=
        EReal.monotone_div_right_of_nonneg (by positivity)
          ((TauCeti.ENNReal.log_enorm_le_posLog _).trans
            (EReal.coe_le_coe_iff.2 (posLog_norm_cocycle_le_birkhoffSum A T hn x)))
    _ = ((birkhoffAverage ℝ T (fun y ↦ Real.posLog ‖A y‖) n x : ℝ) : EReal) := by
        rw [birkhoffAverage, smul_eq_mul, mul_comm, ← div_eq_mul_inv, EReal.coe_div,
          EReal.coe_natCast]

/-- If the norm of the generator is eventually at most `C` along the orbit of `x`, then the maximal
exponent at `x` is at most `log C`. -/
theorem maxExponent_cocycle_le_log {A : Ω → V →L[𝕜] V} {T : Ω → Ω} {x : Ω} {C : ℝ≥0∞}
    (h : ∀ᶠ j in atTop, ‖A (T^[j] x)‖ₑ ≤ C) :
    maxExponent (fun n ↦ cocycle A T n x) ≤ ENNReal.log C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hle (n : ℕ) : ‖cocycle A T (n + N) x‖ₑ ≤ ‖cocycle A T N x‖ₑ * C ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc ‖cocycle A T (n + 1 + N) x‖ₑ
          ≤ ‖A (T^[n + N] x)‖ₑ * ‖cocycle A T (n + N) x‖ₑ := by
            rw [Nat.add_right_comm, cocycle_succ]
            simpa only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using
              nnNorm_mul_le _ _
        _ ≤ C * (‖cocycle A T N x‖ₑ * C ^ n) := by gcongr; exact hN _ (Nat.le_add_left N n)
        _ = ‖cocycle A T N x‖ₑ * C ^ (n + 1) := by ring
  rw [maxExponent_eq_expGrowthSup, ← expGrowthSup_comp_add (fun n ↦ ‖cocycle A T n x‖ₑ) N,
    ← expGrowthSup_pow]
  exact expGrowthSup_le_of_eventually_le eNorm_ne_top (.of_forall hle)

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- The integrated maximal exponent `χ(μ) = ∫ χ(x) dμ(x)` of the cocycle over `T` generated by `A`:
the integral of `x ↦ limsup (1/n) log ‖A_n(x)‖` as an extended-real function, that is the difference
of the lower integrals of its positive and negative parts. If `log⁺ ‖A‖` is integrable and `T`
preserves `μ`, the first of these is finite and `χ(μ) ∈ [-∞, ∞)`
(`MeasureTheory.MeasurePreserving.integratedMaxExponent_lt_top`). -/
noncomputable def integratedMaxExponent (μ : Measure Ω) (A : Ω → V →L[𝕜] V) (T : Ω → Ω) : EReal :=
  erealIntegral μ fun x ↦ maxExponent fun n ↦ cocycle A T n x

/-- The defining formula of `TauCeti.integratedMaxExponent`. -/
theorem integratedMaxExponent_def (μ : Measure Ω) (A : Ω → V →L[𝕜] V) (T : Ω → Ω) :
    integratedMaxExponent μ A T =
      erealIntegral μ fun x ↦ maxExponent fun n ↦ cocycle A T n x := (rfl)

@[simp]
theorem integratedMaxExponent_zero_measure (A : Ω → V →L[𝕜] V) (T : Ω → Ω) :
    integratedMaxExponent 0 A T = 0 := by
  simp [integratedMaxExponent_def]

/-- For a constant generator `B` over a finite measure, the integrated maximal exponent is the
exponential growth rate of `‖B ^ n‖` times the total mass. -/
@[simp]
theorem integratedMaxExponent_const [IsFiniteMeasure μ] (B : V →L[𝕜] V) (T : Ω → Ω) :
    integratedMaxExponent μ (fun _ ↦ B) T = (μ.real .univ : EReal) * maxExponent fun n ↦ B ^ n := by
  simp only [integratedMaxExponent_def, cocycle_const, erealIntegral_const]

end TauCeti

open TauCeti

namespace MeasureTheory

variable {Ω 𝕜 V : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → V →L[𝕜] V} {T : Ω → Ω}

/-- The exponent `χ(x, v x)` of an almost everywhere strongly measurable vector field `v` under a
cocycle is almost everywhere measurable. -/
theorem AEStronglyMeasurable.aemeasurable_vectorExponent_cocycle (hA : AEStronglyMeasurable A μ)
    (hT : QuasiMeasurePreserving T μ μ) {v : Ω → V} (hv : AEStronglyMeasurable v μ) :
    AEMeasurable (fun x ↦ vectorExponent (fun n ↦ cocycle A T n x) (v x)) μ := by
  simp only [vectorExponent_def]
  refine .limsup fun n ↦ ?_
  have hAv : AEStronglyMeasurable (fun x ↦ TauCeti.cocycle A T n x (v x)) μ :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ (hA.cocycle hT n) hv
  exact (EReal.monotone_div_right_of_nonneg (by positivity)).measurable.comp_aemeasurable
    (ENNReal.log_monotone.measurable.comp_aemeasurable hAv.eNorm)

/-- The maximal exponent of a cocycle with almost everywhere strongly measurable generator is
almost everywhere measurable. -/
theorem AEStronglyMeasurable.aemeasurable_maxExponent_cocycle (hA : AEStronglyMeasurable A μ)
    (hT : QuasiMeasurePreserving T μ μ) :
    AEMeasurable (fun x ↦ maxExponent fun n ↦ cocycle A T n x) μ := by
  simp only [maxExponent_def]
  refine .limsup fun n ↦ ?_
  exact (EReal.monotone_div_right_of_nonneg (by positivity)).measurable.comp_aemeasurable
    (ENNReal.log_monotone.measurable.comp_aemeasurable (hA.cocycle hT n).eNorm)

namespace MeasurePreserving

/-- **Finiteness of the maximal exponent.** Let `T` preserve a finite measure `μ` and let
`log⁺ ‖A‖` be integrable. Then almost everywhere the maximal exponent is at most the conditional
expectation of `log⁺ ‖A‖` on the invariant σ-algebra. -/
theorem ae_maxExponent_cocycle_le_condExp [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) :
    ∀ᵐ x ∂μ, maxExponent (fun n ↦ cocycle A T n x) ≤
      ((μ[fun x ↦ Real.posLog ‖A x‖ | MeasurableSpace.invariants T] x : ℝ) : EReal) := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hA] with x hx
  exact (maxExponent_cocycle_le_limsup_birkhoffAverage A T x).trans_eq
    (EReal.tendsto_coe.2 hx).limsup_eq

/-- The integral of the positive part of the maximal exponent is at most `∫ log⁺ ‖A‖`, if
`log⁺ ‖A‖` is integrable. The measure need not be finite. -/
theorem lintegral_toENNReal_maxExponent_cocycle_le (hT : MeasurePreserving T μ μ)
    (hA : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) :
    ∫⁻ x, (maxExponent fun n ↦ cocycle A T n x).toENNReal ∂μ ≤
      ENNReal.ofReal (∫ x, Real.posLog ‖A x‖ ∂μ) :=
  (lintegral_mono fun x ↦ EReal.toENNReal_le_toENNReal
    (maxExponent_cocycle_le_limsup_birkhoffAverage A T x)).trans
    (hT.lintegral_toENNReal_limsup_birkhoffAverage_le hA (ae_of_all _ fun _ ↦ Real.posLog_nonneg))

/-- The integrated maximal exponent is at most `∫ log⁺ ‖A‖`, if `log⁺ ‖A‖` is integrable. -/
theorem integratedMaxExponent_le (hT : MeasurePreserving T μ μ)
    (hA : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) :
    integratedMaxExponent μ A T ≤ ((∫ x, Real.posLog ‖A x‖ ∂μ : ℝ) : EReal) := by
  have h₀ : 0 ≤ ∫ x, Real.posLog ‖A x‖ ∂μ := integral_nonneg fun _ ↦ Real.posLog_nonneg
  rw [integratedMaxExponent_def, erealIntegral_def, ← max_eq_left h₀, ← EReal.coe_ennreal_ofReal,
    ← sub_zero ((ENNReal.ofReal _ : ℝ≥0∞) : EReal)]
  exact EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (hT.lintegral_toENNReal_maxExponent_cocycle_le hA))
    (EReal.coe_ennreal_nonneg _)

/-- The integrated maximal exponent is not `∞`, if `log⁺ ‖A‖` is integrable. -/
theorem integratedMaxExponent_lt_top (hT : MeasurePreserving T μ μ)
    (hA : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) : integratedMaxExponent μ A T < ⊤ :=
  (hT.integratedMaxExponent_le hA).trans_lt (EReal.coe_lt_top _)

/-- **Agreement with the top Lyapunov exponent.** Under the integrability hypotheses of the
Furstenberg–Kesten theorem, on a nonzero space, the integrated maximal exponent is the integral of
the top Lyapunov exponent. In particular it is finite. -/
theorem integratedMaxExponent_eq_integral_lyapunovExponent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {A : Ω → E →L[ℝ] E} (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ)
    (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖Ring.inverse (A x)‖) μ) :
    integratedMaxExponent μ A T = ((∫ x, lyapunovExponent A T 0 x ∂μ : ℝ) : EReal) := by
  rw [integratedMaxExponent_def,
    erealIntegral_congr_ae (hT.ae_maxExponent_cocycle_eq hA hinv hA₁ hA₂),
    erealIntegral_coe (hT.integrable_lyapunovExponent hA hinv hA₁ hA₂ 0)]

end MeasurePreserving

end MeasureTheory
