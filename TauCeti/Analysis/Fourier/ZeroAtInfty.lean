/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Fourier.Continuous

/-!
# The Fourier transform from `L¹` to `C₀`

On a finite-dimensional real inner product space `V`, the Fourier transform of an integrable
function `f : V → E` is continuous, bounded by `‖f‖₁` and, by the Riemann–Lebesgue lemma, tends to
`0` at infinity. Mathlib packages the first two facts as the continuous linear map
`Real.Lp.fourierTransformCLM` from `L¹(V; E)` into the bounded continuous functions. This file
records the third one in the codomain: the Fourier transform is a continuous linear map
`L¹(V; E) → C₀(V, E)` into the continuous functions vanishing at infinity, and its operator norm
is exactly `1` as soon as `E` is a nontrivial complete space. The norm is attained, for instance,
by a nonnegative function times a fixed vector, whose transform at `0` is its integral.

Since every function in `C₀(V, E)` is uniformly continuous, so is the Fourier transform of an
integrable function; the Fourier integral of a non-integrable function is `0`, so `𝓕 f` and
`𝓕⁻ f` are uniformly continuous for every `f`.

## Main declarations

* `TauCeti.fourierL1ToC0`: the Fourier transform `L¹(V; E) →L[ℂ] C₀(V, E)`.
* `TauCeti.fourierL1ToC0_apply`: its value at an `L¹` class is the Fourier integral of a
  representative.
* `TauCeti.toBCF_fourierL1ToC0`: as a bounded continuous function, it is Mathlib's
  `Real.Lp.fourierTransformCLM`.
* `TauCeti.coe_fourierL1ToC0_toLp`: its value at the `L¹` class of an integrable `f` is `𝓕 f`.
* `TauCeti.norm_fourierL1ToC0`: its operator norm is `1` when `E` is nontrivial and complete.
* `Real.uniformContinuous_fourier`, `Real.uniformContinuous_fourierInv`: the Fourier transform
  and the inverse Fourier transform of any function are uniformly continuous.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Proposition 2.2.17 and Exercise 2.2.6(a).
* V. Serov, *Fourier Series, Fourier Transform and Their Applications to Mathematical Physics*,
  Theorem 17.4.
-/

public section

open MeasureTheory Filter
open scoped FourierTransform ZeroAtInfty BoundedContinuousFunction

noncomputable section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (V E) in
/-- The **Fourier transform `L¹(V; E) → C₀(V, E)`**. Its value at an `L¹` class is the Fourier
integral `𝓕 f` of any representative (`fourierL1ToC0_apply`), which vanishes at infinity by the
Riemann–Lebesgue lemma `tendsto_integral_exp_inner_smul_cocompact`; as a bounded continuous
function it is Mathlib's `Real.Lp.fourierTransformCLM` (`toBCF_fourierL1ToC0`), and its operator
norm is `1` for nontrivial complete `E` (`norm_fourierL1ToC0`). -/
def fourierL1ToC0 : Lp E 1 (volume : Measure V) →L[ℂ] C₀(V, E) :=
  LinearMap.mkContinuous
    { toFun f :=
        { toFun := 𝓕 (f : V → E)
          continuous_toFun := (L1.integrable_coeFn f).continuous_fourier
          zero_at_infty' := (tendsto_integral_exp_inner_smul_cocompact (f : V → E)).congr
            fun w => (Real.fourier_eq _ w).symm }
      map_add' f g := by
        ext w
        rw [add_apply, ZeroAtInftyContinuousMap.coe_mk, ZeroAtInftyContinuousMap.coe_mk,
          ZeroAtInftyContinuousMap.coe_mk]
        simpa only [Real.Lp.fourierTransformCLM_apply, Real.Lp.fourierTransform_apply,
          add_apply] using
          congrArg (fun F : V →ᵇ E => F w) ((Real.Lp.fourierTransformCLM V E).map_add f g)
      map_smul' c f := by
        ext w
        rw [RingHom.id_apply, smul_apply, ZeroAtInftyContinuousMap.coe_mk,
          ZeroAtInftyContinuousMap.coe_mk]
        simpa only [Real.Lp.fourierTransformCLM_apply, Real.Lp.fourierTransform_apply,
          smul_apply] using
          congrArg (fun F : V →ᵇ E => F w) ((Real.Lp.fourierTransformCLM V E).map_smul c f) }
    1 fun f => by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, one_mul,
        BoundedContinuousFunction.norm_le (norm_nonneg _)]
      intro w
      rw [LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.toBCF_apply,
        ZeroAtInftyContinuousMap.coe_mk]
      refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
      exact (L1.norm_eq_integral_norm f).symm.le

/-- The value of `fourierL1ToC0` at `w` is the Fourier integral at `w` of a representative. -/
@[simp]
theorem fourierL1ToC0_apply (f : Lp E 1 (volume : Measure V)) (w : V) :
    fourierL1ToC0 V E f w = 𝓕 (f : V → E) w :=
  (rfl)

/-- As a function, `fourierL1ToC0 V E f` is the Fourier integral of a representative of `f`. -/
theorem coe_fourierL1ToC0 (f : Lp E 1 (volume : Measure V)) :
    ⇑(fourierL1ToC0 V E f) = 𝓕 (f : V → E) :=
  (rfl)

/-- On the `L¹` class of an integrable function `f`, `fourierL1ToC0` is the Fourier integral
`𝓕 f`. -/
@[simp]
theorem coe_fourierL1ToC0_toLp {f : V → E} (hf : MemLp f 1) :
    ⇑(fourierL1ToC0 V E hf.toLp) = 𝓕 f :=
  funext (Real.fourier_congr_ae hf.coeFn_toLp)

/-- The value at `w` of `fourierL1ToC0` on the `L¹` class of an integrable function `f` is
`𝓕 f w`. Its `simp` priority is high so that it fires before the general `fourierL1ToC0_apply`,
which would leave the Fourier integral of the representative `hf.toLp` instead of `f`. -/
@[simp high]
theorem fourierL1ToC0_toLp_apply {f : V → E} (hf : MemLp f 1) (w : V) :
    fourierL1ToC0 V E hf.toLp w = 𝓕 f w :=
  Real.fourier_congr_ae hf.coeFn_toLp w

/-- As a bounded continuous function, `fourierL1ToC0 V E f` is Mathlib's
`Real.Lp.fourierTransformCLM V E f`. -/
theorem toBCF_fourierL1ToC0 (f : Lp E 1 (volume : Measure V)) :
    (fourierL1ToC0 V E f).toBCF = Real.Lp.fourierTransformCLM V E f :=
  (rfl)

/-- **The norm of the Fourier transform `L¹ → C₀` is one** for a nontrivial complete target space:
the bound `‖𝓕 f‖_∞ ≤ ‖f‖₁` holds for every `f` and is an equality for some nonzero `f`. -/
theorem norm_fourierL1ToC0 [CompleteSpace E] [Nontrivial E] : ‖fourierL1ToC0 V E‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  -- The indicator of the unit ball times a nonzero vector `e` attains the bound: its transform
  -- at `0` is its integral `vol(B) • e`, whose norm is its `L¹` norm.
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  set s := Metric.ball (0 : V) 1
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hμs : volume s ≠ ⊤ := measure_ball_lt_top.ne
  have hμs₀ : volume s ≠ 0 := (Metric.measure_ball_pos volume 0 one_pos).ne'
  set f : Lp E 1 (volume : Measure V) := indicatorConstLp 1 hs hμs e
  have hf : ‖f‖ = ‖e‖ * volume.real s := by
    simp [f, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  have hpos : 0 < ‖f‖ := by
    rw [hf]
    exact mul_pos (norm_pos_iff.mpr he) (ENNReal.toReal_pos hμs₀ hμs)
  have h0 : ‖f‖ ≤ ‖fourierL1ToC0 V E f‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine le_of_eq_of_le ?_ ((fourierL1ToC0 V E f).toBCF.norm_coe_le_norm 0)
    rw [hf]
    simp [f, Real.fourier_apply_zero, integral_indicatorConstLp, norm_smul, mul_comm,
      abs_of_nonneg measureReal_nonneg]
  exact (le_mul_iff_one_le_left hpos).mp (h0.trans ((fourierL1ToC0 V E).le_opNorm f))

end TauCeti

namespace Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier transform of any function is uniformly continuous: for integrable `f` it is an
element of `C₀(V, E)`, and otherwise it is `0`. -/
theorem uniformContinuous_fourier (f : V → E) : UniformContinuous (𝓕 f) := by
  by_cases hf : Integrable f
  · rw [← TauCeti.coe_fourierL1ToC0_toLp (memLp_one_iff_integrable.mpr hf)]
    exact ZeroAtInftyContinuousMap.uniformContinuous _
  · rw [fourier_eq_zero_of_not_integrable hf]
    exact uniformContinuous_const

/-- The inverse Fourier transform of any function is uniformly continuous, since
`𝓕⁻ f w = 𝓕 f (-w)`. -/
theorem uniformContinuous_fourierInv (f : V → E) : UniformContinuous (𝓕⁻ f) := by
  have h : 𝓕⁻ f = 𝓕 f ∘ Neg.neg := funext (fourierInv_eq_fourier_neg f)
  rw [h]
  exact (uniformContinuous_fourier f).comp _root_.uniformContinuous_neg

end Real
