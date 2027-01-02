/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Probability.Kernel.Defs

/-!
# The Laplace kernel on `ℝ≥0`

The exponential kernel `p ↦ e^{-xp}` of the Laplace transform on `ℝ≥0`, as a plain function
and as a bundled bounded continuous function, together with its basic bounds and its
integrability against finite measures. Its extended-nonnegative-valued integral against a measure
is `TauCeti.laplaceTransformENN`. Applying this transform fibrewise to a transition kernel gives
`ProbabilityTheory.Kernel.laplaceTransform`. This lightweight module is shared by the Chafaï
approximating-measure machinery and the Laplace-representation theory, which otherwise do not
depend on each other.

## Main declarations

* `TauCeti.laplaceKernelBoundedContinuous`: the kernel as a bounded continuous function.
* `TauCeti.integrable_exp_neg_mul`: the kernel is integrable against any finite measure.
* `TauCeti.tendsto_setLIntegral_ofReal_exp_neg_mul_toReal_nhdsGE_zero`: for an extended
  nonnegative `T`, the integral of `e^{-q T}` over `{T < ∞}` tends to `μ {T < ∞}` as `q` decreases
  to `0`.
* `TauCeti.laplaceTransformENN`: the extended-nonnegative-valued Laplace transform of a measure.
* `TauCeti.tendsto_laplaceTransformENN_atTop`: for a finite measure `μ`, the transform tends to
  `μ{0}` at infinity.
* `ProbabilityTheory.Kernel.laplaceTransform`: the fibrewise Laplace transform
  `q ↦ ∫⁻ p, exp (-t p) ∂(κ q)` of a transition kernel `κ` into `ℝ≥0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace NNReal

/-- For fixed nonnegative `p`, the Laplace kernel is antitone in its real parameter. -/
lemma exp_neg_mul_antitone (p : ℝ≥0) :
    Antitone fun t : ℝ => Real.exp (-t * (p : ℝ)) :=
  fun _ _ htu => Real.exp_le_exp.mpr (by gcongr)

end NNReal

namespace TauCeti

/-- The Laplace kernel `p ↦ e^{-tp}` is continuous in the coordinate variable. -/
lemma continuous_exp_neg_mul (t : ℝ) :
    Continuous fun x : ℝ≥0 => Real.exp (-(t * (x : ℝ))) := by
  fun_prop

/-- For `0 ≤ x` the Laplace kernel is bounded by `1` on `ℝ≥0`. -/
lemma exp_neg_mul_le_one {x : ℝ} (hx : 0 ≤ x) (p : ℝ≥0) :
    Real.exp (-(x * (p : ℝ))) ≤ 1 :=
  Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <| by positivity

/-- The Laplace kernel as a bundled bounded continuous test function of the nonnegative
variable `p`, for fixed nonnegative `x`. -/
noncomputable def laplaceKernelBoundedContinuous {x : ℝ} (hx : 0 ≤ x) : ℝ≥0 →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun p => Real.exp (-(x * (p : ℝ)))) (continuous_exp_neg_mul x) 1
    fun p => by simpa [Real.norm_eq_abs] using exp_neg_mul_le_one hx p

/-- The bundled Laplace kernel evaluates to the usual exponential kernel on `ℝ≥0`. -/
@[simp]
lemma laplaceKernelBoundedContinuous_apply {x : ℝ} (hx : 0 ≤ x) (p : ℝ≥0) :
    laplaceKernelBoundedContinuous hx p = Real.exp (-(x * (p : ℝ))) :=
  (rfl)

/-- **The Laplace kernel is integrable against a finite measure.** For `0 ≤ x` the kernel
`p ↦ e^{-xp}` is bounded and continuous on `ℝ≥0`, hence integrable against any finite measure. -/
lemma integrable_exp_neg_mul (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun p : ℝ≥0 => Real.exp (-(x * (p : ℝ)))) μ := by
  have h := (laplaceKernelBoundedContinuous hx).integrable μ
  rwa [funext (laplaceKernelBoundedContinuous_apply hx)] at h

/-- Monotone convergence for the exponentially damped functions `exp (-(ε n * x)) * q x`, where
`ε n` decreases to `0` and `q` is almost everywhere measurable. -/
lemma tendsto_lintegral_ofReal_exp_mul {σ : Measure ℝ≥0} {q : ℝ≥0 → ℝ} {ε : ℕ → ℝ}
    (hε : Antitone ε) (hε₀ : Tendsto ε atTop (𝓝 0)) (hq_meas : AEMeasurable q σ) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (Real.exp (-(ε n * (x : ℝ))) * q x) ∂σ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (q x) ∂σ)) := by
  have hG_mono : ∀ x : ℝ≥0,
      Monotone fun n => ENNReal.ofReal (Real.exp (-(ε n * (x : ℝ))) * q x) := by
    intro x n m hnm
    rcases le_or_gt 0 (q x) with hq | hq
    · exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr <| neg_le_neg <| mul_le_mul_of_nonneg_right (hε hnm) x.coe_nonneg)
        hq
    · simp only [ENNReal.ofReal_of_nonpos (mul_neg_of_pos_of_neg (Real.exp_pos _) hq).le,
        zero_le]
  have hG_tendsto_real : ∀ x : ℝ≥0,
      Tendsto (fun n => Real.exp (-(ε n * (x : ℝ))) * q x) atTop (𝓝 (q x)) := by
    intro x
    have hexp : Tendsto (fun n => Real.exp (-(ε n * (x : ℝ)))) atTop (𝓝 1) := by
      have harg : Tendsto (fun n => -(ε n * (x : ℝ))) atTop (𝓝 0) := by
        simpa [mul_comm] using hε₀.const_mul (-(x : ℝ))
      simpa only [Real.exp_zero] using harg.rexp
    simpa only [one_mul] using hexp.mul_const (q x)
  exact lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (((by fun_prop : Measurable fun x : ℝ≥0 => Real.exp (-(ε n * (x : ℝ))))
      |>.aemeasurable).mul hq_meas).ennreal_ofReal)
    (ae_of_all _ hG_mono)
    (ae_of_all _ fun x => ENNReal.tendsto_ofReal (hG_tendsto_real x))

/-- **The Laplace transform at zero of an extended nonnegative variable.** As `q ≥ 0` tends to `0`,
the integral of `e^{-q T}` over the event `{T < ∞}` tends to the measure of this event. The measure
may be infinite. -/
theorem tendsto_setLIntegral_ofReal_exp_neg_mul_toReal_nhdsGE_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {T : Ω → ℝ≥0∞} (hT : AEMeasurable T μ) :
    Tendsto (fun q : ℝ ↦ ∫⁻ ω in {ω | T ω ≠ ∞},
        ENNReal.ofReal (Real.exp (-(q * (T ω).toReal))) ∂μ)
      (𝓝[≥] 0) (𝓝 (μ {ω | T ω ≠ ∞})) := by
  have hT' : AEMeasurable (fun ω ↦ (T ω).toNNReal) (μ.restrict {ω | T ω ≠ ∞}) :=
    hT.restrict.ennreal_toNNReal
  -- Monotone convergence along `q = 1 / (n + 1)`; the integral is nonincreasing in `q`.
  have hseq := tendsto_lintegral_ofReal_exp_mul (q := fun _ ↦ 1)
    (σ := (μ.restrict {ω | T ω ≠ ∞}).map fun ω ↦ (T ω).toNNReal)
    (fun _ _ h ↦ Nat.one_div_le_one_div h) tendsto_one_div_add_atTop_nhds_zero_nat
    aemeasurable_const
  simp only [mul_one, ENNReal.ofReal_one, lintegral_one, Measure.map_apply_of_aemeasurable hT'
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ] at hseq
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ eventually_nhdsWithin_of_forall fun q hq ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (hseq.eventually_const_lt ha).exists
    rw [lintegral_map' (by fun_prop) hT'] at hn
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (Nat.one_div_pos_of_nat (n := n)))]
      with q hq
    exact hn.trans_le <| lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.2 <|
      neg_le_neg <| mul_le_mul_of_nonneg_right hq ENNReal.toReal_nonneg
  · refine (lintegral_mono fun ω ↦ ?_).trans_lt (setLIntegral_one (μ := μ) _ ▸ ha)
    exact ENNReal.ofReal_le_one.2 <| Real.exp_le_one_iff.2 <| neg_nonpos.2 <|
      mul_nonneg hq ENNReal.toReal_nonneg

/-! ## The extended-nonnegative-valued Laplace transform -/

section Transform

/-- The extended-nonnegative-valued Laplace transform of a measure on `ℝ≥0`. -/
noncomputable def laplaceTransformENN (μ : Measure ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.exp (-(t : ℝ) * (p : ℝ))) ∂μ

/-- The defining formula for `TauCeti.laplaceTransformENN`. -/
theorem laplaceTransformENN_apply (μ : Measure ℝ≥0) (t : ℝ≥0) :
    laplaceTransformENN μ t = ∫⁻ p, ENNReal.ofReal (Real.exp (-(t : ℝ) * (p : ℝ))) ∂μ :=
  (rfl)

/-- At time `0`, the extended-nonnegative-valued Laplace transform is the total mass. -/
@[simp]
theorem laplaceTransformENN_zero (μ : Measure ℝ≥0) :
    laplaceTransformENN μ 0 = μ Set.univ := by
  simp [laplaceTransformENN_apply]

/-- The extended-nonnegative-valued Laplace transform decreases in time. -/
theorem laplaceTransformENN_antitone (μ : Measure ℝ≥0) : Antitone (laplaceTransformENN μ) := by
  intro t u htu
  simp only [laplaceTransformENN_apply]
  exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (p.exp_neg_mul_antitone (mod_cast htu))

/-- The extended-nonnegative-valued Laplace transform is bounded by the total mass. -/
theorem laplaceTransformENN_le_apply_univ (μ : Measure ℝ≥0) (t : ℝ≥0) :
    laplaceTransformENN μ t ≤ μ Set.univ :=
  (laplaceTransformENN_antitone μ (zero_le : (0 : ℝ≥0) ≤ t)).trans_eq
    (laplaceTransformENN_zero μ)

/-- The extended-nonnegative-valued Laplace transform of a finite measure is finite. -/
@[simp]
theorem laplaceTransformENN_ne_top (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (t : ℝ≥0) :
    laplaceTransformENN μ t ≠ ⊤ :=
  ((laplaceTransformENN_le_apply_univ μ t).trans_lt (measure_lt_top _ _)).ne

/-- At infinity, the extended-nonnegative-valued Laplace transform of a finite measure `μ` tends
to the mass `μ{0}` of the atom at `0`, by dominated convergence. -/
theorem tendsto_laplaceTransformENN_atTop (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (laplaceTransformENN μ) atTop (𝓝 (μ {0})) := by
  rw [funext (laplaceTransformENN_apply μ), ← lintegral_indicator_one (measurableSet_singleton 0)]
  refine tendsto_lintegral_filter_of_dominated_convergence 1 (.of_forall fun t ↦ by fun_prop)
    (.of_forall fun t ↦ .of_forall fun p ↦ ?_) (by simp) (.of_forall fun p ↦ ?_)
  · rw [Pi.one_apply, ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    positivity
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    have hp' : (0 : ℝ) < p := by positivity
    rw [Set.indicator_of_notMem (by simpa using hp), ← ENNReal.ofReal_zero]
    simp_rw [neg_mul]
    exact ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const hp'))

end Transform

end TauCeti

/-! ## The fibrewise Laplace transform of a kernel -/

namespace ProbabilityTheory.Kernel

variable {V : Type*} [MeasurableSpace V]

/-- The **fibrewise Laplace transform** of a kernel `κ` from `V` to `ℝ≥0`: the function
`q ↦ ∫⁻ p, exp (-t p) ∂(κ q)` on `V`. -/
noncomputable def laplaceTransform (κ : Kernel V ℝ≥0) (t : ℝ≥0) (q : V) :
    ℝ≥0∞ :=
  TauCeti.laplaceTransformENN (κ q) t

/-- The defining formula for `ProbabilityTheory.Kernel.laplaceTransform`. -/
theorem laplaceTransform_apply (κ : Kernel V ℝ≥0) (t : ℝ≥0) (q : V) :
    laplaceTransform κ t q = TauCeti.laplaceTransformENN (κ q) t :=
  (rfl)

/-- The fibrewise Laplace transform of a kernel is measurable in the base point. -/
@[fun_prop]
theorem measurable_laplaceTransform (κ : Kernel V ℝ≥0) (t : ℝ≥0) :
    Measurable (laplaceTransform κ t) := by
  unfold laplaceTransform TauCeti.laplaceTransformENN
  fun_prop

/-- At time `0`, the fibrewise Laplace transform is the total mass of the fibre. -/
@[simp]
theorem laplaceTransform_zero (κ : Kernel V ℝ≥0) (q : V) :
    laplaceTransform κ 0 q = κ q Set.univ := by
  rw [laplaceTransform_apply, TauCeti.laplaceTransformENN_zero]

/-- The fibrewise Laplace transform decreases in time at each base point. -/
theorem laplaceTransform_antitone (κ : Kernel V ℝ≥0) (q : V) :
    Antitone fun t => laplaceTransform κ t q :=
  TauCeti.laplaceTransformENN_antitone (κ q)

/-- A Markov kernel has fibrewise Laplace transform `1` at time `0`. -/
@[simp]
theorem laplaceTransform_zero_of_isMarkovKernel (κ : Kernel V ℝ≥0)
    [IsMarkovKernel κ] :
    laplaceTransform κ 0 = 1 := by
  funext q
  simp

end ProbabilityTheory.Kernel
