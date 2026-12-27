/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.MartingaleApproximation
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.NNReal
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Continuous
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Tight
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Checks: tightness through martingale approximations

These examples check `TauCeti.Cadlag.isTightMeasureSet_map_of_isMartingaleApproximable` and its
joint forms for finitely and countably many functions.

* The form with an algebra of functions: if every function of a subalgebra `A` of the bounded
  continuous functions is a uniform limit of functions `g` for which the processes `g (X i)` are
  martingale approximable, then the laws of `f (X i)` are tight for every `f ∈ A`, and so are those
  of `(f 0, …, f (k - 1)) (X i)` in `ℝ^k` and of `(f 0, f 1, …) (X i)` in `ℕ → ℝ`, for `f j ∈ A`.
* Lines with random starting points: for `X i t = ξ i + t`, the laws of `f (X i)` are tight for
  every bounded `C¹` function `f` with bounded derivative, whatever the random variables `ξ i`. Here
  the approximation is exact and `p = ∞`. For `ξ i = i` the paths `X i` escape to infinity, so their
  own laws are not tight.
* The exponent `p = 1` does not suffice: the deterministic ramps `t ↦ min ((n + 1) t) 1`, and all
  their powers, have drifts of `L¹` norm at most `1`, but the point masses at the ramps are not
  tight.
-/

open Filter MeasureTheory Set TauCeti.Cadlag
open scoped BoundedContinuousFunction ENNReal NNReal Topology

public noncomputable section

namespace TauCeti.Examples.SkorokhodMartingaleApproximation

-- The real-valued case as Ethier and Kurtz state it, for an algebra of functions.
example {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {F : ∀ i, Filtration ℝ≥0 (m i)}
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → Cadlag E}
    (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t) (A : Subalgebra ℝ (E →ᵇ ℝ))
    (hA : (A : Set (E →ᵇ ℝ)) ⊆
      closure {g | IsMartingaleApproximable F μ fun i t ω ↦ g (X i ω t)}) :
    ∀ f ∈ A, IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map f (X i ω)) := fun _ hf ↦
  isTightMeasureSet_map_of_isMartingaleApproximable hX (hA hf) (hA (pow_mem hf 2))

-- The joint form for an algebra of functions, for `k` functions and for a sequence of functions.
example {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {F : ∀ i, Filtration ℝ≥0 (m i)}
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → Cadlag E}
    (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t) (A : Subalgebra ℝ (E →ᵇ ℝ))
    (hA : (A : Set (E →ᵇ ℝ)) ⊆
      closure {g | IsMartingaleApproximable F μ fun i t ω ↦ g (X i ω t)}) :
    (∀ (k : ℕ) (f : Fin k → E →ᵇ ℝ), (∀ j, f j ∈ A) →
      IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map (fun e j ↦ f j e) (X i ω))) ∧
    ∀ f : ℕ → E →ᵇ ℝ, (∀ j, f j ∈ A) →
      letI : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
      IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map (fun e j ↦ f j e) (X i ω)) :=
  ⟨fun _ _ hf ↦ isTightMeasureSet_map_pi_of_isMartingaleApproximable hX (fun j ↦ hA (hf j))
    fun j ↦ hA (pow_mem (hf j) 2),
  fun _ hf ↦ isTightMeasureSet_map_piCountable_of_isMartingaleApproximable hX (fun j ↦ hA (hf j))
    fun j ↦ hA (pow_mem (hf j) 2)⟩

/-! ### Lines with random starting points -/

/-- The path `t ↦ a + t`. -/
def line (a : ℝ) : Cadlag ℝ := ofContinuous ⟨fun t ↦ a + t, by fun_prop⟩

/-- The value of the line at time `t`. -/
theorem line_apply (a : ℝ) (t : ℝ≥0) : line a t = a + t := by
  simp [line]

/-- If `φ` is bounded and `C¹` with bounded derivative, then the processes `φ (ξ i + t)` are
martingale approximable, for any random variables `ξ i` known at time `0`. -/
theorem isMartingaleApproximable_comp_line {ι : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {F : ∀ i, Filtration ℝ≥0 (m i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {ξ : ∀ i, Ω i → ℝ} (hξ : ∀ i, Measurable[F i 0] (ξ i))
    {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : Continuous φ') {K C : ℝ}
    (hK : ∀ x, ‖φ x‖ ≤ K) (hC : ∀ x, ‖φ' x‖ ≤ C) :
    IsMartingaleApproximable F μ fun i t ω ↦ φ (line (ξ i ω) t) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ (hφ x).continuousAt
  have hξm (i) : Measurable (ξ i) := (hξ i).mono ((F i).le 0) le_rfl
  refine .of_hasMartingaleDrift (Z := fun i s ω ↦ φ' (line (ξ i ω) s)) (fun i ↦ ?_) fun T ↦
    ⟨∞, ENNReal.ofReal C, ENNReal.one_lt_top, ENNReal.ofReal_ne_top, fun i ↦ ?_⟩
  · refine .of_eq_add_setIntegral (Y₀ := fun ω ↦ φ (ξ i ω)) (fun t ω ↦ ?_)
      (hφc.measurable.comp (hξ i)).stronglyMeasurable
      (.of_bound (hφc.measurable.comp (hξm i)).aestronglyMeasurable K (ae_of_all _ fun _ ↦ hK _)) ?_
    · simp only [line_apply]
      rw [setIntegral_Iic_nnvolume_comp_coe (fun x ↦ φ' (ξ i ω + x)),
        intervalIntegral.integral_comp_add_left φ',
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hφ x)
          (hφ'.intervalIntegrable _ _), add_zero, add_sub_cancel]
    · simp only [line_apply]
      have := hξm i
      exact hφ'.measurable.comp (by fun_prop)
  · refine (lintegral_mono fun ω ↦ ?_).trans_eq
      ((lintegral_const _).trans (by rw [measure_univ, mul_one]))
    rw [eLpNorm_exponent_top (by simp only [line_apply]; fun_prop)]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun _ ↦ hC _)

-- The laws of `f (ξ i + t)` are tight for every bounded `C¹` function `f` with bounded derivative.
example {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {ξ : ∀ i, Ω i → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {f : ℝ →ᵇ ℝ} {f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') {C : ℝ}
    (hC : ∀ x, ‖f' x‖ ≤ C) :
    IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map f (line (ξ i ω))) := by
  -- The filtration knows everything at time `0`.
  refine isTightMeasureSet_map_of_isMartingaleApproximable
    (F := fun i ↦ Filtration.const ℝ≥0 (m i) le_rfl) (X := fun i ω ↦ line (ξ i ω))
    (fun i t ↦ by simpa only [line_apply] using
      ((hξ i).add_const (t : ℝ)).mono (Filtration.const_apply t).ge le_rfl)
    (subset_closure (isMartingaleApproximable_comp_line hξ hf hf' f.norm_coe_le_norm hC))
    (subset_closure ?_)
  refine isMartingaleApproximable_comp_line hξ (φ' := fun x ↦ 2 * f x * f' x) (K := ‖f‖ ^ 2)
    (C := 2 * ‖f‖ * C) (fun x ↦ ?_) (by fun_prop) (fun x ↦ ?_) fun x ↦ ?_
  · simpa using (hf x).pow 2
  · rw [FunLike.coe_pow, Pi.pow_apply, norm_pow]
    gcongr
    exact f.norm_coe_le_norm x
  · rw [norm_mul, norm_mul, Real.norm_ofNat]
    gcongr
    · exact f.norm_coe_le_norm x
    · exact hC x

-- The lines starting at `0, 1, 2, …` escape to infinity, so the point masses at them are not tight.
example : ¬IsTightMeasureSet (range fun n : ℕ ↦ Measure.dirac (line n)) := fun h ↦ by
  obtain ⟨K, hK, hKn⟩ := h.exists_isCompact_forall_mem_of_dirac
  obtain ⟨C, hC⟩ := (hK.image continuous_eval_zero).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact (hC _ (mem_image_of_mem _ (hKn n))).not_gt (by simpa [line_apply] using hn)

/-! ### The exponent `p = 1` does not suffice -/

/-- The ramp `t ↦ min ((n + 1) t) 1`, which increases from `0` to `1` on `[0, 1 / (n + 1)]`. -/
def ramp (n : ℕ) : Cadlag ℝ := ofContinuous ⟨fun t ↦ min ((n + 1) * t) 1, by fun_prop⟩

/-- The value of the ramp at time `t`. -/
theorem ramp_apply (n : ℕ) (t : ℝ≥0) : ramp n t = min ((n + 1) * (t : ℝ)) 1 := by
  simp [ramp]

/-- The derivative of the power `k + 1` of the ramp, which vanishes after time `1 / (n + 1)`. -/
def rampDrift (k n : ℕ) : ℝ≥0 → ℝ :=
  (Iic (1 / ((n : ℝ≥0) + 1))).indicator fun s ↦ (k + 1) * (n + 1) ^ (k + 1) * (s : ℝ) ^ k

/-- The drift of a power of the ramp, as an indicator function. -/
theorem rampDrift_def (k n : ℕ) : rampDrift k n =
    (Iic (1 / ((n : ℝ≥0) + 1))).indicator fun s ↦ (k + 1) * (n + 1) ^ (k + 1) * (s : ℝ) ^ k := (rfl)

/-- The drift of a power of the ramp is measurable. -/
theorem measurable_rampDrift (k n : ℕ) : Measurable (rampDrift k n) := by
  rw [rampDrift_def]
  exact Measurable.indicator (by fun_prop) measurableSet_Iic

/-- The powers of the ramp are the integrals of their drifts. -/
theorem setIntegral_rampDrift (k n : ℕ) (t : ℝ≥0) :
    ∫ s in Iic t, rampDrift k n s ∂nnvolume = ramp n t ^ (k + 1) := by
  have hr : (0 : ℝ) < n + 1 := by positivity
  calc ∫ s in Iic t, rampDrift k n s ∂nnvolume
      = ∫ s in Iic (min t (1 / ((n : ℝ≥0) + 1))), (k + 1) * (n + 1) ^ (k + 1) * (s : ℝ) ^ k
          ∂nnvolume := by
        rw [rampDrift_def, setIntegral_indicator measurableSet_Iic, Iic_inter_Iic]
    _ = (k + 1) * (n + 1) ^ (k + 1) *
          ∫ x in (0 : ℝ)..(min t (1 / ((n : ℝ≥0) + 1)) : ℝ≥0), x ^ k := by
        rw [integral_const_mul, setIntegral_Iic_nnvolume_comp_coe (· ^ k)]
    _ = ((n + 1) * (min t (1 / ((n : ℝ≥0) + 1)) : ℝ≥0)) ^ (k + 1) := by
        rw [integral_pow, zero_pow k.succ_ne_zero, sub_zero, mul_pow]
        field_simp
    _ = ramp n t ^ (k + 1) := by
        rw [ramp_apply, NNReal.coe_min, mul_min_of_nonneg _ _ hr.le]
        simp [hr.ne']

/-- The powers of the ramp have drifts of `L¹` norm at most `1` on every interval `[0, T]`. -/
theorem eLpNorm_rampDrift_le (k n : ℕ) (T : ℝ≥0) :
    eLpNorm (rampDrift k n) 1 (nnvolume.restrict (Iic T)) ≤ 1 := by
  have h0 (s : ℝ≥0) : 0 ≤ rampDrift k n s := by
    rw [rampDrift_def]
    exact indicator_nonneg (fun _ _ ↦ by positivity) s
  have hi : IntegrableOn (rampDrift k n) (Iic T) nnvolume := by
    rw [rampDrift_def, ← Icc_bot (a := T)]
    exact IntegrableOn.indicator (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Iic
  rw [Integrable.eLpNorm_one_eq_ofReal_integral_norm hi]
  simp only [Real.norm_of_nonneg (h0 _), setIntegral_rampDrift]
  refine ENNReal.ofReal_le_one.2 (pow_le_one₀ ?_ ?_) <;> rw [ramp_apply]
  · positivity
  · exact min_le_right _ _

-- All powers of the ramps satisfy the conditions of martingale approximability with `p = 1`.
example {Ω : Type*} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k n : ℕ) :
    HasMartingaleDrift F μ (fun t _ ↦ ramp n t ^ (k + 1)) (fun s _ ↦ rampDrift k n s) ∧
      ∀ T, ∫⁻ _, eLpNorm (rampDrift k n) 1 (nnvolume.restrict (Iic T)) ∂μ ≤ 1 := by
  exact ⟨.of_eq_add_setIntegral (Y₀ := 0) (fun t _ ↦ by simp [setIntegral_rampDrift])
    stronglyMeasurable_zero (integrable_zero _ _ _)
    ((measurable_rampDrift k n).comp measurable_fst),
    fun T ↦ by simpa using eLpNorm_rampDrift_le k n T⟩

-- The point masses at the ramps are not tight.
example : ¬IsTightMeasureSet (range fun n ↦ Measure.dirac (ramp n)) := fun h ↦ by
  obtain ⟨δ, hδ, hδn⟩ := (isTightMeasureSet_iff.1 h).2 1 one_pos 1 (1 / 2) one_pos (by simp)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hle := hδn _ (mem_range_self n)
  have hmod : 1 ≤ cadlagModulus (ramp n) δ 1 := by
    -- The first gap of a partition exceeds `δ`, and the ramp rises from `0` to `1` in it.
    refine le_cadlagModulus_of_le_edist (a := 0) (b := 1 / ((n : ℝ≥0) + 1)) one_pos zero_le
      (hn.le.trans le_add_self) (by simp) ?_
    have hr : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    simp [ramp_apply, edist_dist, hr]
  rw [Measure.dirac_apply_of_mem hmod] at hle
  exact hle.not_gt (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)

end TauCeti.Examples.SkorokhodMartingaleApproximation
