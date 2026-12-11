/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniform smoothing of probability measures on the real line

The uniform smoothing of a probability measure `μ` on `ℝ` at scale `ε` is the convolution of `μ`
with the image of the uniform law on `[0, 1]` under `u ↦ ε u`: the law of `X + ε U` for
independent `X ∼ μ` and `U` uniform on `[0, 1]`. At a scale `ε > 0` it has density at most `ε⁻¹`,
it moves mass by at most `|ε|`, and it converges weakly to `μ` as `ε` tends to zero.

## Main results

* `MeasureTheory.ProbabilityMeasure.uniformSmoothing`: the uniform smoothing.
* `MeasureTheory.ProbabilityMeasure.coe_uniformSmoothing_le`: at a scale `ε > 0` the smoothing
  has density at most `ε⁻¹`.
* `MeasureTheory.ProbabilityMeasure.ae_mem_Icc_uniformSmoothing`: smoothing a measure carried by
  `[-M, M]` at a scale `ε ∈ [0, 1]` gives a measure carried by `[-M, M + 1]`.
* `MeasureTheory.ProbabilityMeasure.tendsto_integral_uniformSmoothing`: integrals of a continuous
  function that stays bounded where the smoothings put mass converge as the scale tends to zero.
* `MeasureTheory.ProbabilityMeasure.tendsto_uniformSmoothing`: weak convergence as the scale tends
  to zero.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

/-- The uniform law on `[0, 1]` is a probability measure. -/
instance Real.isProbabilityMeasure_volume_restrict_Icc_zero_one :
    MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

namespace MeasureTheory.ProbabilityMeasure

/-- The uniform smoothing of `μ` at scale `ε`: the convolution of `μ` with the uniform law on
`[0, 1]` scaled by `ε`, that is the law of `X + ε U` for independent `X ∼ μ` and `U` uniform on
`[0, 1]`. -/
@[expose] def uniformSmoothing (μ : ProbabilityMeasure ℝ) (ε : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(μ : Measure ℝ) ∗ (volume.restrict (Icc (0 : ℝ) 1)).map (ε * ·), inferInstance⟩

theorem coe_uniformSmoothing (μ : ProbabilityMeasure ℝ) (ε : ℝ) :
    (μ.uniformSmoothing ε : Measure ℝ) =
      (μ : Measure ℝ) ∗ (volume.restrict (Icc (0 : ℝ) 1)).map (ε * ·) :=
  rfl

/-- The uniform smoothing is the image of `μ ⊗ U[0, 1]` under `(x, u) ↦ x + ε u`. -/
theorem coe_uniformSmoothing_eq_map (μ : ProbabilityMeasure ℝ) (ε : ℝ) :
    (μ.uniformSmoothing ε : Measure ℝ) =
      ((μ : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1))).map fun p ↦ p.1 + ε * p.2 := by
  have hprod : (μ : Measure ℝ).prod ((volume.restrict (Icc (0 : ℝ) 1)).map (ε * ·)) =
      ((μ : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1))).map (Prod.map id (ε * ·)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_mul ε), Measure.map_id]
  rw [coe_uniformSmoothing, Measure.conv, hprod,
    Measure.map_map measurable_add (measurable_id.prodMap (measurable_const_mul ε))]
  rfl

/-- The uniform smoothing at a scale `ε > 0` has density at most `ε⁻¹`. -/
theorem coe_uniformSmoothing_le (μ : ProbabilityMeasure ℝ) {ε : ℝ} (hε : 0 < ε) :
    (μ.uniformSmoothing ε : Measure ℝ) ≤ ENNReal.ofReal ε⁻¹ • volume := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have hm : Measurable fun p : ℝ × ℝ ↦ p.1 + ε * p.2 := by fun_prop
  rw [coe_uniformSmoothing_eq_map, Measure.map_apply hm hA, Measure.prod_apply (hm hA),
    smul_apply, smul_eq_mul]
  calc ∫⁻ x, volume.restrict (Icc (0 : ℝ) 1) (Prod.mk x ⁻¹' ((fun p ↦ p.1 + ε * p.2) ⁻¹' A))
        ∂(μ : Measure ℝ)
      ≤ ∫⁻ _, ENNReal.ofReal ε⁻¹ * volume A ∂(μ : Measure ℝ) := by
        refine lintegral_mono fun x ↦ (Measure.restrict_le_self _).trans_eq ?_
        have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + ε * p.2) ⁻¹' A) =
            (ε * ·) ⁻¹' ((x + ·) ⁻¹' A) := rfl
        rw [hpre, Real.volume_preimage_mul_left hε.ne', measure_preimage_add,
          abs_of_pos (inv_pos.2 hε)]
    _ = ENNReal.ofReal ε⁻¹ * volume A := by simp

/-- Integrals against the uniform smoothing are integrals of `f (x + ε u)` against
`μ ⊗ U[0, 1]`. -/
theorem integral_uniformSmoothing (μ : ProbabilityMeasure ℝ) (ε : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (μ.uniformSmoothing ε : Measure ℝ)) :
    ∫ x, f x ∂(μ.uniformSmoothing ε : Measure ℝ) =
      ∫ p, f (p.1 + ε * p.2) ∂(μ : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [coe_uniformSmoothing_eq_map] at hf ⊢
  exact integral_map (by fun_prop) hf

/-- The uniform smoothing at a scale `ε ∈ [0, 1]` of a measure carried by `[-M, M]` is carried
by `[-M, M + 1]`. -/
theorem ae_mem_Icc_uniformSmoothing {μ : ProbabilityMeasure ℝ} {M ε : ℝ}
    (hM : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (-M) M) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ∀ᵐ x ∂(μ.uniformSmoothing ε : Measure ℝ), x ∈ Icc (-M) (M + 1) := by
  rw [coe_uniformSmoothing_eq_map, ae_map_iff (p := fun x ↦ x ∈ Icc (-M) (M + 1)) (by fun_prop)
    measurableSet_Icc]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM,
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc)] with p h₁ h₂
  have : ε * p.2 ∈ Icc 0 1 :=
    ⟨mul_nonneg hε₀ h₂.1, (mul_le_of_le_one_right hε₀ h₂.2).trans hε₁⟩
  exact ⟨by linarith [h₁.1, this.1], by linarith [h₁.2, this.2]⟩

/-- Integrals of a continuous `g` against the uniform smoothings at scales `ε i → 0` converge to
its integral against `μ`, when `g` is eventually bounded by a common constant almost everywhere
for the smoothings. -/
theorem tendsto_integral_uniformSmoothing {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0)) (μ : ProbabilityMeasure ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ᵐ x ∂(μ.uniformSmoothing (ε i) : Measure ℝ), ‖g x‖ ≤ C) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μ.uniformSmoothing (ε i) : Measure ℝ)) l
      (𝓝 (∫ x, g x ∂(μ : Measure ℝ))) := by
  simp_rw [integral_uniformSmoothing _ _ hg.aestronglyMeasurable]
  have hlim : ∫ x, g x ∂(μ : Measure ℝ) =
      ∫ p, g p.1 ∂(μ : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    simp [integral_fun_fst]
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (.of_forall fun _ ↦ (hg.comp (by fun_prop)).aestronglyMeasurable) (hC.mono fun i hi ↦ ?_)
    (integrable_const _) (.of_forall fun p ↦ (hg.tendsto p.1).comp ?_)
  · rwa [coe_uniformSmoothing_eq_map, ae_map_iff (p := fun x ↦ ‖g x‖ ≤ C) (by fun_prop)
      (isClosed_le (by fun_prop) continuous_const).measurableSet] at hi
  · simpa using (tendsto_const_nhds (x := p.1)).add (hε.mul_const p.2)

/-- The uniform smoothings at scales `ε i → 0` converge weakly to `μ`. -/
theorem tendsto_uniformSmoothing {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : Tendsto ε l (𝓝 0)) (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun i ↦ μ.uniformSmoothing (ε i)) l (𝓝 μ) := by
  have h : Tendsto μ.uniformSmoothing (𝓝 0) (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    exact fun f ↦ tendsto_integral_uniformSmoothing tendsto_id μ f.continuous
      (.of_forall fun _ ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _)
  exact h.comp hε

end MeasureTheory.ProbabilityMeasure
