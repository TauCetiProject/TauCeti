/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IsotropicConstant.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# The isotropic constant of the cube

The cube `[-1/2, 1/2]ⁿ` of `EuclideanSpace ℝ ι` is in isotropic position with constant `1 / √12`
(`TauCeti.isInIsotropicPosition_cube`): its coordinates are independent and uniform on
`[-1/2, 1/2]`, of variance `1 / 12`. So its isotropic constant is `1 / √12` in every positive
dimension (`TauCeti.isotropicConstant_cond_cube`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- Lebesgue measure on the centred unit cube of `EuclideanSpace ℝ ι` is the product of the uniform
measures of `(-1/2, 1/2]`. -/
private theorem volume_restrict_cube :
    (volume : Measure (EuclideanSpace ℝ ι)).restrict
        {x | ∀ i, x i ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)} =
      (Measure.pi fun _ : ι ↦ Probability.uniformMeasure (-(1 / 2)) (1 / 2)).map
        (WithLp.toLp 2) := by
  have hu : Probability.uniformMeasure (-(1 / 2)) (1 / 2) =
      (volume : Measure ℝ).restrict (Set.Icc (-(1 / 2)) (1 / 2)) := by
    rw [Probability.uniformMeasure_def, ProbabilityTheory.cond, Real.volume_Ioc,
      ← restrict_Ioc_eq_restrict_Icc]
    norm_num
  have hpre : WithLp.toLp 2 ⁻¹'
      {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)} =
        Set.univ.pi fun _ ↦ Set.Icc (-(1 / 2)) (1 / 2) := by
    ext x
    simp [Pi.le_def, forall_and]
  have h := (PiLp.volume_preserving_toLp ι).restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
    {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)}
  rw [← h.map_eq, hpre, volume_pi, Measure.restrict_pi_pi, hu]

/-- **The cube is in isotropic position**: `[-1/2, 1/2]ⁿ` has volume `1`, barycenter `0` and
covariance `(1 / 12) • id`. -/
theorem isInIsotropicPosition_cube :
    IsInIsotropicPosition {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)}
      (√12)⁻¹ := by
  set ν := Probability.uniformMeasure (-(1 / 2)) (1 / 2)
  have hν : IsProbabilityMeasure ν := Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hmeas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  refine ⟨?_, by positivity, ?_⟩
  · rw [← Measure.restrict_apply_univ, volume_restrict_cube,
      Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have heval (i : ι) := measurePreserving_eval (fun _ : ι ↦ ν) i
  have hmem (i : ι) : MemLp (fun ω : ι → ℝ ↦ ω i) 2 (Measure.pi fun _ ↦ ν) :=
    (Probability.memLp_id_uniformMeasure 2).comp_measurePreserving (heval i)
  have hind : iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) (Measure.pi fun _ ↦ ν) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  rw [volume_restrict_cube, isCenteredWithCovariance_id_map_iff hmeas.aemeasurable]
  refine .of_pairwise_covariance_eq_zero (X := fun (i : ι) (ω : ι → ℝ) ↦ ω i) hmem
    (fun i ↦ ?_) (fun i ↦ ?_) fun i j hij ↦ (hind.indepFun hij).covariance_eq_zero (hmem i) (hmem j)
  · have h := integral_map (f := fun x ↦ x) (heval i).aemeasurable aestronglyMeasurable_id
    rw [(heval i).map_eq, Probability.integral_id_uniformMeasure (by norm_num)] at h
    exact h.symm.trans (by norm_num)
  · have h := (heval i).variance_fun_comp (f := id) aemeasurable_id
    simp only [id_eq] at h
    rw [h, Probability.variance_id_uniformMeasure (by norm_num), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num

/-- The isotropic constant of the cube is `1 / √12` in every positive dimension. -/
theorem isotropicConstant_cond_cube [Nonempty ι] :
    (volume[|{x : EuclideanSpace ℝ ι |
      ∀ i, x i ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)}]).isotropicConstant = (√12)⁻¹ :=
  (isInIsotropicPosition_cube ι).isotropicConstant_eq

end TauCeti
