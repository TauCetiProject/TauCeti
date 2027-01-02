/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Body.IsotropicPosition
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Pi

/-!
# The cube is in isotropic position

The cube `[-1/2, 1/2]ⁿ` of `EuclideanSpace ℝ ι` is in isotropic position with constant `1 / √12`
(`TauCeti.isInIsotropicPosition_cube`): its coordinates are independent and uniform on
`[-1/2, 1/2]`, of variance `1 / 12`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- **The cube is in isotropic position**: `[-1/2, 1/2]ⁿ` has volume `1`, barycenter `0` and
covariance `(1 / 12) • id`. -/
theorem isInIsotropicPosition_cube :
    IsInIsotropicPosition {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)}
      (√12)⁻¹ := by
  set ν := Probability.uniformMeasure (-(1 / 2)) (1 / 2)
  have hν : IsProbabilityMeasure ν := Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hmeas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hvol : volume {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)} = 1 := by
    have hpre : WithLp.toLp 2 ⁻¹'
        {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)} =
          Set.univ.pi fun _ ↦ Set.Icc (-(1 / 2)) (1 / 2) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [← (PiLp.volume_preserving_toLp ι).measure_preimage_emb
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding, hpre, volume_pi_pi]
    norm_num
  refine ⟨hvol, by positivity, ?_⟩
  -- The cube has volume `1`, so restricting to it is conditioning on it.
  have hcond := measure_smul_cond (hvol.trans_ne ENNReal.one_ne_top)
  rw [hvol, one_smul] at hcond
  rw [← hcond, Probability.cond_euclideanSpace_forall_mem_Icc,
    isCenteredWithCovariance_id_map_iff hmeas.aemeasurable]
  have heval (i : ι) := measurePreserving_eval (fun _ : ι ↦ ν) i
  have hmem (i : ι) : MemLp (fun ω : ι → ℝ ↦ ω i) 2 (Measure.pi fun _ ↦ ν) :=
    (Probability.memLp_id_uniformMeasure 2).comp_measurePreserving (heval i)
  have hind : iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) (Measure.pi fun _ ↦ ν) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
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

end TauCeti
