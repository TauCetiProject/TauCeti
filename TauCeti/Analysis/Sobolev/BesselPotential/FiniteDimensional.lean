/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp

/-!
# The `H^s` norm on the Fourier side for finite-dimensional values

For a Schwartz function `u` with values in a complex Hilbert space, the `H^s` norm is the `L²` norm
of `⟨ξ⟩ ^ s 𝓕 u` (`SchwartzMap.norm_toBesselPotentialSpaceCLM`), by Plancherel's theorem. For
values in a finite-dimensional complex normed space `F`, whose norm need not come from an inner
product, the two are still comparable: there are constants `C` such that

`‖u‖_{H^s} ≤ C ‖⟨ξ⟩ ^ s 𝓕 u‖_{L²}` and `‖⟨ξ⟩ ^ s 𝓕 u‖_{L²} ≤ C ‖u‖_{H^s}`

(`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_toReal_eLpNorm_smul_fourier`,
`SchwartzMap.exists_toReal_eLpNorm_smul_fourier_le_norm_toBesselPotentialSpaceCLM`). Both follow by
transporting `u` to a Euclidean space along a continuous linear equivalence, which commutes with
the Fourier transform and acts boundedly on `H^s` and on the Fourier side
(`SchwartzMap.toReal_eLpNorm_smul_fourier_postcompCLM_le`, for any complete values). Estimates
proved on the Fourier side, such as those for quantizations of symbols with values in operators
between projective tensor products, can so be read in the `H^s` norms.
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℂ F] in
/-- Postcomposing with a continuous linear map `L` multiplies the `L²` norm of `⟨ξ⟩ ^ s 𝓕 u` by
at most `‖L‖`. The values need not be finite-dimensional. -/
theorem toReal_eLpNorm_smul_fourier_postcompCLM_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] (s : ℝ) (L : F →L[ℂ] G) (u : 𝓢(E, F)) :
    (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 (u.postcompCLM L) ξ) 2
        volume).toReal ≤
      ‖L‖ * (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume).toReal := by
  have h : eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 (u.postcompCLM L) ξ) 2
      volume ≤
        ‖L‖₊ • eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (memLp_one_add_norm_sq_rpow_smul_fourier s (u.postcompCLM L) 2
        two_ne_zero).aestronglyMeasurable (.of_forall fun ξ ↦ by
          rw [fourier_postcompCLM_apply, ← map_smul]
          exact L.le_opNNNorm _) 2
  have hne := (memLp_one_add_norm_sq_rpow_smul_fourier s u 2 two_ne_zero).eLpNorm_ne_top
  refine (ENNReal.toReal_mono ?_ h).trans_eq ?_
  · rw [ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hne
  · rw [ENNReal.toReal_smul, NNReal.smul_def, coe_nnNorm, smul_eq_mul]

variable (E F) in
/-- **The `H^s` norm is bounded on the Fourier side.** For a finite-dimensional complex normed
space `F` and a real `s`, there is `C ≥ 0` such that every Schwartz function `u : E → F`
satisfies `‖u‖_{H^s} ≤ C ‖⟨ξ⟩ ^ s 𝓕 u‖_{L²}`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_le_toReal_eLpNorm_smul_fourier (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(E, F), ‖toBesselPotentialSpaceCLM s 2 u‖ ≤
      C * (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume).toReal := by
  -- Move `u` to a Euclidean space, where the two norms agree, and back.
  let L : F ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm
  refine ⟨‖L.symm.toContinuousLinearMap‖ * ‖L.toContinuousLinearMap‖, by positivity, fun u ↦ ?_⟩
  calc ‖toBesselPotentialSpaceCLM s 2 u‖
      ≤ ‖L.symm.toContinuousLinearMap‖ *
          ‖toBesselPotentialSpaceCLM s 2 (u.postcompCLM L.toContinuousLinearMap)‖ := by
        conv_lhs => rw [← postcompCLM_id (𝕜 := ℂ) u, ← L.coe_symm_comp_coe,
          ← postcompCLM_postcompCLM, toBesselPotentialSpaceCLM_postcompCLM]
        exact (BesselPotentialSpace.postcomp E s 2 _).le_of_opNorm_le
          (BesselPotentialSpace.norm_postcomp_le _) _
    _ ≤ ‖L.symm.toContinuousLinearMap‖ * (‖L.toContinuousLinearMap‖ *
          (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume).toReal) := by
        rw [norm_toBesselPotentialSpaceCLM]
        gcongr
        exact toReal_eLpNorm_smul_fourier_postcompCLM_le s _ u
    _ = _ := by ring

variable (E F) in
/-- **The Fourier side is bounded by the `H^s` norm.** For a finite-dimensional complex normed
space `F` and a real `s`, there is `C ≥ 0` such that every Schwartz function `u : E → F`
satisfies `‖⟨ξ⟩ ^ s 𝓕 u‖_{L²} ≤ C ‖u‖_{H^s}`. -/
theorem exists_toReal_eLpNorm_smul_fourier_le_norm_toBesselPotentialSpaceCLM (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(E, F),
      (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume).toReal ≤
        C * ‖toBesselPotentialSpaceCLM s 2 u‖ := by
  let L : F ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm
  refine ⟨‖L.symm.toContinuousLinearMap‖ * ‖L.toContinuousLinearMap‖, by positivity, fun u ↦ ?_⟩
  calc (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume).toReal
      ≤ ‖L.symm.toContinuousLinearMap‖ *
          ‖toBesselPotentialSpaceCLM s 2 (u.postcompCLM L.toContinuousLinearMap)‖ := by
        conv_lhs => rw [← postcompCLM_id (𝕜 := ℂ) u, ← L.coe_symm_comp_coe,
          ← postcompCLM_postcompCLM]
        rw [norm_toBesselPotentialSpaceCLM]
        exact toReal_eLpNorm_smul_fourier_postcompCLM_le s _ _
    _ ≤ ‖L.symm.toContinuousLinearMap‖ *
          (‖L.toContinuousLinearMap‖ * ‖toBesselPotentialSpaceCLM s 2 u‖) := by
        rw [toBesselPotentialSpaceCLM_postcompCLM]
        gcongr
        exact (BesselPotentialSpace.postcomp E s 2 _).le_of_opNorm_le
          (BesselPotentialSpace.norm_postcomp_le _) _
    _ = _ := by ring

end SchwartzMap
