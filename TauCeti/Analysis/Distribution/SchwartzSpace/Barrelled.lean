/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Linear maps from barrelled spaces into Schwartz space

A linear map `L` from a barrelled space, for instance a Fréchet space, into the Schwartz space
`𝓢(E, F)` is continuous as soon as the numbers `∂^m (L a) (x)` depend continuously on `a`, for each
point `x` and each finite sequence `m` of directions
(`LinearMap.continuous_of_forall_continuous_iteratedLineDerivOp`). No uniformity in `x` is needed:
the Schwartz seminorm `sup ‖x‖ ^ k ‖D^l (L a) (x)‖` is a supremum of continuous functions of `a`,
so it is lower semicontinuous, and a lower semicontinuous seminorm on a barrelled space is
continuous.

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, §33.
-/

public section

open scoped SchwartzMap LineDeriv

/-- **Pointwise criterion for continuity into Schwartz space.** A linear map `L` from a barrelled
space into `𝓢(E, F)` is continuous if `a ↦ ∂^m (L a) (x)` is continuous for every finite sequence
`m` of directions and every point `x`. -/
theorem LinearMap.continuous_of_forall_continuous_iteratedLineDerivOp {𝕜 X E F : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [BarrelledSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (L : X →ₗ[𝕜] 𝓢(E, F))
    (h : ∀ (l : ℕ) (m : Fin l → E) (x : E), Continuous fun a ↦ ∂^{m} (L a) x) :
    Continuous L := by
  refine WithSeminorms.continuous_of_continuous_comp (schwartz_withSeminorms 𝕜 E F) L
    fun ⟨k, l⟩ ↦ ?_
  refine Seminorm.continuous_of_lowerSemicontinuous _ (lowerSemicontinuous_iff_isClosed_preimage.2
    fun c ↦ ?_)
  rcases lt_or_ge c 0 with hc | hc
  · convert isClosed_empty
    exact Set.eq_empty_of_forall_notMem fun a ha ↦ (hc.trans_le (apply_nonneg _ a)).not_ge ha
  -- The sublevel set is cut out by the closed conditions
  -- `‖x‖ ^ k * ‖∂^m (L a) x‖ ≤ c * ∏ i, ‖m i‖`.
  have hset : (schwartzSeminormFamily 𝕜 E F (k, l)).comp L ⁻¹' Set.Iic c =
      ⋂ (x : E) (m : Fin l → E), {a | ‖x‖ ^ k * ‖∂^{m} (L a) x‖ ≤ c * ∏ i, ‖m i‖} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Iic, Seminorm.comp_apply, Set.mem_iInter,
      Set.mem_ofPred_eq, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    refine ⟨fun h x m ↦ ?_, fun h ↦ SchwartzMap.seminorm_le_bound 𝕜 k l _ hc fun x ↦ ?_⟩
    · calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (L a) x m‖
          ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ l (L a) x‖ * ∏ i, ‖m i‖) := by
            gcongr
            exact ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (L a) x‖ * ∏ i, ‖m i‖ := (mul_assoc _ _ _).symm
        _ ≤ c * ∏ i, ‖m i‖ := by
            gcongr
            exact (SchwartzMap.le_seminorm 𝕜 k l _ x).trans h
    · have := ContinuousMultilinearMap.opNorm_le_bound
        (f := ‖x‖ ^ k • iteratedFDeriv ℝ l (L a) x) hc fun m ↦ by
          simpa [norm_smul] using h x m
      simpa [norm_smul] using this
  rw [hset]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun m ↦
    isClosed_le ((h l m x).norm.const_mul _) continuous_const
