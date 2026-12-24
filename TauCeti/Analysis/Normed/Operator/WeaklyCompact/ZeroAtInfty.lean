/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Weakly compact operators into `c₀`

Let `ι` be a discrete index type and `E` a real or complex normed space. A bounded operator
`T : E →L[𝕜] C₀(ι, 𝕜)` is determined by its coordinate functionals `y ↦ T y i`. It is weakly
compact if and only if these functionals tend weakly to zero in the dual of `E` along the cofinite
filter. By Gantmacher's criterion, weak compactness means that the bidual adjoint sends each
`Φ ∈ E**` to the canonical image of an element of `C₀(ι, 𝕜)`. That element can only be the family
of values of `Φ` at the coordinate functionals, and the duality `C₀(ι, 𝕜)* = ℓ¹(ι)` shows that it
works as soon as this family tends to zero.

Conversely, a bounded family of functionals that tends to zero pointwise is the family of
coordinate functionals of a bounded operator into `C₀(ι, 𝕜)`.

## Main results

* `ContinuousLinearMap.isWeaklyCompact_iff_tendsto_evalCLM_comp`: an operator into `C₀(ι, 𝕜)` is
  weakly compact iff its coordinate functionals are weakly null.
* `ZeroAtInftyContinuousMap.exists_continuousLinearMap_apply_eq`: a bounded family of functionals
  tending to zero pointwise defines a bounded operator into `C₀(ι, 𝕜)`.
* `TauCeti.exists_isWeaklyCompact_apply_eq`: a weakly null sequence of functionals defines a
  weakly compact operator into `c₀`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, §5.4.
-/

public section

open Filter Function NormedSpace Set Topology
open scoped ZeroAtInfty

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace ι] [DiscreteTopology ι]

/-- A bounded family `f` of continuous linear functionals that tends to zero pointwise along the
cofinite filter defines a bounded operator into `C₀(ι, 𝕜)`, sending `y` to the family of values
`f i y`. -/
theorem ZeroAtInftyContinuousMap.exists_continuousLinearMap_apply_eq {f : ι → StrongDual 𝕜 E}
    (hf : BddAbove (range fun i ↦ ‖f i‖)) (hf₀ : ∀ y, Tendsto (fun i ↦ f i y) cofinite (𝓝 0)) :
    ∃ T : E →L[𝕜] C₀(ι, 𝕜), ∀ y i, T y i = f i y := by
  obtain ⟨C, hC⟩ := hf
  let L : E →ₗ[𝕜] C₀(ι, 𝕜) :=
    { toFun y := mkOfDiscrete (fun i ↦ f i y) (hf₀ y)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have hL (y : E) (i : ι) : L y i = f i y := by simp [L]
  refine ⟨L.mkContinuous (max C 0) fun y ↦ (norm_le (by positivity)).2 fun i ↦ ?_, hL⟩
  rw [hL]
  exact (f i).le_of_opNorm_le ((hC (mem_range_self i)).trans (le_max_left C 0)) y

open ZeroAtInftyContinuousMap in
/-- A bounded operator into `C₀(ι, 𝕜)`, for a discrete index type `ι`, is weakly compact if and
only if its coordinate functionals tend weakly to zero along the cofinite filter. -/
theorem ContinuousLinearMap.isWeaklyCompact_iff_tendsto_evalCLM_comp {T : E →L[𝕜] C₀(ι, 𝕜)} :
    T.IsWeaklyCompact ↔
      Tendsto (fun i ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) ((evalCLM 𝕜 i).comp T)) cofinite (𝓝 0) := by
  classical
  rw [isWeaklyCompact_iff_range_subset, ← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 E)),
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  simp only [map_zero]
  refine ⟨fun h Φ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h ⟨Φ, rfl⟩
    have hΦ (i : ι) : Φ ((evalCLM 𝕜 i).comp T) = z i := by
      simpa using (congrArg (fun Ψ ↦ Ψ (evalCLM 𝕜 i)) hz).symm
    simpa only [hΦ] using z.tendsto_cofinite
  · rintro _ ⟨Φ, rfl⟩
    refine ⟨mkOfDiscrete _ (h Φ), ContinuousLinearMap.ext fun Λ ↦ ?_⟩
    -- The functional `Λ ∘ T` is the norm-convergent series of the multiples `c i • (evalᵢ ∘ T)`.
    let c (i : ι) : 𝕜 := Λ (ZeroAtInftyContinuousMap.single i 1)
    have hs : Summable fun i ↦ c i • (evalCLM 𝕜 i).comp T :=
      .of_norm_bounded ((summable_norm_apply_single_one Λ).mul_right ‖T‖) fun i ↦ by
        rw [norm_smul]
        gcongr
        simpa [opNorm_evalCLM] using (evalCLM 𝕜 i).opNorm_comp_le T
    have hsum : HasSum (fun i ↦ c i • (evalCLM 𝕜 i).comp T) (Λ.comp T) := by
      convert hs.hasSum
      refine ContinuousLinearMap.ext fun y ↦ (hasSum_apply_single_one_mul Λ (T y)).unique ?_
      simpa using hs.hasSum.mapL (ContinuousLinearMap.apply 𝕜 𝕜 y)
    have h₁ := hsum.mapL Φ
    have h₂ := hasSum_apply_single_one_mul Λ (mkOfDiscrete _ (h Φ))
    simp only [map_smul, smul_eq_mul, coe_mkOfDiscrete] at h₁ h₂
    simpa using (h₁.unique h₂).symm

namespace TauCeti

/-- A weakly null sequence of functionals defines a weakly compact operator into `c₀`, sending
`y` to the sequence of values `f n y`. -/
theorem exists_isWeaklyCompact_apply_eq {f : ℕ → StrongDual 𝕜 E}
    (hf : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (f n)) atTop (𝓝 0)) :
    ∃ T : E →L[𝕜] C₀(ℕ, 𝕜), T.IsWeaklyCompact ∧ ∀ y n, T y n = f n y := by
  have hf' : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (f n)) atTop
      (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 E) 0)) := by
    simpa using hf
  have hy (y : E) : Tendsto (fun n ↦ f n y) cofinite (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hf' (inclusionInDoubleDual 𝕜 E y)
  obtain ⟨C, -, hC⟩ := hf'.isBounded_range_of_toWeakSpace.exists_pos_norm_le
  obtain ⟨T, hT⟩ := ZeroAtInftyContinuousMap.exists_continuousLinearMap_apply_eq
    ⟨C, forall_mem_range.2 fun n ↦ hC _ (mem_range_self n)⟩ hy
  refine ⟨T, ContinuousLinearMap.isWeaklyCompact_iff_tendsto_evalCLM_comp.2 ?_, hT⟩
  have hTf (n : ℕ) : (ZeroAtInftyContinuousMap.evalCLM 𝕜 n).comp T = f n :=
    ContinuousLinearMap.ext fun y ↦ by simp [hT]
  simpa only [hTf, Nat.cofinite_eq_atTop] using hf

end TauCeti
