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
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Bidual

/-!
# Weakly compact operators into `c₀`

Let `ι` be a discrete index type and `E` a real or complex normed space. A bounded operator
`T : E →L[𝕜] C₀(ι, 𝕜)` is determined by its coordinate functionals `y ↦ T y i`. It is weakly
compact if and only if these functionals tend weakly to zero in the dual of `E` along the cofinite
filter. By Gantmacher's criterion, weak compactness means that the bidual adjoint sends each
`Φ ∈ E**` to the canonical image of an element of `C₀(ι, 𝕜)`. That element can only be the family
of values of `Φ` at the coordinate functionals, and the duality `C₀(ι, 𝕜)* = ℓ¹(ι)` shows that it
works as soon as this family tends to zero.

## Main results

* `ContinuousLinearMap.isWeaklyCompact_iff_tendsto_evalCLM_comp`: an operator into `C₀(ι, 𝕜)` is
  weakly compact iff its coordinate functionals are weakly null.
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

open ZeroAtInftyContinuousMap in
/-- A bounded operator into `C₀(ι, 𝕜)`, for a discrete index type `ι`, is weakly compact if and
only if its coordinate functionals tend weakly to zero along the cofinite filter. -/
theorem ContinuousLinearMap.isWeaklyCompact_iff_tendsto_evalCLM_comp {T : E →L[𝕜] C₀(ι, 𝕜)} :
    T.IsWeaklyCompact ↔
      Tendsto (fun i ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) ((evalCLM 𝕜 i).comp T)) cofinite (𝓝 0) := by
  rw [isWeaklyCompact_iff_range_subset, ← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 E)),
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  simp only [map_zero, Set.range_subset_iff, mem_range_inclusionInDoubleDual_iff,
    precomp_apply, comp_apply]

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
