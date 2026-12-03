/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.UniformContinuous.Core
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Constants and compactly supported functions for the heat generator on `BUC`

On the Banach space `BUC(E, F)` of bounded uniformly continuous functions on a finite-dimensional
real inner product space `E`, the heat semigroup `e^{tΔ}`
(`TauCeti.heatSemigroupBUC`) fixes the constants: the heat kernel has mass one, so
`e^{tΔ} c = c` (`TauCeti.heatSemigroupBUC_apply_of_eq_const`). A constant therefore lies in the
domain of the generator with `Δ c = 0` (`TauCeti.mem_graph_generator_heatSemigroupBUC_of_eq_const`),
so the realization on `BUC`, unlike those on `Lᵖ` for finite `p`, acts non-trivially on the
constants.

This is what separates the smooth compactly supported functions from the core of smooth functions
with bounded derivatives
(`TauCeti.generator_heatSemigroupBUC_hasCore_smoothBoundedDerivativesSubmodule`).
The smooth compactly supported functions lie in the domain of the generator
(`TauCeti.smoothCompactlySupportedSubmodule_le_domain_generator_heatSemigroupBUC`), but when `E` and
`F` are nontrivial they are not dense in `BUC`
(`BoundedContinuousFunction.not_dense_smoothCompactlySupportedSubmodule`) and they are not a core of
the generator
(`TauCeti.not_hasCore_generator_heatSemigroupBUC_smoothCompactlySupportedSubmodule`). More
generally, no subspace of functions tending to zero at infinity is a core
(`TauCeti.not_hasCore_generator_heatSemigroupBUC_of_forall_tendsto_cocompact`): the closure of the
graph of the generator restricted to such a subspace consists of pairs whose first entry vanishes at
infinity, and so it misses the pair `(c, 0)` of a nonzero constant `c`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Chapter II, 2.12 (the diffusion semigroup on bounded uniformly continuous functions).
-/

public section

noncomputable section

namespace TauCeti

open BoundedContinuousFunction Filter Laplacian MeasureTheory Semigroups Set Topology
open scoped Convolution NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The heat semigroup fixes the constants** on bounded uniformly continuous functions: since the
heat kernel has mass one, `e^{tΔ} c = c` for every constant `c` and every time `t`. -/
theorem heatSemigroupBUC_apply_of_eq_const {f : uniformContinuousSubmodule ℝ E F} {c : F}
    (hf : (f.val : E → F) = fun _ => c) (t : ℝ≥0) : heatSemigroupBUC t f = f := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact congrArg (fun T => T f) heatSemigroupBUC.map_zero
  refine Subtype.ext (BoundedContinuousFunction.ext fun x => ?_)
  rw [coe_heatSemigroupBUC_of_pos ht, hf, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, integral_smul_const]
  rw [integral_heatKernel (by exact_mod_cast ht), one_smul]

/-- **A constant lies in the domain of the heat generator on `BUC`, with generator `0`.** -/
theorem mem_graph_generator_heatSemigroupBUC_of_eq_const {f : uniformContinuousSubmodule ℝ E F}
    {c : F} (hf : (f.val : E → F) = fun _ => c) :
    (f, 0) ∈ (heatSemigroupBUC (E := E) (F := F)).generator.graph := by
  have hd : ContDiff ℝ 2 (f.val : E → F) := hf ▸ contDiff_const
  have h₁ : ∀ y, ‖fderiv ℝ (f.val : E → F) y‖ ≤ 0 := fun y => by simp [hf]
  have h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ (f.val : E → F)) y‖ ≤ 0 := fun y => by
    simp [hf, ContinuousLinearMap.opNorm_zero]
  have hΔ : Δ (f.val : E → F) = ((0 : uniformContinuousSubmodule ℝ E F).val : E → F) := by
    simp [hf]
  exact LinearPMap.mem_graph_iff _ |>.2 ⟨_, rfl, generator_heatSemigroupBUC hd h₁ h₂ hΔ⟩

/-- Smooth compactly supported functions lie in the domain of the heat generator on `BUC`. -/
theorem smoothCompactlySupportedSubmodule_le_domain_generator_heatSemigroupBUC :
    smoothCompactlySupportedSubmodule ℝ E F ≤
      (heatSemigroupBUC (E := E) (F := F)).generator.domain := fun _ hf => by
  rw [StronglyContinuousSemigroup.generator_domain]
  exact (exists_generator_heatSemigroupBUC_eq_laplacian
    (smoothCompactlySupportedSubmodule_le_smoothBoundedDerivativesSubmodule ℝ E F hf)).choose

/-- **Functions vanishing at infinity are not a core of the heat generator on `BUC`.** No subspace
of bounded uniformly continuous functions that all tend to zero at infinity is a core: the
closure of the graph of the restricted generator misses the pair `(c, 0)` of a nonzero constant. -/
theorem not_hasCore_generator_heatSemigroupBUC_of_forall_tendsto_cocompact [Nontrivial E]
    [Nontrivial F] {S : Submodule ℝ (uniformContinuousSubmodule ℝ E F)}
    (hS : ∀ f ∈ S, Tendsto (f.val : E → F) (cocompact E) (𝓝 0)) :
    ¬ (heatSemigroupBUC (E := E) (F := F)).generator.HasCore S := by
  intro hcore
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  let f : uniformContinuousSubmodule ℝ E F :=
    ⟨const E c, (mem_uniformContinuousSubmodule _).2 uniformContinuous_const⟩
  -- The pair `(c, 0)` lies on the generator graph, hence in the closure of the restricted graph.
  have hg := hcore.graph_subset_of_isClosed isClosed_closure subset_closure
    (mem_graph_generator_heatSemigroupBUC_of_eq_const (f := f) rfl)
  -- Its first entry, read in `E →ᵇ F`, lies in the closure of the functions of `S`.
  have hf : f.val ∈ closure (Subtype.val '' (S : Set (uniformContinuousSubmodule ℝ E F))) :=
    map_mem_closure (f := fun p : uniformContinuousSubmodule ℝ E F × _ => p.1.val)
      (by fun_prop) hg fun p hp => by
      obtain ⟨y, hy, -⟩ := (LinearPMap.mem_graph_iff _).1 (SetLike.mem_coe.1 hp)
      refine ⟨p.1, ?_, rfl⟩
      rw [← hy]
      exact (Submodule.mem_inf.1 y.property).1
  have h := tendsto_cocompact_of_mem_closure (by simpa using hS) hf
  exact hc (tendsto_nhds_unique tendsto_const_nhds h)

/-- **Smooth compactly supported functions are not a core of the heat generator on `BUC`**,
although they lie in its domain
(`TauCeti.smoothCompactlySupportedSubmodule_le_domain_generator_heatSemigroupBUC`). -/
theorem not_hasCore_generator_heatSemigroupBUC_smoothCompactlySupportedSubmodule [Nontrivial E]
    [Nontrivial F] :
    ¬ (heatSemigroupBUC (E := E) (F := F)).generator.HasCore
      (smoothCompactlySupportedSubmodule ℝ E F) :=
  not_hasCore_generator_heatSemigroupBUC_of_forall_tendsto_cocompact fun f hf =>
    ((mem_smoothCompactlySupportedSubmodule ℝ E F f).1 hf).2.is_zero_at_infty

end TauCeti
