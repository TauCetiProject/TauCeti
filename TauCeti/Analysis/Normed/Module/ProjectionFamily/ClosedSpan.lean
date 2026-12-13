/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Multiplier

/-!
# Projection decompositions on the closed span of their ranges

A family of pairwise annihilating continuous projections restricts canonically to the closed
span of its ranges. The finite component sums are dense in this subspace, even when they are
not dense in the ambient space. When this subspace is complete, a uniform finite phase bound
alone characterizes unconditionality there and bounds its multipliers with the same constant.
The implication from a phase bound to unconditionality does not need completeness.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, pp. 273–275.
-/

public noncomputable section

open Set
open scoped NNReal

namespace TauCeti.ProjectionFamily

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] (D : ProjectionFamily ι 𝕜 E)

/-- The closed linear span of the ranges of the component projections. -/
def closedSpan : Submodule 𝕜 E :=
  (⨆ i, LinearMap.range (D.component i).toLinearMap).topologicalClosure

/-- The closed span is the closure of the finite sums of component ranges. -/
@[simp]
theorem coe_closedSpan : (D.closedSpan : Set E) = closure D.finiteSumsOfRanges := by
  rw [closedSpan, Submodule.topologicalClosure_coe, D.finiteSumsOfRanges_eq_iSup_range]

/-- Every finite component sum lies in the closed span. -/
theorem partialSum_mem_closedSpan (s : Finset ι) (x : E) :
    D.partialSum s x ∈ D.closedSpan := by
  rw [← SetLike.mem_coe, D.coe_closedSpan]
  exact subset_closure (D.partialSum_mem_finiteSumsOfRanges s x)

/-- Each component takes values in the closed span of the ranges. -/
theorem component_mem_closedSpan (i : ι) (x : E) : D.component i x ∈ D.closedSpan := by
  simpa using D.partialSum_mem_closedSpan {i} x

/-- The closed span lies in a closed submodule precisely when that submodule contains every
component range. -/
theorem closedSpan_le_iff {S : Submodule 𝕜 E} (hS : IsClosed (S : Set E)) :
    D.closedSpan ≤ S ↔ ∀ i x, D.component i x ∈ S := by
  constructor
  · intro h i x
    exact h (D.component_mem_closedSpan i x)
  · intro h
    rw [closedSpan]
    apply Submodule.topologicalClosure_minimal _ ?_ hS
    exact iSup_le fun i ↦ by
      rintro x ⟨y, rfl⟩
      exact h i y

/-- The closed span of component ranges is complete when the ambient space is complete. -/
instance [CompleteSpace E] : CompleteSpace D.closedSpan :=
  Submodule.topologicalClosure.completeSpace _

/-- The projection family restricted to the closed span of its ranges. -/
def onClosedSpan : ProjectionFamily ι 𝕜 D.closedSpan where
  component i := (D.component i).restrict fun x _ ↦ D.component_mem_closedSpan i x
  orthogonal := by
    classical
    apply OrthogonalIdempotents.iff_mul_eq.mpr
    intro i j
    ext x
    split_ifs with hij <;>
      simp [mul_apply_eq_comp, hij]

/-- Restricting the projection family preserves the value of every component. -/
@[simp]
theorem coe_onClosedSpan_component (i : ι) (x : D.closedSpan) :
    (D.onClosedSpan.component i x : E) = D.component i x := (rfl)

/-- The finite component sums in the closed span are exactly the ambient finite component
sums, viewed through the inclusion. -/
theorem image_finiteSumsOfRanges_onClosedSpan :
    (fun x : D.closedSpan ↦ (x : E)) '' D.onClosedSpan.finiteSumsOfRanges =
      D.finiteSumsOfRanges := by
  classical
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, y, rfl⟩ := D.onClosedSpan.mem_finiteSumsOfRanges_iff z |>.mp hz
    exact D.mem_finiteSumsOfRanges_iff _ |>.mpr ⟨s, y, by simp [partialSum_apply]⟩
  · intro hx
    obtain ⟨s, y, rfl⟩ := D.mem_finiteSumsOfRanges_iff x |>.mp hx
    let z : D.closedSpan := ⟨D.partialSum s y, D.partialSum_mem_closedSpan s y⟩
    refine ⟨z, D.onClosedSpan.mem_finiteSumsOfRanges_iff z |>.mpr ⟨s, z, ?_⟩, rfl⟩
    apply Subtype.ext
    simp [z, partialSum_apply, map_sum]

/-- Finite component sums are always dense in the closed span of the ranges. -/
theorem dense_finiteSumsOfRanges_onClosedSpan : Dense D.onClosedSpan.finiteSumsOfRanges := by
  apply (Topology.IsInducing.subtypeVal.dense_iff (f := fun x : D.closedSpan ↦ (x : E))).mpr
  intro x
  rw [D.image_finiteSumsOfRanges_onClosedSpan, ← D.coe_closedSpan]
  exact x.property

/-- A uniform ambient bound on finite projections gives an unconditional decomposition on
the closed span of their ranges. No completeness assumption is needed. -/
theorem onClosedSpan_unconditional_of_bound {C : ℝ}
    (hC : ∀ s : Finset ι, ‖D.partialSum s‖ ≤ C) : D.onClosedSpan.Unconditional := by
  apply D.onClosedSpan.unconditional_of_dense_of_bound
    D.dense_finiteSumsOfRanges_onClosedSpan (C := C)
  intro s
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC s))
  intro x
  simpa only [← Submodule.norm_coe, partialSum_apply, Submodule.coe_sum,
    D.coe_onClosedSpan_component] using
    (D.partialSum s).le_of_opNorm_le (hC s) (x : E)

/-- The finite phase tests on the closed span and on the ambient space have exactly the
same admissible constants. -/
theorem onClosedSpan_phase_bound_iff {C : ℝ≥0} :
    (∀ (s : Finset ι) (x : D.closedSpan) (ε : ι → 𝕜), (∀ i, ‖ε i‖ = 1) →
      ‖∑ i ∈ s, ε i • D.onClosedSpan.component i x‖ ≤
        C * ‖D.onClosedSpan.partialSum s x‖) ↔
    ∀ (s : Finset ι) (x : E) (ε : ι → 𝕜), (∀ i, ‖ε i‖ = 1) →
      ‖∑ i ∈ s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖ := by
  classical
  constructor
  · intro hC s x ε hε
    let y : D.closedSpan := ⟨D.partialSum s x, D.partialSum_mem_closedSpan s x⟩
    have h := hC s y ε hε
    simp only [← Submodule.norm_coe, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      D.coe_onClosedSpan_component, partialSum_apply] at h
    have hcomp (i : ι) (hi : i ∈ s) : D.component i (y : E) = D.component i x := by
      exact (D.component_partialSum s i x).trans (ite_eq_left hi)
    have heq : (∑ i ∈ s, ε i • D.component i (y : E)) =
        ∑ i ∈ s, ε i • D.component i x :=
      Finset.sum_congr rfl fun i hi ↦ congrArg (ε i • ·) (hcomp i hi)
    rw [heq] at h
    rwa [← partialSum_apply, ← ContinuousLinearMap.comp_apply, D.partialSum_comp,
      Finset.inter_self] at h
  · intro hC s x ε hε
    simpa only [← Submodule.norm_coe, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      D.coe_onClosedSpan_component, partialSum_apply] using hC s x ε hε

section Phases

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  (D : ProjectionFamily ι 𝕜 E)

/-- A uniform finite phase bound gives an unconditional decomposition on the closed span of
component ranges, without requiring density in the ambient space or completeness. -/
theorem onClosedSpan_unconditional_of_phase_bound {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) (x : E) (ε : ι → 𝕜), (∀ i, ‖ε i‖ = 1) →
      ‖∑ i ∈ s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖) :
    D.onClosedSpan.Unconditional :=
  D.onClosedSpan.unconditional_of_dense_of_phase_bound
    D.dense_finiteSumsOfRanges_onClosedSpan (D.onClosedSpan_phase_bound_iff.mpr hC)

/-- When the closed span of the ranges is complete, unconditionality there is equivalent to a
uniform finite phase bound. The tests may use arbitrary ambient vectors. -/
theorem onClosedSpan_unconditional_iff_phase_bound [CompleteSpace D.closedSpan] :
    D.onClosedSpan.Unconditional ↔ ∃ C : ℝ≥0,
      ∀ (s : Finset ι) (x : E) (ε : ι → 𝕜), (∀ i, ‖ε i‖ = 1) →
        ‖∑ i ∈ s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖ := by
  rw [D.onClosedSpan.unconditional_iff_dense_and_phase_bound,
    and_iff_right D.dense_finiteSumsOfRanges_onClosedSpan]
  exact exists_congr fun _ ↦ D.onClosedSpan_phase_bound_iff

end Phases

section Multipliers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (D : ProjectionFamily ι 𝕜 E) [CompleteSpace D.closedSpan]

/-- The multiplier on the closed span has norm at most `C` exactly when all finite ambient
phase tests have bound `C`. Thus restriction to the closed span loses no constant. -/
theorem norm_multiplier_onClosedSpan_le_iff_phase_bound
    (hD : D.onClosedSpan.Unconditional) {C : ℝ≥0} :
    ‖hD.multiplier‖ ≤ C ↔
      ∀ (s : Finset ι) (x : E) (ε : ι → 𝕜), (∀ i, ‖ε i‖ = 1) →
        ‖∑ i ∈ s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖ :=
  hD.norm_multiplier_le_iff_phase_bound.trans D.onClosedSpan_phase_bound_iff

end Multipliers

end TauCeti.ProjectionFamily
