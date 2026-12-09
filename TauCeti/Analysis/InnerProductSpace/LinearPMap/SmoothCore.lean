/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow.SmoothCore
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Bounded
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Graph density of smooth vectors

The range of a bounded spectral projection of a self-adjoint operator is invariant and lies in
its domain, hence in its smooth core. The projections onto increasing bounded intervals converge
strongly to the identity and commute with the operator on its domain. They therefore approximate
each graph point by graph points of smooth vectors.
-/

public section

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : H →ₗ.[ℂ] H}

/-- Every vector in a spectral subspace for a bounded set of a self-adjoint operator
belongs to the domain of every power. -/
theorem IsSelfAdjoint.range_spectralPVM_proj_le_smoothCore (hD : IsSelfAdjoint D)
    {B : Set ℝ} (hB : MeasurableSet B) {r : ℝ} (hBr : ∀ t ∈ B, ‖t‖ ≤ r) :
    ((D.spectralPVM hD).proj B hB).range ≤ D.smoothCore := by
  refine (hD.isReducing_range_spectralPVM_proj B hB).isInvariant.le_smoothCore ?_
  rintro _ ⟨x, rfl⟩
  exact LinearPMap.mem_domain_of_mem_graph <|
    hD.mem_graph_spectralCut B hB 0 (max r 0) (le_max_right _ _)
      (fun t ht ↦ by simpa only [sub_zero, Real.norm_eq_abs] using
        (hBr t ht).trans (le_max_left r 0)) x

/-- A self-adjoint operator is the graph closure of its restriction to the common domain
of its powers. -/
theorem IsSelfAdjoint.hasCore_smoothCore (hD : IsSelfAdjoint D) :
    D.HasCore D.smoothCore := by
  refine (hD.isClosed.hasCore_iff_graph_subset_closure D.smoothCore_le_domain).2 ?_
  rintro z hz
  obtain ⟨x, rfl⟩ := (D.mem_graph_iff').1 hz
  let B (r : ℝ) : Set ℝ := {t | ‖t‖ ≤ r}
  have hB (r : ℝ) : MeasurableSet (B r) := measurableSet_le measurable_id.norm measurable_const
  let P (r : ℝ) := (D.spectralPVM hD).proj (B r) (hB r)
  have hlim (y : H) : Tendsto (fun r : ℝ ↦ P r y) atTop (𝓝 y) :=
    (D.spectralPVM hD).tendsto_proj_norm_le_apply measurable_id y
  refine mem_closure_of_tendsto ((hlim x).prodMk_nhds (hlim (D x)))
    (Eventually.of_forall fun r ↦ ?_)
  have hintertwines := hD.intertwines_spectralPVM_proj (B r) (hB r)
  have hx : P r x ∈ D.smoothCore :=
    hD.range_spectralPVM_proj_le_smoothCore (r := r) (hB r) (fun _ ht ↦ ht) ⟨x, rfl⟩
  let v : (D.domRestrict D.smoothCore).domain := ⟨P r x, ⟨hx, hintertwines.mem_domain x⟩⟩
  exact ((D.domRestrict D.smoothCore).mem_graph_iff).2
    ⟨v, rfl, (LinearPMap.domRestrict_apply (x := v) rfl).trans (hintertwines.apply_eq x).symm⟩

/-- The common domain of the powers of a self-adjoint operator is dense in the ambient space. -/
theorem IsSelfAdjoint.dense_smoothCore (hD : IsSelfAdjoint D) : Dense (D.smoothCore : Set H) := by
  intro x
  refine closure_minimal ?_ isClosed_closure (hD.dense_domain x)
  intro y hy
  obtain ⟨z, hz, hzy, _⟩ := hD.hasCore_smoothCore.exists_seq_tendsto ⟨y, hy⟩
  exact mem_closure_of_tendsto hzy (Eventually.of_forall hz)
