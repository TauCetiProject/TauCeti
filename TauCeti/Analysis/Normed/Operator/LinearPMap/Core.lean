/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Norm equality on a core of a partial linear map

If two partial linear maps have equal action norms on a core of the first,
closedness of the second and completeness of its target extend this norm equality
to the whole original domain of the first. In particular, the second admits every
vector in that domain. The target spaces may differ, and neither the source nor
the first target needs to be complete.

This is the closed-graph norm-comparison step for unbounded-operator core arguments
(UnboundedOperators UO-E01). The proof uses the existing native core approximation;
it constructs no additional core or partial-operator carrier.
-/

public section

namespace LinearPMap

open Filter Topology

variable {R E F G : Type*} [CommRing R] [TopologicalSpace R]
  [SeminormedAddCommGroup E] [Module R E] [ContinuousSMul R E]
  [SeminormedAddCommGroup F] [Module R F] [ContinuousSMul R F]
  [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]

/-- Equality of action norms on a core extends to the entire original domain
when the target partial map is closed and its target space is complete. -/
theorem HasCore.exists_mem_domain_norm_eq {A : E →ₗ.[R] F} {B : E →ₗ.[R] G}
    {D : Submodule R E} (hD : A.HasCore D) (hBD : D ≤ B.domain) (hB : B.IsClosed)
    (hnorm : ∀ (u : A.domain) (hu : (u : E) ∈ D),
      ‖B ⟨u, hBD hu⟩‖ = ‖A u‖) (x : A.domain) :
    ∃ hx : (x : E) ∈ B.domain, ‖B ⟨x, hx⟩‖ = ‖A x‖ := by
  obtain ⟨z, hzD, hfst, hsnd⟩ := hD.exists_seq_tendsto x
  let w (n : ℕ) : B.domain := ⟨z n, hBD (hzD n)⟩
  have hCauchy : CauchySeq (fun n ↦ B (w n)) := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hsnd.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hnorm_sub := hnorm (z m - z n) (D.sub_mem (hzD m) (hzD n))
    have hdist : dist (B (w m)) (B (w n)) = dist (A (z m)) (A (z n)) := by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖B.toFun (w m) - B.toFun (w n)‖ = ‖A.toFun (z m) - A.toFun (z n)‖
      rw [← map_sub, ← map_sub]
      exact hnorm_sub
    rw [hdist]
    exact hN m hm n hn
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hCauchy
  obtain ⟨hx, hvalue⟩ := hB.mem_domain_of_tendsto
    (fun n ↦ (w n).property) hfst hy
  have hnorm_lim : Tendsto (fun n ↦ ‖B (w n)‖) atTop (𝓝 ‖A x‖) :=
    hsnd.norm.congr fun n ↦ (hnorm (z n) (hzD n)).symm
  exact ⟨hx, by rw [hvalue]; exact tendsto_nhds_unique hy.norm hnorm_lim⟩

end LinearPMap
