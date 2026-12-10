/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Halvdansson
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
public import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Transfer of norm identities from a graph core

If two partial operators agree in norm on a core for the first, closedness of the second
operator and completeness of its target extend the norm identity to the first operator's domain.
-/

public section

open Filter Topology

namespace LinearPMap.HasCore

variable {R E F G : Type*} [CommRing R] [TopologicalSpace R]
  [AddCommGroup E] [TopologicalSpace E] [FirstCountableTopology E] [ContinuousAdd E]
  [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  [Module R E] [Module R F] [Module R G] [ContinuousSMul R E] [ContinuousSMul R F]
  [CompleteSpace G] {T : E →ₗ.[R] F} {U : E →ₗ.[R] G} {S : Submodule R E}
  (hT : T.HasCore S) (hU : U.IsClosed) (hle : S ≤ U.domain)
  (hn : ∀ x : S, ‖T ⟨x, hT.le_domain x.property⟩‖ = ‖U ⟨x, hle x.property⟩‖)

include hT hU hle hn

private theorem exists_mem_domain_norm_eq (x : T.domain) :
    ∃ hx : (x : E) ∈ U.domain, ‖T x‖ = ‖U ⟨x, hx⟩‖ := by
  obtain ⟨z, hz, hx, hlim⟩ := hT.exists_seq_tendsto x
  let y (n : ℕ) : U.domain := ⟨z n, hle (hz n)⟩
  have hd (i j : ℕ) : dist (U (y i)) (U (y j)) = dist (T (z i)) (T (z j)) := by
    simp only [dist_eq_norm]
    change ‖U.toFun (y i) - U.toFun (y j)‖ = ‖T.toFun (z i) - T.toFun (z j)‖
    rw [← U.toFun.map_sub, ← T.toFun.map_sub]
    exact (hn ⟨_, S.sub_mem (hz i) (hz j)⟩).symm
  have hc : CauchySeq (fun n ↦ U (y n)) := by
    simpa only [Metric.cauchySeq_iff, hd] using hlim.cauchySeq
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨hm, he⟩ := hU.mem_domain_of_tendsto (fun n ↦ (y n).property) hx hu
  refine ⟨hm, ?_⟩
  rw [he]
  exact tendsto_nhds_unique hlim.norm
    (hu.norm.congr fun n ↦ (hn ⟨_, hz n⟩).symm)

/-- Norm agreement on a graph core forces domain inclusion for a closed comparison operator. -/
theorem domain_le_of_norm_eq : T.domain ≤ U.domain :=
  fun x hx ↦ (exists_mem_domain_norm_eq hT hU hle hn ⟨x, hx⟩).choose

/-- Equality of the output norms on a graph core extends to every domain vector. -/
theorem norm_apply_eq_of_norm_eq (x : T.domain) (hx : (x : E) ∈ U.domain) :
    ‖T x‖ = ‖U ⟨x, hx⟩‖ :=
  (exists_mem_domain_norm_eq hT hU hle hn x).choose_spec

end LinearPMap.HasCore
