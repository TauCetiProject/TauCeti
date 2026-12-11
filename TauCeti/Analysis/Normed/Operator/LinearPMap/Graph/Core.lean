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
  [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
  [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  [Module R E] [Module R F] [Module R G] [ContinuousSMul R E] [ContinuousSMul R F]
  [CompleteSpace G] {T : E →ₗ.[R] F} {U : E →ₗ.[R] G} {S : Submodule R E}
  (hT : T.HasCore S) (hU : U.IsClosed) (hle : S ≤ U.domain)
  (hn : ∀ x : S, ‖T ⟨x, hT.le_domain x.property⟩‖ = ‖U ⟨x, hle x.property⟩‖)

include hT hU hle hn

private theorem exists_mem_domain_norm_eq (x : T.domain) :
    ∃ hx : (x : E) ∈ U.domain, ‖T x‖ = ‖U ⟨x, hx⟩‖ := by
  let Γ := ((T.domRestrict S).graph : Set (E × F))
  let l := Filter.comap ((↑) : Γ → E × F) (𝓝 ((x : E), T x))
  have : l.NeBot := mem_closure_iff_comap_neBot.mp
    (hT.graph_subset_of_isClosed isClosed_closure subset_closure (T.mem_graph x))
  have hlim : Tendsto ((↑) : Γ → E × F) l (𝓝 ((x : E), T x)) := tendsto_comap
  have hmem (p : Γ) := (T.domRestrict S).mem_graph_iff.mp p.property
  choose z hz₁ hz₂ using hmem
  let t (p : Γ) : T.domain := ⟨z p, (z p).property.2⟩
  let u (p : Γ) : U.domain := ⟨z p, hle (z p).property.1⟩
  have hx : Tendsto (fun p ↦ (u p : E)) l (𝓝 (x : E)) :=
    hlim.fst_nhds.congr fun p ↦ (hz₁ p).symm
  have ht : Tendsto (fun p ↦ T (t p)) l (𝓝 (T x)) :=
    hlim.snd_nhds.congr fun p ↦ (hz₂ p).symm.trans (domRestrict_apply rfl)
  have hd (i j : Γ) : dist (U (u i)) (U (u j)) = dist (T (t i)) (T (t j)) := by
    rw [dist_eq_norm, dist_eq_norm, ← U.map_sub, ← T.map_sub]
    exact (hn ⟨_, S.sub_mem (z i).property.1 (z j).property.1⟩).symm
  have hc : Cauchy (l.map fun p ↦ U (u p)) := by
    simpa only [cauchy_map_iff', Metric.uniformity_basis_dist.tendsto_right_iff,
      Set.mem_ofPred_eq, hd] using
      ht.cauchy_map
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp hc
  obtain ⟨hm, he⟩ := hU.mem_domain_of_tendsto (fun p ↦ (u p).property) hx hv
  refine ⟨hm, ?_⟩
  rw [he]
  exact tendsto_nhds_unique ht.norm
    (hv.norm.congr fun p ↦ (hn ⟨_, (z p).property.1⟩).symm)

/-- Norm agreement on a graph core forces domain inclusion for a closed comparison operator. -/
theorem domain_le_of_norm_eq : T.domain ≤ U.domain :=
  fun x hx ↦ (exists_mem_domain_norm_eq hT hU hle hn ⟨x, hx⟩).choose

/-- Equality of the output norms on a graph core extends to every domain vector. -/
theorem norm_apply_eq_of_norm_eq (x : T.domain) (hx : (x : E) ∈ U.domain) :
    ‖T x‖ = ‖U ⟨x, hx⟩‖ :=
  (exists_mem_domain_norm_eq hT hU hle hn x).choose_spec

end LinearPMap.HasCore
