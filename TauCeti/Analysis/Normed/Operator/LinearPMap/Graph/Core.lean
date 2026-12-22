/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Halvdansson
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
public import Mathlib.Analysis.Normed.Group.Uniform
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Norm comparison on a graph core

If the norm of a closed partial operator with complete target is bounded on a graph core by the
norm of the first operator, its domain contains the first operator's domain. Equality of norms
on the core extends to equality on that domain.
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

include hT hU hle

private theorem exists_mem_domain_mem_closure
    (hn : ∀ x : S, ‖U ⟨x, hle x.property⟩‖ ≤ ‖T ⟨x, hT.le_domain x.property⟩‖) (x : T.domain) :
    ∃ hx : (x : E) ∈ U.domain, (T x, U ⟨x, hx⟩) ∈ _root_.closure (Set.range fun z : S ↦
      (T ⟨z, hT.le_domain z.property⟩, U ⟨z, hle z.property⟩)) := by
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
  have hd (i j : Γ) : dist (U (u i)) (U (u j)) ≤ dist (T (t i)) (T (t j)) := by
    rw [dist_eq_norm, dist_eq_norm, ← U.map_sub, ← T.map_sub]
    exact hn ⟨_, S.sub_mem (z i).property.1 (z j).property.1⟩
  have hc : Cauchy (l.map fun p ↦ U (u p)) :=
    ht.cauchy_map.map_of_dist_le hd
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp hc
  obtain ⟨hm, he⟩ := U.mem_domain_of_isClosed_graph_of_tendsto hU (fun p ↦ (u p).property) hx hv
  refine ⟨hm, ?_⟩
  rw [he]
  exact mem_closure_of_tendsto (ht.prodMk_nhds hv)
    (.of_forall fun p ↦ ⟨⟨_, (z p).property.1⟩, rfl⟩)

/-- A norm bound on a graph core forces domain inclusion for a closed comparison operator. -/
theorem domain_le_of_norm_le
    (hn : ∀ x : S, ‖U ⟨x, hle x.property⟩‖ ≤ ‖T ⟨x, hT.le_domain x.property⟩‖) :
    T.domain ≤ U.domain :=
  fun x hx ↦ (exists_mem_domain_mem_closure hT hU hle hn ⟨x, hx⟩).choose

/-- Equality of the output norms on a graph core extends to every domain vector. -/
theorem norm_apply_eq_of_norm_eq
    (hn : ∀ x : S, ‖T ⟨x, hT.le_domain x.property⟩‖ = ‖U ⟨x, hle x.property⟩‖) (x : T.domain) :
    ‖T x‖ = ‖U ⟨x, hT.domain_le_of_norm_le hU hle (fun z ↦ (hn z).ge) x.property⟩‖ := by
  obtain ⟨hx, h⟩ := exists_mem_domain_mem_closure hT hU hle (fun z ↦ (hn z).ge) x
  apply closure_minimal (t := {p : F × G | ‖p.1‖ = ‖p.2‖}) _
    (isClosed_eq (continuous_norm.comp continuous_fst) (continuous_norm.comp continuous_snd)) h
  rintro _ ⟨z, rfl⟩
  exact hn z

end LinearPMap.HasCore
