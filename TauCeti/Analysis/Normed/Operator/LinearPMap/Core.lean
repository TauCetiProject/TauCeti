/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
public import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Norm equality on graph-dense restrictions and cores

Let `D` be contained in the domains of partial linear maps `A` and `B`, and suppose
the graph of the restriction of `A` to `D` is dense in the graph of `A`. Equal action
norms on `D` extend to the whole original domain of `A` if the graph of `B` is closed
and its target is complete. Then `A.domain` is contained in `B.domain`. Closedness of `A`
and completeness of its source or target are unnecessary. The source needs only an
additive module structure and an arbitrary topology; neither a source seminorm nor
first-countability nor continuous scalar
multiplication is required for this graph-density statement. The target spaces may differ.

If the action norms agree on `D`, `D` is graph-dense for both maps, both graphs are closed
and both targets complete,
the two original domains are equal and the action norms agree there. A shared core
supplies the two graph-density hypotheses; closedness and completeness remain
separate hypotheses for this two-way application.

## Main results

* `LinearPMap.exists_mem_domain_norm_eq_of_graph_subset_closure`: original-domain admission
  and norm equality from a graph-dense restriction.
* `LinearPMap.HasCore.exists_mem_domain_norm_eq`: the corresponding core statement.
* `LinearPMap.domain_eq_and_norm_eq_of_graph_subset_closure`: two graph-dense restrictions
  give equality of the original domains and action norms for closed maps with complete targets.
* `LinearPMap.HasCore.domain_eq_and_norm_eq`: the shared-core form of this comparison.

-/

public section

namespace LinearPMap

open Filter Topology

section GraphDensity

variable {R E F G : Type*} [Ring R]
  [AddCommGroup E] [TopologicalSpace E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]

/-- Equal action norms on a graph-dense restriction contained in both domains extend
to the original domain of the first map when the second graph is closed and its target complete. -/
theorem exists_mem_domain_norm_eq_of_graph_subset_closure
    (A : E →ₗ.[R] F) {B : E →ₗ.[R] G} {D : Submodule R E}
    (hDA : D ≤ A.domain) (hBD : D ≤ B.domain)
    (hD : (A.graph : Set (E × F)) ⊆
      _root_.closure ((A.domRestrict D).graph : Set (E × F)))
    (hB : _root_.IsClosed (B.graph : Set (E × G)))
    (hnorm : ∀ u : D, ‖B ⟨u, hBD u.property⟩‖ = ‖A ⟨u, hDA u.property⟩‖)
    (x : A.domain) : ∃ hx : (x : E) ∈ B.domain, ‖B ⟨x, hx⟩‖ = ‖A x‖ := by
  classical
  let S := ((A.domRestrict D).graph : Set (E × F))
  let L := 𝓝[S] ((x : E), A x)
  have : NeBot L := mem_closure_iff_nhdsWithin_neBot.mp (hD (A.mem_graph x))
  let M := Filter.comap (Subtype.val : S → E × F) L
  have : NeBot M := comap_coe_neBot_of_le_principal (le_principal_iff.mpr self_mem_nhdsWithin)
  have hlim : Tendsto (Subtype.val : S → E × F) M (𝓝 ((x : E), A x)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  choose u hu₁ hu₂ using fun s : S ↦ (A.domRestrict D).mem_graph_iff.mp s.property
  let z (s : S) : A.domain := ⟨u s, (u s).property.2⟩
  let w (s : S) : B.domain := ⟨u s, hBD (u s).property.1⟩
  have hfst : Tendsto (fun s ↦ (z s : E)) M (𝓝 (x : E)) :=
    hlim.fst_nhds.congr fun s ↦ (hu₁ s).symm
  have hsnd : Tendsto (fun s ↦ A (z s)) M (𝓝 (A x)) :=
    hlim.snd_nhds.congr fun s ↦ (hu₂ s).symm.trans (domRestrict_apply rfl)
  have hdist (s t : S) : dist (B (w s)) (B (w t)) = dist (A (z s)) (A (z t)) := by
    have h := hnorm ⟨(u s : E) - u t, D.sub_mem (u s).property.1 (u t).property.1⟩
    have hBsub : w s - w t =
        ⟨(u s : E) - u t, hBD (D.sub_mem (u s).property.1 (u t).property.1)⟩ :=
      Subtype.ext (Submodule.coe_sub ..)
    have hAsub : z s - z t =
        ⟨(u s : E) - u t, hDA (D.sub_mem (u s).property.1 (u t).property.1)⟩ :=
      Subtype.ext (Submodule.coe_sub ..)
    simpa only [dist_eq_norm, ← B.map_sub, ← A.map_sub, hBsub, hAsub] using h
  have hC : Cauchy (Filter.map (fun s ↦ B (w s)) M) := by
    apply cauchy_map_iff'.mpr
    apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
    have h := tendsto_uniformity_iff_dist_tendsto_zero.mp (cauchy_map_iff'.mp hsnd.cauchy_map)
    exact h.congr fun p ↦ (hdist p.1 p.2).symm
  obtain ⟨y, hy⟩ := cauchy_map_iff_exists_tendsto.mp hC
  obtain ⟨hx, hvalue⟩ := LinearPMap.IsClosed.mem_domain_of_tendsto hB
    (fun s ↦ (w s).property) hfst hy
  have hnorm_lim : Tendsto (fun s ↦ ‖B (w s)‖) M (𝓝 ‖A x‖) :=
    hsnd.norm.congr fun s ↦ (hnorm ⟨u s, (u s).property.1⟩).symm
  refine ⟨hx, ?_⟩
  rw [hvalue]
  exact tendsto_nhds_unique hy.norm hnorm_lim

/-- Equal norms on a restriction graph-dense for both closed maps identify their entire
original domains and action norms when both targets are complete. -/
theorem domain_eq_and_norm_eq_of_graph_subset_closure [CompleteSpace F]
    (A : E →ₗ.[R] F) {B : E →ₗ.[R] G} {D : Submodule R E}
    (hDA : D ≤ A.domain) (hDB : D ≤ B.domain)
    (hD_A : (A.graph : Set (E × F)) ⊆
      _root_.closure ((A.domRestrict D).graph : Set (E × F)))
    (hD_B : (B.graph : Set (E × G)) ⊆
      _root_.closure ((B.domRestrict D).graph : Set (E × G)))
    (hA : _root_.IsClosed (A.graph : Set (E × F)))
    (hB : _root_.IsClosed (B.graph : Set (E × G)))
    (hnorm : ∀ u : D, ‖B ⟨u, hDB u.property⟩‖ = ‖A ⟨u, hDA u.property⟩‖) :
    A.domain = B.domain ∧ ∀ (x : E) (hx : x ∈ A.domain) (hy : x ∈ B.domain),
      ‖A ⟨x, hx⟩‖ = ‖B ⟨x, hy⟩‖ := by
  have hAB := A.exists_mem_domain_norm_eq_of_graph_subset_closure hDA hDB hD_A hB hnorm
  have hBA := B.exists_mem_domain_norm_eq_of_graph_subset_closure hDB hDA hD_B hA
    (fun u ↦ (hnorm u).symm)
  refine ⟨le_antisymm (fun x hx ↦ (hAB ⟨x, hx⟩).choose)
    (fun x hx ↦ (hBA ⟨x, hx⟩).choose), ?_⟩
  intro x hx hy
  exact (hAB ⟨x, hx⟩).choose_spec.symm

end GraphDensity

variable {R E F G : Type*} [CommRing R] [TopologicalSpace R]
  [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
  [Module R E] [ContinuousSMul R E]
  [SeminormedAddCommGroup F] [Module R F] [ContinuousSMul R F]
  [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]

/-- If the action norms of `A` and `B` agree on a core of `A` contained in `B.domain`,
then closedness of `B` and completeness of its target admit every vector in `A.domain`
to `B.domain`, with the same action norm. -/
theorem HasCore.exists_mem_domain_norm_eq {A : E →ₗ.[R] F} {B : E →ₗ.[R] G}
    {D : Submodule R E} (hD : A.HasCore D) (hBD : D ≤ B.domain) (hB : B.IsClosed)
    (hnorm : ∀ (u : A.domain) (hu : (u : E) ∈ D),
      ‖B ⟨u, hBD hu⟩‖ = ‖A u‖) (x : A.domain) :
    ∃ hx : (x : E) ∈ B.domain, ‖B ⟨x, hx⟩‖ = ‖A x‖ :=
  A.exists_mem_domain_norm_eq_of_graph_subset_closure hD.le_domain hBD
    (hD.graph_subset_of_isClosed isClosed_closure subset_closure) hB
    (fun u ↦ hnorm ⟨u, hD.le_domain u.property⟩ u.property) x

/-- A shared core with equal action norms identifies the original domains and norms of
two closed maps with complete targets. The cores supply the two graph-density hypotheses. -/
theorem HasCore.domain_eq_and_norm_eq [CompleteSpace F] [ContinuousSMul R G]
    {A : E →ₗ.[R] F} {B : E →ₗ.[R] G} {D : Submodule R E}
    (hDA : A.HasCore D) (hDB : B.HasCore D) (hA : A.IsClosed) (hB : B.IsClosed)
    (hnorm : ∀ u : D, ‖B ⟨u, hDB.le_domain u.property⟩‖ =
      ‖A ⟨u, hDA.le_domain u.property⟩‖) :
    A.domain = B.domain ∧ ∀ (x : E) (hx : x ∈ A.domain) (hy : x ∈ B.domain),
      ‖A ⟨x, hx⟩‖ = ‖B ⟨x, hy⟩‖ :=
  A.domain_eq_and_norm_eq_of_graph_subset_closure hDA.le_domain hDB.le_domain
    (hDA.graph_subset_of_isClosed isClosed_closure subset_closure)
    (hDB.graph_subset_of_isClosed isClosed_closure subset_closure) hA hB hnorm

end LinearPMap
