/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
public import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Norm equality on graph-dense restrictions and cores

Let the actual domain of `A.domRestrict D` be contained in `B.domain`, and suppose
the graph of this restriction is dense in the graph of `A`. Equal action
norms on the actual restriction domain extend to the whole original domain of `A`
if the graph of `B` is closed
and its target is complete. Then `A.domain` is contained in `B.domain`. Closedness of `A`
and completeness of its source or target are unnecessary. The source needs only an
additive module structure and an arbitrary topology; neither a source seminorm nor
first-countability nor continuous scalar
multiplication is required for this graph-density statement. The target spaces may differ.

If the actual restriction domains agree, the action norms agree there,
`D` is graph-dense for both maps, both graphs are closed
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

section GraphApproximation

variable {R E F : Type*} [Ring R]
  [AddCommGroup E] [TopologicalSpace E] [Module R E]
  [AddCommGroup F] [TopologicalSpace F] [Module R F]

/-- Graph density gives a nontrivial graph-approximation filter and its graph limit. -/
theorem graph_comap_neBot_and_tendsto_of_graph_subset_closure
    (A : E →ₗ.[R] F) {D : Submodule R E}
    (hD : (A.graph : Set (E × F)) ⊆
      _root_.closure ((A.domRestrict D).graph : Set (E × F))) (x : A.domain) :
    NeBot (Filter.comap
      (fun s : (A.domRestrict D).domain ↦ ((s : E), (A.domRestrict D) s))
      (𝓝 ((x : E), A x))) ∧
    Tendsto (fun s : (A.domRestrict D).domain ↦ ((s : E), (A.domRestrict D) s))
      (Filter.comap
        (fun s : (A.domRestrict D).domain ↦ ((s : E), (A.domRestrict D) s))
        (𝓝 ((x : E), A x))) (𝓝 ((x : E), A x)) := by
  let T := A.domRestrict D
  let f : T.domain → E × F := fun s ↦ ((s : E), T s)
  have hg : (T.graph : Set (E × F)) = Set.range f :=
    Set.ext fun p ↦ T.mem_graph_iff'.trans Set.mem_range.symm
  have hp : ((x : E), A x) ∈ _root_.closure (Set.range f) := by
    rw [← hg]
    exact hD (A.mem_graph x)
  exact ⟨comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 hp), tendsto_comap⟩

end GraphApproximation

section GraphLimit

variable {R E F G : Type*} [Ring R]
  [AddCommGroup E] [TopologicalSpace E] [Module R E]
  [AddCommGroup F] [TopologicalSpace F] [Module R F]
  [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]

/-- Cauchy images of the actual graph-approximation filter converge to the second map's
original-domain value when its graph is closed and its target complete. -/
theorem exists_mem_domain_tendsto_of_graph_subset_closure
    (A : E →ₗ.[R] F) {B : E →ₗ.[R] G} {D : Submodule R E}
    (hBD : (A.domRestrict D).domain ≤ B.domain)
    (hD : (A.graph : Set (E × F)) ⊆
      _root_.closure ((A.domRestrict D).graph : Set (E × F)))
    (hB : _root_.IsClosed (B.graph : Set (E × G))) (x : A.domain)
    (hC : Cauchy (Filter.map
      (fun s : (A.domRestrict D).domain ↦ B ⟨s, hBD s.property⟩)
      (Filter.comap (fun s : (A.domRestrict D).domain ↦ ((s : E), (A.domRestrict D) s))
        (𝓝 ((x : E), A x))))) :
    ∃ hx : (x : E) ∈ B.domain,
      Tendsto (fun s : (A.domRestrict D).domain ↦ B ⟨s, hBD s.property⟩)
        (Filter.comap (fun s : (A.domRestrict D).domain ↦ ((s : E), (A.domRestrict D) s))
          (𝓝 ((x : E), A x))) (𝓝 (B ⟨x, hx⟩)) := by
  let T := A.domRestrict D
  let f : T.domain → E × F := fun s ↦ ((s : E), T s)
  let M := Filter.comap f (𝓝 ((x : E), A x))
  have happrox := A.graph_comap_neBot_and_tendsto_of_graph_subset_closure hD x
  have : NeBot M := happrox.1
  have hlim : Tendsto f M (𝓝 ((x : E), A x)) := happrox.2
  obtain ⟨y, hy⟩ := cauchy_map_iff_exists_tendsto.mp hC
  obtain ⟨hx, hvalue⟩ := B.mem_domain_of_isClosed_graph_of_tendsto hB
    (fun s : T.domain ↦ hBD s.property) hlim.fst_nhds hy
  refine ⟨hx, ?_⟩
  rw [hvalue]
  exact hy

end GraphLimit

section GraphDensity

variable {R E F G : Type*} [Ring R]
  [AddCommGroup E] [TopologicalSpace E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]

/-- Equal action norms on a graph-dense restriction contained in both domains extend
to the original domain of the first map when the second graph is closed and its target complete. -/
theorem exists_mem_domain_norm_eq_of_graph_subset_closure
    (A : E →ₗ.[R] F) {B : E →ₗ.[R] G} {D : Submodule R E}
    (hBD : (A.domRestrict D).domain ≤ B.domain)
    (hD : (A.graph : Set (E × F)) ⊆
      _root_.closure ((A.domRestrict D).graph : Set (E × F)))
    (hB : _root_.IsClosed (B.graph : Set (E × G)))
    (hnorm : ∀ u : (A.domRestrict D).domain,
      ‖B ⟨u, hBD u.property⟩‖ = ‖A ⟨u, domRestrict_le.1 u.property⟩‖)
    (x : A.domain) : ∃ hx : (x : E) ∈ B.domain, ‖B ⟨x, hx⟩‖ = ‖A x‖ := by
  classical
  let T := A.domRestrict D
  let f : T.domain → E × F := fun u ↦ ((u : E), T u)
  let M := Filter.comap f (𝓝 ((x : E), A x))
  have happrox := A.graph_comap_neBot_and_tendsto_of_graph_subset_closure hD x
  have : NeBot M := happrox.1
  have hlim : Tendsto f M (𝓝 ((x : E), A x)) := happrox.2
  let z : T.domain →ₗ[R] A.domain := Submodule.inclusion domRestrict_le.1
  let w : T.domain →ₗ[R] B.domain := Submodule.inclusion hBD
  have hsnd : Tendsto (fun s ↦ A (z s)) M (𝓝 (A x)) :=
    hlim.snd_nhds.congr fun s ↦ apply_comp_inclusion domRestrict_le s
  have hnorm' (s : T.domain) : ‖B (w s)‖ = ‖A (z s)‖ := by
    simpa only [z, w, Submodule.inclusion_apply] using hnorm s
  have hdist (s t : T.domain) : dist (B (w s)) (B (w t)) = dist (A (z s)) (A (z t)) := by
    have h : ‖B (w (s - t))‖ = ‖A (z (s - t))‖ := hnorm' (s - t)
    simpa only [dist_eq_norm, z.map_sub, w.map_sub, B.map_sub, A.map_sub] using h
  have hC : Cauchy (Filter.map (fun s ↦ B (w s)) M) := by
    apply cauchy_map_iff'.mpr
    apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
    have h := tendsto_uniformity_iff_dist_tendsto_zero.mp (cauchy_map_iff'.mp hsnd.cauchy_map)
    exact h.congr fun p ↦ (hdist p.1 p.2).symm
  obtain ⟨hx, hy⟩ := A.exists_mem_domain_tendsto_of_graph_subset_closure hBD hD hB x hC
  have hnorm_lim : Tendsto (fun s ↦ ‖B (w s)‖) M (𝓝 ‖A x‖) :=
    hsnd.norm.congr fun s ↦ (hnorm' s).symm
  exact ⟨hx, tendsto_nhds_unique hy.norm hnorm_lim⟩

/-- Equal norms on a restriction graph-dense for both closed maps identify their entire
original domains and action norms when both targets are complete. -/
theorem domain_eq_and_norm_eq_of_graph_subset_closure [CompleteSpace F]
    (A : E →ₗ.[R] F) {B : E →ₗ.[R] G} {D : Submodule R E}
    (hdomains : (A.domRestrict D).domain = (B.domRestrict D).domain)
    (hD_A : (A.graph : Set (E × F)) ⊆
      _root_.closure ((A.domRestrict D).graph : Set (E × F)))
    (hD_B : (B.graph : Set (E × G)) ⊆
      _root_.closure ((B.domRestrict D).graph : Set (E × G)))
    (hA : _root_.IsClosed (A.graph : Set (E × F)))
    (hB : _root_.IsClosed (B.graph : Set (E × G)))
    (hnorm : ∀ u : (A.domRestrict D).domain,
      ‖B ⟨u, domRestrict_le.1 (hdomains.le u.property)⟩‖ =
        ‖A ⟨u, domRestrict_le.1 u.property⟩‖) :
    A.domain = B.domain ∧ ∀ (x : E) (hx : x ∈ A.domain) (hy : x ∈ B.domain),
      ‖A ⟨x, hx⟩‖ = ‖B ⟨x, hy⟩‖ := by
  have hAB := A.exists_mem_domain_norm_eq_of_graph_subset_closure
    (fun u hu ↦ domRestrict_le.1 (hdomains.le hu)) hD_A hB hnorm
  have hBA := B.exists_mem_domain_norm_eq_of_graph_subset_closure
    (fun u hu ↦ domRestrict_le.1 (hdomains.ge hu)) hD_B hA
    (fun u ↦ (hnorm ⟨u, hdomains.ge u.property⟩).symm)
  refine ⟨le_antisymm (fun x hx ↦ (hAB ⟨x, hx⟩).fst)
    (fun x hx ↦ (hBA ⟨x, hx⟩).fst), ?_⟩
  intro x hx _hy
  exact (hAB ⟨x, hx⟩).snd.symm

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
    ∃ hx : (x : E) ∈ B.domain, ‖B ⟨x, hx⟩‖ = ‖A x‖ := by
  have hmem : (A.domRestrict D).domain ≤ D := domRestrict_domain_le A D
  exact A.exists_mem_domain_norm_eq_of_graph_subset_closure
    (fun u hu ↦ hBD (hmem hu))
    (hD.graph_subset_of_isClosed isClosed_closure subset_closure) hB
    (fun u ↦ hnorm ⟨u, domRestrict_le.1 u.property⟩ (hmem u.property)) x

/-- A shared core with equal action norms identifies the original domains and norms of
two closed maps with complete targets. The cores supply the two graph-density hypotheses. -/
theorem HasCore.domain_eq_and_norm_eq [CompleteSpace F] [ContinuousSMul R G]
    {A : E →ₗ.[R] F} {B : E →ₗ.[R] G} {D : Submodule R E}
    (hDA : A.HasCore D) (hDB : B.HasCore D) (hA : A.IsClosed) (hB : B.IsClosed)
    (hnorm : ∀ u : D, ‖B ⟨u, hDB.le_domain u.property⟩‖ =
      ‖A ⟨u, hDA.le_domain u.property⟩‖) :
    A.domain = B.domain ∧ ∀ (x : E) (hx : x ∈ A.domain) (hy : x ∈ B.domain),
      ‖A ⟨x, hx⟩‖ = ‖B ⟨x, hy⟩‖ := by
  have hdomains : (A.domRestrict D).domain = (B.domRestrict D).domain := by
    simp only [domRestrict_domain, inf_eq_left.mpr hDA.le_domain,
      inf_eq_left.mpr hDB.le_domain]
  have hmem : (A.domRestrict D).domain ≤ D := domRestrict_domain_le A D
  exact A.domain_eq_and_norm_eq_of_graph_subset_closure hdomains
    (hDA.graph_subset_of_isClosed isClosed_closure subset_closure)
    (hDB.graph_subset_of_isClosed isClosed_closure subset_closure) hA hB
    (fun u ↦ hnorm ⟨u, hmem u.property⟩)

end LinearPMap
