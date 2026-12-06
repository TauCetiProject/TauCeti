/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Core
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Norm equality on graph-dense restrictions and cores

Let `D` be contained in the domains of partial linear maps `A` and `B`, and suppose
the graph of the restriction of `A` to `D` is dense in the graph of `A`. Equal action
norms on `D` extend to the whole original domain of `A` if the graph of `B` is closed
and its target is complete. Then `A.domain` is contained in `B.domain`. Closedness of `A`
and completeness of its source or target are unnecessary, and no continuous scalar
multiplication is required for this graph-density statement. The target spaces may differ.

If the action norms agree on `D`, `D` is graph-dense for both maps, both graphs are closed
and both targets complete,
the two original domains are equal and the action norms agree there. A shared core
is a special case of these graph-density hypotheses.

## Main results

* `LinearPMap.exists_mem_domain_norm_eq_of_graph_subset_closure`: original-domain admission
  and norm equality from a graph-dense restriction.
* `LinearPMap.HasCore.exists_mem_domain_norm_eq`: the corresponding core statement.

-/

public section

namespace LinearPMap

open Filter Topology

section GraphDensity

variable {R E F G : Type*} [Ring R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]

/-- Equal action norms on a graph-dense restriction contained in both domains extend
to the original domain of the first map when the second graph is closed and its target complete. -/
theorem exists_mem_domain_norm_eq_of_graph_subset_closure
    {A : E →ₗ.[R] F} {B : E →ₗ.[R] G} {D : Submodule R E}
    (hDA : D ≤ A.domain) (hBD : D ≤ B.domain)
    (hD : (A.graph : Set (E × F)) ⊆
      _root_.closure ((A.domRestrict D).graph : Set (E × F)))
    (hB : _root_.IsClosed (B.graph : Set (E × G)))
    (hnorm : ∀ u : D, ‖B ⟨u, hBD u.property⟩‖ = ‖A ⟨u, hDA u.property⟩‖)
    (x : A.domain) : ∃ hx : (x : E) ∈ B.domain, ‖B ⟨x, hx⟩‖ = ‖A x‖ := by
  have hBA : B.IsRelativelyBounded A 0 1 :=
    isRelativelyBounded_of_graph_subset_closure hDA hBD hD hB (fun u ↦ by
      simpa only [zero_mul, one_mul, zero_add] using (hnorm u).le)
  obtain ⟨z, hzD, hfst, hsnd⟩ := exists_seq_tendsto_of_graph_subset_closure hD x
  let w (n : ℕ) : B.domain := ⟨z n, hBA.domain_le (z n).property⟩
  have hy := hBA.tendsto_apply hfst hsnd
  have hnorm_lim : Tendsto (fun n ↦ ‖B (w n)‖) atTop (𝓝 ‖A x‖) :=
    hsnd.norm.congr fun n ↦ (hnorm ⟨z n, hzD n⟩).symm
  exact ⟨hBA.domain_le x.property, tendsto_nhds_unique hy.norm hnorm_lim⟩

end GraphDensity

variable {R E F G : Type*} [CommRing R] [TopologicalSpace R]
  [SeminormedAddCommGroup E] [Module R E] [ContinuousSMul R E]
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
  exists_mem_domain_norm_eq_of_graph_subset_closure hD.le_domain hBD
    (hD.graph_subset_of_isClosed isClosed_closure subset_closure) hB
    (fun u ↦ hnorm ⟨u, hD.le_domain u.property⟩ u.property) x

end LinearPMap
