/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Halvdansson
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
public import TauCeti.LinearAlgebra.LinearPMap.Basic
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Norm comparison on graph-dense restrictions and cores

If the norm of a closed partial operator with complete target is bounded on a graph core by the
norm of the first operator, its domain contains the first operator's domain. Equality of norms
on the core extends to equality on that domain. More generally, if `A.graph` lies in the closure
of `T.graph`, a norm bound by `T` admits every vector of `A.domain` to the closed comparison map
and approximates the pair of output values by pairs coming from `T.domain`. For semilinear
maps the graph is the set of pairs `(x, T x)` with `x ∈ T.domain`. Both the norm
bound and equality of norms on `T.domain` therefore extend to `A.domain`.

A partial operator `A` is also identified by a norm bound: if bounded maps `ι : X → H` and
`T : X → Z` out of a complete space send every `x` to a pair `(ι x, T x)` of the graph of `A`, the
range of `ι` contains a core of `A`, and the norm of `X` is bounded by the graph norm on a dense
subset, then the graph of `A` consists exactly of these pairs
(`LinearPMap.HasCore.mem_graph_iff_of_norm_le`). For `A` out of an `L²` product `H₀ × H₁` and
`ι = ι₀ × ι₁`, a bound on squared norms suffices (`LinearPMap.HasCore.mem_graph_iff_of_norm_sq_le`).

## Main results

* `LinearPMap.coe_graph_eq_range`: the linear graph as a set of input-output pairs.
* `LinearPMap.exists_tendsto_apply_of_mem_closure_graph`: graph approximation with a
  convergent comparison image whenever that image is Cauchy along the graph filter.
* `LinearPMap.exists_mem_domain_mem_closure_of_graph_subset_closure`: domain admission and
  approximation of both output values under a norm inequality on a graph-dense partial map.
* `LinearPMap.exists_mem_domain_norm_le_of_graph_subset_closure`: the norm bound on the
  original domain.
* `LinearPMap.exists_mem_domain_norm_eq_of_graph_subset_closure`: norm equality on the
  original domain from equal norms on the graph-dense partial map.
* `LinearPMap.HasCore.domain_le_of_norm_le`: the norm-inequality comparison on a core.
* `LinearPMap.HasCore.norm_apply_eq_of_norm_eq`: the norm-equality comparison on a core.
* `LinearPMap.HasCore.range_subset_closure_range_domRestrict`: core graph density in
  input-output range form.
-/

public section

open Filter Topology

namespace LinearPMap

/-- The graph of a partial linear map consists of its input-output pairs. -/
theorem coe_graph_eq_range {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] (A : E →ₗ.[R] F) :
    (A.graph : Set (E × F)) = Set.range (fun x : A.domain ↦ ((x : E), A x)) := by
  ext p
  exact A.mem_graph_iff'

section GraphLimit

variable {R S U E F G : Type*} [Ring R] [Ring S] [Ring U]
  {σ : R →+* S} {τ : R →+* U}
  [AddCommGroup E] [TopologicalSpace E] [Module R E]
  [AddCommGroup F] [TopologicalSpace F] [Module U F]
  [AddCommGroup G] [UniformSpace G] [Module S G] [CompleteSpace G]

/-- A point in the closure of a partial map's graph is approached along a nontrivial filter on
its domain. If the comparison values are Cauchy along this filter, the closed comparison graph
contains the limiting input and the comparison values converge to its value there. -/
theorem exists_tendsto_apply_of_mem_closure_graph {B : E →ₛₗ.[σ] G} {T : E →ₛₗ.[τ] F}
    (hBT : T.domain ≤ B.domain) (hB : _root_.IsClosed (Set.range fun s : B.domain ↦ ((s : E), B s)))
    {x : E} {y : F} (hxy : (x, y) ∈ _root_.closure (Set.range fun s : T.domain ↦ ((s : E), T s)))
    (hC : ∀ l : Filter T.domain, l.NeBot →
      Tendsto (fun s : T.domain ↦ (s : E)) l (𝓝 x) →
      Tendsto T l (𝓝 y) → Cauchy (l.map fun s : T.domain ↦ B ⟨s, hBT s.property⟩)) :
    ∃ l : Filter T.domain, l.NeBot ∧ Tendsto (fun s : T.domain ↦ (s : E)) l (𝓝 x) ∧
      Tendsto T l (𝓝 y) ∧ ∃ hx : x ∈ B.domain,
        Tendsto (fun s : T.domain ↦ B ⟨s, hBT s.property⟩) l (𝓝 (B ⟨x, hx⟩)) := by
  let l := comap (fun s : T.domain ↦ ((s : E), T s)) (𝓝 (x, y))
  have hl : l.NeBot := comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 hxy)
  have hlim : Tendsto (fun s : T.domain ↦ ((s : E), T s)) l (𝓝 (x, y)) := tendsto_comap
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp (hC l hl hlim.fst_nhds hlim.snd_nhds)
  have hgraph := hB.mem_of_tendsto (hlim.fst_nhds.prodMk_nhds hv)
    (.of_forall fun s : T.domain ↦ ⟨⟨s, hBT s.property⟩, rfl⟩)
  obtain ⟨u, hu⟩ := hgraph
  change ((u : E), B u) = (x, v) at hu
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
  exact ⟨l, hl, hlim.fst_nhds, hlim.snd_nhds, u.property, hv⟩

end GraphLimit

section GraphDensity

variable {R S U E F G : Type*} [Ring R] [Ring S] [Ring U]
  {σ : R →+* S} {τ : R →+* U}
  [AddCommGroup E] [TopologicalSpace E] [Module R E]
  [SeminormedAddCommGroup F] [Module U F]
  [SeminormedAddCommGroup G] [Module S G] [CompleteSpace G]

/-- A norm bound on a graph-dense partial map admits each original-domain vector to the
closed comparison map and approximates the pair of output values from the dense graph. -/
theorem exists_mem_domain_mem_closure_of_graph_subset_closure
    (A : E →ₛₗ.[τ] F) {B : E →ₛₗ.[σ] G} {T : E →ₛₗ.[τ] F}
    (hBT : T.domain ≤ B.domain)
    (hT : Set.range (fun s : A.domain ↦ ((s : E), A s)) ⊆
      _root_.closure (Set.range fun s : T.domain ↦ ((s : E), T s)))
    (hB : _root_.IsClosed (Set.range fun s : B.domain ↦ ((s : E), B s)))
    (hnorm : ∀ u : T.domain, ‖B ⟨u, hBT u.property⟩‖ ≤ ‖T u‖)
    (x : A.domain) : ∃ hx : (x : E) ∈ B.domain,
      (A x, B ⟨x, hx⟩) ∈ _root_.closure
        (Set.range fun u : T.domain ↦ (T u, B ⟨u, hBT u.property⟩)) := by
  have hdist (u v : T.domain) :
      dist (B ⟨u, hBT u.property⟩) (B ⟨v, hBT v.property⟩) ≤ dist (T u) (T v) := by
    rw [dist_eq_norm, dist_eq_norm, ← B.map_sub, ← T.map_sub]
    exact hnorm (u - v)
  obtain ⟨_, hl, _, ht, hx, hb⟩ :=
    exists_tendsto_apply_of_mem_closure_graph hBT hB (hT ⟨x, rfl⟩)
      (fun _ hl _ ht ↦ let := hl; ht.cauchy_map.map_of_dist_le hdist)
  let := hl
  exact ⟨hx, mem_closure_of_tendsto (ht.prodMk_nhds hb) (.of_forall fun u ↦ ⟨u, rfl⟩)⟩

/-- An upper bound on the comparison norm on a graph-dense partial map extends to every point
of the original domain when the comparison graph is closed and its target is complete. -/
theorem exists_mem_domain_norm_le_of_graph_subset_closure
    (A : E →ₛₗ.[τ] F) {B : E →ₛₗ.[σ] G} {T : E →ₛₗ.[τ] F}
    (hBT : T.domain ≤ B.domain)
    (hT : Set.range (fun s : A.domain ↦ ((s : E), A s)) ⊆
      _root_.closure (Set.range fun s : T.domain ↦ ((s : E), T s)))
    (hB : _root_.IsClosed (Set.range fun s : B.domain ↦ ((s : E), B s)))
    (hnorm : ∀ u : T.domain, ‖B ⟨u, hBT u.property⟩‖ ≤ ‖T u‖)
    (x : A.domain) : ∃ hx : (x : E) ∈ B.domain, ‖B ⟨x, hx⟩‖ ≤ ‖A x‖ := by
  obtain ⟨hx, h⟩ := A.exists_mem_domain_mem_closure_of_graph_subset_closure hBT hT hB hnorm x
  refine ⟨hx, ?_⟩
  apply closure_minimal (t := {p : F × G | ‖p.2‖ ≤ ‖p.1‖}) _
    (isClosed_le (continuous_norm.comp continuous_snd) (continuous_norm.comp continuous_fst)) h
  rintro _ ⟨u, rfl⟩
  exact hnorm u

/-- Equal output norms on a graph-dense partial map extend to the original domain when the
comparison graph is closed and its target is complete. -/
theorem exists_mem_domain_norm_eq_of_graph_subset_closure
    (A : E →ₛₗ.[τ] F) {B : E →ₛₗ.[σ] G} {T : E →ₛₗ.[τ] F}
    (hBT : T.domain ≤ B.domain)
    (hT : Set.range (fun s : A.domain ↦ ((s : E), A s)) ⊆
      _root_.closure (Set.range fun s : T.domain ↦ ((s : E), T s)))
    (hB : _root_.IsClosed (Set.range fun s : B.domain ↦ ((s : E), B s)))
    (hnorm : ∀ u : T.domain, ‖B ⟨u, hBT u.property⟩‖ = ‖T u‖)
    (x : A.domain) : ∃ hx : (x : E) ∈ B.domain, ‖B ⟨x, hx⟩‖ = ‖A x‖ := by
  obtain ⟨hx, h⟩ := A.exists_mem_domain_mem_closure_of_graph_subset_closure
    hBT hT hB (fun u ↦ (hnorm u).le) x
  refine ⟨hx, ?_⟩
  apply closure_minimal (t := {p : F × G | ‖p.2‖ = ‖p.1‖}) _
    (isClosed_eq (continuous_norm.comp continuous_snd) (continuous_norm.comp continuous_fst)) h
  rintro _ ⟨u, rfl⟩
  exact hnorm u

end GraphDensity

end LinearPMap

namespace LinearPMap.HasCore

/-- The input-output pairs of a partial map lie in the closure of those of its restriction
to a core. -/
theorem range_subset_closure_range_domRestrict {R E F : Type*} [CommRing R]
    [TopologicalSpace R] [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
    [AddCommGroup F] [TopologicalSpace F] [ContinuousAdd F]
    [Module R E] [Module R F] [ContinuousSMul R E] [ContinuousSMul R F]
    {T : E →ₗ.[R] F} {S : Submodule R E} (hT : T.HasCore S) :
    Set.range (fun x : T.domain ↦ ((x : E), T x)) ⊆
      _root_.closure
        (Set.range fun x : (T.domRestrict S).domain ↦ ((x : E), (T.domRestrict S) x)) := by
  simpa only [coe_graph_eq_range] using
    hT.graph_subset_of_isClosed isClosed_closure subset_closure

variable {R E F G : Type*} [CommRing R] [TopologicalSpace R]
  [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
  [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  [Module R E] [Module R F] [Module R G] [ContinuousSMul R E] [ContinuousSMul R F]
  [CompleteSpace G] {T : E →ₗ.[R] F} {U : E →ₗ.[R] G} {S : Submodule R E}
  (hT : T.HasCore S) (hU : U.IsClosed) (hle : S ≤ U.domain)

include hT hU hle

private theorem exists_mem_domain_mem_closure
    (hn : ∀ x : S, ‖U ⟨x, hle x.property⟩‖ ≤ ‖T ⟨x, hT.le_domain x.property⟩‖)
    (x : T.domain) : ∃ hx : (x : E) ∈ U.domain,
      (T x, U ⟨x, hx⟩) ∈ _root_.closure
        (Set.range fun y : S ↦ (T ⟨y, hT.le_domain y.property⟩, U ⟨y, hle y.property⟩)) := by
  obtain ⟨hx, h⟩ := T.exists_mem_domain_mem_closure_of_graph_subset_closure
    (T := T.domRestrict S)
    (fun _ hz ↦ hle (domRestrict_domain_le T S hz))
    hT.range_subset_closure_range_domRestrict
    (by rw [← coe_graph_eq_range]; exact hU)
    (fun z ↦ by
      have hz := domRestrict_apply (f := T) (x := z)
        (y := ⟨z, (Submodule.mem_inf.1 z.property).2⟩) rfl
      rw [hz]
      exact hn ⟨z, domRestrict_domain_le T S z.property⟩) x
  refine ⟨hx, closure_mono ?_ h⟩
  rintro _ ⟨z, rfl⟩
  refine ⟨⟨z, domRestrict_domain_le T S z.property⟩, ?_⟩
  exact Prod.ext (domRestrict_apply rfl).symm rfl

/-- A norm bound on a graph core forces domain inclusion for a closed comparison operator. -/
theorem domain_le_of_norm_le
    (hn : ∀ x : S, ‖U ⟨x, hle x.property⟩‖ ≤ ‖T ⟨x, hT.le_domain x.property⟩‖) :
    T.domain ≤ U.domain :=
  fun x hx ↦ (hT.exists_mem_domain_mem_closure hU hle hn ⟨x, hx⟩).fst

/-- Equality of the output norms on a graph core extends to every domain vector. -/
theorem norm_apply_eq_of_norm_eq
    (hn : ∀ x : S, ‖T ⟨x, hT.le_domain x.property⟩‖ = ‖U ⟨x, hle x.property⟩‖) (x : T.domain) :
    ‖T x‖ = ‖U ⟨x, hT.domain_le_of_norm_le hU hle (fun z ↦ (hn z).ge) x.property⟩‖ := by
  apply closure_minimal (t := {p : F × G | ‖p.1‖ = ‖p.2‖}) _
    (isClosed_eq (continuous_norm.comp continuous_fst) (continuous_norm.comp continuous_snd))
    (hT.exists_mem_domain_mem_closure hU hle (fun z ↦ (hn z).ge) x).snd
  rintro _ ⟨z, rfl⟩
  exact hn z

omit hT hU hle

section GraphNorm

variable {𝕜 X Y H H₀ H₁ Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [NormedAddCommGroup H₀] [NormedSpace 𝕜 H₀]
  [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- **A graph-norm bound identifies the graph.** Let `S` be a core of `A`, and let `ι : X → H` and
`T : X → Z` be bounded maps out of a complete space `X` with `(ι x, T x)` in the graph of `A` for
every `x` and with `S` inside the range of `ι`. If the norm of `X` is bounded by the graph norm,
`‖x‖ ≤ C (‖ι x‖ + ‖T x‖)`, on a dense subset of `X`, then the graph of `A` consists exactly of the
pairs `(ι x, T x)`. -/
theorem mem_graph_iff_of_norm_le {A : H →ₗ.[𝕜] Z} {S : Submodule 𝕜 H} (hS : A.HasCore S)
    {ι : X →L[𝕜] H} {T : X →L[𝕜] Z} (hT : ∀ x, (ι x, T x) ∈ A.graph)
    (hSι : S ≤ LinearMap.range ι.toLinearMap) {D : Set X} (hD : Dense D) {C : ℝ}
    (hC : ∀ x ∈ D, ‖x‖ ≤ C * (‖ι x‖ + ‖T x‖)) {z : H} {w : Z} :
    (z, w) ∈ A.graph ↔ ∃ x, ι x = z ∧ T x = w := by
  -- The bound extends from `D` to `X` by continuity, so the range of `x ↦ (ι x, T x)` is closed.
  have hcl : _root_.IsClosed (LinearMap.range (ι.prod T).toLinearMap : Set (H × Z)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    exact ContinuousLinearMap.isClosed_range_prod_of_norm_le fun x ↦
      hD.induction hC (isClosed_le (by fun_prop) (by fun_prop)) x
  -- By the core property, this closed subspace of the graph of `A` is the whole graph.
  have hG := hS.graph_eq_of_isClosed hcl (by rintro _ ⟨x, rfl⟩; exact hT x) fun z hz ↦ ?_
  · rw [hG, LinearMap.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩,
      fun ⟨x, hx, hy⟩ ↦ ⟨x, Prod.ext hx hy⟩⟩
  · obtain ⟨x, rfl⟩ := hSι hz
    exact ⟨(ι x, T x), ⟨x, rfl⟩, rfl⟩

/-- **A graph-norm bound identifies the graph, `L²` product form.** Let the span of `s` be a core
of a partial map `A` out of the `L²` product of `H₀` and `H₁`, and let `ι₀ : X → H₀`,
`ι₁ : Y → H₁` and `T : X × Y → Z` be bounded maps out of complete spaces with
`((ι₀ x, ι₁ y), T (x, y))` in the graph of `A` for all `x` and `y`, and every vector of `s` of the
form `(ι₀ x, ι₁ y)`. If
`‖x‖² + ‖y‖² ≤ C (‖ι₀ x‖² + ‖ι₁ y‖² + ‖T (x, y)‖²)` on a product of dense subsets, then the
graph of `A` consists exactly of the pairs `((ι₀ x, ι₁ y), T (x, y))`. -/
theorem mem_graph_iff_of_norm_sq_le {A : WithLp 2 (H₀ × H₁) →ₗ.[𝕜] Z}
    {s : Set (WithLp 2 (H₀ × H₁))} (hs : A.HasCore (Submodule.span 𝕜 s)) {ι₀ : X →L[𝕜] H₀}
    {ι₁ : Y →L[𝕜] H₁} {T : X × Y →L[𝕜] Z}
    (hT : ∀ x y, (WithLp.toLp 2 (ι₀ x, ι₁ y), T (x, y)) ∈ A.graph)
    (hsι : ∀ z ∈ s, ∃ x y, WithLp.toLp 2 (ι₀ x, ι₁ y) = z) {D₀ : Set X} {D₁ : Set Y}
    (hD₀ : Dense D₀) (hD₁ : Dense D₁) {C : ℝ}
    (hC : ∀ x ∈ D₀, ∀ y ∈ D₁,
      ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ C * (‖ι₀ x‖ ^ 2 + ‖ι₁ y‖ ^ 2 + ‖T (x, y)‖ ^ 2))
    {z : WithLp 2 (H₀ × H₁)} {w : Z} :
    (z, w) ∈ A.graph ↔ ∃ x y, WithLp.toLp 2 (ι₀ x, ι₁ y) = z ∧ T (x, y) = w := by
  let ι : X × Y →L[𝕜] WithLp 2 (H₀ × H₁) :=
    (WithLp.prodContinuousLinearEquiv 2 𝕜 H₀ H₁).symm.toContinuousLinearMap ∘L ι₀.prodMap ι₁
  have hι (x : X) (y : Y) : ι (x, y) = WithLp.toLp 2 (ι₀ x, ι₁ y) := rfl
  -- Since `‖(ι₀ x, ι₁ y)‖² = ‖ι₀ x‖² + ‖ι₁ y‖²`, the bound gives
  -- `‖(x, y)‖ ≤ (C⁺ + 1) (‖ι (x, y)‖ + ‖T (x, y)‖)`.
  have hb : ∀ p ∈ D₀ ×ˢ D₁, ‖p‖ ≤ (max C 0 + 1) * (‖ι p‖ + ‖T p‖) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hsq : C * (‖ι₀ x‖ ^ 2 + ‖ι₁ y‖ ^ 2 + ‖T (x, y)‖ ^ 2) ≤
        (max C 0 + 1) ^ 2 * (‖ι (x, y)‖ + ‖T (x, y)‖) ^ 2 := by
      have hn : ‖ι (x, y)‖ ^ 2 = ‖ι₀ x‖ ^ 2 + ‖ι₁ y‖ ^ 2 := by
        rw [hι, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [← hn]
      calc C * (‖ι (x, y)‖ ^ 2 + ‖T (x, y)‖ ^ 2)
          ≤ max C 0 * (‖ι (x, y)‖ ^ 2 + ‖T (x, y)‖ ^ 2) := by gcongr; exact le_max_left _ _
        _ ≤ max C 0 * (‖ι (x, y)‖ + ‖T (x, y)‖) ^ 2 := by
          gcongr; nlinarith [norm_nonneg (ι (x, y)), norm_nonneg (T (x, y))]
        _ ≤ (max C 0 + 1) ^ 2 * (‖ι (x, y)‖ + ‖T (x, y)‖) ^ 2 := by
          gcongr; nlinarith [le_max_right C 0]
    have h := (hC x hx y hy).trans hsq
    rw [Prod.norm_mk, max_le_iff]
    constructor <;>
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow]
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  rw [hs.mem_graph_iff_of_norm_le (ι := ι) (fun p ↦ hT p.1 p.2)
    (Submodule.span_le.2 fun z hz ↦ ?_) (hD₀.prod hD₁) hb]
  · exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨x, y, hp⟩ ↦ ⟨(x, y), hp⟩⟩
  · obtain ⟨x, y, rfl⟩ := hsι z hz
    exact ⟨(x, y), rfl⟩

end GraphNorm

end LinearPMap.HasCore
