/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Bound
public import TauCeti.Analysis.Normed.Operator.LinearPMap.Core

/-!
# Relative bounds on graph-dense restrictions and cores

A submodule `D` may satisfy that the graph
of `A` lies in the closure of the graph of its restriction to `D`, without `A` being closed.
If the graph of `B` is closed, its target is complete,
and `B` has a bundled relative bound with respect to `A.domRestrict D`, the bound holds
on the entire original domain
of `A`, which is then contained in `B.domain`
(`LinearPMap.isRelativelyBounded_of_graph_subset_closure`). The constants may have either
sign; only ring modules over seminormed groups are required, without continuous scalar
multiplication, completeness of the source or first target, or closedness of `A`.
`LinearPMap.HasCore.isRelativelyBounded_of_domRestrict` gives the corresponding core statement.

Suppose that `T` is closed and relatively bounded with respect to `A`, a core
`C` of `T` lies in the domain of `A`, and `D` is a core of `A`. Then `D` is a core of `T`
(`LinearPMap.HasCore.transfer_of_isRelativelyBounded`). The target spaces of `A` and `T` need
not agree. Approximation from `D` first recovers the graph over `C`; taking its closure then
recovers the whole graph of `T`. The seminormed groups are modules over a commutative ring with
continuous scalar multiplication. No density, completeness, norm separation or inner product
assumption is needed, and the scalar ring need not be a normed field.

As a special case, let `V` be relatively bounded with respect to a partial linear map `A`
between seminormed modules:
`dom A ⊆ dom V` and `‖V x‖ ≤ a ‖x‖ + b ‖A x‖` on `dom A`. If `S` is a core of `A` and `A + V`
is closed, then `S` is a core of `A + V`
(`LinearPMap.HasCore.add_of_isRelativelyBounded`). No condition on the constants is needed: if
`x_n ∈ S` converge to `x ∈ dom A` with `A x_n → A x`, the relative bound applied to `x_n - x`
gives `V x_n → V x`, so `(A + V) x_n → (A + V) x`.

By the Kato–Rellich theorem (`IsSelfAdjoint.add_of_isRelativelyBounded`) this applies to a
self-adjoint `A` and a symmetric `V` with relative bound `b < 1`, and in particular to a bounded
self-adjoint `V` (`ContinuousLinearMap.isRelativelyBounded_toPMap`): every core of `A` is a core
of `A + V`.

## Main results

* `LinearPMap.isRelativelyBounded_of_graph_subset_closure`: extend a bound from a graph-dense
  restriction to the original domain.
* `LinearPMap.HasCore.isRelativelyBounded_of_domRestrict`: extend a bound from a core.
* `LinearPMap.HasCore.transfer_of_isRelativelyBounded`: transfer a core through a graph bound.
* `LinearPMap.HasCore.add_of_isRelativelyBounded`: cores of `A` are cores of a closed `A + V`.
* `LinearPMap.HasCore.vadd_of_isClosed`: the same for a bounded perturbation written `T +ᵥ A`.
-/

public section

open Filter Topology

namespace LinearPMap

section GraphDensity

variable {R E F : Type*} [Ring R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  {A : E →ₗ.[R] F} {a b : ℝ}

/-- A relative bound on a graph-dense restriction extends to the entire original domain
when the second graph is closed and its target is complete. Constants may have either sign. -/
theorem isRelativelyBounded_of_graph_subset_closure (A : E →ₗ.[R] F)
    {G : Type*} [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]
    {B : E →ₗ.[R] G} {D : Submodule R E}
    (hD : (A.graph : Set (E × F)) ⊆
      _root_.closure ((A.domRestrict D).graph : Set (E × F)))
    (hB : _root_.IsClosed (B.graph : Set (E × G)))
    (hbound : B.IsRelativelyBounded (A.domRestrict D) a b) :
    B.IsRelativelyBounded A a b := by
  have hadmit (x : A.domain) : ∃ hx : (x : E) ∈ B.domain,
      ‖B ⟨x, hx⟩‖ ≤ a * ‖(x : E)‖ + b * ‖A x‖ := by
    let T := A.domRestrict D
    let f : T.domain → E × F := fun s ↦ ((s : E), T s)
    have hg : (T.graph : Set (E × F)) = Set.range f :=
      Set.ext fun p ↦ T.mem_graph_iff'.trans Set.mem_range.symm
    have hp : ((x : E), A x) ∈ _root_.closure (Set.range f) := by
      rw [← hg]
      exact hD (A.mem_graph x)
    let M := Filter.comap f (𝓝 ((x : E), A x))
    have : NeBot M := comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 hp)
    have hlim : Tendsto f M (𝓝 ((x : E), A x)) := tendsto_comap
    have hfst := hlim.fst_nhds
    have hsnd := hlim.snd_nhds
    have hE := tendsto_uniformity_iff_dist_tendsto_zero.mp
      (cauchy_map_iff'.mp hfst.cauchy_map)
    have hF := tendsto_uniformity_iff_dist_tendsto_zero.mp
      (cauchy_map_iff'.mp hsnd.cauchy_map)
    have hC : Cauchy (Filter.map (fun s : T.domain ↦ B ⟨s, hbound.domain_le s.property⟩) M) := by
      apply cauchy_map_iff'.mpr
      apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun p ↦ by simpa only [dist_eq_norm] using hbound.norm_sub_apply_le p.1 p.2)
        (by simpa only [dist_eq_norm, mul_zero, add_zero] using
          (hE.const_mul a).add (hF.const_mul b))
    obtain ⟨hx, hy⟩ := A.exists_mem_domain_tendsto_of_graph_subset_closure
      hbound.domain_le hD hB x hC
    have hR : Tendsto (fun s : T.domain ↦ a * ‖(s : E)‖ + b * ‖T s‖) M
        (𝓝 (a * ‖(x : E)‖ + b * ‖A x‖)) :=
      (hfst.norm.const_mul a).add (hsnd.norm.const_mul b)
    exact ⟨hx, le_of_tendsto_of_tendsto' hy.norm hR hbound.norm_apply_le⟩
  refine ⟨fun x hx ↦ (hadmit ⟨x, hx⟩).fst, fun x ↦ ?_⟩
  exact (hadmit x).snd

end GraphDensity

variable {R E F : Type*} [CommRing R] [TopologicalSpace R]
  [SeminormedAddCommGroup E] [Module R E] [ContinuousSMul R E]
  [SeminormedAddCommGroup F] [Module R F] [ContinuousSMul R F]
  {A V : E →ₗ.[R] F} {a b : ℝ}

/-- A bundled relative bound on the restriction to a core of the first map extends
to the entire original domain when the second
operator is closed and its target is complete. The constants need not be nonnegative. -/
theorem HasCore.isRelativelyBounded_of_domRestrict
    {G : Type*} [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]
    {B : E →ₗ.[R] G} {D : Submodule R E} (hD : A.HasCore D)
    (hB : B.IsClosed) (hbound : B.IsRelativelyBounded (A.domRestrict D) a b) :
    B.IsRelativelyBounded A a b :=
  A.isRelativelyBounded_of_graph_subset_closure
    (hD.graph_subset_of_isClosed isClosed_closure subset_closure) hB
    hbound

/-- **Transfer through a graph bound.** If `T` is closed and `A`-bounded, a core of `T` lies in
the domain of `A`, and `D` is a core of `A`, then `D` is a core of `T`. -/
theorem HasCore.transfer_of_isRelativelyBounded
    {G : Type*} [SeminormedAddCommGroup G] [Module R G] [ContinuousSMul R G]
    {T : E →ₗ.[R] G} {C D : Submodule R E}
    (hD : A.HasCore D) (hC : T.HasCore C) (hCA : C ≤ A.domain)
    (hAT : T.IsRelativelyBounded A a b) (hT : T.IsClosed) : T.HasCore D := by
  refine (hT.hasCore_iff_graph_subset_closure (hD.le_domain.trans hAT.domain_le)).2 ?_
  refine hC.graph_subset_of_isClosed isClosed_closure ?_
  intro p hp
  obtain ⟨x, hx₁, hx₂⟩ := (T.domRestrict C).mem_graph_iff.1 hp
  obtain rfl : p = ((x : E), (T.domRestrict C) x) := Prod.ext hx₁.symm hx₂.symm
  have hleC : (T.domRestrict C).domain ≤ C := domRestrict_domain_le T C
  let xA : A.domain := ⟨x, hCA (hleC x.property)⟩
  obtain ⟨z, hzD, hfst, hsnd⟩ := hD.exists_seq_tendsto xA
  have hTlim := hAT.tendsto_apply hfst hsnd
  have hxT : (T.domRestrict C) x = T ⟨xA, hAT.domain_le xA.property⟩ :=
    domRestrict_apply rfl
  rw [hxT]
  refine mem_closure_of_tendsto (hfst.prodMk_nhds hTlim) (.of_forall fun n ↦ ?_)
  have hzT : (z n : E) ∈ (T.domRestrict D).domain := by
    rw [domRestrict_domain, Submodule.mem_inf]
    exact ⟨hzD n, hAT.domain_le (z n).property⟩
  exact ((T.domRestrict D).exists_apply_eq_iff_mem_graph).1
    ⟨hzT, domRestrict_apply rfl⟩

/-- **Cores survive relatively bounded perturbations.** If `V` is relatively bounded with respect
to `A`, `S` is a core of `A` and `A + V` is closed, then `S` is a core of `A + V`. -/
theorem HasCore.add_of_isRelativelyBounded {S : Submodule R E} (hS : A.HasCore S)
    (hAV : V.IsRelativelyBounded A a b) (hT : (A + V).IsClosed) : (A + V).HasCore S := by
  have hA : A.IsRelativelyBounded A 0 1 := ⟨le_rfl, fun x ↦ by simp⟩
  have hcore : (A + V).HasCore A.domain := by
    simpa only [hT.closure_eq, hAV.domain_add] using (A + V).closureHasCore
  exact hS.transfer_of_isRelativelyBounded hcore le_rfl (hA.add hAV) hT

section Bounded

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {A : E →ₗ.[𝕜] F}

/-- **Cores survive bounded perturbations.** If `T` is a bounded operator, `S` is a core of `A`
and `T +ᵥ A` is closed, then `S` is a core of `T +ᵥ A`. -/
theorem HasCore.vadd_of_isClosed {S : Submodule 𝕜 E} (hS : A.HasCore S) (T : E →L[𝕜] F)
    (hT : ((T : E →ₗ[𝕜] F) +ᵥ A).IsClosed) : ((T : E →ₗ[𝕜] F) +ᵥ A).HasCore S := by
  rw [vadd_eq_add_toPMap_top] at hT ⊢
  exact hS.add_of_isRelativelyBounded (T.isRelativelyBounded_toPMap le_top) hT

end Bounded

end LinearPMap
