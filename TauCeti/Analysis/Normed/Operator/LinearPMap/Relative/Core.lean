/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Bound
public import TauCeti.LinearAlgebra.LinearPMap.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Relative bounds on graph-dense restrictions and cores

A submodule `D` contained in both `A.domain` and `B.domain` may satisfy that the graph
of `A` lies in the closure of the graph of its restriction to `D`, without `A` being closed.
If the graph of `B` is closed, its target is complete,
and `‖B x‖ ≤ a * ‖x‖ + b * ‖A x‖` on `D`, the bound holds on the entire original domain
of `A`, which is then contained in `B.domain`
(`LinearPMap.isRelativelyBounded_of_graph_subset_closure`). The constants may have either
sign; only ring modules over seminormed groups are required, without continuous scalar
multiplication, completeness of the source or first target, or closedness of `A`.
`LinearPMap.HasCore.isRelativelyBounded_of_le` gives the corresponding core statement.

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
* `LinearPMap.HasCore.isRelativelyBounded_of_le`: extend a bound from a core.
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

private theorem cauchySeq_apply_of_core_bound
    {G : Type*} [SeminormedAddCommGroup G] [Module R G]
    {B : E →ₗ.[R] G} {D : Submodule R E} (hBD : D ≤ B.domain)
    (hbound : ∀ (u : A.domain) (hu : (u : E) ∈ D),
      ‖B ⟨u, hBD hu⟩‖ ≤ a * ‖(u : E)‖ + b * ‖A u‖)
    (z : ℕ → A.domain) (hzD : ∀ n, (z n : E) ∈ D)
    (hfst : CauchySeq (fun n ↦ (z n : E))) (hsnd : CauchySeq (fun n ↦ A (z n))) :
    CauchySeq (fun n ↦ B ⟨z n, hBD (hzD n)⟩) := by
  obtain ⟨c, hc0, hc, hclim⟩ := cauchySeq_iff_le_tendsto_0.mp hfst
  obtain ⟨d, hd0, hd, hdlim⟩ := cauchySeq_iff_le_tendsto_0.mp hsnd
  refine cauchySeq_iff_le_tendsto_0.mpr ⟨fun n ↦ |a| * c n + |b| * d n,
    fun n ↦ add_nonneg (mul_nonneg (abs_nonneg a) (hc0 n))
      (mul_nonneg (abs_nonneg b) (hd0 n)), ?_, ?_⟩
  · intro n m N hn hm
    have hdiff := hbound (z n - z m) (D.sub_mem (hzD n) (hzD m))
    have hBdiff : dist (B ⟨z n, hBD (hzD n)⟩) (B ⟨z m, hBD (hzD m)⟩) =
        ‖B ⟨z n - z m, hBD (D.sub_mem (hzD n) (hzD m))⟩‖ := by
      rw [dist_eq_norm, ← B.map_sub]
      rfl
    rw [hBdiff]
    calc
      _ ≤ a * ‖((z n - z m : A.domain) : E)‖ + b * ‖A (z n - z m)‖ := hdiff
      _ = a * dist (z n : E) (z m : E) + b * dist (A (z n)) (A (z m)) := by
        rw [Submodule.coe_sub, A.map_sub, dist_eq_norm, dist_eq_norm]
      _ ≤ |a| * dist (z n : E) (z m : E) + |b| * dist (A (z n)) (A (z m)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_abs_self a) dist_nonneg)
          (mul_le_mul_of_nonneg_right (le_abs_self b) dist_nonneg)
      _ ≤ |a| * c N + |b| * d N := by
        gcongr
        · exact hc n m N hn hm
        · exact hd n m N hn hm
  · simpa using (hclim.const_mul |a|).add (hdlim.const_mul |b|)

/-- A relative bound on a graph-dense restriction extends to the entire original domain
when the second graph is closed and its target is complete. Constants may have either sign. -/
theorem isRelativelyBounded_of_graph_subset_closure
    {G : Type*} [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]
    {B : E →ₗ.[R] G} {D : Submodule R E} (hDA : D ≤ A.domain) (hBD : D ≤ B.domain)
    (hD : (A.graph : Set (E × F)) ⊆
      _root_.closure ((A.domRestrict D).graph : Set (E × F)))
    (hB : _root_.IsClosed (B.graph : Set (E × G)))
    (hbound : ∀ u : D,
      ‖B ⟨u, hBD u.property⟩‖ ≤ a * ‖(u : E)‖ + b * ‖A ⟨u, hDA u.property⟩‖) :
    B.IsRelativelyBounded A a b := by
  have hadmit (x : A.domain) : ∃ hx : (x : E) ∈ B.domain,
      ‖B ⟨x, hx⟩‖ ≤ a * ‖(x : E)‖ + b * ‖A x‖ := by
    obtain ⟨z, hzD, hfst, hsnd⟩ := exists_seq_tendsto_of_graph_subset_closure hD x
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_apply_of_core_bound hBD (fun u hu ↦ hbound ⟨u, hu⟩)
        z hzD hfst.cauchySeq hsnd.cauchySeq)
    have hmem := hB.mem_of_tendsto (hfst.prodMk_nhds hy)
      (.of_forall fun n ↦ B.mem_graph ⟨z n, hBD (hzD n)⟩)
    have hx := mem_domain_of_mem_graph hmem
    have hvalue : B ⟨x, hx⟩ = y := ((image_iff _).2 hmem).symm
    have hlim : Tendsto (fun n ↦ a * ‖(z n : E)‖ + b * ‖A (z n)‖) atTop
        (𝓝 (a * ‖(x : E)‖ + b * ‖A x‖)) :=
      (hfst.norm.const_mul a).add (hsnd.norm.const_mul b)
    refine ⟨hx, ?_⟩
    rw [hvalue]
    exact le_of_tendsto_of_tendsto' hy.norm hlim (fun n ↦ hbound ⟨z n, hzD n⟩)
  refine ⟨fun x hx ↦ (hadmit ⟨x, hx⟩).choose, fun x ↦ ?_⟩
  exact (hadmit x).choose_spec

end GraphDensity

variable {R E F : Type*} [CommRing R] [TopologicalSpace R]
  [SeminormedAddCommGroup E] [Module R E] [ContinuousSMul R E]
  [SeminormedAddCommGroup F] [Module R F] [ContinuousSMul R F]
  {A V : E →ₗ.[R] F} {a b : ℝ}

/-- A relative bound on a core extends to the entire original domain when the second
operator is closed and its target is complete. The constants need not be nonnegative. -/
theorem HasCore.isRelativelyBounded_of_le
    {G : Type*} [SeminormedAddCommGroup G] [Module R G] [CompleteSpace G]
    {B : E →ₗ.[R] G} {D : Submodule R E} (hD : A.HasCore D)
    (hBD : D ≤ B.domain) (hB : B.IsClosed)
    (hbound : ∀ (u : A.domain) (hu : (u : E) ∈ D),
      ‖B ⟨u, hBD hu⟩‖ ≤ a * ‖(u : E)‖ + b * ‖A u‖) :
    B.IsRelativelyBounded A a b :=
  isRelativelyBounded_of_graph_subset_closure hD.le_domain hBD
    (hD.graph_subset_of_isClosed isClosed_closure subset_closure) hB
    (fun u ↦ hbound ⟨u, hD.le_domain u.property⟩ u.property)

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
  let xA : A.domain := ⟨x, hCA x.property.1⟩
  obtain ⟨z, hzD, hfst, hsnd⟩ := hD.exists_seq_tendsto xA
  have hTlim := hAT.tendsto_apply hfst hsnd
  have hxT : (T.domRestrict C) x = T ⟨xA, hAT.domain_le xA.property⟩ :=
    domRestrict_apply rfl
  rw [hxT]
  refine mem_closure_of_tendsto (hfst.prodMk_nhds hTlim) (.of_forall fun n ↦ ?_)
  exact (T.domRestrict D).mem_graph_iff.2
    ⟨⟨z n, hzD n, hAT.domain_le (z n).property⟩, rfl, domRestrict_apply rfl⟩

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
