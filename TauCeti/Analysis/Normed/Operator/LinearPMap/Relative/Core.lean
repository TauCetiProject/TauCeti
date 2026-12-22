/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Bound
public import TauCeti.LinearAlgebra.LinearPMap.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Cores under relatively bounded perturbations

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

* `LinearPMap.HasCore.transfer_of_isRelativelyBounded`: transfer a core through a graph bound.
* `LinearPMap.HasCore.add_of_isRelativelyBounded`: cores of `A` are cores of a closed `A + V`.
* `LinearPMap.HasCore.vadd_of_isClosed`: the same for a bounded perturbation written `T +ᵥ A`.
-/

public section

open Filter Topology

namespace LinearPMap

variable {R E F : Type*} [CommRing R] [TopologicalSpace R]
  [SeminormedAddCommGroup E] [Module R E] [ContinuousSMul R E]
  [SeminormedAddCommGroup F] [Module R F] [ContinuousSMul R F]
  {A V : E →ₗ.[R] F} {a b : ℝ}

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
