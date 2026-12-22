/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.GraphProjection
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.GraphSpace

/-!
# The composition domain as a graph core

For a closed operator `T` between real or complex Hilbert spaces,
the natural domain of `T†T` is dense in the graph space of `T` and is a core for `T`.
In particular the natural square domain of a self-adjoint operator is a core.
The proof uses only the adjoint domain and also applies when the original domain is not dense.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012),
  §1.1, for the graph scalar product.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Chapter 5, for `T†T`.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The natural composition domain of `T†T` is dense in the graph Hilbert space of `T`. -/
theorem denseRange_toGraphSpace_adjointComp_domain (T : E →ₗ.[𝕜] F) (hT : T.IsClosed) :
    DenseRange (fun x : T.adjointComp.domain ↦
      T.toGraphSpace ⟨x, T.adjointComp_domain_le x.property⟩) := by
  let : CompleteSpace T.graphSpace := hT.completeSpace_graphSpace
  let J : T.adjointComp.domain →ₗ[𝕜] T.graphSpace :=
    T.toGraphSpace.toLinearMap.comp (Submodule.inclusion T.adjointComp_domain_le)
  -- DenseRange is density of the function range; the linear-map range has that same carrier.
  change Dense (J.range : Set T.graphSpace)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  let u : T.domain := T.toGraphSpace.symm g
  have hgu : g = T.toGraphSpace u := (T.toGraphSpace.apply_symm_apply g).symm
  obtain ⟨z, hz⟩ := LinearPMap.IsClosed.exists_inner_sub_eq_inner_map hT (u : E)
  have hzT : T z ∈ T.adjoint.domain :=
    mem_adjoint_domain_of_exists _ ⟨(u : E) - (z : E), hz⟩
  let x : T.adjointComp.domain := ⟨z, mem_adjointComp_domain.mpr ⟨z.property, hzT⟩⟩
  have hinner : ⟪J x, g⟫_𝕜 = 0 := hg (J x) (LinearMap.mem_range_self J x)
  have hJ (y : T.adjointComp.domain) :
      J y = T.toGraphSpace ⟨y, T.adjointComp_domain_le y.property⟩ := rfl
  rw [hJ] at hinner
  rw [hgu, T.inner_toGraphSpace] at hinner
  have hxz : (⟨x, T.adjointComp_domain_le x.property⟩ : T.domain) = z :=
    Subtype.ext rfl
  rw [hxz] at hinner
  rw [← hz u, inner_sub_left] at hinner
  have hu : u = 0 := Subtype.ext (inner_self_eq_zero.mp (by linear_combination hinner))
  rw [hgu, hu]
  exact _root_.map_zero T.toGraphSpace

/-- The natural domain of `T†T` is a graph core of a closed operator `T`. -/
theorem IsClosed.hasCore_adjointComp_domain {T : E →ₗ.[𝕜] F} (hT : T.IsClosed) :
    T.HasCore T.adjointComp.domain :=
  hT.hasCore_of_denseRange_toGraphSpace T.adjointComp_domain_le
    (T.denseRange_toGraphSpace_adjointComp_domain hT)

/-- The natural square domain of a self-adjoint operator is a graph core of that operator. -/
theorem _root_.IsSelfAdjoint.hasCore_adjointComp_domain {T : E →ₗ.[𝕜] E}
    (hT : IsSelfAdjoint T) : T.HasCore T.adjointComp.domain :=
  hT.isClosed.hasCore_adjointComp_domain

end LinearPMap
