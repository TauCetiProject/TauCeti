/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HermitianDilation
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Projecting a graph core of a Hermitian dilation

A graph core of the closed operator sending `(x,y)` to `(T† y,T x)` projects onto a
graph core of `T`. This lets one pass from a core of a graded operator to one of
its even-to-odd block without assuming the core is invariant under the grading.
-/

public section

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {T : E →ₗ.[𝕜] F}

/-- Projection onto the first summand carries a core of the closed Hermitian dilation
to a core of the original operator. -/
theorem HasCore.fst_of_hermitianDilation {S : Submodule 𝕜 (WithLp 2 (E × F))}
    (hS : T.hermitianDilation.HasCore S) (hD : T.hermitianDilation.IsClosed) :
    T.HasCore (S.map (WithLp.fstₗ 2 𝕜 E F)) := by
  let ι : E × F → WithLp 2 (E × F) × WithLp 2 (E × F) :=
    fun p ↦ (WithLp.toLp 2 (p.1, 0), WithLp.toLp 2 (0, p.2))
  have hι : Continuous ι :=
    ((WithLp.prod_continuous_toLp 2 E F).comp (by fun_prop)).prodMk
      ((WithLp.prod_continuous_toLp 2 E F).comp (by fun_prop))
  have hgraph : (T.graph : Set (E × F)) = ι ⁻¹' T.hermitianDilation.graph := by
    ext p
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_graph_hermitianDilation_iff]
    simp [ι]
  have hT : T.IsClosed := by
    rw [LinearPMap.IsClosed, hgraph]
    exact hD.preimage hι
  have hle : S.map (WithLp.fstₗ 2 𝕜 E F) ≤ T.domain := by
    rintro _ ⟨u, hu, rfl⟩
    exact (mem_hermitianDilation_domain.mp (hS.le_domain hu)).1
  refine (hT.hasCore_iff_graph_subset_closure hle).mpr ?_
  let π : WithLp 2 (E × F) × WithLp 2 (E × F) → E × F := fun p ↦ (p.1.fst, p.2.snd)
  have hπ : Continuous π := by unfold π; fun_prop
  intro p hp
  have hm : ι p ∈ T.hermitianDilation.graph := by rwa [hgraph] at hp
  refine hS.graph_subset_of_isClosed (isClosed_closure.preimage hπ) ?_ hm
  intro z hz
  have hz' := le_graph_of_le domRestrict_le hz
  have hx := (mem_graph_hermitianDilation_iff.mp hz').1
  have hs : z.1.fst ∈ S.map (WithLp.fstₗ 2 𝕜 E F) :=
    ⟨z.1, (mem_domain_of_mem_graph hz).1, rfl⟩
  obtain ⟨x, hxe, hTx⟩ := (mem_graph_iff T).mp hx
  exact subset_closure ((mem_graph_iff _).mpr
    ⟨⟨z.1.fst, hs, mem_domain_of_mem_graph hx⟩, rfl, (domRestrict_apply hxe.symm).trans hTx⟩)

end LinearPMap
