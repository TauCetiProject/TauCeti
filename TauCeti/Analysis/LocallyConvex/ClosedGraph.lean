/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.Analysis.LocallyConvex.Barrel
import TauCeti.Topology.Algebra.OpenMapping.Complete

/-!
# The closed graph theorem for barrelled spaces

A linear map with closed graph from a barrelled space `E` to a Fréchet space `F` is continuous
(`LinearMap.continuous_of_isClosed_graph_of_barrelledSpace`). In contrast with the closed graph
theorem for F-spaces (`LinearMap.continuous_of_isClosed_graph_of_hasZeroSequenceOfUnits`) the source
need be neither metrizable nor complete, so the theorem applies to spaces of test functions and to
spaces of distributions. The price is that the target is locally convex.

For the proof let `G ⊆ E × F` be the graph of `f`. Since `(x, y) - (0, y - f x)` lies in `G`, the
map `j : F → (E × F) ⧸ G`, `y ↦ [(0, y)]`, is a continuous linear bijection onto a Hausdorff space.
If `U` is a neighbourhood of `0` in `F`, then the closure of `f ⁻¹' U` is a neighbourhood of `0`
(`LinearMap.closure_preimage_mem_nhds_zero_of_barrelledSpace`), and this makes the closure of
`j '' U` a neighbourhood of `0`.
As `F` is complete and first countable, `j` is then open
(`TauCeti.isOpenMap_of_closure_image_mem_nhds`). So `f` is continuous, because
`j (f x) = -[(x, 0)]` is continuous in `x`.

## Main results

* `LinearMap.continuous_of_isClosed_graph_of_barrelledSpace`: the closed graph theorem.
* `LinearMap.continuous_of_injective_comp_of_barrelledSpace`: a linear map from a barrelled space to
  a Fréchet space is continuous as soon as its composite with one injective continuous map into a
  Hausdorff space is.

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Chapter IV, §8 (the open mapping and
  closed graph theorems).
* A. P. Robertson, W. Robertson, *Topological Vector Spaces*, Chapter VI.
-/

public section

open Filter Set Topology
open scoped ComplexOrder

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F]
  [LocallyConvexSpace 𝕜 F]

namespace LinearMap

variable [CompleteSpace F] [(𝓝 (0 : F)).IsCountablyGenerated]

/-- **The closed graph theorem for barrelled spaces.** A linear map with closed graph from a
barrelled space over `ℝ` or `ℂ` to a complete first countable locally convex space, for instance a
Fréchet space, is continuous. -/
theorem continuous_of_isClosed_graph_of_barrelledSpace (f : E →ₗ[𝕜] F)
    (hf : IsClosed (f.graph : Set (E × F))) : Continuous f := by
  -- So the quotient by the graph is Hausdorff (`Submodule.t3_quotient_of_isClosed`).
  have : IsClosed (f.graph : Set (E × F)) := hf
  -- The map `y ↦ [(0, y)]` is a continuous linear injection of `F` into the quotient by the graph.
  let j : F →L[𝕜] (E × F) ⧸ f.graph := f.graph.mkQL ∘L ContinuousLinearMap.inr 𝕜 E F
  have hj (x : E) (y : F) : f.graph.mkQ (x, y) = j (y - f x) := by
    refine (Submodule.Quotient.eq _).2 ?_
    simp [LinearMap.mem_graph_iff]
  have hinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun y hy ↦ ?_
    have := (Submodule.Quotient.mk_eq_zero _).1 hy
    simpa [LinearMap.mem_graph_iff] using this
  have hopen : IsOpenMap j := by
    refine TauCeti.isOpenMap_of_closure_image_mem_nhds j j.continuous.continuousAt fun U hU ↦ ?_
    -- For `V - V ⊆ U` the closure of `j '' U` contains the image of `closure (f ⁻¹' V) ×ˢ V`.
    obtain ⟨V, hV, hVU⟩ := exists_nhds_half_neg hU
    have hq : IsOpenMap f.graph.mkQ := f.graph.isOpenMap_mkQ
    have hprod : closure (f ⁻¹' V) ×ˢ V ∈ 𝓝 (0 : E × F) :=
      prod_mem_nhds (f.closure_preimage_mem_nhds_zero_of_barrelledSpace hV) hV
    refine mem_of_superset (by simpa using hq.image_mem_nhds hprod) ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hc : Continuous fun x : E ↦ f.graph.mkQ (x, y) :=
      f.graph.mkQL.continuous.comp (by fun_prop)
    refine map_mem_closure (f := fun x : E ↦ f.graph.mkQ (x, y)) hc hx fun z hz ↦ ?_
    exact ⟨y - f z, hVU y hy _ hz, (hj z y).symm⟩
  have hcomp : Continuous (j ∘ f) := by
    have : j ∘ f = fun x ↦ -f.graph.mkQL (x, 0) := by
      funext x
      have := hj x 0
      simp only [zero_sub, map_neg] at this
      exact (neg_eq_iff_eq_neg.2 this).symm
    rw [this]
    fun_prop
  exact (IsOpenEmbedding.of_continuous_injective_isOpenMap j.continuous hinj hopen
    ).isInducing.continuous_iff.2 hcomp

/-- **Continuity through an injective continuous map.** Let `e` be a linear map from a barrelled
space `E` over `ℝ` or `ℂ` to a complete first countable locally convex space `F`, for instance a
Fréchet space, and let `g` be an injective continuous map from `F` to a Hausdorff space. If `g ∘ e`
is continuous, then `e` is continuous. -/
theorem continuous_of_injective_comp_of_barrelledSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    (e : E →ₗ[𝕜] F) {g : F → X} (hg : Continuous g) (hg_inj : Function.Injective g)
    (h : Continuous (g ∘ e)) : Continuous e := by
  refine e.continuous_of_isClosed_graph_of_barrelledSpace ?_
  have : (e.graph : Set (E × F)) = {q | g q.2 = (g ∘ e) q.1} := by
    ext q
    simp [LinearMap.mem_graph_iff, hg_inj.eq_iff]
  rw [this]
  exact isClosed_eq (hg.comp continuous_snd) (h.comp continuous_fst)

end LinearMap
