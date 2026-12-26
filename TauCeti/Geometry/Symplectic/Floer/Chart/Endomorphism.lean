/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Symplectic.Floer.Chart

/-!
# Families of almost complex structures which are smooth in charts are smooth sections

A family `J(z, x)` of almost complex structures on the tangent spaces of a manifold `M`, with `z` in
a normed space, enters Floer theory in two forms. Compactness and elliptic regularity read it in the
charts of `M` (`TauCeti.Floer.almostComplexInChartAt`), and the linearized Floer operator needs it
as a section `(z, x) ↦ J(z, x)` of the bundle of endomorphisms of the tangent spaces, whose
covariant derivatives it contains. A section that is `Cⁿ` jointly is `Cⁿ` in every chart
(`TauCeti.Floer.contDiffOn_almostComplexInChartAt`). This file proves the converse: a family which
is `Cⁿ` in the charts over an open set `U` of parameters is a `Cⁿ` section at the points of `U × M`
(`TauCeti.Floer.contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt`).
-/

public section

open Bundle Set
open scoped Manifold Topology

namespace TauCeti.Floer

variable {E G M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **A family of almost complex structures which is `Cⁿ` in the charts of `M` is a `Cⁿ` section**
of the bundle of endomorphisms of the tangent spaces, jointly in the parameter and the point, over
an open set `U` of parameters. It suffices to know this in the chart at the point considered. -/
theorem contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt {n : ℕ∞}
    {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set P} (hU : IsOpen U)
    {z : P} (hz : z ∈ U) {x : M}
    (hJ : ContDiffOn ℝ n (almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target)) :
    ContMDiffAt (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x) := by
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_snd, ?_⟩
  have hc : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) n
      (fun p : P × M ↦ (p.1, extChartAt I x p.2)) (z, x) :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt.of_le (by exact_mod_cast le_top)).comp (z, x) contMDiffAt_snd)
  have hmem : U ×ˢ (extChartAt I x).target ∈ 𝓝 (z, extChartAt I x x) :=
    prod_mem_nhds (hU.mem_nhds hz) (extChartAt_target_mem_nhds x)
  refine ((hJ.contDiffAt hmem).contMDiffAt.comp (z, x) hc).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := I) x)] with p hp
  -- The coordinates of the bundle at `x` are those in which `J` is read in the chart at `x`.
  ext v
  rw [Function.comp_apply, almostComplexInChartAt_apply, (extChartAt I x).left_inv hp,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']

end TauCeti.Floer
