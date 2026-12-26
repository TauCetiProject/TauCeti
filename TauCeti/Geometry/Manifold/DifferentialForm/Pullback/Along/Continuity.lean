/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Along
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Continuity and pullback of differential forms along a family of linear maps

Let `f : M → N` be a continuous map of manifolds, `ω` a continuous form on `N`, and
`Df x : T_xM →L[ℝ] T_{f x}N` a family of linear maps along `f`, of which no regularity is assumed.
The pullback `TauCeti.RoughForm.pullbackAlong f Df ω` is in general no more regular than `Df`. This
file contains what the continuity of `f` and `ω` gives.

* `TauCeti.IsSmoothForm.pullbackAlong_of_degree_zero`: in degree zero the pullback is continuous.
* `TauCeti.IsSmoothForm.continuousOn_inChartAt_comp`: in charts, the coefficient of `ω` at the image
  point, which is the first factor in `TauCeti.RoughForm.inChartAt_pullbackAlong`, is continuous.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M E' H' N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} {k : ℕ}

/-- **Degree zero.** The pullback of a continuous form of degree zero along a continuous map is
continuous, for every family `Df`. -/
theorem IsSmoothForm.pullbackAlong_of_degree_zero [IsManifold I 1 M] [IsManifold J 1 N]
    {ω : RoughForm J N F 0} (hω : IsSmoothForm J 0 ω) (hf : Continuous f) :
    IsSmoothForm I 0 (RoughForm.pullbackAlong f Df ω) := by
  have h : ω = RoughForm.ofFunction J fun y ↦ ω y 0 := by
    ext y v
    rw [RoughForm.ofFunction_apply, Subsingleton.elim v 0]
  rw [h, RoughForm.pullbackAlong_ofFunction, isSmoothForm_ofFunction_iff, contMDiff_zero_iff]
  exact (hω.continuous_apply continuous_id fun j ↦ j.elim0).comp hf

/-- The coefficient of `ω` read at the image point, `y ↦ ω.inChartAt y₀ (ψ (f (φ⁻¹ y)))`, is
continuous on the set where the charts `φ` at `x₀` and `ψ` at `y₀` are used. -/
theorem IsSmoothForm.continuousOn_inChartAt_comp [IsManifold J 1 N] {ω : RoughForm J N F k}
    (hω : IsSmoothForm J 0 ω) (hf : Continuous f) (x₀ : M) (y₀ : N) :
    ContinuousOn (fun y ↦ ω.inChartAt y₀ (extChartAt J y₀ (f ((extChartAt I x₀).symm y))))
      (chartPreimageDomain I J x₀ y₀ f) :=
  (hω.continuousOn_inChartAt y₀).comp
    ((continuousOn_extChartAt y₀).comp (hf.comp_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono fun _ hy ↦ (mem_chartPreimageDomain.1 hy).1))
        fun _ hy ↦ (mem_chartPreimageDomain.1 hy).2)
    fun _ hy ↦ (extChartAt J y₀).map_source (mem_chartPreimageDomain.1 hy).2

end TauCeti
