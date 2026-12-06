/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Where the derivative of a map into a manifold vanishes, read in a chart

Let `f : F → M` be a map from a normed space into a manifold. In an extended chart whose source
contains `f x`, the derivative of the coordinate expression `extChartAt I α ∘ f` is the manifold
derivative of `f` followed by the invertible derivative of the chart
(`ContinuousAt.fderiv_extChartAt_comp_apply`), so the two vanish on the same vectors
(`ContinuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff`). For a `Cⁿ` map the coordinate expression
is `Cⁿ` on the preimage of the chart source (`ContMDiff.contDiffOn_extChartAt_comp`), and that of
a map `Cⁿ` on a set mapped into the chart source is `Cⁿ` there
(`ContMDiffOn.contDiffOn_extChartAt_comp`). Hence, for a
`C¹` map, the points where the derivative does not vanish on a given vector form an open set
(`ContMDiff.isOpen_setOf_mfderiv_apply_ne_zero`): for a curve, the points of nonzero velocity; for
a map of the plane, the points where a partial derivative is nonzero.
-/

public section

open Set
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {f : F → M}

/-- **A derivative read in a chart vanishes exactly when the manifold derivative does.** In an
extended chart whose source contains `f x`, the derivative of the coordinate expression of `f`
vanishes on `v` exactly when the manifold derivative of `f` does. -/
theorem ContinuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff [IsManifold I 1 M] {x : F} {α : M}
    (hf : ContinuousAt f x) (hx : f x ∈ (extChartAt I α).source) (v : F) :
    fderiv 𝕜 (extChartAt I α ∘ f) x v = 0 ↔ mfderiv 𝓘(𝕜, F) I f x v = 0 := by
  rw [hf.fderiv_extChartAt_comp_apply hx]
  exact ⟨fun h ↦ (isInvertible_mfderiv_extChartAt hx).injective (h.trans (map_zero _).symm),
    fun h ↦ by rw [h]; exact map_zero _⟩

/-- **The coordinate expression of a map `Cⁿ` on a set is `Cⁿ` there.** If `f` is `Cⁿ` on `s` and
maps `s` into the source of the chart at `α`, its coordinate expression in that chart is `Cⁿ` on
`s`. -/
theorem ContMDiffOn.contDiffOn_extChartAt_comp {n : WithTop ℕ∞} [IsManifold I n M] {s : Set F}
    {α : M} (hf : ContMDiffOn 𝓘(𝕜, F) I n f s) (hs : MapsTo f s (extChartAt I α).source) :
    ContDiffOn 𝕜 n (extChartAt I α ∘ f) s :=
  contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_extChartAt (n := n)).comp hf
    fun y hy ↦ by rw [mem_preimage, ← extChartAt_source I]; exact hs hy

/-- **The coordinate expression of a `Cⁿ` map is `Cⁿ` on the preimage of the chart source.** -/
theorem ContMDiff.contDiffOn_extChartAt_comp {n : WithTop ℕ∞} [IsManifold I n M]
    (hf : ContMDiff 𝓘(𝕜, F) I n f) (α : M) :
    ContDiffOn 𝕜 n (extChartAt I α ∘ f) (f ⁻¹' (extChartAt I α).source) :=
  hf.contMDiffOn.contDiffOn_extChartAt_comp (mapsTo_preimage _ _)

/-- **The derivative of a `C¹` map is nonzero on a vector on an open set.** For a `C¹` map `f`
from a normed space into a manifold and a vector `v`, the points `x` with `df_x v ≠ 0` form an open
set. -/
theorem ContMDiff.isOpen_setOf_mfderiv_apply_ne_zero [IsManifold I 1 M]
    (hf : ContMDiff 𝓘(𝕜, F) I 1 f) (v : F) : IsOpen {x | mfderiv 𝓘(𝕜, F) I f x v ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  have hU : IsOpen (f ⁻¹' (extChartAt I (f x)).source) :=
    (isOpen_extChartAt_source (f x)).preimage hf.continuous
  have hxU : x ∈ f ⁻¹' (extChartAt I (f x)).source := mem_extChartAt_source (f x)
  -- In the chart at `f x`, the derivative of the coordinate expression is continuous near `x`.
  have hd : ContinuousAt (fun y ↦ fderiv 𝕜 (extChartAt I (f x) ∘ f) y v) x :=
    (((hf.contDiffOn_extChartAt_comp (f x)).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
      (hU.mem_nhds hxU)).clm_apply continuousAt_const
  filter_upwards [hd.eventually_ne
      ((hf.continuous.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff hxU v).not.2 hx),
    hU.mem_nhds hxU] with y hy hyU
  exact (hf.continuous.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff hyU v).not.1 hy
