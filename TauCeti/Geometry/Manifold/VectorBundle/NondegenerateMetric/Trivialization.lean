/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Trivialization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# A nondegenerate metric read in trivializations and charts of the atlas

`NondegenerateMetric/Basic.lean` reads a nondegenerate metric in the preferred trivialization and
in the preferred chart at a point (`inCoordinates`, `chartMetric`). This file reads it in an
arbitrary trivialization of the tangent bundle and in an arbitrary chart of the atlas, relates two
such readings by the coordinate change, and proves that they are as regular as the metric. This is
what is needed to show that a condition on the coefficients of a metric does not depend on charts.

## Main definitions and results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.inTrivialization`: the metric read in a
  trivialization of the tangent bundle; `inTrivialization_eq_bilinearComp` is its change under a
  change of trivialization.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.atlasChartMetric`: the metric read in a chart of
  the atlas.
* `contMDiffAt_inTrivialization_of_le` and `contMDiffAt_inCoordinates_of_le`: a metric of class
  `C^k` read in a trivialization is of class `C^n` for every `n ≤ k` with `n ≤ ∞`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {x : M}

/-- The metric `g` at `y`, read in a trivialization `t` of the tangent bundle: the continuous
bilinear form `(v, w) ↦ g y (t⁻¹ v) (t⁻¹ w)` on the model space. It is meaningful for `y` in the
base set of `t`. -/
def inTrivialization (t : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
    [t.IsLinear ℝ] (y : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  (((t.symmL ℝ y).precomp ℝ).comp (g y)).comp (t.symmL ℝ y)

variable (t : Trivialization E (TotalSpace.proj : TangentBundle I M → M))

@[simp]
theorem inTrivialization_apply [t.IsLinear ℝ] (y : M) (v w : E) :
    g.inTrivialization t y v w = g y (t.symmL ℝ y v) (t.symmL ℝ y w) :=
  (rfl)

/-- Lowering the regularity of a metric does not change it as read in a trivialization. -/
@[simp]
theorem inTrivialization_ofLE [t.IsLinear ℝ] {l : ℕ∞ω} (hlk : l ≤ k) :
    (g.ofLE hlk).inTrivialization t = g.inTrivialization t := by
  ext y v w
  simp only [inTrivialization_apply, ofLE_apply]

/-- Lowering the regularity of a metric does not change it as read in the preferred trivialization
at a point. -/
@[simp]
theorem inCoordinates_ofLE {l : ℕ∞ω} (hlk : l ≤ k) (a : M) :
    (g.ofLE hlk).inCoordinates a = g.inCoordinates a := by
  funext y
  simp only [inCoordinates_eq_tangentBilinFormInCoordinates, ofLE_apply]

/-- In the preferred trivialization at `a`, on its base set, `inTrivialization` is
`inCoordinates`. -/
theorem inTrivialization_trivializationAt {a y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) :
    g.inTrivialization (trivializationAt E (TangentSpace I) a) y = g.inCoordinates a y := by
  ext v w
  rw [inTrivialization_apply, inCoordinates_apply g a hy, Trivialization.symmL_apply _ hy,
    Trivialization.symmL_apply _ hy]

/-- The metric read in `t'` is the congruence of the metric read in `t` by the coordinate change
from `t'` to `t`. -/
theorem inTrivialization_eq_bilinearComp (t' : Trivialization E
    (TotalSpace.proj : TangentBundle I M → M)) [t.IsLinear ℝ] [t'.IsLinear ℝ] {y : M}
    (hy : y ∈ t'.baseSet ∩ t.baseSet) :
    g.inTrivialization t' y = (g.inTrivialization t y).bilinearComp
      (t'.coordChangeL ℝ t y : E →L[ℝ] E) (t'.coordChangeL ℝ t y : E →L[ℝ] E) := by
  ext v w
  simp only [inTrivialization_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe, t.symmL_coordChangeL ℝ t' hy]

/-- The metric `g` read in a chart `e` of the atlas: at a point `z` of the model space, the
bilinear form on `E` obtained by reading `g` at `(e.extend I).symm z` in the trivialization of the
tangent bundle given by `e`. It is meaningful on the target of `e.extend I`. For a preferred chart
it is `chartMetric`, see `atlasChartMetric_achart`. -/
def atlasChartMetric (e : atlas H M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  g.inTrivialization (tangentTrivialization I e) ((e.val.extend I).symm z)

theorem atlasChartMetric_def (e : atlas H M) (z : E) :
    g.atlasChartMetric e z =
      g.inTrivialization (tangentTrivialization I e) ((e.val.extend I).symm z) :=
  (rfl)

/-- In the preferred chart at `a`, `atlasChartMetric` is `chartMetric` on the chart target. -/
theorem atlasChartMetric_achart (a : M) {z : E} (hz : z ∈ (extChartAt I a).target) :
    g.atlasChartMetric (achart H a) z = g.chartMetric a z := by
  rw [atlasChartMetric_def, chartMetric_def]
  simp only [tangentTrivialization_achart]
  exact g.inTrivialization_trivializationAt (by simpa using (extChartAt I a).map_target hz)

/-- The metric, as a section of the bundle of bilinear forms read in the preferred trivialization of
that bundle at `a`, is `inCoordinates`. -/
theorem snd_trivializationAt_apply (a y : M) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) a ⟨y, g y⟩).2 =
      g.inCoordinates a y := by
  rw [hom_trivializationAt_apply, inCoordinates_eq_tangentBilinFormInCoordinates,
    tangentBilinFormInCoordinates_def]

/-- The metric read in a trivialization of the tangent-bundle atlas is of class `C^k` at the points
of its base set, for `k ≤ ∞`. -/
theorem contMDiffAt_inTrivialization [ENat.LEInfty k] [MemTrivializationAtlas t]
    (hx : x ∈ t.baseSet) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) k (g.inTrivialization t) x := by
  have hx' := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) k
      (fun y ↦ (t.coordChangeL ℝ (trivializationAt E (TangentSpace I) x) y : E →L[ℝ] E)) x :=
    contMDiffAt_coordChangeL hx hx'
  have hB := g.contMDiffAt_inCoordinates x hx'
  have hflip : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) k
      (fun y ↦ (t.coordChangeL ℝ (trivializationAt E (TangentSpace I) x) y : E →L[ℝ] E).precomp ℝ)
      x := hc.clm_precomp
  refine (hflip.clm_comp (hB.clm_comp hc)).congr_of_eventuallyEq ?_
  filter_upwards [t.open_baseSet.mem_nhds hx,
    (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx'] with y hy hy'
  rw [g.inTrivialization_eq_bilinearComp (trivializationAt E (TangentSpace I) x) t ⟨hy, hy'⟩,
    g.inTrivialization_trivializationAt hy']
  ext v w
  simp

/-- A metric of class `C^k`, read in a trivialization of the tangent-bundle atlas, is of class `C^n`
at the points of its base set, for every `n ≤ k` with `n ≤ ∞`. -/
theorem contMDiffAt_inTrivialization_of_le {n : ℕ∞ω} [ENat.LEInfty n] (hn : n ≤ k)
    [MemTrivializationAtlas t] (hx : x ∈ t.baseSet) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n (g.inTrivialization t) x := by
  rw [← g.inTrivialization_ofLE t hn]
  exact (g.ofLE hn).contMDiffAt_inTrivialization t hx

/-- A metric of class `C^k`, read in the preferred trivialization at `a`, is of class `C^n` at the
points of its base set, for every `n ≤ k` with `n ≤ ∞`. -/
theorem contMDiffAt_inCoordinates_of_le {n : ℕ∞ω} [ENat.LEInfty n] (hn : n ≤ k) (a : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) a).baseSet) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n (g.inCoordinates a) x := by
  rw [← g.inCoordinates_ofLE hn]
  exact (g.ofLE hn).contMDiffAt_inCoordinates a hx

end TauCeti.Manifold.ContMDiffNondegenerateMetric
