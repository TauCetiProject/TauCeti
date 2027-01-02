/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.LipschitzGraph

/-!
# Lipschitz graphs in an almost complex manifold

Let `(M, J)` be an almost complex manifold without boundary. A subset `Z` of `M` is a Lipschitz
graph near a point `y` if, in a chart at `y`, it is the graph `{b = F a}` of a Lipschitz function
`F : ℂ → ℂ` with `F 0 = 0`, in affine coordinates `(a, b) ↦ x + P (a, b)` centred at the image `x`
of `y` whose linear part `P` is complex linear for `J` at `y`. This file shows that the property
does not depend on the chart. Indeed the derivative of a change of charts is complex linear for `J`
(`ContMDiffAlmostComplexStructure.exists_hasStrictFDerivAt_extChartAt_comp_extChartAt_symm`),
and a Lipschitz graph in a nonlinear chart is one in the affine chart tangent to it
(`HasStrictFDerivAt.exists_lipschitzOnWith_eventually_mem_iff`).

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.exists_lipschitzOnWith_eventually_mem_iff_of_chart`: a
  Lipschitz graph near a point in one extended chart, in affine coordinates which are complex for
  `J`, is one in every extended chart around the point.
* `TauCeti.SmoothAlmostComplexStructure.exists_lipschitzOnWith_eventually_mem_iff_of_chart`: the
  same for a smooth almost complex structure.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace ContMDiffAlmostComplexStructure

variable {n : ℕ∞}

/-- **Being a Lipschitz graph near a point does not depend on the chart.** Let `y` lie in the
sources of the extended charts at `p` and at `q`. If `Z` is near `y` the graph of a Lipschitz
function vanishing at `0`, in affine coordinates of the chart at `p` which are centred at `y` and
complex for `J` at `y`, then the same holds in the chart at `q`. -/
theorem exists_lipschitzOnWith_eventually_mem_iff_of_chart
    (J : ContMDiffAlmostComplexStructure I n M) {Z : Set M} {p q y : M}
    (hp : y ∈ (extChartAt I p).source) (hq : y ∈ (extChartAt I q).source) {P : (ℂ × ℂ) ≃L[ℝ] E}
    (hP : ∀ v, J.inChart p (extChartAt I p y) (P v) = P (Complex.I • v)) {F : ℂ → ℂ} {t : Set ℂ}
    {L : ℝ≥0} (ht : t ∈ 𝓝 0) (hF : LipschitzOnWith L F t) (hF0 : F 0 = 0)
    (hZ : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ),
      (extChartAt I p).symm (extChartAt I p y + P v) ∈ Z ↔ v.2 = F v.1) :
    ∃ (P : (ℂ × ℂ) ≃L[ℝ] E) (F : ℂ → ℂ) (t : Set ℂ) (L : ℝ≥0),
      (∀ v, J.inChart q (extChartAt I q y) (P v) = P (Complex.I • v)) ∧ t ∈ 𝓝 0 ∧
      LipschitzOnWith L F t ∧ F 0 = 0 ∧
      ∀ᶠ v in 𝓝 (0 : ℂ × ℂ),
        (extChartAt I q).symm (extChartAt I q y + P v) ∈ Z ↔ v.2 = F v.1 := by
  obtain ⟨T, hT, hTJ⟩ := J.exists_hasStrictFDerivAt_extChartAt_comp_extChartAt_symm hp hq
  set x := extChartAt I p y
  have hxy : (extChartAt I p).symm x = y := (extChartAt I p).left_inv hp
  set f : ℂ × ℂ → E := fun v ↦ extChartAt I q ((extChartAt I p).symm (x + P v))
  have hf0 : f 0 = extChartAt I q y := by simp only [f, map_zero, add_zero, hxy]
  have hf : HasStrictFDerivAt f ((P.trans T : (ℂ × ℂ) ≃L[ℝ] E) : ℂ × ℂ →L[ℝ] E) 0 :=
    HasStrictFDerivAt.comp (0 : ℂ × ℂ) (g := extChartAt I q ∘ (extChartAt I p).symm)
      (g' := (T : E →L[ℝ] E)) (f := fun v ↦ x + P v)
      (by simpa only [map_zero, add_zero] using hT) (P.hasStrictFDerivAt.const_add x)
  have hc : Tendsto (fun v ↦ (extChartAt I p).symm (x + P v)) (𝓝 0) (𝓝 y) := by
    have h : Tendsto (fun v ↦ x + P v) (𝓝 0) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hs := (continuousAt_extChartAt_symm' hp).tendsto.comp h
    rwa [hxy] at hs
  obtain ⟨F', t', L', ht', hF', hF0', h⟩ := hf.exists_lipschitzOnWith_eventually_mem_iff ht hF hF0
    (S := (extChartAt I q).symm ⁻¹' Z) (by
      filter_upwards [hZ, hc (extChartAt_source_mem_nhds' hq)] with v hv hvs
      rw [mem_preimage, (extChartAt I q).left_inv hvs, hv])
  refine ⟨P.trans T, F', t', L', fun v ↦ ?_, ht', hF', hF0', by rwa [hf0] at h⟩
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, hTJ, hP]

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

/-- **Being a Lipschitz graph near a point does not depend on the chart**, for a smooth almost
complex structure. Let `y` lie in the sources of the extended charts at `p` and at `q`. If `Z` is
near `y` the graph of a Lipschitz function vanishing at `0`, in affine coordinates of the chart at
`p` which are centred at `y` and complex for `J` at `y`, then the same holds in the chart at `q`.
-/
theorem exists_lipschitzOnWith_eventually_mem_iff_of_chart (J : SmoothAlmostComplexStructure I M)
    {Z : Set M} {p q y : M} (hp : y ∈ (extChartAt I p).source) (hq : y ∈ (extChartAt I q).source)
    {P : (ℂ × ℂ) ≃L[ℝ] E}
    (hP : ∀ v, J.inChart p (extChartAt I p y) (P v) = P (Complex.I • v)) {F : ℂ → ℂ} {t : Set ℂ}
    {L : ℝ≥0} (ht : t ∈ 𝓝 0) (hF : LipschitzOnWith L F t) (hF0 : F 0 = 0)
    (hZ : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ),
      (extChartAt I p).symm (extChartAt I p y + P v) ∈ Z ↔ v.2 = F v.1) :
    ∃ (P : (ℂ × ℂ) ≃L[ℝ] E) (F : ℂ → ℂ) (t : Set ℂ) (L : ℝ≥0),
      (∀ v, J.inChart q (extChartAt I q y) (P v) = P (Complex.I • v)) ∧ t ∈ 𝓝 0 ∧
      LipschitzOnWith L F t ∧ F 0 = 0 ∧
      ∀ᶠ v in 𝓝 (0 : ℂ × ℂ),
        (extChartAt I q).symm (extChartAt I q y + P v) ∈ Z ↔ v.2 = F v.1 := by
  simpa only [toContMDiff_inChart] using
    (J.toContMDiff ⊤).exists_lipschitzOnWith_eventually_mem_iff_of_chart hp hq
      (by simpa only [toContMDiff_inChart] using hP) ht hF hF0 hZ

end SmoothAlmostComplexStructure

end TauCeti
