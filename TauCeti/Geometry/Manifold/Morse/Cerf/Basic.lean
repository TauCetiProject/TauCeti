/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.Coordinates
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
-- Private: used only inside proofs.
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Families with only birth–death degeneracies on a manifold

Cerf's theorem says that a generic one-parameter family of functions has, besides nondegenerate
critical points, only birth–death points: critical points at which the derivative of the
parametrized differential is onto and the third derivative does not vanish along the kernel of
the Hessian. On a finite-dimensional real normed space this is
`TauCeti.HasBirthDeathCriticalPointsOn`. This file states the condition for a family
`f : ℝ → M → ℝ` of functions on a manifold and proves that it does not depend on the chart in
which it is read.

A family **has only birth–death degeneracies** on a set `s ⊆ ℝ × M`
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn I f s`) when, for every `(t, x) ∈ s`, the family
`(t, y) ↦ f t (φ⁻¹ y)` read in the preferred extended chart `φ` at `x` has only birth–death
degeneracies at `(t, φ x)`. The transition between two charts does not depend on the parameter,
so the invariance of the Euclidean condition under such changes of coordinates
(`TauCeti.hasBirthDeathCriticalPointsOn_singleton_iff_of_eventuallyEq`) shows that, on a
boundaryless finite-dimensional manifold and for a jointly `C³` family, the condition may be read
in any chart of the `C³` maximal atlas whose source contains `x`
(`TauCeti.hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_maximalAtlas`), and on any
part of `ℝ × M` lying over the source of a single chart
(`TauCeti.hasManifoldBirthDeathCriticalPointsOn_iff_of_mem_maximalAtlas`). This is the form in
which a perturbation made in one chart is checked, chart by chart, when the Euclidean genericity
statements of `TauCeti.Analysis.Calculus.Morse.Cerf.Persistence` are transferred to a compact
manifold.

## Main declarations

* `TauCeti.HasManifoldBirthDeathCriticalPointsOn`: every critical point of the family in a set is
  nondegenerate or a birth–death point.
* `TauCeti.HasManifoldBirthDeathCriticalPointsOn.congr_of_eventuallyEq`: the condition only
  depends on the family near the points of the set.
* `TauCeti.hasManifoldBirthDeathCriticalPointsOn_modelSpace_iff`: on a normed space it is the
  Euclidean condition.
* `TauCeti.hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_maximalAtlas` and
  `TauCeti.hasManifoldBirthDeathCriticalPointsOn_iff_of_mem_maximalAtlas`: the condition may be
  read in any chart.
* `TauCeti.hasManifoldBirthDeathCriticalPointsOn_of_isManifoldNondegenerateCriticalPoint`:
  nondegenerate critical points satisfy it.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (generic one-parameter families and bifurcations).
-/

public section

open Function Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {f : ℝ → M → ℝ}
  {s s' : Set (ℝ × M)} {t : ℝ} {x : M}

variable (I) in
/-- A one-parameter family `f t : M → ℝ` of functions on a manifold **has only birth–death
degeneracies** on a set `s ⊆ ℝ × M` when, for every `(t, x) ∈ s`, the family read in the preferred
extended chart at `x` has only birth–death degeneracies (`TauCeti.HasBirthDeathCriticalPointsOn`)
at the image of `(t, x)`. As with `TauCeti.IsManifoldNondegenerateCriticalPoint`, the definition
carries no smoothness or boundary hypotheses; for a jointly `C³` family on a boundaryless
finite-dimensional manifold it does not depend on the chart
(`TauCeti.hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_maximalAtlas`). -/
def HasManifoldBirthDeathCriticalPointsOn (f : ℝ → M → ℝ) (s : Set (ℝ × M)) : Prop :=
  ∀ z ∈ s, HasBirthDeathCriticalPointsOn (fun t y ↦ f t ((extChartAt I z.2).symm y))
    {(z.1, extChartAt I z.2 z.2)}

/-- The introduction and elimination rule for `HasManifoldBirthDeathCriticalPointsOn`. -/
theorem hasManifoldBirthDeathCriticalPointsOn_iff :
    HasManifoldBirthDeathCriticalPointsOn I f s ↔
      ∀ z ∈ s, HasBirthDeathCriticalPointsOn (fun t y ↦ f t ((extChartAt I z.2).symm y))
        {(z.1, extChartAt I z.2 z.2)} :=
  Iff.rfl

/-- At a single point, having only birth–death degeneracies is the condition in the preferred
chart at that point. -/
theorem hasManifoldBirthDeathCriticalPointsOn_singleton_iff :
    HasManifoldBirthDeathCriticalPointsOn I f {(t, x)} ↔
      HasBirthDeathCriticalPointsOn (fun t y ↦ f t ((extChartAt I x).symm y))
        {(t, extChartAt I x x)} := by
  simp [hasManifoldBirthDeathCriticalPointsOn_iff]

/-- Having only birth–death degeneracies passes to subsets. -/
theorem HasManifoldBirthDeathCriticalPointsOn.mono (h : HasManifoldBirthDeathCriticalPointsOn I f s)
    (hs : s' ⊆ s) : HasManifoldBirthDeathCriticalPointsOn I f s' :=
  fun z hz ↦ h z (hs hz)

/-- Having only birth–death degeneracies on a union is having them on each of its parts. -/
@[simp]
theorem hasManifoldBirthDeathCriticalPointsOn_union :
    HasManifoldBirthDeathCriticalPointsOn I f (s ∪ s') ↔
      HasManifoldBirthDeathCriticalPointsOn I f s ∧ HasManifoldBirthDeathCriticalPointsOn I f s' :=
  forall_mem_union

/-- **Locality.** Having only birth–death degeneracies on `s` depends only on the family near the
points of `s`. -/
theorem HasManifoldBirthDeathCriticalPointsOn.congr_of_eventuallyEq {g : ℝ → M → ℝ}
    (h : HasManifoldBirthDeathCriticalPointsOn I f s)
    (hfg : ∀ z ∈ s, uncurry f =ᶠ[𝓝 z] uncurry g) :
    HasManifoldBirthDeathCriticalPointsOn I g s := by
  intro z hz
  refine (h z hz).congr_of_eventuallyEq ?_
  simp only [mem_singleton_iff, forall_eq]
  -- Reading the manifold variable in the preferred chart at `z.2` is continuous at the image of
  -- `z`.
  have hcont : ContinuousAt (fun q : ℝ × E ↦ (q.1, (extChartAt I z.2).symm q.2))
      (z.1, extChartAt I z.2 z.2) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt_symm z.2).comp_of_eq continuousAt_snd rfl)
  exact (hfg z hz).comp_tendsto (hcont.tendsto.mono_right (by rw [extChartAt_to_inv]))

/-- **On a normed space, the condition is the Euclidean one.** For a family of functions on `E`,
read with the identity chart, having only birth–death degeneracies on `s` in the manifold sense is
`TauCeti.HasBirthDeathCriticalPointsOn`. -/
theorem hasManifoldBirthDeathCriticalPointsOn_modelSpace_iff {f : ℝ → E → ℝ}
    {s : Set (ℝ × E)} :
    HasManifoldBirthDeathCriticalPointsOn 𝓘(ℝ, E) f s ↔ HasBirthDeathCriticalPointsOn f s := by
  simp only [hasManifoldBirthDeathCriticalPointsOn_iff, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  exact hasBirthDeathCriticalPointsOn_iff_forall_singleton.symm

/-! ### Reading the condition in an arbitrary chart -/

section Chart

variable [I.Boundaryless] {e : OpenPartialHomeomorph M H}

/-- **Nondegenerate critical points are birth–death admissible.** On a boundaryless manifold, if
at every point `(t, x) ∈ s` at which `x` is a critical point of `f t` the family is jointly `C²`
and the critical point is nondegenerate, then `f` has only birth–death degeneracies on `s`. -/
theorem hasManifoldBirthDeathCriticalPointsOn_of_isManifoldNondegenerateCriticalPoint
    [IsManifold I 2 M]
    (hf : ∀ z ∈ s, z.2 ∈ criticalPoints I (f z.1) →
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry f) z)
    (h : ∀ z ∈ s, z.2 ∈ criticalPoints I (f z.1) →
      IsManifoldNondegenerateCriticalPoint I (f z.1) z.2) :
    HasManifoldBirthDeathCriticalPointsOn I f s := by
  intro z hz
  -- A critical point of the family read in the preferred chart is a critical point on `M`.
  have hcrit
      (hc : fderiv ℝ (fun y ↦ f z.1 ((extChartAt I z.2).symm y)) (extChartAt I z.2 z.2) = 0) :
      z.2 ∈ criticalPoints I (f z.1) := by
    rw [mem_criticalPoints, mvfderiv_eq_fderiv_comp_extChartAt_symm, Function.comp_def]
    exact hc
  refine hasBirthDeathCriticalPointsOn_of_isNondegenerateCriticalPoint ?_ ?_ <;>
    simp only [mem_singleton_iff, forall_eq] <;> intro hc
  · exact (hf z hz (hcrit hc)).contDiffAt_comp_prodMap_extend_symm
      (IsManifold.chart_mem_maximalAtlas z.2) (mem_chart_source H z.2)
  · simpa only [Function.comp_def] using
      (isManifoldNondegenerateCriticalPoint_iff I).mp (h z hz (hcrit hc))

variable [FiniteDimensional ℝ E]

/-- **The birth–death condition may be read in any chart.** On a boundaryless finite-dimensional
manifold, let `f` be jointly `C³` at `(t, x)` and `e` a chart of the `C³` maximal atlas whose
source contains `x`. Then `f` has only birth–death degeneracies at `(t, x)` exactly when the family
`(t, y) ↦ f t (e⁻¹ y)` read in the extended chart `e` has only birth–death degeneracies at
`(t, e x)`. -/
theorem hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_maximalAtlas
    (he : e ∈ IsManifold.maximalAtlas I 3 M) (hx : x ∈ e.source)
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) (t, x)) :
    HasManifoldBirthDeathCriticalPointsOn I f {(t, x)} ↔
      HasBirthDeathCriticalPointsOn (fun s y ↦ f s ((e.extend I).symm y)) {(t, e.extend I x)} := by
  rw [hasManifoldBirthDeathCriticalPointsOn_singleton_iff]
  -- The transition `φ` from the preferred chart at `x` to `e` does not involve the parameter.
  set φ : E → E := e.extend I ∘ (extChartAt I x).symm with hφ
  have hφx : φ (extChartAt I x x) = e.extend I x := by simp [φ]
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) he
  have hφ3 : ContDiffAt ℝ 3 φ (extChartAt I x x) :=
    contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp (e.contMDiffAt_extend he hx)
  have hφinv : (fderiv ℝ φ (extChartAt I x x)).IsInvertible := by
    rw [hφ, ← mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact isInvertible_mvfderiv_extend he1 hx
  -- Near `(t, φ⁻¹ x)`, the preferred coordinate expression of the family factors through `φ`.
  have hmem : (extChartAt I x).symm ⁻¹' e.source ∈ 𝓝 (extChartAt I x x) :=
    (continuousAt_extChartAt_symm (I := I) x).preimage_mem_nhds
      (by simpa only [extChartAt_to_inv] using e.open_source.mem_nhds hx)
  have hfg : (uncurry fun s y ↦ f s ((extChartAt I x).symm y)) =ᶠ[𝓝 (t, extChartAt I x x)]
      uncurry fun s y ↦ f s ((e.extend I).symm (φ y)) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds hmem] with ⟨s, y⟩ hy
    have hy' : (extChartAt I x).symm y ∈ (e.extend I).source := by
      rwa [e.extend_source]
    simp only [uncurry_apply_pair, φ, comp_apply, (e.extend I).left_inv hy']
  have hg : ContDiffAt ℝ 3 (uncurry fun s y ↦ f s ((e.extend I).symm y)) (t, e.extend I x) :=
    hf.contDiffAt_comp_prodMap_extend_symm he hx
  rw [← hφx] at hg ⊢
  exact hasBirthDeathCriticalPointsOn_singleton_iff_of_eventuallyEq
    (g := fun s y ↦ f s ((e.extend I).symm y)) hfg hg hφ3 hφinv

/-- **The birth–death condition over the source of a chart.** On a boundaryless finite-dimensional
manifold, let `e` be a chart of the `C³` maximal atlas, and `s` a set of points of `ℝ × M` lying
over the source of `e` at which `f` is jointly `C³`. Then `f` has only birth–death degeneracies on
`s` exactly when the family `(t, y) ↦ f t (e⁻¹ y)` read in the extended chart `e` has only
birth–death degeneracies on the image of `s` under `(t, x) ↦ (t, e x)`. -/
theorem hasManifoldBirthDeathCriticalPointsOn_iff_of_mem_maximalAtlas
    (he : e ∈ IsManifold.maximalAtlas I 3 M) (hs : ∀ z ∈ s, z.2 ∈ e.source)
    (hf : ∀ z ∈ s, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) z) :
    HasManifoldBirthDeathCriticalPointsOn I f s ↔
      HasBirthDeathCriticalPointsOn (fun t y ↦ f t ((e.extend I).symm y))
        (Prod.map id (e.extend I) '' s) := by
  rw [hasManifoldBirthDeathCriticalPointsOn_iff, hasBirthDeathCriticalPointsOn_iff_forall_singleton,
    forall_mem_image]
  refine forall₂_congr fun z hz ↦ ?_
  obtain ⟨t, x⟩ := z
  simp only [Prod.map_apply, id_eq]
  exact hasManifoldBirthDeathCriticalPointsOn_singleton_iff.symm.trans
    (hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_maximalAtlas he (hs _ hz) (hf _ hz))

end Chart

end TauCeti
