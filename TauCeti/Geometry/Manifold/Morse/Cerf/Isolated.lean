/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cerf.Basic
public import TauCeti.Geometry.Manifold.Morse.Hessian
-- Private: used only inside proofs.
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Calculus.Morse.Cerf.Persistence
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Birth–death points of a family on a manifold are isolated degeneracies

Let `f t : M → ℝ` be a one-parameter family of functions on a boundaryless finite-dimensional
manifold, jointly `C³`, with only birth–death degeneracies
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn`): at each of its critical points the family is
transverse, and the third derivative does not vanish along the kernel of the Hessian. This file
shows that the degenerate critical points of such a family are **isolated**: near a point `(t, x)`
at which the family has only birth–death degeneracies, every critical point `y` of a nearby `f s`,
with `(s, y) ≠ (t, x)`, is nondegenerate
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn.eventually_isManifoldNondegenerateCriticalPoint`).
Consequently, a family with only birth–death degeneracies on a compact set `K ⊆ ℝ × M` has only
finitely many degenerate critical points in `K`
(`finite_setOf_mem_criticalPoints_and_not_isManifoldNondegenerateCriticalPoint` in the namespace
`TauCeti.HasManifoldBirthDeathCriticalPointsOn`), and hence only finitely many parameters `t` at
which `f t` has one there.

Together with the density of the families with only birth–death degeneracies on a compact set
(`TauCeti.dense_setOf_hasManifoldBirthDeathCriticalPointsOn`), this is the statement of Cerf's
theorem that a generic one-parameter family has only isolated birth–death degeneracies.

Both results are read off their Euclidean counterparts,
`TauCeti.HasBirthDeathCriticalPointsOn.eventually_isNondegenerateCriticalPoint` and
`TauCeti.eventually_isNondegenerateCriticalPoint_of_fderiv_eq_zero`, in the preferred chart at
`x`. The map `(s, y) ↦ (s, φ y)`, with `φ` the extended chart at `x`, is injective on its source,
so it sends punctured neighbourhoods of `(t, x)` to punctured neighbourhoods of `(t, φ x)`, and on
the source of the chart both criticality and nondegeneracy of `y` may be read in `φ`
(`TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero` and
`TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas`).

## Main results

* `TauCeti.HasManifoldBirthDeathCriticalPointsOn.eventually_isManifoldNondegenerateCriticalPoint`:
  near a point with only birth–death degeneracies, every other critical point of the family is
  nondegenerate.
* `TauCeti.HasManifoldBirthDeathCriticalPointsOn` namespace,
  `finite_setOf_mem_criticalPoints_and_not_isManifoldNondegenerateCriticalPoint`: a family with
  only birth–death degeneracies on a compact set has finitely many degenerate critical points
  there.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (generic one-parameter families and bifurcations).
-/

public section

open Function Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 3 M] {f : ℝ → M → ℝ} {t : ℝ} {x : M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 3 M] in
/-- Reading the manifold variable in the extended chart at `x` sends punctured neighbourhoods of
`(t, x)` to punctured neighbourhoods of `(t, φ x)`, since the chart is injective on its source. -/
private theorem tendsto_prodMk_extChartAt_nhdsNE (t : ℝ) (x : M) :
    Tendsto (fun z : ℝ × M ↦ (z.1, extChartAt I x z.2)) (𝓝[≠] (t, x))
      (𝓝[≠] (t, extChartAt I x x)) := by
  have hcont : ContinuousAt (fun z : ℝ × M ↦ (z.1, extChartAt I x z.2)) (t, x) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := I) x).comp_of_eq continuousAt_snd rfl)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := I) x)), self_mem_nhdsWithin] with z hz hzx
  refine mem_compl_singleton_iff.2 fun h ↦ hzx ?_
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 ((extChartAt I x).injOn hz (mem_extChartAt_source x) h.2)

omit [FiniteDimensional ℝ E] in
/-- On the source of the chart at `x`, a critical point of `f s` on `M` is a critical point of the
coordinate expression of `f s` in the extended chart at `x`. -/
private theorem mem_criticalPoints_iff_fderiv_comp_extChartAt_symm {s : ℝ} {y : M}
    (hy : y ∈ (chartAt H x).source) :
    y ∈ criticalPoints I (f s) ↔
      fderiv ℝ (fun y' ↦ f s ((extChartAt I x).symm y')) (extChartAt I x y) = 0 :=
  mem_criticalPoints.trans (mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
    (IsManifold.maximalAtlas_subset_of_le (m := 1) (by norm_num)
      (IsManifold.chart_mem_maximalAtlas (n := 3) x)) hy)

omit [FiniteDimensional ℝ E] in
/-- On the source of the chart at `x`, a nondegenerate critical point of `f s` on `M` is a
nondegenerate critical point of the coordinate expression of `f s` in the extended chart at
`x`. -/
private theorem isManifoldNondegenerateCriticalPoint_iff_comp_extChartAt_symm {s : ℝ} {y : M}
    (hy : y ∈ (chartAt H x).source) :
    IsManifoldNondegenerateCriticalPoint I (f s) y ↔
      IsNondegenerateCriticalPoint (fun y' ↦ f s ((extChartAt I x).symm y'))
        (extChartAt I x y) :=
  isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (m := 2) (by norm_num)
      (IsManifold.chart_mem_maximalAtlas (n := 3) x)) hy

namespace HasManifoldBirthDeathCriticalPointsOn

/-- **Degeneracies are isolated at a point where only birth–death degeneracies occur.** Let `f t`
be a family of functions on a boundaryless finite-dimensional manifold, jointly `C³` at `(t, x)`,
with only birth–death degeneracies at `(t, x)`. Then near `(t, x)`, every critical point `y` of
`f s`, with `(s, y) ≠ (t, x)`, is nondegenerate.

At a critical point `x` of `f t` the hypothesis says that `x` is either nondegenerate or a
birth–death point; at any other point there is no critical point of the family nearby. -/
theorem eventually_isManifoldNondegenerateCriticalPoint
    (h : HasManifoldBirthDeathCriticalPointsOn I f {(t, x)})
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) (t, x)) :
    ∀ᶠ z in 𝓝[≠] (t, x), z.2 ∈ criticalPoints I (f z.1) →
      IsManifoldNondegenerateCriticalPoint I (f z.1) z.2 := by
  -- The Euclidean statement for the family read in the preferred chart at `x`.
  have hg : ContDiffAt ℝ 3 (uncurry fun s y ↦ f s ((extChartAt I x).symm y))
      (t, extChartAt I x x) :=
    hf.contDiffAt_comp_prodMap_extend_symm (IsManifold.chart_mem_maximalAtlas (n := 3) x)
      (mem_chart_source H x)
  have hE := HasBirthDeathCriticalPointsOn.eventually_isNondegenerateCriticalPoint
    (hasManifoldBirthDeathCriticalPointsOn_singleton_iff.1 h) hg
  filter_upwards [(tendsto_prodMk_extChartAt_nhdsNE t x).eventually hE,
    nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds (chart_source_mem_nhds H x))]
    with z hz hzs hzc
  exact (isManifoldNondegenerateCriticalPoint_iff_comp_extChartAt_symm hzs).2
    (hz ((mem_criticalPoints_iff_fderiv_comp_extChartAt_symm hzs).1 hzc))

/-- **A family with only birth–death degeneracies has finitely many of them in a compact set.** Let
`f t` be a family of functions on a boundaryless finite-dimensional manifold with only birth–death
degeneracies on a compact set `K ⊆ ℝ × M`, jointly `C³` at every point of `K`. Then only finitely
many points `(t, x) ∈ K` are degenerate critical points of `f t`, so only finitely many parameters
`t` have one in `K`. -/
theorem finite_setOf_mem_criticalPoints_and_not_isManifoldNondegenerateCriticalPoint
    {K : Set (ℝ × M)} (h : HasManifoldBirthDeathCriticalPointsOn I f K) (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) z) :
    {z ∈ K | z.2 ∈ criticalPoints I (f z.1) ∧
      ¬ IsManifoldNondegenerateCriticalPoint I (f z.1) z.2}.Finite := by
  -- The degenerate critical points are the complement in `K` of a set codiscrete within `K`.
  have hcod : {z : ℝ × M | z.2 ∈ criticalPoints I (f z.1) →
      IsManifoldNondegenerateCriticalPoint I (f z.1) z.2} ∈ codiscreteWithin K := by
    refine mem_codiscreteWithin.2 fun z hz ↦ disjoint_principal_right.2 ?_
    filter_upwards [eventually_isManifoldNondegenerateCriticalPoint
      (h.mono (singleton_subset_iff.2 hz)) (hf z hz)] with w hw hwK
    exact hwK.2 hw
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hcod).subset ?_
  rintro z ⟨hzK, hzc, hzn⟩
  exact ⟨hzK, fun hz ↦ hzn (hz hzc)⟩

end HasManifoldBirthDeathCriticalPointsOn

end TauCeti
