/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Riemannian
import TauCeti.Analysis.Distribution.Flat.Simplex.Boundary
import TauCeti.Analysis.Distribution.Flat.Simplex.Pushforward

/-!
# Boundary of chart-local simplex currents

Let `σ` be a Lipschitz `(n + 1)`-simplex in a manifold whose image lies in one preferred chart,
with chart representative Lipschitz on the closed simplex. Then the boundary of its native
manifold current is the alternating sum of the currents of its faces in the same chart:
`∂[σ] = ∑ᵢ (-1)ⁱ [σ ∘ δᵢ]`, which is the generator identity `∂[α] = [∂α]` for chart-contained
Lipschitz chains. A single cutoff for `σ` also serves for every face
(`TauCeti.TopCat.boundaryCLM_simplexChartCurrentWith`), and the canonical currents satisfy the
same identity (`TauCeti.TopCat.boundaryCLM_simplexChartCurrent`). On a Riemannian manifold the
Lipschitz hypothesis on the chart representative is automatic
(`TauCeti.TopCat.boundaryCLM_simplexChartCurrent_of_riemannian`).

The proof reads the identity in the chart: the localized pullback of `dη` is the flat exterior
derivative of the localized pullback of `η` wherever the cutoff is one
(`TauCeti.TestForm.chartPullbackCLM_extDerivCLM_apply`), in particular near the support of the
coordinate simplex current, and the coordinate current satisfies the Euclidean face formula
`Distribution.lipschitzPushforward_simplexCurrent_comp_extDerivCLM`.

## Main results

* `TauCeti.TopCat.boundaryCLM_simplexChartCurrentWith`: the face formula with a common cutoff.
* `TauCeti.TopCat.boundaryCLM_simplexChartCurrent`: the face formula for the canonical
  chart-local currents.
* `TauCeti.TopCat.boundaryCLM_simplexChartCurrent_of_riemannian`: the same on a Riemannian
  manifold, with no Lipschitz hypothesis on the chart representative.

## References

* C. Riedweg and D. Schäppi, *Singular (Lipschitz) homology and homology of integral currents*,
  arXiv:0902.3831 (the chain map from Lipschitz chains to integral currents).
* H. Federer, *Geometric Measure Theory*, §4.1 (boundaries and pushforwards of currents).
-/

public section

noncomputable section

open Bundle CategoryTheory Distribution Filter Set TopologicalSpace TestFunction
open scoped ContDiff Distributions Manifold NNReal Simplicial Topology

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [ChartedSpace H M] {n : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The coordinate representative of a face agrees on the closed simplex with the coordinate
representative of the simplex composed with the face inclusion. -/
theorem simplexInChart_δ_eqOn (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n + 1⦌)) (x : M)
    (i : Fin (n + 2)) :
    EqOn (simplexInChart (I := I) ((lipschitzSingularSubcomplex M).toSSet.δ i σ) x)
      (simplexInChart (I := I) σ x ∘ simplexMapAmbient i.succAbove) (fullSimplex n) := by
  intro t ht
  rw [Function.comp_apply, simplexInChart_apply_of_mem _ _ ht, simplexOnFull_δ,
    simplexInChart_apply_of_mem _ _ (mapsTo_simplexMapAmbient i.succAbove ht)]
  congr 2
  exact Subtype.ext (simplexMapAmbient_succAbove_coe i ⟨t, ht⟩).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- If the chart representative of a simplex is Lipschitz on the closed simplex, so is the chart
representative of each of its faces. -/
theorem exists_lipschitzOnWith_simplexInChart_δ
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n + 1⦌)} {x : M} {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex (n + 1)))
    (i : Fin (n + 2)) :
    ∃ L, LipschitzOnWith L
      (simplexInChart (I := I) ((lipschitzSingularSubcomplex M).toSSet.δ i σ) x)
      (fullSimplex n) := by
  obtain ⟨L, hL⟩ :=
    (simplexMapAmbient i.succAbove).toAffineMap.lipschitzWith_of_finiteDimensional
  have heq := simplexInChart_δ_eqOn (I := I) σ x i
  refine ⟨K * L, fun a ha b hb ↦ ?_⟩
  rw [heq ha, heq hb]
  exact hK.comp hL.lipschitzOnWith (mapsTo_simplexMapAmbient i.succAbove) ha hb

variable [IsManifold I ∞ M] [T2Space M] [LindelofSpace M]

/-- The boundary of a chart-local simplex current is the alternating sum of the currents of its
faces, all read with the cutoff of the simplex. The chart representative need only be Lipschitz
on the closed simplex. -/
theorem boundaryCLM_simplexChartCurrentWith
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n + 1⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    (c : SimplexChartCutoff I σ x) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex (n + 1))) :
    Current.boundaryCLM (simplexChartCurrentWith σ x c) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) •
        simplexChartCurrentWith ((lipschitzSingularSubcomplex M).toSSet.δ i σ) x
          (c.ofRangeSubset (range_simplexOnFull_δ_subset σ i)) := by
  let f := simplexInChart (I := I) σ x
  let T : 𝓓((⊤ : Opens E), E [⋀^Fin (n + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    lipschitzPushforward (simplexCurrent (n + 1) ⊤) f
  let P (k : ℕ) := (TestFunction.ofSupportedInCLM ℝ (Ω := (⊤ : Opens E)) (by simp)).comp
    (TestForm.chartPullbackCLM (k := k) x c.cutoff c.compact c.subset_target c.support_mapsTo)
  -- The coordinate current lives on the chart image of the simplex.
  have hsupp : dsupport T ⊆ f '' fullSimplex (n + 1) :=
    dsupport_lipschitzPushforward_simplexCurrent_subset hK
  -- Near that image the cutoff is one, so localizing commutes with the exterior derivative.
  have hloc (η : TestForm I M n) : T (P (n + 1) (TestForm.extDerivCLM η)) =
      T (TestFunction.extDerivCLM (P n η)) := by
    refine map_eq_map_of_eventuallyEq T (eventually_nhdsSet_iff_forall.2 fun z hz ↦ ?_)
    obtain ⟨t, ht, rfl⟩ := hsupp hz
    have htarget : f t ∈ (extChartAt I x).target := simplexInChart_mem_target_of_mem hx ht
    have hone : ∀ᶠ w in 𝓝 (f t), c.cutoff ((extChartAt I x).symm w) = 1 := by
      have hq := c.eq_one.filter_mono (nhds_le_nhdsSet (mem_range_self (⟨t, ht⟩ : fullSimplex _)))
      rw [← extChartAt_symm_simplexInChart_of_mem hx ht] at hq
      exact (continuousAt_extChartAt_symm'' htarget).eventually hq
    filter_upwards [hone.eventually_nhds, extChartAt_target_mem_nhds' htarget] with w hw hwt
    simp only [P, ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM,
      TestFunction.extDerivCLM_apply, coe_ofSupportedIn]
    exact TestForm.chartPullbackCLM_extDerivCLM_apply _ _ _ _ _ η hwt hw
  -- Read the boundary in the chart and apply the Euclidean face formula.
  ext η
  have hb := DFunLike.congr_fun
    (lipschitzPushforward_simplexCurrent_comp_extDerivCLM (Ω := (⊤ : Opens E)) hK) (P n η)
  rw [Current.boundaryCLM_apply, simplexChartCurrentWith_apply_pushforward]
  refine (hloc η).trans ?_
  rw [ContinuousLinearMap.comp_apply] at hb
  refine hb.trans ?_
  simp only [sum_apply, smul_apply, simplexChartCurrentWith_apply_pushforward]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((_ : ℝ) • ·) ?_
  have hcomp := lipschitzPushforward_congr
    (Ω' := (⊤ : Opens E)) (T := simplexCurrent n ⊤)
    (((simplexInChart_δ_eqOn (I := I) σ x i).symm).mono (dsupport_simplexCurrent_subset _))
  have hform := DFunLike.congr_fun (c.ofSupportedInCLM_comp_chartPullbackCLM_ofRangeSubset
    (range_simplexOnFull_δ_subset σ i)) η
  simp only [ContinuousLinearMap.comp_apply] at hform
  rw [hcomp, hform]
  simp only [P, ContinuousLinearMap.comp_apply]

/-- The boundary of the canonical current of a chart-contained simplex is the alternating sum of
the canonical currents of its faces in the same chart. The chart representative need only be
Lipschitz on the closed simplex. -/
theorem boundaryCLM_simplexChartCurrent
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n + 1⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex (n + 1))) :
    Current.boundaryCLM (simplexChartCurrent (I := I) σ x hx) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) •
        simplexChartCurrent (I := I) ((lipschitzSingularSubcomplex M).toSSet.δ i σ) x
          ((range_simplexOnFull_δ_subset σ i).trans hx) := by
  let c := (nonempty_simplexChartCutoff (I := I) hx).some
  rw [simplexChartCurrent_eq_with hx hK c, boundaryCLM_simplexChartCurrentWith hx c hK]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((_ : ℝ) • ·) ?_
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_simplexInChart_δ hK i
  exact (simplexChartCurrent_eq_with ((range_simplexOnFull_δ_subset σ i).trans hx) hL
    (c.ofRangeSubset _)).symm

end TauCeti.TopCat

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [T2Space M] [LindelofSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q)]
  {n : ℕ}

/-- On a boundaryless Riemannian manifold, the boundary of the current of a chart-contained
Riemannian Lipschitz simplex is the alternating sum of the currents of its faces in the same
chart. -/
theorem boundaryCLM_simplexChartCurrent_of_riemannian
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n + 1⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) :
    Current.boundaryCLM (simplexChartCurrent (I := I) σ x hx) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) •
        simplexChartCurrent (I := I) ((lipschitzSingularSubcomplex M).toSSet.δ i σ) x
          ((range_simplexOnFull_δ_subset σ i).trans hx) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_simplexInChart_of_riemannian hx
  exact boundaryCLM_simplexChartCurrent hx hK

end TauCeti.TopCat
