/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Affine
import TauCeti.Analysis.Distribution.Flat.Simplex.Subdivision.Basic

/-!
# Subdivision of chart-local simplex currents

Let a simplex lie in a chart, with chart representative Lipschitz on the closed simplex. Then its
current equals the signed sum of the currents of its barycentric pieces in the same chart. A
single cutoff for the original simplex also works for every piece.

The proof transports the Euclidean signed subdivision identity
`TauCeti.AffineChain.lipschitzPushforward_simplexCurrent_subdivision` to the chart
representative. The canonical version then follows from the cutoff independence result
`TauCeti.TopCat.simplexChartCurrent_eq_with`.
-/

public section

noncomputable section

open CategoryTheory Distribution Set TopologicalSpace TestFunction
open scoped ContDiff Distributions Manifold NNReal Simplicial

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- If the chart representative is Lipschitz on the closed simplex, then with the inherited
cutoff the native chart current equals the signed sum of its barycentric pieces. -/
theorem simplexChartCurrentWith_subdivision
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (c : SimplexChartCutoff I σ x) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    simplexChartCurrentWith σ x c =
      ∑ π : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) •
        simplexChartCurrentWith
          (lipschitzSimplexCompAffine σ (BarycentricSubdivision.vertex π)) x
          (c.ofRangeSubset (range_simplexOnFull_lipschitzSimplexCompAffine_subset σ _)) := by
  ext η
  simp only [sum_apply, smul_apply, simplexChartCurrentWith_apply_pushforward]
  rw [AffineChain.lipschitzPushforward_simplexCurrent_subdivision hK]
  simp only [sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hcomp := lipschitzPushforward_congr
    (Ω' := (⊤ : Opens E)) (T := simplexCurrent n ⊤)
    ((simplexInChart_lipschitzSimplexCompAffine_eqOn (I := I) σ x
      (BarycentricSubdivision.vertex π)).mono (dsupport_simplexCurrent_subset _))
  have hform := DFunLike.congr_fun (c.ofSupportedInCLM_comp_chartPullbackCLM_ofRangeSubset
    (range_simplexOnFull_lipschitzSimplexCompAffine_subset σ (BarycentricSubdivision.vertex π))) η
  simp only [ContinuousLinearMap.comp_apply] at hform
  rw [hcomp, hform]

/-- If the chart representative is Lipschitz on the closed simplex, the canonical chart current
is unchanged by signed barycentric subdivision in that chart. -/
theorem simplexChartCurrent_subdivision [T2Space M]
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    {K : ℝ≥0} (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    simplexChartCurrent (I := I) σ x hx =
      ∑ π : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) •
        simplexChartCurrent (I := I)
          (lipschitzSimplexCompAffine σ (BarycentricSubdivision.vertex π)) x
          ((range_simplexOnFull_lipschitzSimplexCompAffine_subset σ _).trans hx) := by
  let c := (nonempty_simplexChartCutoff (I := I) hx).some
  rw [simplexChartCurrent_eq_with hx hK c, simplexChartCurrentWith_subdivision c hK]
  refine Finset.sum_congr rfl fun π _ ↦ congrArg ((_ : ℝ) • ·) ?_
  obtain ⟨L, hL⟩ := exists_lipschitzWith_coordinateAffineMap (BarycentricSubdivision.vertex π)
  exact (simplexChartCurrent_eq_with
    ((range_simplexOnFull_lipschitzSimplexCompAffine_subset σ _).trans hx)
    (lipschitzOnWith_simplexInChart_lipschitzSimplexCompAffine hK hL.lipschitzOnWith)
    (c.ofRangeSubset _)).symm

end TauCeti.TopCat
