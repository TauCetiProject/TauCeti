/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Affine
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent
public import TauCeti.Analysis.Distribution.Flat.Simplex.Subdivision.AffineChain
import TauCeti.Analysis.Distribution.Flat.Simplex.Subdivision.Basic

/-!
# Subdivision of chart-local simplex currents

The current of a simplex contained in a chart equals the signed sum of the currents of its
barycentric pieces in the same chart. A single cutoff for the original simplex also works for
every piece.
-/

public section

noncomputable section

open CategoryTheory Distribution Set Filter WithLp TopologicalSpace TestFunction
open scoped ContDiff Distributions Manifold NNReal Simplicial Topology

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m n : ℕ}

local notation "V" => (Fin (m + 1) → Convexity.StdSimplex ℝ (Fin (n + 1)))

/-- A chart cutoff for a simplex also serves as a cutoff for any affine restriction. -/
def SimplexChartCutoff.compAffine
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (c : SimplexChartCutoff I σ x) (v : V) :
    SimplexChartCutoff I (lipschitzSimplexCompAffine σ v) x where
  cutoff := c.cutoff
  compact := c.compact
  subset_target := c.subset_target
  support_mapsTo := c.support_mapsTo
  eq_one := c.eq_one.filter_mono (nhdsSet_mono
    (range_simplexOnFull_lipschitzSimplexCompAffine_subset σ v))

/-- Inheriting the cutoff preserves its localized chart test form in the whole model space. -/
theorem SimplexChartCutoff.chartPullback_compAffine
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (c : SimplexChartCutoff I σ x) (v : V) {k : ℕ} (η : TestForm I M k) :
    let d := c.compAffine v
    TestFunction.ofSupportedInCLM ℝ (show (d.compact : Set E) ⊆ (⊤ : Opens E) by simp)
        (TestForm.chartPullbackCLM x d.cutoff d.compact d.subset_target d.support_mapsTo η) =
      TestFunction.ofSupportedInCLM ℝ (show (c.compact : Set E) ⊆ (⊤ : Opens E) by simp)
        (TestForm.chartPullbackCLM x c.cutoff c.compact c.subset_target c.support_mapsTo η) := by
  unfold compAffine
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The coordinate representative of an affine restriction agrees with the composite on the
whole closed simplex. -/
theorem simplexInChart_lipschitzSimplexCompAffine_eqOn
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (x : M) (v : V) :
    EqOn (simplexInChart (I := I) (lipschitzSimplexCompAffine σ v) x)
      (simplexInChart (I := I) σ x ∘ coordinateAffineMap v) (fullSimplex m) := by
  intro t ht
  rw [Function.comp_apply, simplexInChart_apply_of_mem _ _ ht,
    simplexOnFull_lipschitzSimplexCompAffine,
    simplexInChart_apply_of_mem _ _ (mapsTo_coordinateAffineMap v ht)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A Lipschitz chart representative stays Lipschitz after an affine restriction. -/
theorem exists_lipschitzOnWith_simplexInChart_compAffine
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M} {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) (v : V) :
    ∃ L, LipschitzOnWith L (simplexInChart (I := I) (lipschitzSimplexCompAffine σ v) x)
      (fullSimplex m) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_coordinateAffineMap v
  have h := hK.comp hL.lipschitzOnWith (mapsTo_coordinateAffineMap v)
  have heq := simplexInChart_lipschitzSimplexCompAffine_eqOn (I := I) σ x v
  refine ⟨K * L, fun a ha b hb ↦ ?_⟩
  rw [heq ha, heq hb]
  exact h ha hb

/-- With the inherited cutoff, the native chart current equals the signed sum of its
barycentric pieces. -/
theorem simplexChartCurrentWith_subdivision
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (c : SimplexChartCutoff I σ x) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    simplexChartCurrentWith σ x c =
      ∑ π : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) •
        simplexChartCurrentWith
          (lipschitzSimplexCompAffine σ (BarycentricSubdivision.vertex π)) x
          (c.compAffine (BarycentricSubdivision.vertex π)) := by
  ext η
  simp only [sum_apply, smul_apply, simplexChartCurrentWith_apply_pushforward]
  rw [AffineChain.lipschitzPushforward_simplexCurrent_subdivision hK]
  simp only [sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hcomp := lipschitzPushforward_congr
    (Ω' := (⊤ : Opens E)) (T := simplexCurrent n ⊤)
    ((simplexInChart_lipschitzSimplexCompAffine_eqOn (I := I) σ x
      (BarycentricSubdivision.vertex π)).mono (dsupport_simplexCurrent_subset _))
  rw [hcomp]
  rfl

/-- The canonical chart current is unchanged by signed barycentric subdivision in that chart. -/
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
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_simplexInChart_compAffine hK
    (BarycentricSubdivision.vertex π)
  exact (simplexChartCurrent_eq_with
    ((range_simplexOnFull_lipschitzSimplexCompAffine_subset σ _).trans hx) hL
    (c.compAffine _)).symm

end TauCeti.TopCat
