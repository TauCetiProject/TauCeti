/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Affine
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent

/-!
# Affine restrictions of chart-local simplices

On the closed parameter simplex, the coordinate representative of an affine restriction of a
chart-local simplex is the original coordinate representative composed with the affine
coordinate map. Hence a Lipschitz bound on the original closed simplex gives a Lipschitz bound on
the closed parameter simplex of every affine restriction.
-/

public section

open Set
open scoped Manifold NNReal Simplicial

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [PseudoEMetricSpace M] [ChartedSpace H M] {m n : ℕ}

local notation "V" => (Fin (m + 1) → Convexity.StdSimplex ℝ (Fin (n + 1)))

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

/-- If the chart representative is Lipschitz on the original closed simplex, the representative
of an affine restriction is Lipschitz on the closed parameter simplex of the restriction. The
representatives are extended by zero, so this is not a Lipschitz bound on the whole space. -/
theorem lipschitzOnWith_simplexInChart_lipschitzSimplexCompAffine
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M} {K L : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) {v : V}
    (hL : LipschitzOnWith L (coordinateAffineMap v) (fullSimplex m)) :
    LipschitzOnWith (K * L) (simplexInChart (I := I) (lipschitzSimplexCompAffine σ v) x)
      (fullSimplex m) := by
  have heq := simplexInChart_lipschitzSimplexCompAffine_eqOn (I := I) σ x v
  intro a ha b hb
  rw [heq ha, heq hb]
  exact hK.comp hL (mapsTo_coordinateAffineMap v) ha hb

end TauCeti.TopCat
