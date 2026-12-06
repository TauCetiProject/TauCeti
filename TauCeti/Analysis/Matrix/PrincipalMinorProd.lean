/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd

/-!
# Analyticity of determinants and products of principal minors

A matrix-valued map whose entries are analytic at a point has a determinant that is analytic
there (`AnalyticAt.matrix_det`), the analytic case of `ContDiffAt.matrix_det`. Consequently the
product of principal minors `Matrix.principalMinorProd` of such a map is analytic at every point
where the matrix is invertible (`Matrix.analyticAt_principalMinorProd`), the analytic counterpart
of `Matrix.continuous_principalMinorProd`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0): `Matrix.analyticAt_principalMinorProd` follows `analyticAt_weightMinors` in
  `src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`, with `New.weightMinors`
  replaced by `Matrix.principalMinorProd`.
-/

public section

open scoped ContDiff

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Fintype ι] [DecidableEq ι]

/-- A matrix-valued map whose entries are analytic at a point has a determinant which is analytic
there. -/
theorem AnalyticAt.matrix_det {M : E → Matrix ι ι 𝕜} {x : E}
    (hM : ∀ i j, AnalyticAt 𝕜 (fun y ↦ M y i j) x) : AnalyticAt 𝕜 (fun y ↦ (M y).det) x :=
  (ContDiffAt.matrix_det (n := ω) fun i j ↦ (hM i j).contDiffAt).analyticAt

namespace Matrix

/-- Products of principal minors are analytic on invertible matrices: if every entry of `f` is
analytic at `x` and `f x` is invertible, then `y ↦ (f y).principalMinorProd w` is analytic at
`x`. -/
theorem analyticAt_principalMinorProd {f : E → Matrix ι ι 𝕜} {x : E}
    (hf : ∀ a c, AnalyticAt 𝕜 (fun y ↦ f y a c) x) (hx : (f x).det ≠ 0) (w : ι → ℤ) :
    AnalyticAt 𝕜 (fun y ↦ (f y).principalMinorProd w) x := by
  simp only [principalMinorProd_def, principalMinor_def]
  refine Finset.analyticAt_fun_prod _ fun t _ ↦
    (AnalyticAt.matrix_det fun a c ↦ hf _ _).div ?_ ?_
  · split_ifs
    · exact AnalyticAt.matrix_det hf
    · exact analyticAt_const
  · split_ifs
    · exact hx
    · exact one_ne_zero

end Matrix
