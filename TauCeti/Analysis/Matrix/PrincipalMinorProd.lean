/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Analyticity of products of principal minors

Since a matrix-valued map whose entries are analytic at a point has an analytic determinant
(`AnalyticAt.matrix_det`), the product of principal minors `Matrix.principalMinorProd` of such a
map is analytic at every point where the matrix is invertible
(`Matrix.analyticAt_principalMinorProd`), the analytic counterpart of
`Matrix.continuous_principalMinorProd`. Likewise, the diagonal character `Matrix.diagChar` is
analytic wherever the diagonal entries of the map are analytic and nonzero
(`Matrix.analyticAt_diagChar`). For the identity map these apply with
`Matrix.analyticAt_apply_apply`: the entries of a matrix are analytic functions of it in the
operator norm.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0): `Matrix.analyticAt_principalMinorProd` follows `analyticAt_weightMinors` in
  `src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`, with `New.weightMinors`
  replaced by `Matrix.principalMinorProd`.
-/

public section

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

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

omit [DecidableEq ι] in
open scoped Matrix.Norms.Operator in
/-- Each entry `N ↦ N a c` of a matrix is an analytic function of the matrix, for the operator
norm. -/
theorem analyticAt_apply_apply [CompleteSpace 𝕜] (a c : ι) (M : Matrix ι ι 𝕜) :
    AnalyticAt 𝕜 (fun N : Matrix ι ι 𝕜 ↦ N a c) M :=
  (entryLinearMap 𝕜 𝕜 a c).toContinuousLinearMap.analyticAt _

omit [DecidableEq ι] in
/-- The diagonal character `Matrix.diagChar w` is analytic wherever the diagonal entries of `f`
are analytic and nonzero at `x`. -/
theorem analyticAt_diagChar {f : E → Matrix ι ι 𝕜} {x : E}
    (hf : ∀ i, AnalyticAt 𝕜 (fun y ↦ f y i i) x) (hx : ∀ i, f x i i ≠ 0) (w : ι → ℤ) :
    AnalyticAt 𝕜 (fun y ↦ diagChar w (f y)) x := by
  simp only [diagChar_def]
  exact Finset.analyticAt_fun_prod _ fun i _ ↦ (hf i).zpow (hx i)

end Matrix
