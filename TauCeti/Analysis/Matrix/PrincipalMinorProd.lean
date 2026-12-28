/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Analyticity of products of principal minors

Since a matrix-valued map whose entries are analytic at a point has an analytic determinant
(`AnalyticAt.matrix_det`), the product of principal minors `Matrix.principalMinorProd` of such a
map is analytic at every point where the matrix is invertible
(`Matrix.analyticAt_principalMinorProd`), the analytic counterpart of
`Matrix.continuous_principalMinorProd`. Likewise, the diagonal character `Matrix.diagChar` is
analytic wherever the diagonal entries of the map are analytic and nonzero
(`Matrix.analyticAt_diagChar`).

If a function `f` of matrices over `𝕜`, with the `L^∞` operator norm, has the derivative `D`
at `1` and is `diagChar w` times `f 1` along the line `1 + t E_ij` near `t = 0`, then
`D E_ij = δ_ij w_i • f 1`
(`HasFDerivAt.apply_single_eq_of_eventually_eq_diagChar`).

Every diagonal character is `1` on the exponential of a strictly block triangular matrix
(`Matrix.StrictBlockTriangular.diagChar_normedSpace_exp_eq_one`).

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0): `Matrix.analyticAt_principalMinorProd` follows `analyticAt_weightMinors` in
  `src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`, with `New.weightMinors`
  replaced by `Matrix.principalMinorProd`.
* `HasFDerivAt.apply_single_eq_of_eventually_eq_diagChar` is adapted from
  `New.fderiv_eq_of_borel_equivariant` in
  `src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).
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
/-- The diagonal character `Matrix.diagChar w` is analytic wherever the diagonal entries of `f`
are analytic and nonzero at `x`. -/
theorem analyticAt_diagChar {f : E → Matrix ι ι 𝕜} {x : E}
    (hf : ∀ i, AnalyticAt 𝕜 (fun y ↦ f y i i) x) (hx : ∀ i, f x i i ≠ 0) (w : ι → ℤ) :
    AnalyticAt 𝕜 (fun y ↦ diagChar w (f y)) x := by
  simp only [diagChar_def]
  exact Finset.analyticAt_fun_prod _ fun i _ ↦ (hf i).zpow (hx i)

/-- Every diagonal character is `1` on the exponential of a strictly block triangular matrix, for
any ring topology on the matrices. -/
theorem StrictBlockTriangular.diagChar_normedSpace_exp_eq_one {K α : Type*} [Field K] [Algebra ℚ K]
    [TopologicalSpace (Matrix ι ι K)] [IsTopologicalRing (Matrix ι ι K)] [LinearOrder α]
    {M : Matrix ι ι K} {b : ι → α} (hM : M.StrictBlockTriangular b) (w : ι → ℤ) :
    diagChar w (NormedSpace.exp M) = 1 := by
  simp [diagChar_def, hM.normedSpace_exp_apply_of_le le_rfl]

end Matrix

open Matrix
open scoped Topology Matrix.Norms.Operator

/-- **Derivative along a line of triangular matrices.** If `f : Matrix ι ι 𝕜 → E` has the
derivative `D` over `𝕜` at `1` and `f (1 + t E_ij) = diagChar w (1 + t E_ij) • f 1` for `t` near
`0`, then `D E_ij = δ_ij w_i • f 1`. -/
theorem HasFDerivAt.apply_single_eq_of_eventually_eq_diagChar {f : Matrix ι ι 𝕜 → E}
    {D : Matrix ι ι 𝕜 →L[𝕜] E} (hf : HasFDerivAt f D 1) {w : ι → ℤ} {i j : ι}
    (h : ∀ᶠ t : 𝕜 in 𝓝 0,
      f (1 + t • single i j 1) = diagChar w (1 + t • single i j (1 : 𝕜)) • f 1) :
    D (single i j 1) = (if i = j then (w i : 𝕜) else 0) • f 1 := by
  -- `diagChar w (1 + t E_ij)` is `(1 + t) ^ w i` if `i = j` and `1` otherwise
  have h_fun : (fun t : 𝕜 ↦ diagChar w (1 + t • single i j (1 : 𝕜))) =
      fun t ↦ if i = j then (1 + t) ^ w i else 1 := by
    funext t
    rw [diagChar_def]
    split_ifs with hij
    · subst hij
      rw [Finset.prod_eq_single i (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
      simp
    · refine Finset.prod_eq_one fun b _ ↦ ?_
      have : ¬(i = b ∧ j = b) := fun h ↦ hij (h.1.trans h.2.symm)
      simp [this]
  have h_char : HasDerivAt (fun t : 𝕜 ↦ if i = j then (1 + t) ^ w i else 1)
      (if i = j then (w i : 𝕜) else 0) 0 := by
    split_ifs
    · simpa [Function.comp_def] using (hasDerivAt_zpow (w i) ((1 : 𝕜) + 0) (Or.inl (by simp))).comp
        (0 : 𝕜) ((hasDerivAt_id (0 : 𝕜)).const_add 1)
    · exact hasDerivAt_const _ _
  have hline : HasDerivAt (fun t : 𝕜 ↦ f (1 + t • single i j 1)) (D (single i j 1)) 0 :=
    hf.hasLineDerivAt _
  refine hline.unique ((h_char.smul_const (f 1)).congr_of_eventuallyEq ?_)
  filter_upwards [h] with t ht
  rw [ht]
  exact congrArg (· • f 1) (congrFun h_fun t)
