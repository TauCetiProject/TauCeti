/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Splitting the Laplacian on an orthogonal product

The Laplacian for the Euclidean product metric is the sum of the Laplacians of the two
slices. This separates variables without choosing coordinates on either factor.
-/

public section

open InnerProductSpace Laplacian WithLp ContinuousAffineMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- On an orthogonal product, the Laplacian splits into its two partial Laplacians. -/
theorem ContDiffAt.laplacian_prodLp {f : WithLp 2 (E × F) → G} {x : E} {y : F}
    (hf : ContDiffAt ℝ 2 f (toLp 2 (x, y))) :
    Δ f (toLp 2 (x, y)) =
      Δ (fun z ↦ f (toLp 2 (z, y))) x + Δ (fun w ↦ f (toLp 2 (x, w))) y := by
  let e := (prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.toContinuousAffineMap
  let l := e.comp ((ContinuousAffineMap.id ℝ E).prod (const ℝ E y))
  let r := e.comp ((const ℝ F x).prod (ContinuousAffineMap.id ℝ F))
  let b := stdOrthonormalBasis ℝ E
  let c := stdOrthonormalBasis ℝ F
  -- The affine slices evaluate to the specified pairs, with linear parts the two inclusions.
  have hl : (fun z ↦ f (toLp 2 (z, y))) = f ∘ l := rfl
  have hr : (fun w ↦ f (toLp 2 (x, w))) = f ∘ r := rfl
  rw [hl, hr, laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.prod c),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ c]
  simp only [Fintype.sum_sum_type]
  simp only [l.iteratedFDeriv_comp_right (x := x) (f := f) hf (k := 2) le_rfl,
    r.iteratedFDeriv_comp_right (x := y) (f := f) hf (k := 2) le_rfl]
  simp only [OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  -- In each slot, the identity contributes the basis vector and the constant contributes
  -- zero to the linear part. The inverse product equivalence wraps that pair in toLp,
  -- giving exactly the left or right inclusion in the product basis.
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    congr 1 <;> funext j <;> fin_cases j <;> rfl
