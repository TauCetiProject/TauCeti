/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
public import TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.MvPolynomial.Divergence

/-!
# Green's formula for polynomials on a simplex

For a polynomial vector field `p` and a polynomial `r` on a simplex `K` of dimension `n ≥ 1` in
`ℝⁿ`, Green's formula (`Affine.Simplex.setIntegral_trace_fderiv_mul_eq_sum_sub`) reads

`∫_K p · ∇r = -∫_K (div p) r + ∑ₐ ∫_{Fₐ} (p · nₐ) r`,

where `Fₐ` are the facets of `K` and `nₐ` their outward unit normals
(`Affine.Simplex.setIntegral_inner_gradient_polynomialEvalₗ_eq`). Divergence and normal component
are the formal ones, `TauCeti.polyDivergence` and `TauCeti.normalComp`.
-/

public section

open MeasureTheory MvPolynomial TauCeti
open scoped Gradient RealInnerProductSpace

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι]

/-- **Green's formula on a simplex**, for a polynomial vector field `p` and a polynomial `r`: with
the outward unit normals `nₐ` of the facets `Fₐ` of an `n`-simplex `K` of `ℝⁿ`, `n ≥ 1`,
`∫_K p · ∇r = -∫_K (div p) r + ∑ₐ ∫_{Fₐ} (p · nₐ) r`. -/
theorem setIntegral_inner_gradient_polynomialEvalₗ_eq {n : ℕ} [NeZero n]
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (hι : Fintype.card ι = n)
    (p : ι → MvPolynomial ι ℝ) (r : MvPolynomial ι ℝ) :
    ∫ x in K.closedInterior, ⟪WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) x,
        ∇ (polynomialEvalₗ ι r) x⟫ =
      -(∫ x in K.closedInterior, polynomialEvalₗ ι (polyDivergence p) x * polynomialEvalₗ ι r x) +
        ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
          normalComp p (K.facetNormal a) x * polynomialEvalₗ ι r x ∂μHE[n - 1] := by
  have hp : ContDiff ℝ 1 fun y ↦ WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) y :=
    contDiff_euclidean.2 fun i ↦ (p i).contDiff_polynomialEvalₗ
  have h := K.setIntegral_trace_fderiv_mul_eq_sum_sub (by rw [finrank_euclideanSpace, hι])
    (fun _ _ ↦ hp.contDiffAt) fun _ _ ↦ (r.contDiff_polynomialEvalₗ (n := 1)).contDiffAt
  simp only [trace_fderiv_toLp_polynomialEvalₗ, ← normalComp_eq_inner] at h
  simp only [inner_gradient_right, conj_trivial, h]
  ring

end Affine.Simplex
