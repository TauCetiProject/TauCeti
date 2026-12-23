/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
public import TauCeti.Analysis.MvPolynomial.RaviartThomasTrace
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Green's formula for polynomials on a simplex

For a polynomial vector field `p` and a polynomial `r` on a simplex `K` of dimension `n ≥ 2` in
`ℝⁿ`, Green's formula reads

`∫_K p · ∇r = -∫_K (div p) r + ∑ₐ ∫_{Fₐ} (p · nₐ) r`,

where `Fₐ` are the facets of `K` and `nₐ` their outward unit normals
(`Affine.Simplex.setIntegral_inner_gradient_eq`). Divergence and normal component are the formal
ones, `TauCeti.polyDivergence` and `TauCeti.normalComp`. It is the divergence theorem on a simplex
for the field `r p`.
-/

public section

open MeasureTheory MvPolynomial TauCeti
open scoped Gradient RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The trace of the derivative of a polynomial vector field is its formal divergence. -/
theorem trace_fderiv_toLp_polynomialEvalₗ (p : ι → MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) :
    LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ (fun y ↦ WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) y) x :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      polynomialEvalₗ ι (polyDivergence p) x := by
  classical
  have hd (i : ι) :
      HasFDerivAt (polynomialEvalₗ ι (p i)) (fderiv ℝ (polynomialEvalₗ ι (p i)) x) x :=
    (((p i).contDiff_polynomialEvalₗ (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  have h : HasFDerivAt (fun y ↦ WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) y)
      ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i ↦ fderiv ℝ (polynomialEvalₗ ι (p i)) x) x :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_pi.2 hd)
  rw [h.fderiv, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ), polyDivergence_apply,
    map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (p i).fderiv_polynomialEvalₗ_single x i]
  simp [EuclideanSpace.inner_single_left]

/-- The normal component of a polynomial vector field is its inner product with the normal. -/
theorem normalComp_eq_inner (p : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) :
    normalComp p n x = ⟪WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) x, n⟫ := by
  simp [normalComp_def, PiLp.inner_apply]

/-- **Green's formula on a simplex**, for a polynomial vector field `p` and a polynomial `r`: with
the outward unit normals `nₐ` of the facets `Fₐ` of an `n`-simplex `K` of `ℝⁿ`, `n ≥ 2`,
`∫_K p · ∇r = -∫_K (div p) r + ∑ₐ ∫_{Fₐ} (p · nₐ) r`. -/
theorem _root_.Affine.Simplex.setIntegral_inner_gradient_eq {n : ℕ} [NeZero n]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ ι) n) (hι : Fintype.card ι = n) (hn : 2 ≤ n)
    (p : ι → MvPolynomial ι ℝ) (r : MvPolynomial ι ℝ) :
    ∫ x in K.closedInterior, ⟪WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) x,
        ∇ (polynomialEvalₗ ι r) x⟫ =
      -(∫ x in K.closedInterior, polynomialEvalₗ ι (polyDivergence p) x * polynomialEvalₗ ι r x) +
        ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
          normalComp p (K.facetNormal a) x * polynomialEvalₗ ι r x ∂μHE[n - 1] := by
  classical
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ ι) = n := by rw [finrank_euclideanSpace, hι]
  have hcont (s : MvPolynomial ι ℝ) : Continuous (polynomialEvalₗ ι s) :=
    (s.contDiff_polynomialEvalₗ (n := 0)).continuous
  have h := K.setIntegral_trace_fderiv_eq_sum_setIntegral_inner hrank hn
    (u := fun y ↦ WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i * r) y) fun x _ ↦
      (contDiff_euclidean.2 fun i ↦ (p i * r).contDiff_polynomialEvalₗ).contDiffAt
  simp only [trace_fderiv_toLp_polynomialEvalₗ fun i ↦ p i * r, ← normalComp_eq_inner] at h
  have hdiv (x : EuclideanSpace ℝ ι) :
      polynomialEvalₗ ι (polyDivergence fun i ↦ p i * r) x =
        polynomialEvalₗ ι (polyDivergence p) x * polynomialEvalₗ ι r x +
          ⟪WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) x, ∇ (polynomialEvalₗ ι r) x⟫ := by
    rw [r.gradient_polynomialEvalₗ, inner_sum]
    simp [Finset.sum_add_distrib, Finset.mul_sum, inner_smul_right,
      EuclideanSpace.inner_single_right, mul_comm]
  have hnorm (a : Fin (n + 1)) (x : EuclideanSpace ℝ ι) :
      normalComp (fun i ↦ p i * r) (K.facetNormal a) x =
        normalComp p (K.facetNormal a) x * polynomialEvalₗ ι r x := by
    simp [normalComp_def, Finset.sum_mul, mul_assoc]
  have hgrad : Continuous fun x ↦
      ⟪WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) x, ∇ (polynomialEvalₗ ι r) x⟫ := by
    have := ((hcont (polyDivergence fun i ↦ p i * r)).sub
      ((hcont (polyDivergence p)).mul (hcont r)))
    exact this.congr fun x ↦ by rw [Pi.sub_apply, Pi.mul_apply, hdiv]; ring
  simp only [hdiv, hnorm] at h
  have hint : IntegrableOn
      (fun x ↦ polynomialEvalₗ ι (polyDivergence p) x * polynomialEvalₗ ι r x) K.closedInterior :=
    ((hcont _).mul (hcont r)).continuousOn.integrableOn_compact K.isCompact_closedInterior
  rw [integral_add hint (hgrad.continuousOn.integrableOn_compact K.isCompact_closedInterior)] at h
  linarith

end TauCeti
