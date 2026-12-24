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
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Distribution.TestFunction.Divergence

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
  have hd : DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) y) x :=
    (contDiff_euclidean.2 fun i ↦ (p i).contDiff_polynomialEvalₗ (n := 1)).differentiable
      one_ne_zero x
  rw [trace_fderiv_eq_sum_fderiv_apply_single hd, polyDivergence_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (p i).fderiv_polynomialEvalₗ_single x i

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
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ ι) = n := by rw [finrank_euclideanSpace, hι]
  have hr : ContDiff ℝ 1 (polynomialEvalₗ ι r) := r.contDiff_polynomialEvalₗ
  have hp : ContDiff ℝ 1 fun y ↦ WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) y :=
    contDiff_euclidean.2 fun i ↦ (p i).contDiff_polynomialEvalₗ
  have h := K.setIntegral_trace_fderiv_eq_sum_setIntegral_inner hrank hn
    (u := fun y ↦ polynomialEvalₗ ι r y • WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) y)
    fun x _ ↦ (hr.smul hp).contDiffAt
  simp only [trace_fderiv_smul (hr.differentiable one_ne_zero _) (hp.differentiable one_ne_zero _),
    trace_fderiv_toLp_polynomialEvalₗ, real_inner_smul_left, ← normalComp_eq_inner] at h
  have hdiv : IntegrableOn
      (fun x ↦ polynomialEvalₗ ι r x * polynomialEvalₗ ι (polyDivergence p) x) K.closedInterior :=
    (hr.continuous.mul (contDiff_polynomialEvalₗ (n := 0) _).continuous).continuousOn
      |>.integrableOn_compact K.isCompact_closedInterior
  have hgrad : IntegrableOn (fun x ↦ fderiv ℝ (polynomialEvalₗ ι r) x
      (WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (p i) x)) K.closedInterior :=
    ((hr.continuous_fderiv one_ne_zero).clm_apply hp.continuous).continuousOn
      |>.integrableOn_compact K.isCompact_closedInterior
  rw [integral_add hdiv hgrad] at h
  simp only [inner_gradient_right, conj_trivial, mul_comm _ (polynomialEvalₗ ι r _)]
  linarith

end TauCeti
