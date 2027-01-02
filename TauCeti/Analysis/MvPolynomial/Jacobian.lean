/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.Topology.Algebra.Algebra

/-!
# Analytic derivatives of multivariate polynomial families

The formal partial derivatives of a multivariate polynomial give its Fréchet derivative on the
finite coordinate space over any nontrivially normed field. For a family of equations, with the
product topology on its target, this identifies the analytic derivative with the linear map of
`TauCeti.jacobiMatrixAt`. In particular the derivative is surjective exactly when the Jacobian
matrix is, and the evaluation map of the family is analytic. Applied to a direction and read in a
single coordinate, the derivative is the corresponding entry of the Jacobian matrix-vector product
(`TauCeti.fderiv_eval_family_apply`); for a homogeneous family the radial direction lies in its
kernel at every common zero, including the origin
(`TauCeti.fderiv_eval_family_apply_self_eq_zero`). For a single polynomial, read as a
scalar-valued function, the derivative is surjective exactly where some partial derivative does
not vanish (`MvPolynomial.surjective_fderiv_eval_iff`).

For real or complex Euclidean coordinate spaces, we also give the derivative applied to an
arbitrary direction and to a standard coordinate direction, and record that evaluating a polynomial
over any normed commutative `𝕜`-algebra (`[RCLike 𝕜]`) on `EuclideanSpace 𝕜 σ` is `C^k` for every
`k : ℕ∞ω` (`MvPolynomial.contDiff_eval_euclidean_algebraMap`).
-/

public section

open MvPolynomial

variable {𝕜 σ ι : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]

/-- The derivative of polynomial evaluation is the sum of its evaluated formal partial
derivatives times the coordinate projections. -/
theorem MvPolynomial.hasFDerivAt_eval (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasFDerivAt (fun y ↦ eval y p)
      (∑ j, eval x (pderiv j p) • (ContinuousLinearMap.proj j : (σ → 𝕜) →L[𝕜] 𝕜)) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    convert! hasFDerivAt_const (𝕜 := 𝕜) a x using 1
    · simp
    · ext y
      simp
  | add p q hp hq =>
    convert! hp.add hq using 1
    · ext y
      simp
    · ext y
      simp [Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    convert! hp.mul (hasFDerivAt_apply i x) using 1
    · ext y
      simp
    · ext y
      simp [Finset.sum_add_distrib, mul_add, Finset.mul_sum,
        Pi.single_apply, apply_ite, mul_comm, mul_left_comm]

omit [Fintype σ] in
/-- **The Jacobian criterion for a single polynomial.** The derivative of polynomial evaluation
at `x` is surjective exactly when some formal partial derivative of the polynomial is nonzero
at `x`. -/
theorem MvPolynomial.surjective_fderiv_eval_iff [Finite σ] (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    Function.Surjective (fderiv 𝕜 (fun y ↦ eval y p) x) ↔ ∃ j, eval x (pderiv j p) ≠ 0 := by
  classical
  let := Fintype.ofFinite σ
  rw [(p.hasFDerivAt_eval x).fderiv]
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ c ↦ ⟨Pi.single j (c / eval x (pderiv j p)), ?_⟩⟩
  · by_contra! h0
    obtain ⟨y, hy⟩ := h 1
    simp [h0] at hy
  · simp [Pi.single_apply, mul_div_cancel₀ _ hj]

section

variable {𝕜 : Type*} [RCLike 𝕜]

namespace MvPolynomial

/-- The Fréchet derivative of polynomial evaluation on Euclidean space, applied to a direction,
is the evaluated formal gradient paired with that direction. -/
theorem fderiv_eval_euclidean_apply (p : MvPolynomial σ 𝕜)
    (x v : EuclideanSpace 𝕜 σ) :
    fderiv 𝕜 (fun y : EuclideanSpace 𝕜 σ ↦ eval y p) x v =
      ∑ i, eval x (pderiv i p) * v i := by
  have h := (p.hasFDerivAt_eval (EuclideanSpace.equiv σ 𝕜 x)).comp x
    (EuclideanSpace.equiv σ 𝕜).hasFDerivAt
  simpa [PiLp.coe_continuousLinearEquiv, Function.comp_def] using
    congrArg (fun L ↦ L v) h.fderiv

omit [Fintype σ] in
/-- Differentiating polynomial evaluation in a standard coordinate direction gives evaluation
of the corresponding formal partial derivative. This also simplifies derivatives along
`EuclideanSpace.basisFun`, whose simp normal form is `EuclideanSpace.single i 1`. -/
@[simp]
theorem fderiv_eval_euclidean_single [Finite σ] [DecidableEq σ] (p : MvPolynomial σ 𝕜)
    (x : EuclideanSpace 𝕜 σ) (i : σ) :
    fderiv 𝕜 (fun y : EuclideanSpace 𝕜 σ ↦ eval y p) x
      (EuclideanSpace.single i 1) = eval x (pderiv i p) := by
  let := Fintype.ofFinite σ
  simp [fderiv_eval_euclidean_apply, PiLp.single_apply]

open scoped ContDiff in
/-- Evaluating a polynomial over a normed commutative `𝕜`-algebra (`[RCLike 𝕜]`) on
`EuclideanSpace 𝕜 σ` is `C^k` for every `k : ℕ∞ω` (in particular analytic for `k = ω`). -/
theorem contDiff_eval_euclidean_algebraMap {R : Type*} [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {k : ℕ∞ω} (p : MvPolynomial σ R) :
    ContDiff 𝕜 k fun x : EuclideanSpace 𝕜 σ ↦ eval (fun i ↦ algebraMap 𝕜 R (x i)) p := by
  have h := (AnalyticOnNhd.eval_continuousLinearMap'
    (fun i ↦ (algebraMapCLM 𝕜 R).comp (EuclideanSpace.proj i)) p).contDiff (n := k)
  simpa only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
    algebraMapCLM_apply] using h

end MvPolynomial

end

namespace TauCeti

/-- The analytic derivative of a polynomial family is its Jacobian matrix, viewed as a
continuous linear map. -/
theorem hasFDerivAt_eval_family (p : ι → MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasFDerivAt (fun y ↦ fun i ↦ eval y (p i))
      (ContinuousLinearMap.pi fun i ↦
        ∑ j, eval x (pderiv j (p i)) •
          (ContinuousLinearMap.proj j : (σ → 𝕜) →L[𝕜] 𝕜)) x :=
  hasFDerivAt_pi.mpr fun i ↦ (p i).hasFDerivAt_eval x

/-- The Fréchet derivative of a polynomial family agrees with its formal Jacobian. -/
theorem fderiv_eval_family (p : ι → MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    (fderiv 𝕜 (fun y ↦ fun i ↦ eval y (p i)) x).toLinearMap =
      (jacobiMatrixAt p x).mulVecLin := by
  classical
  rw [(hasFDerivAt_eval_family p x).fderiv]
  ext y i
  simp [Matrix.mulVec, dotProduct]

/-- The Fréchet derivative of a polynomial family, applied to a direction and read in one
coordinate, is the corresponding entry of the Jacobian matrix-vector product. -/
theorem fderiv_eval_family_apply (p : ι → MvPolynomial σ 𝕜) (x v : σ → 𝕜) (j : ι) :
    fderiv 𝕜 (fun y ↦ fun i ↦ eval y (p i)) x v j = (jacobiMatrixAt p x).mulVec v j := by
  have h := congrArg (fun L : (σ → 𝕜) →ₗ[𝕜] (ι → 𝕜) ↦ L v j) (fderiv_eval_family p x)
  simpa using h

omit [Fintype σ] in
/-- Euler's identity at a common zero of a homogeneous family: the radial direction lies in the
kernel of the Fréchet derivative, including at the origin. -/
theorem fderiv_eval_family_apply_self_eq_zero [Finite σ] {p : ι → MvPolynomial σ 𝕜} {d : ι → ℕ}
    (hp : ∀ i, (p i).IsHomogeneous (d i)) {x : σ → 𝕜} (hx : ∀ i, eval x (p i) = 0) :
    fderiv 𝕜 (fun y ↦ fun i ↦ eval y (p i)) x x = 0 := by
  cases nonempty_fintype σ
  simpa [jacobiMatrixAt_mulVec_self_eq_zero hp hx]
    using congrArg (fun L : (σ → 𝕜) →ₗ[𝕜] (ι → 𝕜) ↦ L x) (fderiv_eval_family p x)

/-- The Fréchet derivative of a polynomial family is surjective exactly when its Jacobian matrix
is. -/
theorem surjective_fderiv_eval_family_iff (p : ι → MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    Function.Surjective (fderiv 𝕜 (fun y ↦ fun i ↦ eval y (p i)) x) ↔
      Function.Surjective (jacobiMatrixAt p x).mulVec := by
  have h := congrArg (fun T : (σ → 𝕜) →ₗ[𝕜] (ι → 𝕜) ↦ ⇑T) (fderiv_eval_family p x)
  simp only [ContinuousLinearMap.coe_coe, Matrix.coe_mulVecLin] at h
  rw [h]

/-- The evaluation map of a polynomial family is analytic. -/
theorem analyticOnNhd_eval_family [Fintype ι] (p : ι → MvPolynomial σ 𝕜) :
    AnalyticOnNhd 𝕜 (fun x : σ → 𝕜 ↦ fun i ↦ eval x (p i)) Set.univ :=
  AnalyticOnNhd.pi fun i ↦
    AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id 𝕜 (σ → 𝕜)) (p i)

end TauCeti
