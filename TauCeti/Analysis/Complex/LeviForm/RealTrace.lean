/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Matrix.Hermitian.Dual
public import TauCeti.LinearAlgebra.Matrix.Realify
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.Realify
import TauCeti.Topology.Algebra.Matrix.Realify
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Real principal coefficients of the Levi form

The real trace pairing of a complex matrix with the Levi-form matrix equals one
quarter of the trace pairing of its realification with the real second derivative.
The two real coordinate directions associated to a complex vector are the vector
itself and its multiple by the imaginary unit. Reading a function through the coordinates of
a basis turns its Levi matrix on that basis into its Levi matrix on the standard vectors.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Matrix
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

namespace TauCeti

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι]

/-- The Levi-form trace pairing is a real second-derivative contraction with the realified
coefficient matrix. The identity applies to any family of test vectors. -/
theorem re_trace_mul_leviForm_eq_trace_realify_mul
    (f : V → ℝ) (x : V) (v : ι → V) (A : Matrix ι ι ℂ) :
    (A * Matrix.of (fun i j ↦ leviForm f x (v i) (v j))).trace.re =
      (A.realify * Matrix.of (fun i j ↦ fderiv ℝ (fderiv ℝ f) x
        (Sum.elim v (fun k ↦ I • v k) i) (Sum.elim v (fun k ↦ I • v k) j))).trace / 4 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    realify_apply_inl_inl, realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr]
  simp only [← Complex.reCLM_apply, map_sum]
  simp only [Complex.reCLM_apply, Complex.mul_re, re_leviForm_apply, im_leviForm_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im]
  ring

local notation "Hermitian" => selfAdjoint.submodule ℝ (Matrix ι ι ℂ)

omit [Fintype ι] in
/-- The matrix of a Levi form on a family of complex tangent vectors. -/
def leviFormMatrix (f : V → ℝ) (x : V) (v : ι → V) (hf : ContDiffAt ℝ 2 f x) :
    Hermitian := by
  let H : Matrix ι ι ℂ := Matrix.of (fun i j ↦ leviForm f x (v i) (v j))
  have hH : H.IsHermitian := by
    ext i j
    simp only [H, conjTranspose_apply, Matrix.of_apply]
    exact LinearMap.isSymm_def.1 (isSymm_leviForm hf) _ _
  exact ⟨H, hH.isSelfAdjoint⟩

omit [Fintype ι] in
/-- The matrix entries of the Levi form are the values on the selected vectors. -/
@[simp]
theorem coe_leviFormMatrix (f : V → ℝ) (x : V) (v : ι → V) (hf : ContDiffAt ℝ 2 f x) :
    (leviFormMatrix f x v hf : Matrix ι ι ℂ) = Matrix.of (fun i j ↦ leviForm f x (v i) (v j)) :=
  (rfl)

/-- Reading a function through the coordinates of a finite basis `b`, its Levi matrix on the
standard vectors is its Levi matrix on `b`. -/
theorem _root_.Module.Basis.leviFormMatrix_comp_equivFunL_symm [DecidableEq ι]
    (b : Module.Basis ι ℂ V) {f : V → ℝ} {ζ : ι → ℂ} {x : V} (hx : b.equivFunL.symm ζ = x)
    (hf : ContDiffAt ℝ 2 f x) (hcd : ContDiffAt ℝ 2 (f ∘ b.equivFunL.symm) ζ) :
    leviFormMatrix (f ∘ b.equivFunL.symm) ζ (fun i ↦ Pi.single i 1) hcd =
      leviFormMatrix f x b hf := by
  subst hx
  ext1
  rw [coe_leviFormMatrix, coe_leviFormMatrix]
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply,
    leviForm_comp_apply hf b.equivFunL.symm.contDiff.contDiffAt, ContinuousLinearEquiv.fderiv,
    ContinuousLinearEquiv.coe_coe]
  simp only [b.equivFunL_symm_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The real principal matrix attached to a real linear functional on complex Hermitian matrices.
The factor of one quarter is kept outside the real matrix in the Levi contraction formula. -/
def _root_.ContinuousLinearMap.leviPrincipalMatrix (L : Hermitian →L[ℝ] ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  (L.hermitianTraceDual : Matrix ι ι ℂ).realify

/-- The Levi principal matrix is the realification of the Hermitian trace representative. -/
theorem _root_.ContinuousLinearMap.leviPrincipalMatrix_def (L : Hermitian →L[ℝ] ℝ) :
    L.leviPrincipalMatrix = (L.hermitianTraceDual : Matrix ι ι ℂ).realify := by
  rfl

/-- A functional on Levi matrices acts as contraction with its real principal matrix. -/
theorem _root_.ContinuousLinearMap.apply_leviFormMatrix (L : Hermitian →L[ℝ] ℝ)
    (f : V → ℝ) (x : V) (v : ι → V) (hf : ContDiffAt ℝ 2 f x) :
    L (leviFormMatrix f x v hf) =
      (L.leviPrincipalMatrix * Matrix.of (fun i j ↦ fderiv ℝ (fderiv ℝ f) x
        (Sum.elim v (fun k ↦ I • v k) i) (Sum.elim v (fun k ↦ I • v k) j))).trace / 4 := by
  rw [hermitianTraceDual_apply, RCLike.re_eq_complex_re, coe_leviFormMatrix]
  exact re_trace_mul_leviForm_eq_trace_realify_mul f x v L.hermitianTraceDual

/-- Positive rank-one directions give a positive definite real principal matrix. -/
theorem _root_.ContinuousLinearMap.posDef_leviPrincipalMatrix (L : Hermitian →L[ℝ] ℝ)
    (hL : ∀ v : ι → ℂ, v ≠ 0 →
      0 < L ⟨vecMulVec v (star v), (posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩) :
    (L.leviPrincipalMatrix).PosDef :=
  posDef_realify_iff.mpr (L.posDef_hermitianTraceDual hL)

/-- The real principal matrix varies continuously with the spectral linear functional. -/
theorem _root_.ContinuousLinearMap.continuous_leviPrincipalMatrix :
    Continuous (leviPrincipalMatrix (ι := ι)) :=
  isClosedEmbedding_realify.continuous.comp
    (continuous_subtypeVal.comp continuous_hermitianTraceDual)

/-- In the split real coordinates of a complex coordinate chart, applying a functional to
the Levi form is the nondivergence second-order operator with the real principal matrix. -/
theorem _root_.ContinuousLinearMap.apply_leviFormMatrix_splitCoordinates [DecidableEq ι]
    (L : Hermitian →L[ℝ] ℝ) (f : (ι → ℂ) → ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) (hf : ContDiffAt ℝ 2 f ((complexToRealEuclidean ι).symm x)) :
    L (leviFormMatrix f ((complexToRealEuclidean ι).symm x) (fun i ↦ Pi.single i 1) hf) =
      (∑ i, ∑ j, L.leviPrincipalMatrix i j *
        fderiv ℝ (fderiv ℝ (f ∘ (complexToRealEuclidean ι).symm)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) / 4 := by
  let τ := (complexToRealEuclidean ι).symm.toContinuousLinearMap
  have hτ (i : ι ⊕ ι) : τ (EuclideanSpace.single i 1) =
      Sum.elim (fun k ↦ Pi.single k (1 : ℂ)) (fun k ↦ I • Pi.single k (1 : ℂ)) i := by
    ext j
    cases i with
    | inl i => by_cases h : j = i <;> simp [τ, complexToRealEuclidean_symm_apply, h]
    | inr i => by_cases h : j = i <;>
        simp [τ, complexToRealEuclidean_symm_apply, Pi.smul_apply, smul_eq_mul, h]
  have hfτ : ContDiffAt ℝ 2 f (τ x) := hf
  have hu : ContDiffAt ℝ 2 (f ∘ τ) x := hfτ.comp x τ.contDiff.contDiffAt
  have hess (j i : ι ⊕ ι) :
      fderiv ℝ (fderiv ℝ (f ∘ τ)) x
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ f) (τ x)
          (Sum.elim (fun k ↦ Pi.single k (1 : ℂ)) (fun k ↦ I • Pi.single k (1 : ℂ)) j)
          (Sum.elim (fun k ↦ Pi.single k (1 : ℂ)) (fun k ↦ I • Pi.single k (1 : ℂ)) i) := by
    simpa only [← hτ, τ, ContinuousLinearEquiv.coe_coe] using
      (complexToRealEuclidean ι).symm.fderiv_fderiv_comp_right_apply_apply f x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  rw [apply_leviFormMatrix]
  apply congrArg (· / 4)
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  apply congrArg (L.leviPrincipalMatrix i j * ·)
  exact (hess j i).symm.trans (hu.isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))

end TauCeti
