/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Asymptotics.LaplaceMethod.CriticalPointCoeff
public import TauCeti.Analysis.Distribution.SchwartzSpace.QuadDiffOp
public import TauCeti.LinearAlgebra.Matrix.Signature
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Fourier.StationaryPhase.Fresnel
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The stationary phase expansion for a quadratic phase in coordinates

Let `H` be a symmetric invertible real `m × m` matrix and `F` a Schwartz function on `ℝ^m`. With
`Q = ∑ᵢⱼ (H⁻¹)ᵢⱼ ∂ᵢ∂ⱼ` and

`P(λ) = (2π/λ)^{m/2} |det H|^{-1/2} exp (iπ sgn H / 4)`,

the oscillatory integral with phase `λ (x - x₀)ᵀ H (x - x₀) / 2` has the expansion

`∫ exp (i λ (x - x₀)ᵀ H (x - x₀) / 2) F(x) dx`
`  = P(λ) ∑_{ν<n} (i / (2λ))^ν / ν! · Q^ν F(x₀) + O(λ^{-(m/2+n)})`

to every order `n`, with a constant valid for all `λ > 0`
(`Matrix.IsSymm.exists_norm_integral_cexp_mul_sub_sum_le`).

This is `IsSelfAdjoint.norm_integral_cexp_inner_mul_sub_sum_le`, the coordinate-free expansion on a
finite-dimensional inner product space, read on `Fin m → ℝ` in the notation
`TauCeti.quadDiffOp` of the coefficients `TauCeti.criticalPointCoeff` of the general expansion at a
nondegenerate critical point.

## Main declarations

* `TauCeti.stationaryPhaseFactor`: the factor `P(λ)`, with its norm
  `TauCeti.norm_stationaryPhaseFactor`.
* `SchwartzMap.quadDiffOpCLM_toEuclideanCLM_apply`,
  `SchwartzMap.quadDiffOpCLM_toEuclideanCLM_pow_apply`: on Euclidean space, the coordinate-free
  operator `SchwartzMap.quadDiffOpCLM` of a matrix and its powers are `TauCeti.quadDiffOp` and its
  iterates.
* `Matrix.IsSymm.exists_norm_integral_cexp_mul_sub_sum_le`: the expansion.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  1990, Lemma 7.7.3.
* M. Zworski, *Semiclassical Analysis*, American Mathematical Society, 2012, Theorem 3.13.
-/

public section

open Complex Finset LineDeriv Matrix MeasureTheory
open scoped FourierTransform LineDeriv Nat Real RealInnerProductSpace SchwartzMap

namespace TauCeti

variable {m : ℕ}

/-- The factor `(2π/λ)^{m/2} |det H|^{-1/2} exp (iπ sgn H / 4)` in front of the stationary phase
expansion at a critical point with Hessian matrix `H`. -/
noncomputable def stationaryPhaseFactor (H : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ) : ℂ :=
  (((2 * π / lam) ^ ((m : ℝ) / 2) * |H.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    cexp (π * I * Matrix.signature H / 4)

/-- The defining formula of `stationaryPhaseFactor`. -/
theorem stationaryPhaseFactor_def (H : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ) :
    stationaryPhaseFactor H lam =
      (((2 * π / lam) ^ ((m : ℝ) / 2) * |H.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (π * I * Matrix.signature H / 4) :=
  (rfl)

/-- The factor `stationaryPhaseFactor H λ` is a constant multiple of `λ^{-m/2}` in norm. -/
theorem norm_stationaryPhaseFactor (H : Matrix (Fin m) (Fin m) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖stationaryPhaseFactor H lam‖ =
      (2 * π) ^ ((m : ℝ) / 2) * |H.det| ^ (-(1 / 2 : ℝ)) * lam ^ (-((m : ℝ) / 2)) := by
  have hexp : (π * I * Matrix.signature H / 4 : ℂ) =
      ((π * Matrix.signature H / 4 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [stationaryPhaseFactor_def, hexp, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.div_rpow (by positivity) hlam.le, Real.rpow_neg hlam.le]
  ring

/-! ### The operator `∑ᵢⱼ Bᵢⱼ ∂ᵢ∂ⱼ` on Euclidean space -/

section QuadDiffOp

variable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 ℂ]

/-- On Euclidean space, the operator `SchwartzMap.quadDiffOpCLM` of a matrix `B` is
`TauCeti.quadDiffOp B` in coordinates. -/
theorem _root_.SchwartzMap.quadDiffOpCLM_toEuclideanCLM_apply (B : Matrix (Fin m) (Fin m) ℝ)
    (a : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (y : EuclideanSpace ℝ (Fin m)) :
    SchwartzMap.quadDiffOpCLM 𝕜 ℂ (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B) a y =
      quadDiffOp (B.map ((↑) : ℝ → ℂ)) (fun x ↦ a (WithLp.toLp 2 x)) (WithLp.ofLp y) := by
  have hsecond (v w : EuclideanSpace ℝ (Fin m)) : (∂_{v} (∂_{w} a)) y =
      fderiv ℝ (fderiv ℝ fun x ↦ a (WithLp.toLp 2 x)) (WithLp.ofLp y) (WithLp.ofLp v)
        (WithLp.ofLp w) := by
    rw [← iteratedFDeriv_two_comp_ofLp_apply]
    simp only [WithLp.toLp_ofLp]
    rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, iteratedLineDerivOp_succ_left,
      iteratedLineDerivOp_one]
    simp [Fin.tail_def]
  rw [SchwartzMap.quadDiffOpCLM_apply_eq_sum 𝕜 (EuclideanSpace.basisFun (Fin m) ℝ),
    _root_.sum_apply, quadDiffOp_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : B *ᵥ Pi.single j 1 = ∑ i, B i j • (Pi.single i 1 : Fin m → ℝ) := by
    rw [mulVec_single_one]
    exact pi_eq_sum_univ' _
  rw [hsecond, ofLp_toEuclideanCLM, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, hcol]
  simp

/-- On Euclidean space, the powers of the operator `SchwartzMap.quadDiffOpCLM` of a matrix `B` are
the iterates of `TauCeti.quadDiffOp B` in coordinates. -/
theorem _root_.SchwartzMap.quadDiffOpCLM_toEuclideanCLM_pow_apply (B : Matrix (Fin m) (Fin m) ℝ)
    (n : ℕ) (a : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (y : EuclideanSpace ℝ (Fin m)) :
    (SchwartzMap.quadDiffOpCLM 𝕜 ℂ (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B) ^ n) a y =
      (quadDiffOp (B.map ((↑) : ℝ → ℂ)))^[n] (fun x ↦ a (WithLp.toLp 2 x)) (WithLp.ofLp y) := by
  induction n generalizing a with
  | zero => rw [pow_zero, one_apply_eq_self, Function.iterate_zero_apply, WithLp.toLp_ofLp]
  | succ n ih =>
    have h : (fun x ↦ SchwartzMap.quadDiffOpCLM 𝕜 ℂ (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B) a
        (WithLp.toLp 2 x)) =
          quadDiffOp (B.map ((↑) : ℝ → ℂ)) fun x ↦ a (WithLp.toLp 2 x) :=
      funext fun x ↦ by rw [SchwartzMap.quadDiffOpCLM_toEuclideanCLM_apply, WithLp.ofLp_toLp]
    rw [pow_succ, mul_apply_eq_comp, ih, h, ← Function.iterate_succ_apply]

end QuadDiffOp

/-! ### The expansion -/

/-- The Fresnel expansion `IsSelfAdjoint.norm_integral_cexp_inner_mul_sub_sum_le` for the operator
of a symmetric invertible matrix on Euclidean space. -/
private theorem norm_integral_euclideanSpace_sub_sum_le {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsSymm) (hdet : H.det ≠ 0) (a : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (n : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    ‖(∫ y, cexp (((lam * (WithLp.ofLp y ⬝ᵥ H *ᵥ WithLp.ofLp y / 2) : ℝ) : ℂ) * I) * a y) -
        stationaryPhaseFactor H lam * ∑ ν ∈ range n, (I / (2 * lam)) ^ ν / (ν ! : ℂ) *
          (SchwartzMap.quadDiffOpCLM ℂ ℂ (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) H⁻¹) ^ ν) a 0‖ ≤
      ‖stationaryPhaseFactor H lam‖ * ((2 * lam)⁻¹ ^ n / (n ! : ℝ) * ∫ ξ,
        ‖𝓕 ((SchwartzMap.quadDiffOpCLM ℂ ℂ
          (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) H⁻¹) ^ n) a) ξ‖) := by
  let Q := H.toEuclideanCLE hdet
  have hQ (x) : ⟪Q x, x⟫ = WithLp.ofLp x ⬝ᵥ H *ᵥ WithLp.ofLp x := by
    rw [real_inner_comm, ← ContinuousLinearEquiv.coe_coe, coe_toEuclideanCLE, inner_toEuclideanCLM]
  have hQsymm : (Q.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) =
      toEuclideanCLM (n := Fin m) (𝕜 := ℝ) H⁻¹ :=
    ContinuousLinearMap.ext fun x ↦ by
      rw [ContinuousLinearEquiv.coe_coe, toEuclideanCLE_symm_apply, toEuclideanCLM_apply]
  have hQself : IsSelfAdjoint (Q : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) := by
    have hHself : IsSelfAdjoint H := by
      rw [isSelfAdjoint_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hH.eq]
    rw [coe_toEuclideanCLE]
    exact hHself.map (toEuclideanCLM (n := Fin m) (𝕜 := ℝ))
  have hdetQ : LinearMap.det ((Q : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = H.det := by
    rw [coe_toEuclideanCLE]
    exact det_toEuclideanCLM H
  -- The quadratic form of `Q` is that of `H`, read on Euclidean space.
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  let q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin m)) := H.toQuadraticForm'.comp e.toLinearMap
  have hq (x) : q x = ⟪Q x, x⟫ := by
    rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv,
      toQuadraticForm'_apply, hQ]
  have hneg : sigNeg q = sigNeg H.toQuadraticForm' :=
    QuadraticForm.sigNeg_comp_of_surjective _ e.surjective
  have hfactor : (((2 * π / lam) ^ ((m : ℝ) / 2) * |H.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      cexp (((π / 4 * ((m : ℝ) - 2 * sigNeg q)) : ℝ) * I) = stationaryPhaseFactor H lam := by
    rw [stationaryPhaseFactor_def, hH.signature_eq_rank_sub_two_mul_sigNeg, hneg,
      rank_of_isUnit H ((isUnit_iff_isUnit_det H).2 (isUnit_iff_ne_zero.2 hdet)), Fintype.card_fin]
    congr 2
    push_cast
    ring
  have hmain := hQself.norm_integral_cexp_inner_mul_sub_sum_le hq a n hlam
  have hnorm : (2 * π / lam) ^ ((m : ℝ) / 2) * |H.det| ^ (-(1 / 2 : ℝ)) =
      ‖stationaryPhaseFactor H lam‖ := by
    rw [← hfactor, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hdetQ, finrank_euclideanSpace_fin, hfactor, hQsymm, hnorm] at hmain
  simpa only [hQ, mul_div_assoc] using hmain

/-- **The stationary phase expansion for a quadratic phase.** For a symmetric invertible matrix
`H` and a Schwartz function `F` on `ℝ^m`, the integral
`∫ exp (i λ (x - x₀)ᵀH(x - x₀) / 2) F(x) dx` differs from
`(2π/λ)^{m/2} |det H|^{-1/2} exp (iπ sgn H / 4) ∑_{ν<n} (i/(2λ))^ν/ν! · Q^ν F(x₀)`, with
`Q = ∑ᵢⱼ (H⁻¹)ᵢⱼ ∂ᵢ∂ⱼ`, by at most `C λ^{-(m/2+n)}` for all `λ > 0`. -/
theorem _root_.Matrix.IsSymm.exists_norm_integral_cexp_mul_sub_sum_le
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsSymm) (hdet : H.det ≠ 0) (F : 𝓢(Fin m → ℝ, ℂ))
    (x₀ : Fin m → ℝ) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ‖(∫ x, cexp (((lam * ((x - x₀) ⬝ᵥ (H *ᵥ (x - x₀)) / 2) : ℝ) : ℂ) * I) * F x) -
        stationaryPhaseFactor H lam * ∑ ν ∈ range n, (I / (2 * lam)) ^ ν / (ν ! : ℂ) *
          (quadDiffOp (H⁻¹.map ((↑) : ℝ → ℂ)))^[ν] F x₀‖ ≤
        C * lam ^ (-((m : ℝ) / 2 + n)) := by
  -- `F`, recentred at `x₀` and read on Euclidean space.
  let a : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m ↦ ℝ) (F.compSubConstCLM ℂ (-x₀))
  have ha (y) : a y = F (x₀ + WithLp.ofLp y) := by
    simp [a, add_comm, PiLp.coe_continuousLinearEquiv]
  let D := SchwartzMap.quadDiffOpCLM ℂ ℂ (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) H⁻¹)
  let c : ℝ := (2 * π) ^ ((m : ℝ) / 2) * |H.det| ^ (-(1 / 2 : ℝ))
  let J : ℝ := ∫ ξ, ‖𝓕 ((D ^ n) a) ξ‖
  have hJ : 0 ≤ J := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨c * (2⁻¹ ^ n / (n ! : ℝ)) * J, mul_nonneg (by positivity) hJ, fun lam hlam ↦ ?_⟩
  have hint : ∫ x, cexp (((lam * ((x - x₀) ⬝ᵥ (H *ᵥ (x - x₀)) / 2) : ℝ) : ℂ) * I) * F x =
      ∫ y, cexp (((lam * (WithLp.ofLp y ⬝ᵥ H *ᵥ WithLp.ofLp y / 2) : ℝ) : ℂ) * I) * a y := by
    rw [← integral_add_left_eq_self _ x₀, ← (PiLp.volume_preserving_ofLp (Fin m)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurableEmbedding]
    simp only [add_sub_cancel_left, ha]
  have hvalue (ν : ℕ) : (quadDiffOp (H⁻¹.map ((↑) : ℝ → ℂ)))^[ν] F x₀ = (D ^ ν) a 0 := by
    have haF : (fun x ↦ a (WithLp.toLp 2 x)) = fun x ↦ F (x₀ + x) :=
      funext fun x ↦ by rw [ha, WithLp.ofLp_toLp]
    rw [SchwartzMap.quadDiffOpCLM_toEuclideanCLM_pow_apply, haF, iterate_quadDiffOp_comp_add_left,
      WithLp.ofLp_zero, add_zero]
  simp only [hvalue]
  rw [hint]
  refine (norm_integral_euclideanSpace_sub_sum_le hH hdet a n hlam).trans_eq ?_
  rw [norm_stationaryPhaseFactor H hlam, neg_add, Real.rpow_add hlam, Real.rpow_neg hlam.le (n : ℝ),
    Real.rpow_natCast, mul_inv, mul_pow, inv_pow lam]
  ring

end TauCeti
