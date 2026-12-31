/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Asymptotics.LaplaceMethod.CriticalPointCoeff
public import TauCeti.LinearAlgebra.Matrix.Signature
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Fourier.StationaryPhase.Fresnel
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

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
* `Matrix.IsSymm.exists_norm_integral_cexp_mul_sub_sum_le`: the expansion.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  1990, Lemma 7.7.3.
* M. Zworski, *Semiclassical Analysis*, American Mathematical Society, 2012, Theorem 3.13.
-/

public section

open Complex Finset Matrix MeasureTheory
open scoped ContDiff FourierTransform LineDeriv Nat Real RealInnerProductSpace SchwartzMap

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

/-- The directional derivatives of a Schwartz function on Euclidean space that is `F`, recentred
at `x₀`. -/
private theorem lineDerivOp_apply_of_eq {a : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    {F : (Fin m → ℝ) → ℂ} (hF : Differentiable ℝ F) {x₀ : Fin m → ℝ}
    (ha : ∀ y, a y = F (x₀ + WithLp.ofLp y)) (v y : EuclideanSpace ℝ (Fin m)) :
    (∂_{v} a) y = fderiv ℝ F (x₀ + WithLp.ofLp y) (WithLp.ofLp v) := by
  have hcomp := (hF (x₀ + WithLp.ofLp y)).hasFDerivAt.comp y
    ((PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) (p := 2) y).const_add x₀)
  have hfun : (a : EuclideanSpace ℝ (Fin m) → ℂ) = F ∘ fun z ↦ x₀ + WithLp.ofLp z := funext ha
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun, hcomp.fderiv]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, PiLp.coe_continuousLinearEquiv]

/-- The operator `SchwartzMap.quadDiffOpCLM` of a matrix `B` is `quadDiffOp B` in coordinates. -/
private theorem quadDiffOpCLM_toEuclideanCLM_apply_of_eq (B : Matrix (Fin m) (Fin m) ℝ)
    {a : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)} {F : (Fin m → ℝ) → ℂ} (hF : ContDiff ℝ 2 F)
    {x₀ : Fin m → ℝ} (ha : ∀ y, a y = F (x₀ + WithLp.ofLp y)) (y : EuclideanSpace ℝ (Fin m)) :
    SchwartzMap.quadDiffOpCLM ℂ ℂ (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B) a y =
      quadDiffOp (B.map ((↑) : ℝ → ℂ)) F (x₀ + WithLp.ofLp y) := by
  have hdF : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [SchwartzMap.quadDiffOpCLM_apply_eq_sum ℂ (EuclideanSpace.basisFun (Fin m) ℝ),
    _root_.sum_apply, quadDiffOp_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : B *ᵥ Pi.single j 1 = ∑ i, B i j • (Pi.single i 1 : Fin m → ℝ) := by
    rw [mulVec_single_one]
    exact pi_eq_sum_univ' _
  rw [lineDerivOp_apply_of_eq (F := fun x ↦ fderiv ℝ F x (Pi.single j 1))
    (x₀ := x₀) (hdF.clm_apply (differentiable_const _)) (fun z ↦ by
      rw [lineDerivOp_apply_of_eq (hF.differentiable two_ne_zero) ha, EuclideanSpace.basisFun_apply,
        PiLp.ofLp_single]),
    fderiv_clm_apply_const_apply (hdF _), ofLp_toEuclideanCLM, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, hcol]
  simp

private theorem quadDiffOpCLM_toEuclideanCLM_pow_apply_of_eq (B : Matrix (Fin m) (Fin m) ℝ)
    (n : ℕ) {a : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)} {F : (Fin m → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    {x₀ : Fin m → ℝ} (ha : ∀ y, a y = F (x₀ + WithLp.ofLp y)) (y : EuclideanSpace ℝ (Fin m)) :
    (SchwartzMap.quadDiffOpCLM ℂ ℂ (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B) ^ n) a y =
      (quadDiffOp (B.map ((↑) : ℝ → ℂ)))^[n] F (x₀ + WithLp.ofLp y) := by
  induction n generalizing a F with
  | zero => exact ha y
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, Function.iterate_succ_apply]
    exact ih (contDiff_quadDiffOp _ hF le_rfl)
      (quadDiffOpCLM_toEuclideanCLM_apply_of_eq B (contDiff_infty.1 hF 2) ha)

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
    ContinuousLinearMap.ext fun x ↦ toEuclideanCLE_symm_apply H hdet x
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
  have hq (x) : q x = ⟪Q x, x⟫ := (toQuadraticForm'_apply H _).trans (hQ x).symm
  have hneg : sigNeg q = sigNeg H.toQuadraticForm' :=
    QuadraticMap.Equivalent.sigNeg_eq ⟨{ e with map_app' := fun _ ↦ rfl }⟩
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
    rw [quadDiffOpCLM_toEuclideanCLM_pow_apply_of_eq H⁻¹ ν (F.smooth ⊤) ha 0, WithLp.ofLp_zero,
      add_zero]
  simp only [hvalue]
  rw [hint]
  refine (norm_integral_euclideanSpace_sub_sum_le hH hdet a n hlam).trans_eq ?_
  rw [norm_stationaryPhaseFactor H hlam, neg_add, Real.rpow_add hlam, Real.rpow_neg hlam.le (n : ℝ),
    Real.rpow_natCast, mul_inv, mul_pow, inv_pow lam]
  ring

end TauCeti
