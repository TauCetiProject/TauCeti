/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Calculus.FDeriv.MaurerCartan
public import TauCeti.FieldTheory.RatFunc.NumDenom
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Data.Matrix.Basic

/-!
# Rational right Maurer–Cartan forms

For polynomial families `p(z, s)` and `P(z, s)` in a spectral variable `z`, this file gives a
rational formula for the right Maurer–Cartan form of `p(z, s)⁻¹ • P(z, s)`. By
`map_eval_rationalRightMaurerCartan_eq`, evaluation agrees with
the analytic form when the coefficients are differentiable at `s` and `p` and `det P` are
nonzero at `z`. Evaluation of the polynomial fractions at such points is described by
`RingHom.eval_algebraMap_div_algebraMap` in `TauCeti.FieldTheory.RatFunc.NumDenom`.

The general forward q-Lax equation and its parameter pullback are in
`TauCeti.Analysis.Calculus.FDeriv.MaurerCartan`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Matrix
open scoped Matrix.Norms.Operator Ring Topology

namespace TauCeti

section General

variable {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

private theorem rightMaurerCartan_inv_smul_sum {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → 𝔸) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (∑ k : Fin d, p_c k s * z ^ (k : ℕ)) ≠ 0) (v : E) :
    let p (t : E) : 𝕜 := ∑ k : Fin d, p_c k t * z ^ (k : ℕ)
    let P (t : E) : 𝔸 := ∑ k : Fin m, z ^ (k : ℕ) • P_c k t
    DifferentiableAt 𝕜 (fun t ↦ (p t)⁻¹ • P t) s ∧
      rightMaurerCartan 𝕜 (fun t ↦ (p t)⁻¹ • P t) s v =
        ((p s)⁻¹ • (∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s v) +
          (-(p s ^ 2)⁻¹ * (∑ k : Fin d, z ^ (k : ℕ) * fderiv 𝕜 (p_c k) s v)) • P s) *
          ((p s)⁻¹ • P s)⁻¹ʳ := by
  intro p P
  have hp_f : HasFDerivAt p (∑ k : Fin d, z ^ (k : ℕ) • fderiv 𝕜 (p_c k) s) s := by
    exact HasFDerivAt.fun_sum fun k _ ↦ (hp_diff k).hasFDerivAt.mul_const (z ^ (k : ℕ))
  have hP_f : HasFDerivAt P (∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s) s :=
    HasFDerivAt.fun_sum fun k _ ↦ (hP_diff k).hasFDerivAt.const_smul (z ^ (k : ℕ))
  have hB_f := ((hasFDerivAt_inv hp_ne).comp s hp_f).fun_smul hP_f
  refine ⟨hB_f.differentiableAt, ?_⟩
  have hf_eq := hB_f.fderiv
  dsimp only [Function.comp_def] at hf_eq
  rw [rightMaurerCartan_apply, hf_eq]
  simp only [add_apply, smul_apply, smulRight_apply, sum_apply, ContinuousLinearMap.comp_apply,
    toSpanSingleton_apply, smul_eq_mul, neg_mul, neg_smul, mul_neg]
  rw [mul_comm (∑ x : Fin d, z ^ (x : ℕ) * fderiv 𝕜 (p_c x) s v)]

end General

section RationalMaurerCartan

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] [DecidableEq 𝕜]

/-- The unreduced matrix numerator `p * (∂ᵥP * adj P) - (∂ᵥp * det P) * 1` used in
`rationalRightMaurerCartan`. -/
def rationalRightMaurerCartanUnreducedNum {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) : Matrix ι ι (Polynomial 𝕜) :=
  Polynomial.ofFn d (fun k ↦ p_c k s) •
    (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
      fderiv 𝕜 (fun t ↦ P_c k t i j) s v)) *
      (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).adjugate) -
    (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v) *
      (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det) • 1

theorem rationalRightMaurerCartanUnreducedNum_def {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) :
    rationalRightMaurerCartanUnreducedNum p_c P_c s v =
      Polynomial.ofFn d (fun k ↦ p_c k s) •
        (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
          fderiv 𝕜 (fun t ↦ P_c k t i j) s v)) *
          (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).adjugate) -
        (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v) *
          (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det) • 1 := by rfl

section Denominator

variable {R T : Type*} [CommRing R] [DecidableEq R]

/-- The common polynomial denominator `p * det P` used in `rationalRightMaurerCartan`. -/
def rationalRightMaurerCartanCommonDenom {d m : ℕ} (p_c : Fin d → T → R)
    (P_c : Fin m → T → Matrix ι ι R) (s : T) : Polynomial R :=
  Polynomial.ofFn d (fun k ↦ p_c k s) *
    (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det

theorem rationalRightMaurerCartanCommonDenom_def {d m : ℕ} (p_c : Fin d → T → R)
    (P_c : Fin m → T → Matrix ι ι R) (s : T) :
    rationalRightMaurerCartanCommonDenom p_c P_c s =
      Polynomial.ofFn d (fun k ↦ p_c k s) *
        (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det := by rfl

end Denominator

/-- Rational matrix `Ω_v(z, s) ∈ Matrix ι ι (RatFunc 𝕜)` for the family
`B(z, s) = p(z, s)⁻¹ • P(z, s)`. The theorem
`map_eval_rationalRightMaurerCartan_eq` identifies its evaluation
with the right Maurer–Cartan form where the coefficients are differentiable at `s` and
`p(z, s)` and `det P(z, s)` are nonzero. -/
def rationalRightMaurerCartan {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) : Matrix ι ι (RatFunc 𝕜) :=
  Matrix.of fun i j ↦
    algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (rationalRightMaurerCartanUnreducedNum p_c P_c s v i j) /
      algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (rationalRightMaurerCartanCommonDenom p_c P_c s)

@[simp] theorem rationalRightMaurerCartan_apply {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) (i j : ι) :
    rationalRightMaurerCartan p_c P_c s v i j =
    algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (rationalRightMaurerCartanUnreducedNum p_c P_c s v i j) /
      algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (rationalRightMaurerCartanCommonDenom p_c P_c s) :=
  (rfl)

/-- Mapping the polynomial numerator commutes with the adjugate and determinant formula. -/
theorem _root_.RingHom.map_rationalRightMaurerCartanUnreducedNum {R : Type*} [CommRing R]
    (φ : Polynomial 𝕜 →+* R) {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) :
    (rationalRightMaurerCartanUnreducedNum p_c P_c s v).map φ =
      φ (Polynomial.ofFn d (fun k ↦ p_c k s)) •
        ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
          fderiv 𝕜 (fun t ↦ P_c k t i j) s v))).map φ *
          ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map φ).adjugate) -
        (φ (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v)) *
          ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map φ).det) • 1 := by
  have hadj : (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).adjugate.map φ =
      ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map φ).adjugate := by
    simpa only [RingHom.mapMatrix_apply] using
      φ.map_adjugate (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s)))
  have hdet : φ (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det =
      ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map φ).det :=
    φ.map_det _
  simp only [rationalRightMaurerCartanUnreducedNum_def, Matrix.map_sub_smul_one,
    Matrix.map_smul' φ _ _ (map_mul φ), Matrix.map_mul, map_mul, hadj, hdet]

/-- Matrix identity in `Matrix ι ι (RatFunc 𝕜)`: whenever `p` and `det P` are nonzero
polynomials, `rationalRightMaurerCartan` equals `(∂ᵥP) * P⁻¹ - (∂ᵥp / p) • 1`. -/
theorem rationalRightMaurerCartan_eq_mul_inv_sub {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E)
    (hp : Polynomial.ofFn d (fun k ↦ p_c k s) ≠ 0)
    (hP : (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det ≠ 0) :
    rationalRightMaurerCartan p_c P_c s v =
      (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
        fderiv 𝕜 (fun t ↦ P_c k t i j) s v))).map (algebraMap (Polynomial 𝕜) (RatFunc 𝕜)) *
        ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map
          (algebraMap (Polynomial 𝕜) (RatFunc 𝕜)))⁻¹ -
        (algebraMap (Polynomial 𝕜) (RatFunc 𝕜)
          (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v)) /
          algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (Polynomial.ofFn d (fun k ↦ p_c k s))) • 1 := by
  let ιR := algebraMap (Polynomial 𝕜) (RatFunc 𝕜)
  have hpR : ιR (Polynomial.ofFn d (fun k ↦ p_c k s)) ≠ 0 := RatFunc.algebraMap_ne_zero hp
  have hPR : ιR (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det ≠ 0 :=
    RatFunc.algebraMap_ne_zero hP
  have hdet : ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map ιR).det =
      ιR (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_det]
  rw [← Matrix.inv_smul_smul_mul_adjugate_sub_smul_one _ _ _ _ hpR (by rwa [hdet])]
  ext i j
  have hm := congrFun (congrFun (ιR.map_rationalRightMaurerCartanUnreducedNum p_c P_c s v) i) j
  rw [Matrix.map_apply] at hm
  rw [rationalRightMaurerCartan_apply, hm, rationalRightMaurerCartanCommonDenom_def, map_mul,
    Matrix.smul_apply, smul_eq_mul, hdet, div_eq_inv_mul]

section Frame

variable {F T : Type*} [Field F] [DecidableEq F] {d m : ℕ}
  (p_c : Fin d → T → F) (P_c : Fin m → T → Matrix ι ι F)

/-- The matrix family obtained by evaluating the quotient of a matrix polynomial by
a scalar polynomial at the spectral parameter `z`. -/
def rationalFrame (z : F) (t : T) : Matrix ι ι F :=
  ((Polynomial.ofFn d (fun k ↦ p_c k t)).eval z)⁻¹ •
    (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k t))).map (Polynomial.eval z)

@[simp]
theorem rationalFrame_apply (z : F) (t : T) :
    rationalFrame p_c P_c z t =
      ((Polynomial.ofFn d (fun k ↦ p_c k t)).eval z)⁻¹ •
        (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k t))).map (Polynomial.eval z) :=
  (rfl)

/-- The evaluated frame as a function of the coefficient parameter. -/
theorem rationalFrame_eq_inv_smul_sum (z : F) :
    rationalFrame p_c P_c z = fun t ↦
      (∑ k : Fin d, p_c k t * z ^ (k : ℕ))⁻¹ • ∑ k : Fin m, z ^ (k : ℕ) • P_c k t := by
  funext t
  rw [rationalFrame_apply, Polynomial.eval_ofFn, matPolyEquiv_symm_ofFn_map_eval]

/-- The evaluated matrix is a unit wherever the scalar denominator and determinant
of the matrix numerator are nonzero. -/
theorem isUnit_rationalFrame {s : T} {z : F}
    (hp_ne : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z ≠ 0)
    (hP_det : ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map
      (Polynomial.eval z)).det ≠ 0) : IsUnit (rationalFrame p_c P_c z s) := by
  rw [rationalFrame_apply, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp_ne)) hP_det

end Frame

/-- At fixed spectral parameter the evaluated frame is differentiable wherever the scalar
denominator is nonzero, even for a singular matrix numerator. -/
theorem differentiableAt_rationalFrame {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z ≠ 0) :
    DifferentiableAt 𝕜 (rationalFrame p_c P_c z) s := by
  rw [Polynomial.eval_ofFn] at hp_ne
  rw [rationalFrame_eq_inv_smul_sum]
  exact (rightMaurerCartan_inv_smul_sum p_c P_c hp_diff hP_diff hp_ne 0).1

/-- Evaluation of the rational right Maurer–Cartan form agrees with the analytic form
at points where the denominator and the determinant of the numerator are nonzero. -/
theorem map_eval_rationalRightMaurerCartan_eq
    {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z ≠ 0)
    (hP_det : ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map
      (Polynomial.eval z)).det ≠ 0)
    (v : E) :
    (rationalRightMaurerCartan p_c P_c s v).map (RatFunc.eval (RingHom.id 𝕜) z) =
      rightMaurerCartan 𝕜 (rationalFrame p_c P_c z) s v := by
  let p (t : E) : 𝕜 := ∑ k : Fin d, p_c k t * z ^ (k : ℕ)
  let P (t : E) : Matrix ι ι 𝕜 := ∑ k : Fin m, z ^ (k : ℕ) • P_c k t
  have hp_eval : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z = p s := by
    simp [p, Polynomial.eval_ofFn]
  have hp_ne' : p s ≠ 0 := hp_eval ▸ hp_ne
  have hP_det' : (P s).det ≠ 0 := by simpa [P] using hP_det
  have hinvB : ((p s)⁻¹ • P s)⁻¹ʳ = p s • (P s)⁻¹ := by
    rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_smul, inv_inv]
  obtain ⟨-, hmc⟩ := rightMaurerCartan_inv_smul_sum p_c P_c hp_diff hP_diff hp_ne' v
  rw [rationalFrame_eq_inv_smul_sum, hmc, hinvB]
  have hden_ev : (rationalRightMaurerCartanCommonDenom p_c P_c s).eval z = p s * (P s).det := by
    rw [rationalRightMaurerCartanCommonDenom, Polynomial.eval_mul, ← Polynomial.coe_evalRingHom,
      RingHom.map_det]
    simp [hp_eval, P]
  let dP := ∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s v
  let dp := ∑ k : Fin d, z ^ (k : ℕ) * fderiv 𝕜 (p_c k) s v
  have hdp_eval : (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v)).eval z = dp := by
    simp [dp, Polynomial.eval_ofFn, mul_comm]
  have hnum : (rationalRightMaurerCartanUnreducedNum p_c P_c s v).map (Polynomial.eval z) =
      p s • (dP * (P s).adjugate) - (dp * (P s).det) • 1 := by
    simpa only [Polynomial.coe_evalRingHom, hp_eval, hdp_eval,
      matPolyEquiv_symm_ofFn_map_eval, fun k ↦ (hP_diff k).matrixOf_fderiv_apply v]
      using (Polynomial.evalRingHom z).map_rationalRightMaurerCartanUnreducedNum p_c P_c s v
  ext i j
  have hrat := RingHom.eval_algebraMap_div_algebraMap (RingHom.id 𝕜) (a := z)
    (p := rationalRightMaurerCartanUnreducedNum p_c P_c s v i j)
    (q := rationalRightMaurerCartanCommonDenom p_c P_c s)
    (by simpa only [Polynomial.eval₂_id, hden_ev] using mul_ne_zero hp_ne' hP_det')
  have hm := congrFun (congrFun hnum i) j
  rw [Matrix.map_apply] at hm
  rw [Matrix.map_apply, rationalRightMaurerCartan_apply, hrat, Polynomial.eval₂_id,
    Polynomial.eval₂_id, hm, hden_ev]
  have h := (Matrix.inv_smul_smul_mul_adjugate_sub_smul_one (p s) dp (P s) dP hp_ne' hP_det').trans
    (Matrix.inv_smul_add_smul_mul_smul_inv (p s) dp (P s) dP hp_ne' hP_det').symm
  -- The analytic coefficient sums are the definitions of p, P, dp and dP.
  simpa only [div_eq_inv_mul, Matrix.smul_apply, smul_eq_mul] using! congrFun₂ h i j

end RationalMaurerCartan

end TauCeti
