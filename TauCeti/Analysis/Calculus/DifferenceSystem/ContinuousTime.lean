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
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Data.Matrix.Basic
import TauCeti.Algebra.Ring.Commutator

/-!
# Continuous-time q-Lax and zero-curvature equations

Let `𝔸` be a normed `𝕜`-algebra, `σ : Z → Z` a spatial shift, and `A B : Z → E → 𝔸` families
depending on a parameter in a normed `𝕜`-space `E`. Suppose
`A z t * B z t = B (σ z) t * C` near `s` for a constant `C`, and `B z` and `B (σ z)` are
differentiable at `s`. If both frame values are invertible, the horizontal equation determines
the derivative of `A z` at `s` by the continuous-time `q`-Lax formula

`∂ᵥ A(z, s) = Ω(σ z, s) v * A(z, s) - A(z, s) * Ω(z, s) v`,

where `Ω z s = rightMaurerCartan 𝕜 (B z) s` is the right Maurer–Cartan form `(∂B) B⁻¹`.

This file proves:
* the forward `q`-Lax equation (`DifferentiableAt.fderiv_eq_rightMaurerCartan_mul_sub_mul`),
  and its compatibility with parameter pullback;
* a rational formula in the spectral variable `z` for the right Maurer–Cartan form of
  `p(z, s)⁻¹ • P(z, s)`. By
  `differentiableAt_and_isUnit_and_map_eval_rationalRightMaurerCartan_eq`, evaluation agrees with
  the analytic form when the coefficients are differentiable at `s` and `p` and `det P` are
  nonzero at `z`;
* concrete rank-one `q = 1/2` and noncommuting `2 × 2` zero-curvature witnesses.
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
  [Fintype ι] [DecidableEq ι]

attribute [local instance] Classical.decEq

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

variable {R T : Type*} [CommRing R]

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
`differentiableAt_and_isUnit_and_map_eval_rationalRightMaurerCartan_eq` identifies its evaluation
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
    let P := (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map φ
    let dP := (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
      fderiv 𝕜 (fun t ↦ P_c k t i j) s v))).map φ
    (rationalRightMaurerCartanUnreducedNum p_c P_c s v).map φ =
      φ (Polynomial.ofFn d (fun k ↦ p_c k s)) • (dP * P.adjugate) -
        (φ (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v)) * P.det) • 1 := by
  intro P dP
  have hadj : (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).adjugate.map φ =
      P.adjugate := by
    simpa only [RingHom.mapMatrix_apply] using
      φ.map_adjugate (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s)))
  have hdet : φ (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det = P.det :=
    φ.map_det _
  simp only [rationalRightMaurerCartanUnreducedNum_def, Matrix.map_sub_smul_one,
    Matrix.map_smul' φ _ _ (map_mul φ), Matrix.map_mul, map_mul, hadj, hdet, dP]

/-- Matrix identity in `Matrix ι ι (RatFunc 𝕜)`: whenever `p` and `det P` are nonzero
polynomials, `rationalRightMaurerCartan` equals `(∂ᵥP) * P⁻¹ - (∂ᵥp / p) • 1`. -/
theorem rationalRightMaurerCartan_eq_mul_inv_sub {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E)
    (hp : Polynomial.ofFn d (fun k ↦ p_c k s) ≠ 0)
    (hP : (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det ≠ 0) :
    let ιR := algebraMap (Polynomial 𝕜) (RatFunc 𝕜)
    let dP : Matrix ι ι (Polynomial 𝕜) :=
      matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
        fderiv 𝕜 (fun t ↦ P_c k t i j) s v))
    rationalRightMaurerCartan p_c P_c s v =
      dP.map ιR * ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map ιR)⁻¹ -
        (ιR (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v)) /
          ιR (Polynomial.ofFn d (fun k ↦ p_c k s))) • 1 := by
  intro ιR dP
  have hpR : ιR (Polynomial.ofFn d (fun k ↦ p_c k s)) ≠ 0 := RatFunc.algebraMap_ne_zero hp
  have hPR : ιR (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det ≠ 0 :=
    RatFunc.algebraMap_ne_zero hP
  have hdet : ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map ιR).det =
      ιR (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_det]
  rw [← Matrix.inv_smul_sub_smul_adjugate _ _ _ _ hpR (by rwa [hdet])]
  ext i j
  have hm := congrFun (congrFun (ιR.map_rationalRightMaurerCartanUnreducedNum p_c P_c s v) i) j
  rw [Matrix.map_apply] at hm
  rw [rationalRightMaurerCartan_apply, hm, rationalRightMaurerCartanCommonDenom_def, map_mul,
    Matrix.smul_apply, smul_eq_mul, hdet, div_eq_mul_inv, mul_comm]

/-- **Rationality of the right Maurer–Cartan form**: for `B(z, t) = p(z, t)⁻¹ • P(z, t)` with
polynomial `p, P` in `z` whose coefficients are differentiable at `s`, at every `z` where
`p(z, s) ≠ 0` and `det P(z, s) ≠ 0`, `B z` is differentiable and invertible at `s`, and its
right Maurer–Cartan form equals the evaluation of `rationalRightMaurerCartan` at `z`.
The entrywise rational evaluation uses `RingHom.eval_algebraMap_div_algebraMap` from
`TauCeti.FieldTheory.RatFunc.NumDenom`. -/
theorem differentiableAt_and_isUnit_and_map_eval_rationalRightMaurerCartan_eq
    {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z ≠ 0)
    (hP_det : ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map
      (Polynomial.eval z)).det ≠ 0)
    (v : E) :
    let B (w : 𝕜) (t : E) : Matrix ι ι 𝕜 :=
      ((Polynomial.ofFn d (fun k ↦ p_c k t)).eval w)⁻¹ •
        (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k t))).map (Polynomial.eval w)
    DifferentiableAt 𝕜 (B z) s ∧ IsUnit (B z s) ∧
      (rationalRightMaurerCartan p_c P_c s v).map (RatFunc.eval (RingHom.id 𝕜) z) =
        rightMaurerCartan 𝕜 (B z) s v := by
  intro B
  let p (t : E) : 𝕜 := ∑ k : Fin d, p_c k t * z ^ (k : ℕ)
  let P (t : E) : Matrix ι ι 𝕜 := ∑ k : Fin m, z ^ (k : ℕ) • P_c k t
  have hB_eq : B z = fun t ↦ (p t)⁻¹ • P t := funext fun t ↦ by
    simp [B, p, P, Polynomial.eval_ofFn]
  have hp_eval : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z = p s := by
    simp [p, Polynomial.eval_ofFn]
  have hp_ne' : p s ≠ 0 := hp_eval ▸ hp_ne
  have hP_det' : (P s).det ≠ 0 := by simpa [P] using hP_det
  have huB : IsUnit ((p s)⁻¹ • P s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp_ne')) hP_det'
  have hinvB : ((p s)⁻¹ • P s)⁻¹ʳ = p s • (P s)⁻¹ := by
    rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_smul, inv_inv]
  obtain ⟨hdiff, hmc⟩ := rightMaurerCartan_inv_smul_sum p_c P_c hp_diff hP_diff hp_ne' v
  refine ⟨by rwa [hB_eq], by rwa [hB_eq], ?_⟩
  rw [hB_eq, hmc, hinvB]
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
  have h := Matrix.inv_smul_sub_smul_adjugate (p s) dp (P s) dP hp_ne' hP_det'
  rw [div_eq_mul_inv, mul_comm, ← smul_eq_mul, ← Matrix.smul_apply, h]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    smul_smul, smul_smul, inv_mul_cancel₀ hp_ne', one_smul,
    Matrix.mul_nonsing_inv _ hP_det'.isUnit]
  rw [show -(p s ^ 2)⁻¹ * dp * p s = -(dp / p s) by field_simp, neg_smul, sub_eq_add_neg]
  rfl

end RationalMaurerCartan

section Examples

/- Concrete rank-one `q = 1/2` example: `B(z, s) = z² / (z² - s)`,
`A(z, s) = (z² - s) / (z² - 4s)`, and `Ω(z, s) = 1 / (z² - s)` satisfy the horizontal equation,
the formula for the right Maurer–Cartan form, and the continuous-time `q`-Lax equation. -/
example {z s : ℂ} (hz0 : z ≠ 0) (hz : z ^ 2 - s ≠ 0)
    (hz4 : z ^ 2 - 4 * s ≠ 0) :
    let B (w t : ℂ) : ℂ := w ^ 2 / (w ^ 2 - t)
    let A (w t : ℂ) : ℂ := (w ^ 2 - t) / (w ^ 2 - 4 * t)
    let Ω (w t : ℂ) : ℂ := (w ^ 2 - t)⁻¹
    A z s * B z s = B (z / 2) s * A z 0 ∧
      rightMaurerCartan ℂ (B z) s 1 = Ω z s ∧
      fderiv ℂ (A z) s 1 = Ω (z / 2) s * A z s - A z s * Ω z s := by
  intro B A Ω
  have hz_half : (z / 2) ^ 2 - s ≠ 0 := fun h ↦ hz4 (by linear_combination 4 * h)
  have hhor : ∀ᶠ t in 𝓝 s, A z t * B z t = B (z / 2) t * A z 0 := by
    have hc : ContinuousAt (fun t : ℂ ↦ z ^ 2 - 4 * t) s := by fun_prop
    filter_upwards [(continuousAt_const.sub continuousAt_id).eventually_ne hz,
      hc.eventually_ne hz4] with t ht ht4
    change z ^ 2 - t ≠ 0 at ht
    have hhalf : (z / 2) ^ 2 - t ≠ 0 := fun h ↦ ht4 (by linear_combination 4 * h)
    simp only [A, B, mul_zero, sub_zero]
    field_simp [ht, ht4, hhalf]
    ring
  have frame (w : ℂ) (hw : w ≠ 0) (hs : w ^ 2 - s ≠ 0) :
      DifferentiableAt ℂ (B w) s ∧ IsUnit (B w s) ∧
        rightMaurerCartan ℂ (B w) s 1 = Ω w s := by
    have hd : DifferentiableAt ℂ (fun t ↦ w ^ 2 - t) s :=
      ((hasDerivAt_id s).const_sub (w ^ 2)).differentiableAt
    refine ⟨(differentiableAt_const _).div hd hs, (div_ne_zero (pow_ne_zero 2 hw) hs).isUnit, ?_⟩
    rw [rightMaurerCartan_apply, fderiv_apply_one_eq_deriv, Ring.inverse_eq_inv']
    simp only [B, Ω, deriv_const_div _ hd hs, deriv_const_sub_id]
    field_simp [hs, pow_ne_zero 2 hw]
  obtain ⟨hB, hu, hω⟩ := frame z hz0 hz
  obtain ⟨hB₂, hu₂, hω₂⟩ := frame (z / 2) (by positivity) hz_half
  refine ⟨hhor.self_of_nhds, hω, ?_⟩
  rw [hB.fderiv_eq_rightMaurerCartan_mul_sub_mul hB₂ hu hu₂ hhor, hω, hω₂]

/- Concrete noncommuting `2 × 2` zero-curvature check: for
`B(s, t) = (1 + s • E₁₂) * (1 + t • E₂₁)`, the right Maurer–Cartan components are
`Ωₛ = E₁₂` and `Ωₜ = !![s, -s²; 1, -s]`, and the Maurer–Cartan flatness equation gives
`∂ₛ Ωₜ - ∂ₜ Ωₛ = [Ωₛ, Ωₜ] = !![1, -2s; 0, -1]`. -/
example (p : ℂ × ℂ) :
    let E₁₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let E₂₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    let B (q : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (1 + q.1 • E₁₂) * (1 + q.2 • E₂₁)
    rightMaurerCartan ℂ B p (1, 0) = E₁₂ ∧
      rightMaurerCartan ℂ B p (0, 1) = !![p.1, -p.1 ^ 2; 1, -p.1] ∧
      ⁅rightMaurerCartan ℂ B p (1, 0), rightMaurerCartan ℂ B p (0, 1)⁆ =
        !![1, -2 * p.1; 0, -1] ∧
      fderiv ℂ (fun q ↦ rightMaurerCartan ℂ B q (0, 1)) p (1, 0) -
        fderiv ℂ (fun q ↦ rightMaurerCartan ℂ B q (1, 0)) p (0, 1) =
        !![1, -2 * p.1; 0, -1] := by
  intro E₁₂ E₂₁ B
  have hE₁₂ : E₁₂ * E₁₂ = 0 :=
    Matrix.single_mul_single_of_ne (c := (1 : ℂ)) 0 (1 : Fin 2) 0 (by decide) 1
  have hE₂₁ : E₂₁ * E₂₁ = 0 :=
    Matrix.single_mul_single_of_ne (c := (1 : ℂ)) 1 (0 : Fin 2) 1 (by decide) 1
  have h1 : ContDiff ℂ 2 (fun q : ℂ × ℂ ↦ 1 + q.1 • E₁₂) :=
    contDiff_const.add (contDiff_fst.smul contDiff_const)
  have h2 : ContDiff ℂ 2 (fun q : ℂ × ℂ ↦ 1 + q.2 • E₂₁) :=
    contDiff_const.add (contDiff_snd.smul contDiff_const)
  have tr (i j : Fin 2) (h : i ≠ j) (t : ℂ) :
      1 + t • Matrix.single i j (1 : ℂ) = (transvectionUnit h t).val := by
    rw [coe_transvectionUnit_eq_one_add_single, Matrix.smul_single, smul_eq_mul, mul_one]
  have hu (q : ℂ × ℂ) : IsUnit (B q) := by
    unfold B E₁₂ E₂₁
    rw [tr 0 1 (by decide), tr 1 0 (by decide)]
    exact Units.isUnit _ |>.mul (Units.isUnit _)
  have hu2 : IsUnit (1 + p.2 • E₂₁) := by
    rw [tr 1 0 (by decide)]
    exact Units.isUnit _
  have hinv : (1 + p.1 • E₁₂)⁻¹ʳ = 1 - p.1 • E₁₂ := by
    rw [tr 0 1 (by decide), Ring.inverse_unit, transvectionUnit_inv, ← tr, neg_smul, sub_eq_add_neg]
  have hω_formula (v : ℂ × ℂ) : rightMaurerCartan ℂ B p v =
      v.1 • E₁₂ + (1 + p.1 • E₁₂) * (v.2 • E₂₁) * (1 - p.1 • E₁₂) := by
    rw [rightMaurerCartan_mul (h1.contDiffAt.differentiableAt two_ne_zero)
      (h2.contDiffAt.differentiableAt two_ne_zero) hu2,
      differentiableAt_fst.rightMaurerCartan_one_add_smul_const hE₁₂,
      differentiableAt_snd.rightMaurerCartan_one_add_smul_const hE₂₁,
      hinv, fderiv_fst, fderiv_snd]
    simp only [add_apply, ContinuousLinearMap.comp_apply, mulLeftRight_apply, smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hωs : rightMaurerCartan ℂ B p (1, 0) = E₁₂ := by simp [hω_formula]
  have hωt : rightMaurerCartan ℂ B p (0, 1) = !![p.1, -p.1 ^ 2; 1, -p.1] := by
    rw [hω_formula]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E₁₂, E₂₁, Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  have hcomm : ⁅rightMaurerCartan ℂ B p (1, 0), rightMaurerCartan ℂ B p (0, 1)⁆ =
      !![1, -2 * p.1; 0, -1] := by
    rw [hωs, hωt, Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E₁₂, Matrix.single_apply, Matrix.vecMul_apply_eq_sum, two_mul, sub_eq_add_neg]
  exact ⟨hωs, hωt, hcomm,
    ((h1.mul h2).contDiffAt.fderiv_rightMaurerCartan_apply_sub_swap (by simp)
      (Filter.Eventually.of_forall hu)
      (1, 0) (0, 1)).trans hcomm⟩

end Examples

end TauCeti
