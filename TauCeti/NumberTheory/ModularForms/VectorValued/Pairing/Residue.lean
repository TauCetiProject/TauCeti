/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module
public import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.Data.Matrix.DotProduct
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
/-!
# Cusp gauge cancellation and the finite constant-term pairing

Opposite matrix-exponential gauges cancel before taking the cusp expansion. The finite pairing
uses the coefficient range p ≤ n ≤ -q and the inverse-transposed dual of weight two minus the
original weight. No complex conjugation enters the bilinear pairing.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, Section 3.5.
-/
public noncomputable section
open scoped ComplexConjugate Manifold Matrix MatrixGroups ModularForm Real Topology
  UpperHalfPlane
open Complex Filter Matrix MulAction NormedSpace Set Topology UpperHalfPlane
namespace TauCeti.VectorValuedModularForm
section Gauge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Opposite cusp gauges cancel before passing to the native cusp function, including for nonzero
nilpotent blocks; eventual equality at `im z → +∞` suffices near the puncture `q = 0`. -/
theorem cuspFunction_dotProduct_eventuallyEq_of_exp_gauges (A : Matrix ι ι ℂ)
    (width : ℝ) (hwidth : 0 < width) (F G a b : ℂ → ι → ℂ)
    (hF : ∀ᶠ z in Filter.comap Complex.im atTop,
      F z = exp ((2 * π * I * z / (width : ℂ)) • A) *ᵥ
        a (Function.Periodic.qParam width z))
    (hG : ∀ᶠ z in Filter.comap Complex.im atTop,
      G z = exp (-((2 * π * I * z / (width : ℂ)) • A)ᵀ) *ᵥ
        b (Function.Periodic.qParam width z)) :
    Function.Periodic.cuspFunction width (fun y ↦ F y ⬝ᵥ G y) =ᶠ[𝓝[≠] 0]
      (fun y ↦ a y ⬝ᵥ b y) := by
  have hfg := (Function.Periodic.invQParam_tendsto hwidth).eventually (hF.and hG)
  filter_upwards [hfg, self_mem_nhdsWithin] with q hq hq0
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq0
  rw [Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
  rw [hq.1, hq.2]
  rw [dotProduct_exp_mulVec_exp_neg_transpose_mulVec,
    Function.Periodic.qParam_right_inv hwidth.ne' hq0]
end Gauge
section Coefficients
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The finite coefficient pairing selected by lower cutoffs `p` and `q`. -/
public noncomputable abbrev finiteCoefficientPairing {R : Type*} [Semiring R] (p q : ℤ)
    (a b : ℤ → ι → R) : R :=
  ∑ n ∈ Finset.Icc p (-q), a n ⬝ᵥ b (-n)
/-- Complementary vector transformation laws give a weight-two scalar slash invariant. -/
theorem dotProduct_slash_eq (F G : ℍ → ι → ℂ) (ρ : SL(2, ℤ) → Matrix ι ι ℂ)
    (k : ℤ)
    (hF : ∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k) • (ρ γ *ᵥ F τ))
    (hG : ∀ (γ : SL(2, ℤ)) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (2 - k)) • (((ρ γ)⁻¹)ᵀ *ᵥ G τ))
    (γ : SL(2, ℤ)) :
    (fun τ ↦ F τ ⬝ᵥ G τ) ∣[(2 : ℤ)] γ = fun τ ↦ F τ ⬝ᵥ G τ := by
  by_cases hunit : IsUnit (ρ γ).det
  · funext τ
    rw [ModularForm.SL_slash_apply, hF γ τ, hG γ τ,
      zpow_smul_mulVec_dotProduct_zpow_smul_invTranspose_mulVec (ρ γ) hunit
        _ (denom_ne_zero _ τ) k (2 - k)]
    rw [show k + (2 - k) = 2 by omega]
    have hmap : Matrix.SpecialLinearGroup.mapGL ℝ γ =
        Matrix.SpecialLinearGroup.toGL
          ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ) := by
      rfl
    rw [← hmap, _root_.zpow_neg, mul_right_comm,
      mul_inv_cancel₀ (_root_.zpow_ne_zero (2 : ℤ)
        (denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ)), one_mul]
  · have hGzero (z : ℍ) : G z = 0 := by
      have h := hG γ (γ⁻¹ • z)
      rw [smul_inv_smul, Matrix.nonsing_inv_apply_not_isUnit _ hunit,
        Matrix.transpose_zero, Matrix.zero_mulVec, smul_zero] at h
      exact h
    funext τ
    rw [ModularForm.SL_slash_apply]
    simp [hGzero]

end Coefficients

end TauCeti.VectorValuedModularForm
