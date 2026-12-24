/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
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
open scoped Complex.UnitDisc ComplexConjugate Manifold Matrix MatrixGroups Real Topology
  UpperHalfPlane
open Complex Filter Matrix MulAction NormedSpace Set Topology UpperHalfPlane
namespace TauCeti.Terry
section Gauge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Opposite cusp gauges cancel before passing to the native cusp function, including for nonzero
nilpotent blocks; eventual equality at `im z → +∞` suffices near the puncture `q = 0`. -/
theorem cuspFunction_pairedScalar_eq_of_opposite_gauges (A : Matrix ι ι ℂ)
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
public noncomputable abbrev finiteCoefficientPairing (p q : ℤ) (a b : ℤ → ι → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc p (-q), a n ⬝ᵥ b (-n)
/-- The Möbius derivative cancels weight two, descending `h(τ) dτ` through effective `PSL₂(ℝ)`. -/
theorem pairedScalar_mul_smulDeriv_SL
    {Γ : Subgroup SL(2, ℤ)} (F G : ℍ → ι → ℂ) (ρ : Γ → Matrix ι ι ℂ)
    (k : ℤ) (γ : Γ) (τ : ℍ) (hρ : IsUnit (ρ γ).det)
    (hF : F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ F τ))
    (hG : G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (((ρ γ)⁻¹)ᵀ *ᵥ G τ)) :
    (fun y ↦ F y ⬝ᵥ G y) (γ • τ) *
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv (sl2zToPSL2R γ) τ =
        (fun y ↦ F y ⬝ᵥ G y) τ := by
  dsimp only
  rw [hF, hG,
    dotProduct_weight_contragredient (ρ γ) hρ _ k,
    sl2zToPSL2R_apply, Matrix.SpecialLinearGroup.smulDeriv_coe]
  simp only [zpow_ofNat]
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (denom_ne_zero _ τ)
  calc
    (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2 *
        (fun y ↦ F y ⬝ᵥ G y) τ) *
        (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2)⁻¹ =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2 *
        (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ 2)⁻¹) *
          (fun y ↦ F y ⬝ᵥ G y) τ := by ring
    _ = (fun y ↦ F y ⬝ᵥ G y) τ := by rw [mul_inv_cancel₀ hd, one_mul]
/-- The covector identity descends from `Γ ≤ SL₂(ℤ)` to its effective image in `PSL₂(ℝ)`;
an image element is lifted only to apply the original transformation laws. -/
theorem pairedScalar_mul_smulDeriv_effectiveImage
    {Γ : Subgroup SL(2, ℤ)} (F G : ℍ → ι → ℂ) (ρ : Γ → Matrix ι ι ℂ)
    (k : ℤ)
    (hF : ∀ (γ : Γ) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ F τ))
    (hG : ∀ (γ : Γ) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (((ρ γ)⁻¹)ᵀ *ᵥ G τ))
    (q : Γ.map sl2zToPSL2R) (τ : ℍ) :
    (fun y ↦ F y ⬝ᵥ G y) (q • τ) *
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv (q : PSL(2, ℝ)) τ =
        (fun y ↦ F y ⬝ᵥ G y) τ := by
  obtain ⟨γ, hγ, hmap⟩ := Subgroup.mem_map.mp q.property
  let γΓ : Γ := ⟨γ, hγ⟩
  by_cases hunit : IsUnit (ρ γΓ).det
  · -- Expose the image action so the chosen SL₂ lift can replace it.
    change (fun y ↦ F y ⬝ᵥ G y) ((q : PSL(2, ℝ)) • τ) *
        Matrix.ProjectiveSpecialLinearGroup.smulDeriv (q : PSL(2, ℝ)) τ = _
    rw [← hmap, UpperHalfPlane.sl2zToPSL2R_smul]
    simpa only [γΓ, Subgroup.smul_def] using
      pairedScalar_mul_smulDeriv_SL F G ρ k γΓ τ hunit (hF γΓ τ) (hG γΓ τ)
  · -- A singular inverse is zero; global covariance and invertibility of the group action
    -- therefore force the dual coefficient to vanish everywhere.
    have hGzero (z : ℍ) : G z = 0 := by
      have h := hG γΓ (γΓ⁻¹ • z)
      rw [smul_inv_smul, Matrix.nonsing_inv_apply_not_isUnit _ hunit,
        Matrix.transpose_zero, Matrix.zero_mulVec, smul_zero] at h
      exact h
    simp [hGzero]

end Coefficients

end TauCeti.Terry
