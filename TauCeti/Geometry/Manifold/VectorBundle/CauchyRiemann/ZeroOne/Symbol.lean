/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Basic
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The Cauchy–Riemann symbol on a fibre

For a real cotangent vector `ξ`, project `ξ ⊗ v` to the actual complex range of the
`(0,1)`-projection. This defines a complex-linear map on the coefficient fibre. On an
almost complex surface it is bijective for every nonzero `ξ`.
-/

public noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (j : SmoothAlmostComplexStructure I M)
  {V : M → Type*} [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]

/-- The `(0,1)`-projection of `ξ ⊗ v`, as a complex-linear map of `v`. -/
def zeroOnePartSMulRight (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    V x →ₗ[ℂ] j.zeroOneFormSubmodule (V := V) x :=
  (j.zeroOnePartToRange x).comp ξ.smulRightₗ

/-- The tensor projection is the native `(0,1)`-projection of the scalar multiple of a covector. -/
@[simp]
theorem coe_zeroOnePartSMulRight (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    (j.zeroOnePartSMulRight x ξ v : TangentSpace I x →L[ℝ] V x) =
      j.zeroOnePart (ξ.smulRight v) := by
  simp only [zeroOnePartSMulRight, LinearMap.comp_apply,
    ContinuousLinearMap.coe_smulRightₗ,
    coe_zeroOnePartToRange]

/-- Evaluating the symbol at a tangent vector gives multiplication by the complex number with
real part `ξ(w)/2` and imaginary part `ξ(jw)/2`. -/
theorem zeroOnePartSMulRight_apply_apply (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ)
    (v : V x) (w : TangentSpace I x) :
    (j.zeroOnePartSMulRight x ξ v : TangentSpace I x →L[ℝ] V x) w =
      (2⁻¹ : ℝ) • ((⟨ξ w, ξ (j x w)⟩ : ℂ) • v) := by
  rw [coe_zeroOnePartSMulRight, j.zeroOnePart_apply]
  simp only [ContinuousLinearMap.smulRight_apply]
  rw [smul_comm Complex.I (ξ (j x w)), ← Complex.re_smul_add_im_smul (⟨ξ w, ξ (j x w)⟩ : ℂ)]

/-- The tensor projection of a nonzero real covector is injective in the coefficient vector. -/
theorem zeroOnePartSMulRight_injective (x : M) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (j.zeroOnePartSMulRight (V := V) x ξ) := by
  obtain ⟨w, hw⟩ : ∃ w, ξ w ≠ 0 := by
    by_contra! hn
    exact hξ (ContinuousLinearMap.ext fun w ↦ hn w)
  have hc : (⟨ξ w, ξ (j x w)⟩ : ℂ) ≠ 0 := fun h ↦ hw (congrArg Complex.re h)
  intro v v' hv
  have he := congrArg (fun η : j.zeroOneFormSubmodule (V := V) x ↦ η.val w) hv
  simp only [zeroOnePartSMulRight_apply_apply] at he
  exact (smul_right_injective (V x) hc)
    ((smul_right_injective (V x) (inv_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0))) he)

/-- A real covector in complex coordinates is determined by its values at `1` and `i`. -/
private theorem realCovector_eq_zero_of_basisOneI {U : Type*} [AddCommGroup U] [Module ℝ U]
    (φ : ℂ ≃ₗ[ℝ] U) (ξ : U →ₗ[ℝ] ℝ) (h₁ : ξ (φ 1) = 0)
    (hi : ξ (φ Complex.I) = 0) : ξ = 0 := by
  have hcomp : ξ ∘ₗ φ.toLinearMap = 0 := by
    apply Complex.basisOneI.ext
    intro i
    fin_cases i <;> simp [h₁, hi]
  ext w
  obtain ⟨z, rfl⟩ := φ.surjective w
  simpa using DFunLike.congr_fun hcomp z

/-- In real dimension two the tensor projection of a nonzero covector maps the coefficient
fibre bijectively onto the space of `(0,1)`-forms. This uses no dimension bound on the
coefficient fibre. -/
theorem zeroOnePartSMulRight_bijective (hE : finrank ℝ E = 2) (x : M)
    {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Bijective (j.zeroOnePartSMulRight (V := V) x ξ) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (hE ▸ by decide)
  let K := (-j).almostComplexStructureAt x
  obtain ⟨φ, hφ⟩ := K.exists_linearEquiv_I_smul (G := ℂ) (by
    rw [VectorBundle.finrank_eq ℝ E (TangentSpace I) x, hE, finrank_self, mul_one])
  have hφ' (z : ℂ) : φ (Complex.I • z) = -(j x (φ z)) :=
    (hφ z).trans (((-j).almostComplexStructureAt_apply x (φ z)).trans (j.neg_apply x (φ z)))
  set c : ℂ := ⟨ξ (φ 1), ξ (j x (φ 1))⟩ with hc_def
  have hc : c ≠ 0 := by
    intro hz
    have hr : ξ (φ 1) = 0 := congrArg Complex.re hz
    have hi' : ξ (j x (φ 1)) = 0 := congrArg Complex.im hz
    have hi : ξ (φ Complex.I) = 0 := by
      rw [← mul_one Complex.I, ← smul_eq_mul, hφ', map_neg, hi', neg_zero]
    have hlinear := realCovector_eq_zero_of_basisOneI φ ξ.toLinearMap hr hi
    exact hξ (ContinuousLinearMap.ext fun w ↦ DFunLike.congr_fun hlinear w)
  refine ⟨j.zeroOnePartSMulRight_injective x hξ, fun η ↦ ?_⟩
  let L := j.zeroOneFormLinearEquiv x φ hφ' (V := V)
  refine ⟨c⁻¹ • ((2 : ℝ) • η.val (φ 1)), L.injective (LinearMap.ext_ring ?_)⟩
  simp only [L, j.zeroOneFormLinearEquiv_apply, zeroOnePartSMulRight_apply_apply]
  rw [← hc_def, smul_inv_smul₀ hc, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

end TauCeti.SmoothAlmostComplexStructure
