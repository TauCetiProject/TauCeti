/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart

/-!
# The scalar commutator of the adjoint in dual-line coordinates

On a Hermitian complex tangent line, writing the formal adjoint's real scalar commutator
in Hermitian dual covectors gives the `(0,1)` part of the scalar differential. For a tangent
argument `w` of the output form and a canonical covector argument `v`, the output conversion
of a value `u` is `-½ ⟪w,v⟫ • innerSL ℂ u`. The factor `-½` accounts for the minus in the
adjoint symbol and the factor `½` in the `(0,1)` projection.
-/

public noncomputable section

open Bundle Complex Module
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold

namespace TauCeti

section Fibre

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℂ T]

private theorem inner_mul_apply_eq_swap (hT : finrank ℂ T = 1)
    (L : T → ℂ) (hL0 : L 0 = 0) (hL : ∀ c u, L (c • u) = c * L u)
    (w v g : T) :
    inner ℂ w v * L g = inner ℂ w g * L v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [hL0]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hT hv g
  rw [← hc, hL, inner_smul_right]
  ring

/-- For a compatible real and Hermitian metric, the `(0,1)` part of the real covector
`⟪g, ·⟫_ℝ` is the conjugate-linear covector `w ↦ ½ ⟪w,g⟫_ℂ`. -/
theorem complexAntilinearPart_ofReal_comp_innerSL
    [InnerProductSpace ℝ T] [IsScalarTower ℝ ℂ T]
    (hmetric : ∀ v w : T, (inner ℂ v w).re = inner ℝ v w) (g w : T) :
    (Complex.ofRealCLM.comp (innerSL ℝ g)).complexAntilinearPart w =
      (2 : ℂ)⁻¹ * inner ℂ w g := by
  have hc : (inner ℝ g w : ℂ) + I * (inner ℝ g (I • w) : ℂ) = inner ℂ w g := by
    rw [← hmetric, ← hmetric, inner_smul_right]
    calc
      _ = conj (inner ℂ g w) := by
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, conj_re, conj_im,
            zero_mul, mul_zero, one_mul, zero_sub, sub_zero, zero_add, add_zero]
      _ = inner ℂ w g := inner_conj_symm w g
  rw [ContinuousLinearMap.complexAntilinearPart_apply]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
    smul_eq_mul, hc, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]

end Fibre

namespace IsRealCauchyRiemannOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {j : SmoothAlmostComplexStructure I M}
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

/-- **The dual-line Leibniz commutator.** Suppose the real tangent metric at `x` is the real
part of a Hermitian metric on a complex line, and the form at `x` is conjugate-linear in that
complex tangent argument. Pairing the formal adjoint commutator with the coefficient fibre
through Hermitian Riesz and multiplying by `-½ ⟪w,v⟫` gives `(∂bar f)(w)` times the dual
covector `innerSL ℂ (η x v)`. The equality is in the actual strong dual of the coefficient
fibre and uses the given scalar differential, with `f` real-valued. -/
theorem formalAdjoint_smul_dualLine_commutator
    (hD : IsRealCauchyRiemannOperator F j D) (cov : _root_.CovariantDerivative I F V)
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    {η : Π y : M, TangentSpace I y →L[ℝ] V y}
    (hη : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (η y)) x)
    [InnerProductSpace ℂ (TangentSpace I x)] [IsScalarTower ℝ ℂ (TangentSpace I x)]
    [InnerProductSpace ℂ (V x)]
    (hmetric : ∀ v w : TangentSpace I x, (inner ℂ v w).re = inner ℝ v w)
    (hJ : ∀ u : TangentSpace I x, j x u = Complex.I • u)
    (hT : finrank ℂ (TangentSpace I x) = 1)
    (ζ : TangentSpace I x →L[ℂ] StrongDual ℂ (V x))
    (hζ : ∀ v e, ζ v e = inner ℂ (η x v) e)
    (w v : TangentSpace I x) :
    (-(2 : ℂ)⁻¹ * inner ℂ w v) • innerSL ℂ
        (hD.formalAdjoint cov (f • η) x - f x • hD.formalAdjoint cov η x) =
      j.dbarFunction (fun y ↦ (f y : ℂ)) x w • innerSL ℂ (η x v) := by
  have hdf : j.dbarFunction (fun y ↦ (f y : ℂ)) x w =
      (Complex.ofRealCLM.comp (mvfderiv I f x)).complexAntilinearPart w := by
    change j.dbarFunction (Complex.ofRealCLM ∘ f) x w = _
    rw [j.dbarFunction_apply, hJ, Complex.ofRealCLM.mvfderiv_comp_apply hf,
      Complex.ofRealCLM.mvfderiv_comp_apply hf, ContinuousLinearMap.complexAntilinearPart_apply]
    rfl
  let g := TauCeti.Manifold.mgradient I f x
  have hg : mvfderiv I f x = innerSL ℝ g := by
    ext u
    rw [innerSL_apply_apply, TauCeti.Manifold.inner_mgradient]
  rw [hD.formalAdjoint_smul cov hf hη, sub_sub_cancel_left, hdf, hg,
    complexAntilinearPart_ofReal_comp_innerSL hmetric]
  refine DFunLike.ext _ _ fun e ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, inner_neg_left,
    smul_eq_mul, mul_neg, neg_mul, neg_neg]
  have hswap := inner_mul_apply_eq_swap hT (fun u ↦ ζ u e) (by simp)
    (fun c u ↦ by rw [map_smul]; rfl) w v g
  rw [mul_assoc, ← hζ g e, ← hζ v e, hswap, ← mul_assoc]

end IsRealCauchyRiemannOperator

end TauCeti
