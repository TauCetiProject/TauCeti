/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# The scalar commutator of the adjoint in dual-line coordinates

Let `D*` be the formal adjoint of a real Cauchy–Riemann operator `D` on a complex bundle `V`
over a Riemann surface, `η` a complex-antilinear `V`-valued tangent form and `f` a real
function. On a compatible Hermitian tangent line, for tangent vectors `w` and `v`,
`(-½ ⟪w,v⟫) • innerSL ℂ (D*(f • η) - f • D*η) = (∂bar f)(w) • innerSL ℂ (η(v))`
holds in the continuous complex dual of the coefficient fibre.

## Purpose

The surjectivity half of the line-bundle vanishing theorem (McDuff–Salamon, Theorem C.1.10 (iii))
applies the injectivity half to the formal adjoint. For that, `D*` has to be read as an operator
on sections of the dual-valued canonical line `T^{1,0}Σ ⊗ V*`, sending the antilinear form `η`
to a section of that line through the Hermitian identification `η(v) ↦ innerSL ℂ (η(v))`, and
this transported operator has to be a real Cauchy–Riemann operator: its commutator with a real
function `f` must be multiplication by `∂bar f`. The theorem below is exactly that Leibniz law,
evaluated at a pair of tangent vectors and written in the continuous complex dual of the fibre.
The proof combines the native formal-adjoint Leibniz identity `formalAdjoint_smul` with the
`(0,1)` part of the real gradient covector; the rank-one hypothesis on the tangent space moves
the remaining tangent argument from the gradient of `f` to `v`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Theorem C.1.10 and
  its proof, Appendix C.
-/
public noncomputable section

open Bundle Complex Module
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold

namespace TauCeti

namespace IsRealCauchyRiemannOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [instV : ∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {j : SmoothAlmostComplexStructure I M}
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

/-- The formal-adjoint Leibniz term for a real function, written in continuous Hermitian dual
covectors. The tangent space at `x` is a complex line whose complex scalar action by `i` is
`j x` and whose Hermitian metric has the given real tangent metric as its real part. The
Hermitian metric on the fibre `V x` has the bundle's own complex scalar action (`hVsmul`), and
the form at `x` is complex-antilinear for the complex scalar actions of the tangent space and of
the bundle. -/
theorem smul_innerSL_formalAdjoint_smul_sub_eq_dbarFunction_smul_innerSL
    (hD : IsRealCauchyRiemannOperator F j D) (cov : _root_.CovariantDerivative I F V)
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    {η : Π y : M, TangentSpace I y →L[ℝ] V y}
    (hη : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (η y)) x)
    [InnerProductSpace ℂ (TangentSpace I x)] [IsScalarTower ℝ ℂ (TangentSpace I x)]
    [hV : InnerProductSpace ℂ (V x)]
    (hmetric : ∀ v w : TangentSpace I x, (inner ℂ v w).re = inner ℝ v w)
    (hJ : ∀ u : TangentSpace I x, j x u = Complex.I • u)
    (hT : finrank ℂ (TangentSpace I x) = 1)
    (hVsmul : ∀ (c : ℂ) (e : V x), hV.toNormedSpace.toModule.smul c e = (instV x).smul c e)
    (hηanti : ∀ (c : ℂ) (u : TangentSpace I x), η x (c • u) = (instV x).smul (conj c) (η x u))
    (w v : TangentSpace I x) :
    (-(2 : ℂ)⁻¹ * inner ℂ w v) • innerSL ℂ
        (hD.formalAdjoint cov (f • η) x - f x • hD.formalAdjoint cov η x) =
      j.dbarFunction (fun y ↦ (f y : ℂ)) x w • innerSL ℂ (η x v) := by
  have hdf : j.dbarFunction (fun y ↦ (f y : ℂ)) x w =
      (Complex.ofRealCLM.comp (mvfderiv I f x)).complexAntilinearPart w := by
    have hofReal : (fun y ↦ (f y : ℂ)) = Complex.ofRealCLM ∘ f :=
      funext fun y ↦ (Complex.ofRealCLM_apply (f y)).symm
    rw [hofReal, j.dbarFunction_apply, hJ, Complex.ofRealCLM.mvfderiv_comp_apply hf,
      Complex.ofRealCLM.mvfderiv_comp_apply hf, ContinuousLinearMap.complexAntilinearPart_apply]
    simp only [ContinuousLinearMap.comp_apply]
  let g := TauCeti.Manifold.mgradient I f x
  have hg : mvfderiv I f x = innerSL ℝ g := by
    ext u
    rw [innerSL_apply_apply, TauCeti.Manifold.inner_mgradient]
  rw [hD.formalAdjoint_smul cov hf hη, sub_sub_cancel_left, hdf, hg,
    ContinuousLinearMap.complexAntilinearPart_ofRealCLM_comp_innerSL_apply hmetric]
  refine DFunLike.ext _ _ fun e ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, inner_neg_left,
    smul_eq_mul, mul_neg, neg_mul, neg_neg]
  let L : TangentSpace I x →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ inner ℂ (η x u) e
      map_add' := fun u z ↦ by rw [map_add, inner_add_left]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, hηanti, ← hVsmul]
        exact (inner_smul_left (𝕜 := ℂ) _ e (conj c)).trans (by rw [conj_conj, smul_eq_mul]) }
  have hswap : inner ℂ w v * inner ℂ (η x g) e = inner ℂ w g * inner ℂ (η x v) e := by
    have hL (u : TangentSpace I x) : L u = inner ℂ (η x u) e := rfl
    have h := LinearMap.congr_fun
      (Module.Dual.apply_smul_eq_apply_smul_of_finrank_eq_one hT (innerₛₗ ℂ w) L v) g
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, innerₛₗ_apply_apply,
      innerₛₗ_apply_apply, hL, hL] at h
    rw [mul_comm (inner ℂ w g)]
    exact h
  rw [mul_assoc, hswap, ← mul_assoc]

end IsRealCauchyRiemannOperator

end TauCeti
