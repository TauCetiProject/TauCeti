/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The operators `∂bar` and `∂` on functions over an almost complex manifold

Let `j` be a smooth almost complex structure on a manifold `M` and `F` a complex normed space.
Functions `M → F` are the sections of the trivial bundle `M × F`, and their `∂bar`,
`∂bar σ = (dσ)^{0,1}`, is the `(0,1)`-part of the canonical connection of the trivial bundle. So
it is a complex linear real Cauchy–Riemann operator: `∂bar (g σ) = g ∂bar σ + (∂bar g) ⊗ σ` for
real valued `g`. The complementary operator `∂ σ = dσ - ∂bar σ = (dσ)^{1,0}` is also defined here;
its values are `(1,0)`-forms. On a nonempty base with nontrivial tangent model and target,
it is not a real Cauchy–Riemann operator. On a complex normed space with multiplication by `i`
as its almost complex structure, `∂bar` and `∂` are the conjugate Wirtinger derivative and the
Wirtinger derivative.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.dbarFunction`: the operator `σ ↦ (dσ)^{0,1}` on
  `F`-valued functions.
* `TauCeti.SmoothAlmostComplexStructure.isRealCauchyRiemannOperator_dbarFunction`,
  `TauCeti.SmoothAlmostComplexStructure.isComplexLinearOperator_dbarFunction`: it is a complex
  linear real Cauchy–Riemann operator on the trivial bundle.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_const_smul`: it commutes with multiplication
  by a constant scalar, such as a real or complex number, with no differentiability hypothesis.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_smul`: the Leibniz rule
  `∂bar (f σ) = f ∂bar σ + (∂bar f) ⊗ σ` for a complex valued function `f`.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_clm_apply₂`: the Leibniz rule
  `∂bar (B(f, g)) = B(∂bar f, g) + B(f, ∂bar g)` for a complex bilinear map `B`.
* `TauCeti.SmoothAlmostComplexStructure.contMDiffCovariantDerivativeOn_dbarFunction`: it is
  smooth, sending `C^(n + 1)` functions to `C^n` one-forms.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_eq_zero_iff`,
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction_eq_zero_iff_isPseudoholomorphicAt`,
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_eq_zero_iff`: its kernel
  at a point consists of the functions whose differential is complex linear there. Among the
  functions real differentiable at the point, these are the pseudoholomorphic functions, which on
  a complex manifold are the holomorphic ones; a function that is not differentiable there has
  zero differential and so also lies in the kernel.
* `TauCeti.SmoothAlmostComplexStructure.delFunction`: the operator `σ ↦ (dσ)^{1,0}` on
  `F`-valued functions.
* `TauCeti.SmoothAlmostComplexStructure.delFunction_add_dbarFunction`,
  `TauCeti.SmoothAlmostComplexStructure.delFunction_apply_almostComplex`: `dσ = ∂ σ + ∂bar σ`, and
  `∂ σ` is a `(1,0)`-form.
* `TauCeti.SmoothAlmostComplexStructure.delFunction_smul`,
  `TauCeti.SmoothAlmostComplexStructure.delFunction_clm_apply₂`: the Leibniz rules for `∂`.
* `TauCeti.SmoothAlmostComplexStructure.delFunction_conj`,
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction_conj`: `∂ (conj f) = conj (∂bar f)` and
  `∂bar (conj f) = conj (∂ f)`.
* `TauCeti.SmoothAlmostComplexStructure.isComplexLinearOperator_delFunction`,
  `TauCeti.SmoothAlmostComplexStructure.contMDiffCovariantDerivativeOn_delFunction`: `∂` is a
  complex linear operator, and it is smooth.
* `TauCeti.SmoothAlmostComplexStructure.not_isRealCauchyRiemannOperator_delFunction`: `∂` is not a
  real Cauchy–Riemann operator on a nonempty manifold of positive dimension with nonzero target.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_self_apply`,
  `TauCeti.SmoothAlmostComplexStructure.delFunction_ofComplexManifold_self_apply`: on a complex
  normed space with multiplication by `i`, `∂bar` and `∂` are the Wirtinger derivatives.

* `TauCeti.conjSMulForm`: the real-linear coefficient `ξ ↦ conj ξ • η` for a one-form `η`.
* `TauCeti.SmoothAlmostComplexStructure.isRealCauchyRiemannOperator_dbarFunction_add_conjSMulForm`:
  `∂bar σ + conj σ • η` is a real Cauchy–Riemann operator for every `(0,1)`-form `η`.
* `TauCeti.SmoothAlmostComplexStructure.sectionComplexLinearPart_dbarFunction_add_conjSMulForm`,
  `TauCeti.SmoothAlmostComplexStructure.antilinearPart_dbarFunction_add_conjSMulForm`: its complex
  part is `∂bar` and its antilinear part is the conjugate coefficient.
* `TauCeti.SmoothAlmostComplexStructure.isComplexLinearOperator_dbarFunction_add_conjSMulForm_iff`:
  this operator is complex linear exactly when `η` vanishes everywhere.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1, Definition C.1.5 and Exercise C.1.7.
-/

public section

open Bundle
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

section ConjugateCoefficient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The real-linear coefficient `ξ ↦ conj ξ • η x` for a complex-valued one-form `η`.
It takes values in continuous real linear forms on the tangent space. -/
def conjSMulForm (η : Π x : M, TangentSpace I x →L[ℝ] ℂ) (x : M) :
    ℂ →L[ℝ] TangentSpace I x →L[ℝ] ℂ :=
  -- Real components use the existing real scalar action on tangent covectors; a direct
  -- complex `smulRight` would require an additional joint complex scalar-action instance.
  Complex.reCLM.smulRight (η x) - Complex.imCLM.smulRight (Complex.I • η x)

@[simp]
theorem conjSMulForm_apply (η : Π x : M, TangentSpace I x →L[ℝ] ℂ) (x : M) (ξ : ℂ) :
    conjSMulForm η x ξ = starRingEnd ℂ ξ • η x := by
  simp only [conjSMulForm, sub_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  simpa only [Complex.conj_re, Complex.conj_im, neg_smul, sub_eq_add_neg] using
    Complex.re_smul_add_im_smul (starRingEnd ℂ ξ) (η x)

/-- The coefficient `ξ ↦ conj ξ • η x` is complex antilinear. -/
theorem conjSMulForm_complex_I_smul (η : Π x : M, TangentSpace I x →L[ℝ] ℂ)
    (x : M) (ξ : ℂ) : conjSMulForm η x (Complex.I • ξ) = -(Complex.I • conjSMulForm η x ξ) := by
  ext v
  simp only [conjSMulForm_apply, smul_apply, _root_.neg_apply, smul_eq_mul, map_mul,
    Complex.conj_I]
  ring

end ConjugateCoefficient

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (j : SmoothAlmostComplexStructure I M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The operator `∂bar σ = (dσ)^{0,1}` on functions `σ : M → F` into a complex normed space, the
sections of the trivial bundle `M × F`:
`∂bar σ (v) = ½ (dσ (v) + i • dσ (j v))`
(`TauCeti.SmoothAlmostComplexStructure.dbarFunction_apply`). It is the `(0,1)`-part of the
canonical connection `CovariantDerivative.trivial` of the trivial bundle. -/
def dbarFunction (σ : M → F) (x : M) : TangentSpace I x →L[ℝ] F :=
  j.zeroOnePart (V := Bundle.Trivial M F) (mvfderiv I σ x)

/-- `∂bar σ` is the `(0,1)`-part of the differential `dσ`. -/
theorem dbarFunction_eq_zeroOnePart (σ : M → F) (x : M) :
    j.dbarFunction σ x = j.zeroOnePart (V := Bundle.Trivial M F) (mvfderiv I σ x) := by
  rw [dbarFunction]

/-- `∂bar σ` at `x` depends only on the germ of `σ` at `x`. -/
theorem _root_.Filter.EventuallyEq.dbarFunction_eq {σ₁ σ : M → F} {x : M} (h : σ₁ =ᶠ[𝓝 x] σ) :
    j.dbarFunction σ₁ x = j.dbarFunction σ x := by
  rw [dbarFunction_eq_zeroOnePart, dbarFunction_eq_zeroOnePart, h.mvfderiv_eq]

theorem dbarFunction_apply (σ : M → F) (x : M) (v : TangentSpace I x) :
    j.dbarFunction σ x v =
      (2⁻¹ : ℝ) • (mvfderiv I σ x v + Complex.I • mvfderiv I σ x (j x v)) :=
  j.zeroOnePart_apply (V := Bundle.Trivial M F) _ v

/-- `∂bar σ` is a `(0,1)`-form: `∂bar σ (j v) = -(i • ∂bar σ (v))`. -/
@[simp]
theorem dbarFunction_apply_almostComplex (σ : M → F) (x : M) (v : TangentSpace I x) :
    j.dbarFunction σ x (j x v) = -(Complex.I • j.dbarFunction σ x v) :=
  isZeroOneForm_iff.1 (j.isZeroOneForm_zeroOnePart (V := Bundle.Trivial M F) (mvfderiv I σ x)) v

/-- `∂bar σ` vanishes at `x` exactly when the differential of `σ` at `x` is complex linear:
`dσ (j v) = i • dσ (v)`. -/
theorem dbarFunction_eq_zero_iff (σ : M → F) (x : M) :
    j.dbarFunction σ x = 0 ↔ ∀ v, mvfderiv I σ x (j x v) = Complex.I • mvfderiv I σ x v := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · -- The zero functional on the type synonym `TangentSpace I x` evaluates to `0`.
    have hv : (2⁻¹ : ℝ) • (mvfderiv I σ x v + Complex.I • mvfderiv I σ x (j x v)) = 0 :=
      (j.dbarFunction_apply σ x v).symm.trans (by rw [h]; rfl)
    rw [smul_eq_zero, add_eq_zero_iff_eq_neg] at hv
    rw [hv.resolve_left (by norm_num), smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      _root_.neg_neg]
  · rw [j.dbarFunction_apply σ x v, h, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel,
      smul_zero, zero_apply]

/-- At a point where `σ` is differentiable, `∂bar σ` vanishes exactly when `σ` is
pseudoholomorphic there, for the almost complex structure of the complex normed space `F`. -/
theorem dbarFunction_eq_zero_iff_isPseudoholomorphicAt {σ : M → F} {x : M}
    (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x) :
    j.dbarFunction σ x = 0 ↔ IsPseudoholomorphicAt j (ofComplexManifold F F) σ x := by
  -- `mvfderiv` reads `mfderiv` in the model space `F` through the identity `fromTangentSpace`.
  rw [dbarFunction_eq_zero_iff, isPseudoholomorphicAt_iff_mfderiv, and_iff_right hσ]
  exact forall_congr' fun v ↦ Eq.congr_right
    (ofComplexManifold_apply (E := F) (M := F) (σ x) (mvfderiv I σ x v)).symm

/-- `∂bar` vanishes on constant functions. -/
@[simp]
theorem dbarFunction_const (c : F) (x : M) : j.dbarFunction (fun _ ↦ c) x = 0 := by
  rw [dbarFunction, mvfderiv_const, zeroOnePart_zero]

/-- `∂bar` of a constant function vanishes on every tangent vector. Not `@[simp]`: `simp` proves
it from `dbarFunction_const` and `zero_apply`, but this form also rewrites applications to a vector
of the model space that is only defeq to the tangent space. -/
theorem dbarFunction_const_apply (c : F) (x : M) (v : TangentSpace I x) :
    j.dbarFunction (fun _ ↦ c) x v = 0 := by
  rw [dbarFunction_const, zero_apply]

/-- `∂bar` vanishes on the zero function. -/
@[simp]
theorem dbarFunction_zero (x : M) : j.dbarFunction (0 : M → F) x = 0 :=
  j.dbarFunction_const 0 x

/-- `∂bar` on functions is additive on functions differentiable at the point. -/
theorem dbarFunction_add {σ τ : M → F} {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x)
    (hτ : MDifferentiableAt I 𝓘(ℝ, F) τ x) :
    j.dbarFunction (σ + τ) x = j.dbarFunction σ x + j.dbarFunction τ x := by
  rw [dbarFunction, mvfderiv_add hσ hτ, zeroOnePart_add, dbarFunction, dbarFunction]

/-- `∂bar` on functions commutes with multiplication by a constant scalar, such as a real or a
complex number. -/
@[simp]
theorem dbarFunction_const_smul {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [SMulCommClass ℂ R F] [ContinuousConstSMul R F] (c : R) (σ : M → F)
    (x : M) : j.dbarFunction (c • σ) x = c • j.dbarFunction σ x := by
  rw [dbarFunction, dbarFunction, mvfderiv_const_smul_field]
  ext v
  simp only [zeroOnePart_apply, smul_apply, smul_add, smul_comm (2⁻¹ : ℝ) c,
    smul_comm Complex.I c]

/-- `∂bar` on functions commutes with negation. -/
@[simp]
theorem dbarFunction_neg (σ : M → F) (x : M) : j.dbarFunction (-σ) x = -j.dbarFunction σ x := by
  simpa using j.dbarFunction_const_smul (-1 : ℝ) σ x

/-- `∂bar` on functions commutes with subtraction of functions differentiable at the point. -/
theorem dbarFunction_sub {σ τ : M → F} {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x)
    (hτ : MDifferentiableAt I 𝓘(ℝ, F) τ x) :
    j.dbarFunction (σ - τ) x = j.dbarFunction σ x - j.dbarFunction τ x := by
  rw [sub_eq_add_neg, dbarFunction_add j hσ hτ.neg, dbarFunction_neg, sub_eq_add_neg]

/-- The Leibniz rule for `∂bar` on functions: `∂bar (f σ) = f ∂bar σ + (∂bar f) ⊗ σ` for a complex
valued function `f`, at a point where `f` and `σ` are differentiable. -/
theorem dbarFunction_smul {f : M → ℂ} {σ : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x) :
    j.dbarFunction (f • σ) x =
      f x • j.dbarFunction σ x + (j.dbarFunction f x).smulRight (σ x) := by
  rw [dbarFunction, dbarFunction, dbarFunction, mvfderiv_smul_algebra hf hσ, zeroOnePart_add,
    zeroOnePart_complex_smul, add_right_inj]
  ext v
  simp only [zeroOnePart_apply, ContinuousLinearMap.smulRight_apply, add_smul, smul_assoc]

omit [IsManifold I ∞ M] in
/-- The product rule for a continuous complex bilinear map applied to two functions which are real
differentiable at a point. -/
private theorem mvfderiv_clm_apply₂ {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] (B : F₁ →L[ℂ] F₂ →L[ℂ] F) {f : M → F₁} {g : M → F₂}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F₁) f x) (hg : MDifferentiableAt I 𝓘(ℝ, F₂) g x)
    (v : TangentSpace I x) :
    mvfderiv I (fun z ↦ B (f z) (g z)) x v =
      B (mvfderiv I f x v) (g x) + B (f x) (mvfderiv I g x v) := by
  -- `B` is a constant family of real bilinear maps.
  have h := mvfderiv_comp_clm_apply_apply (J := I) (Γ := fun _ : M ↦ B.bilinearRestrictScalars ℝ ℝ)
    mdifferentiableAt_const mdifferentiableAt_id hf hg v
  rw [mvfderiv_const] at h
  simpa using h

/-- The Leibniz rule for `∂bar` and a continuous complex bilinear map `B`:
`∂bar (B(f, g)) = B(∂bar f, g) + B(f, ∂bar g)`, at a point where `f` and `g` are differentiable. -/
theorem dbarFunction_clm_apply₂ {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] (B : F₁ →L[ℂ] F₂ →L[ℂ] F) {f : M → F₁} {g : M → F₂}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F₁) f x) (hg : MDifferentiableAt I 𝓘(ℝ, F₂) g x)
    (v : TangentSpace I x) :
    j.dbarFunction (fun z ↦ B (f z) (g z)) x v =
      B (j.dbarFunction f x v) (g x) + B (f x) (j.dbarFunction g x v) := by
  rw [dbarFunction_apply, dbarFunction_apply, dbarFunction_apply, mvfderiv_clm_apply₂ B hf hg,
    mvfderiv_clm_apply₂ B hf hg,
    LinearMapClass.map_smul_of_tower B, LinearMapClass.map_smul_of_tower (B (f x))]
  simp only [map_add, map_smul, smul_apply, add_apply, smul_add]
  abel

/-- `∂bar` on functions is the `(0,1)`-part of the canonical connection of the trivial bundle. -/
theorem dbarFunction_eq_zeroOnePart_trivial :
    j.dbarFunction (F := F) = fun σ x ↦
      j.zeroOnePart (V := Bundle.Trivial M F) (CovariantDerivative.trivial (I := I) F σ x) := by
  funext σ x
  rw [CovariantDerivative.trivial_apply]
  rfl

/-- `∂bar` on functions is a real Cauchy–Riemann operator on the trivial bundle: its values are
`(0,1)`-forms, and `∂bar (g σ) = g ∂bar σ + (∂bar g) ⊗ σ` for real valued `g`. -/
theorem isRealCauchyRiemannOperator_dbarFunction :
    IsRealCauchyRiemannOperator F j (V := Bundle.Trivial M F) j.dbarFunction := by
  rw [dbarFunction_eq_zeroOnePart_trivial]
  exact (CovariantDerivative.trivial (I := I) (M := M) F).isCovariantDerivativeOnUniv
    |>.isRealCauchyRiemannOperator_zeroOnePart j

/-- `∂bar` on functions is a complex linear operator on the trivial bundle. -/
theorem isComplexLinearOperator_dbarFunction :
    IsComplexLinearOperator F (V := Bundle.Trivial M F) j.dbarFunction := by
  rw [dbarFunction_eq_zeroOnePart_trivial]
  refine (CovariantDerivative.trivial (I := I) (M := M) F).isCovariantDerivativeOnUniv
    |>.isComplexLinearOperator_zeroOnePart j fun σ x hσ ↦ ?_
  rw [Trivial.mdifferentiableAt_section_iff] at hσ
  simp only [CovariantDerivative.trivial_apply]
  exact mvfderiv_const_smul hσ Complex.I

/-- Multiplying a `(0,1)`-form by the conjugate coefficient gives a `(0,1)`-form. -/
theorem isZeroOneForm_conjSMulForm (η : Π x : M, TangentSpace I x →L[ℝ] ℂ)
    (hη : ∀ x, j.IsZeroOneForm (V := Trivial M ℂ) (η x)) (x : M) (ξ : ℂ) :
    j.IsZeroOneForm (V := Trivial M ℂ) (conjSMulForm η x ξ) := by
  refine isZeroOneForm_iff.2 fun v ↦ ?_
  rw [conjSMulForm_apply, smul_apply, isZeroOneForm_iff.1 (hη x) v, smul_neg, smul_comm]
  simp only [smul_apply]

/-- `∂bar σ + conj σ • η` is a real Cauchy–Riemann operator when `η` is a `(0,1)`-form. -/
theorem isRealCauchyRiemannOperator_dbarFunction_add_conjSMulForm
    (η : Π x : M, TangentSpace I x →L[ℝ] ℂ)
    (hη : ∀ x, j.IsZeroOneForm (V := Trivial M ℂ) (η x)) :
    IsRealCauchyRiemannOperator ℂ j (V := Trivial M ℂ)
      (fun σ x ↦ j.dbarFunction σ x + starRingEnd ℂ (σ x) • η x) := by
  simpa only [conjSMulForm_apply] using
    j.isRealCauchyRiemannOperator_dbarFunction.add_zeroOrder (conjSMulForm η)
      (j.isZeroOneForm_conjSMulForm η hη)

/-- The complex-linear part of `∂bar σ + conj σ • η` is `∂bar`, for every function `σ`,
including at points where it is not differentiable. -/
@[simp]
theorem sectionComplexLinearPart_dbarFunction_add_conjSMulForm
    (η : Π x : M, TangentSpace I x →L[ℝ] ℂ) (σ : M → ℂ) (x : M) :
    sectionComplexLinearPart (V := Trivial M ℂ)
      (fun σ x ↦ j.dbarFunction σ x + starRingEnd ℂ (σ x) • η x) σ x = j.dbarFunction σ x := by
  have hi := conjSMulForm_complex_I_smul η x (σ x)
  simp only [conjSMulForm_apply] at hi
  rw [sectionComplexLinearPart_apply, dbarFunction_const_smul, Pi.smul_apply, hi]
  simp only [smul_add, smul_neg, smul_smul Complex.I Complex.I, Complex.I_mul_I]
  module

/-- The operator `∂bar σ + conj σ • η` is complex linear exactly when the coefficient form
vanishes everywhere. This includes the empty manifold. -/
theorem isComplexLinearOperator_dbarFunction_add_conjSMulForm_iff
    (η : Π x : M, TangentSpace I x →L[ℝ] ℂ) :
    IsComplexLinearOperator ℂ (V := Trivial M ℂ)
      (fun σ x ↦ j.dbarFunction σ x + starRingEnd ℂ (σ x) • η x) ↔ ∀ x, η x = 0 := by
  constructor
  · intro h x
    have hσ : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun _ : M ↦ (1 : ℂ)) x := mdifferentiableAt_const
    have h₁ := (h.sectionComplexLinearPart_eq
      (Trivial.mdifferentiableAt_section_iff.2 hσ)).symm.trans
        (j.sectionComplexLinearPart_dbarFunction_add_conjSMulForm η (fun _ ↦ (1 : ℂ)) x)
    have h₂ : starRingEnd ℂ 1 • η x = 0 := add_eq_left.1 h₁
    simpa only [map_one, one_smul] using h₂
  · intro hη
    have heq : (fun σ x ↦ j.dbarFunction σ x + starRingEnd ℂ (σ x) • η x) = j.dbarFunction := by
      funext σ x
      ext v
      simp only [add_apply, smul_apply, hη, zero_apply, smul_zero, add_zero]
    rw [heq]
    exact j.isComplexLinearOperator_dbarFunction

/-- The antilinear zeroth-order part of `∂bar σ + conj σ • η` in McDuff–Salamon Exercise C.1.7
is `ξ ↦ conj ξ • η`. -/
@[simp]
theorem antilinearPart_dbarFunction_add_conjSMulForm
    (η : Π x : M, TangentSpace I x →L[ℝ] ℂ)
    (hD : IsRealCauchyRiemannOperator ℂ j (V := Trivial M ℂ)
      (fun σ x ↦ j.dbarFunction σ x + starRingEnd ℂ (σ x) • η x)) (x : M) :
    hD.antilinearPart x = conjSMulForm η x :=
  hD.antilinearPart_eq_of_eq_add j.isComplexLinearOperator_dbarFunction (conjSMulForm η)
    (conjSMulForm_complex_I_smul η) (fun _ _ _ ↦ by rw [conjSMulForm_apply]) x

/-- `∂bar` on functions is smooth: it sends `C^(n + 1)` functions to `C^n` sections of the bundle
`Hom(TM, M × F)`. -/
theorem contMDiffCovariantDerivativeOn_dbarFunction
    {n : ℕ∞ω} (hn : n ≤ ∞) :
    ContMDiffCovariantDerivativeOn F n (V := Bundle.Trivial M F) j.dbarFunction Set.univ := by
  rw [dbarFunction_eq_zeroOnePart_trivial]
  have htriv : (CovariantDerivative.trivial (I := I) (M := M) F).ContMDiffCovariantDerivative n :=
    inferInstance
  exact htriv.contMDiff.zeroOnePart j hn

/-- The operator `∂ σ = (dσ)^{1,0} = dσ - ∂bar σ` on functions `σ : M → F` into a complex normed
space: `∂ σ (v) = ½ (dσ (v) - i • dσ (j v))`
(`TauCeti.SmoothAlmostComplexStructure.delFunction_apply`). -/
def delFunction (σ : M → F) (x : M) : TangentSpace I x →L[ℝ] F :=
  mvfderiv I σ x - j.dbarFunction σ x

/-- `∂ σ` is the differential `dσ` minus `∂bar σ`. -/
theorem delFunction_eq_sub (σ : M → F) (x : M) :
    j.delFunction σ x = mvfderiv I σ x - j.dbarFunction σ x := by
  rw [delFunction]

theorem delFunction_apply (σ : M → F) (x : M) (v : TangentSpace I x) :
    j.delFunction σ x v =
      (2⁻¹ : ℝ) • (mvfderiv I σ x v - Complex.I • mvfderiv I σ x (j x v)) :=
  ((sub_apply _ _ v).trans (congrArg (mvfderiv I σ x v - ·) (j.dbarFunction_apply σ x v))).trans
    (by module)

/-- The differential splits as `dσ = ∂ σ + ∂bar σ`. -/
@[simp]
theorem delFunction_add_dbarFunction (σ : M → F) (x : M) :
    j.delFunction σ x + j.dbarFunction σ x = mvfderiv I σ x :=
  sub_add_cancel _ _

/-- `∂` vanishes on constant functions. -/
@[simp]
theorem delFunction_const (c : F) (x : M) : j.delFunction (fun _ ↦ c) x = 0 := by
  rw [delFunction, dbarFunction_const, mvfderiv_const, sub_zero]

/-- `∂` vanishes on the zero function. -/
@[simp]
theorem delFunction_zero (x : M) : j.delFunction (0 : M → F) x = 0 :=
  j.delFunction_const 0 x

/-- `∂` on functions is additive on functions differentiable at the point. -/
theorem delFunction_add {σ τ : M → F} {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x)
    (hτ : MDifferentiableAt I 𝓘(ℝ, F) τ x) :
    j.delFunction (σ + τ) x = j.delFunction σ x + j.delFunction τ x := by
  rw [delFunction, mvfderiv_add hσ hτ, dbarFunction_add j hσ hτ, delFunction, delFunction,
    add_sub_add_comm]

/-- `∂` on functions commutes with multiplication by a constant scalar, such as a real or a
complex number. -/
@[simp]
theorem delFunction_const_smul {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass ℝ R F] [SMulCommClass ℂ R F] [ContinuousConstSMul R F] (c : R) (σ : M → F)
    (x : M) : j.delFunction (c • σ) x = c • j.delFunction σ x := by
  rw [delFunction, delFunction, mvfderiv_const_smul_field, dbarFunction_const_smul, smul_sub]

/-- `∂` on functions commutes with negation. -/
@[simp]
theorem delFunction_neg (σ : M → F) (x : M) : j.delFunction (-σ) x = -j.delFunction σ x := by
  simpa using j.delFunction_const_smul (-1 : ℝ) σ x

/-- `∂` on functions commutes with subtraction of functions differentiable at the point. -/
theorem delFunction_sub {σ τ : M → F} {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x)
    (hτ : MDifferentiableAt I 𝓘(ℝ, F) τ x) :
    j.delFunction (σ - τ) x = j.delFunction σ x - j.delFunction τ x := by
  rw [delFunction, mvfderiv_sub hσ hτ, dbarFunction_sub j hσ hτ, delFunction, delFunction,
    sub_sub_sub_comm]

/-- `∂` on functions is a complex linear operator on the trivial bundle. -/
theorem isComplexLinearOperator_delFunction :
    IsComplexLinearOperator F (V := Bundle.Trivial M F) j.delFunction where
  add hσ hσ' := by
    rw [Trivial.mdifferentiableAt_section_iff] at hσ hσ'
    exact j.delFunction_add hσ hσ'
  smul_const a _ _ _ := j.delFunction_const_smul a _ _
  complex_I_smul _ := j.delFunction_const_smul Complex.I _ _

/-- `∂` on functions is smooth: it sends `C^(n + 1)` functions to `C^n` sections of the bundle
`Hom(TM, M × F)`. -/
theorem contMDiffCovariantDerivativeOn_delFunction
    {n : ℕ∞ω} (hn : n ≤ ∞) :
    ContMDiffCovariantDerivativeOn F n (V := Bundle.Trivial M F) j.delFunction Set.univ where
  contMDiff {σ} hσ := by
    have htriv : (CovariantDerivative.trivial (I := I) (M := M) F).ContMDiffCovariantDerivative n :=
      inferInstance
    have hd := htriv.contMDiff.contMDiff hσ
    refine (hd.sub_section ((j.contMDiffCovariantDerivativeOn_dbarFunction hn).contMDiff
      hσ)).congr fun y _ ↦ ?_
    rw [Pi.sub_apply, CovariantDerivative.trivial_apply, delFunction]

/-- The Leibniz rule for `∂` on functions: `∂ (f σ) = f ∂ σ + (∂ f) ⊗ σ` for a complex valued
function `f`, at a point where `f` and `σ` are differentiable. -/
theorem delFunction_smul {f : M → ℂ} {σ : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ x) :
    j.delFunction (f • σ) x =
      f x • j.delFunction σ x + (j.delFunction f x).smulRight (σ x) := by
  ext v
  rw [delFunction, sub_apply, mvfderiv_smul_algebra hf hσ, dbarFunction_smul j hf hσ]
  simp only [delFunction, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_sub, sub_smul]
  abel

/-- The Leibniz rule for `∂` and a continuous complex bilinear map `B`:
`∂ (B(f, g)) = B(∂ f, g) + B(f, ∂ g)`, at a point where `f` and `g` are differentiable. -/
theorem delFunction_clm_apply₂ {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] (B : F₁ →L[ℂ] F₂ →L[ℂ] F) {f : M → F₁} {g : M → F₂}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F₁) f x) (hg : MDifferentiableAt I 𝓘(ℝ, F₂) g x)
    (v : TangentSpace I x) :
    j.delFunction (fun z ↦ B (f z) (g z)) x v =
      B (j.delFunction f x v) (g x) + B (f x) (j.delFunction g x v) := by
  simp only [delFunction, sub_apply, mvfderiv_clm_apply₂ B hf hg, dbarFunction_clm_apply₂ j B hf hg,
    map_sub]
  abel

/-- Conjugation exchanges `∂` and `∂bar`: `∂ (conj f) = conj (∂bar f)` for a complex valued function
`f`, at a point where `f` is differentiable. -/
theorem delFunction_conj {f : M → ℂ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (v : TangentSpace I x) :
    j.delFunction (fun z ↦ starRingEnd ℂ (f z)) x v = starRingEnd ℂ (j.dbarFunction f x v) := by
  have hd (w : TangentSpace I x) : mvfderiv I (fun z ↦ starRingEnd ℂ (f z)) x w =
      starRingEnd ℂ (mvfderiv I f x w) :=
    Complex.conjCLE.toContinuousLinearMap.mvfderiv_comp_apply hf w
  rw [delFunction_apply, dbarFunction_apply, hd, hd]
  simp [sub_eq_add_neg, Complex.conj_ofNat]

/-- Conjugation exchanges `∂bar` and `∂`: `∂bar (conj f) = conj (∂ f)` for a complex valued function
`f`, at a point where `f` is differentiable. -/
theorem dbarFunction_conj {f : M → ℂ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (v : TangentSpace I x) :
    j.dbarFunction (fun z ↦ starRingEnd ℂ (f z)) x v = starRingEnd ℂ (j.delFunction f x v) := by
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun z ↦ starRingEnd ℂ (f z)) x :=
    Complex.conjCLE.toContinuousLinearMap.mdifferentiableAt.comp x hf
  simpa using (congrArg (starRingEnd ℂ) (j.delFunction_conj hf' v)).symm

/-- `∂ σ` is a `(1,0)`-form: it is complex linear, `∂ σ (j v) = i • ∂ σ (v)`. -/
@[simp]
theorem delFunction_apply_almostComplex (σ : M → F) (x : M) (v : TangentSpace I x) :
    j.delFunction σ x (j x v) = Complex.I • j.delFunction σ x v := by
  rw [delFunction, dbarFunction, sub_apply, sub_apply, zeroOnePart_apply, zeroOnePart_apply,
    apply_apply, map_neg]
  simp only [smul_sub, smul_add, smul_neg, smul_comm Complex.I (2⁻¹ : ℝ),
    smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul]
  module

/-- The operator `∂` on functions into a nonzero complex normed space, over a nonempty manifold
of positive dimension, is not a real Cauchy–Riemann operator: its values are not all
`(0,1)`-forms. -/
theorem not_isRealCauchyRiemannOperator_delFunction [Nontrivial E] [Nontrivial F] [Nonempty M] :
    ¬IsRealCauchyRiemannOperator F j (V := Bundle.Trivial M F) j.delFunction := by
  -- Read `z = f (φ y) • w` in the chart `φ` at `x₀`, for a real linear form `f` and `w ≠ 0`. If
  -- `∂ z` were a `(0,1)`-form at `x₀` it would vanish, being a `(1,0)`-form, so `dz = ∂bar z`
  -- would be a `(0,1)`-form; but `dz (j v) = f (j v) • w` is not `-(i • f v • w)` if `f v ≠ 0`.
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  set z : M → F := f.smulRight w ∘ extChartAt I x₀
  have hdz (u : TangentSpace I x₀) : mvfderiv I z x₀ u = f u • w := by
    rw [ContinuousLinearMap.mvfderiv_comp_apply _
      (mdifferentiableAt_extChartAt (mem_chart_source H x₀)),
      mvfderiv_apply_of_eventuallyEq_extChartAt .rfl]
    -- The tangent vector `u` is read as a vector of the model space `E`.
    rfl
  have hdel (u : TangentSpace I x₀) : j.delFunction z x₀ u = 0 := by
    have h₁ := isZeroOneForm_iff.1 (h.isZeroOneForm z x₀) u
    rw [delFunction_apply_almostComplex, eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero,
      smul_eq_zero] at h₁
    simpa [Complex.I_ne_zero] using h₁
  have hdbar (u : TangentSpace I x₀) : j.dbarFunction z x₀ u = f u • w := by
    rw [← hdz, ← delFunction_add_dbarFunction, add_apply, hdel, zero_add]
  have h₂ := dbarFunction_apply_almostComplex j z x₀ v
  rw [hdbar (j x₀ v), hdbar v] at h₂
  have h₃ : ((f (j x₀ v) : ℂ) + Complex.I * f v) • w = 0 := by
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, h₂, neg_add_cancel]
  have h₄ := congrArg Complex.im ((smul_eq_zero.1 h₃).resolve_right hw)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at h₄
  rw [hf, RCLike.ofReal_real_eq_id, id, norm_eq_zero] at h₄
  exact hv h₄

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

/-! ### Functions on a complex manifold -/

/-- On a complex manifold `M`, at a point where a function `σ : M → F` is real differentiable,
`∂bar σ` vanishes exactly when `σ` is holomorphic there. -/
theorem SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_eq_zero_iff {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {σ : M → F}
    {x : M} (hσ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) σ x) :
    (ofComplexManifold E M).dbarFunction σ x = 0 ↔ MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) σ x := by
  rw [dbarFunction_eq_zero_iff_isPseudoholomorphicAt _ hσ,
    isPseudoholomorphicAt_ofComplexManifold_iff]

/-- **`∂bar` of a holomorphic family of complex linear maps applied to a function.** On a complex
manifold, if `A` is a family of continuous complex linear maps `F → F'` which is holomorphic at
`x`, then `∂bar (z ↦ A z (g z)) = A x ∘ ∂bar g` at `x` for every `g` real differentiable at `x`:
the variation of `A` is complex linear, so it has no `(0,1)`-part. -/
theorem SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_clm_apply {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] {A : M → F →L[ℂ] F'} {g : M → F} {x : M}
    (hA : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F') A x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g x) :
    (ofComplexManifold E M).dbarFunction (fun z ↦ A z (g z)) x =
      ((A x).restrictScalars ℝ).comp ((ofComplexManifold E M).dbarFunction g x) := by
  have hAℝ := hA.restrictScalars_modelWithCornersSelf ℝ
  ext v
  -- The Leibniz rule for the evaluation pairing, in which `∂bar A = 0`.
  have h := dbarFunction_clm_apply₂ (ofComplexManifold E M) (.id ℂ (F →L[ℂ] F')) hAℝ hg v
  rw [(dbarFunction_ofComplexManifold_eq_zero_iff hAℝ).2 hA] at h
  simpa using h

/-! ### Functions on a complex normed space -/

section ComplexNormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- On a complex normed space `E`, with multiplication by `i` as its almost complex structure,
`∂bar` on functions is the conjugate Wirtinger derivative. -/
@[simp]
theorem SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_self_apply (σ : E → F)
    (x v : E) :
    (ofComplexManifold E E).dbarFunction σ x v = conjWirtingerDeriv σ x v := by
  refine ((ofComplexManifold E E).dbarFunction_apply σ x v).trans ?_
  rw [ofComplexManifold_apply, conjWirtingerDeriv_apply, mvfderiv_eq_fderiv,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.coe_smul]
  -- `mvfderiv_eq_fderiv_apply` cannot rewrite here: its vector lives in the type synonym
  -- `TangentSpace 𝓘(ℝ, E) x` of `E`, and composing with `fromTangentSpace`, the identity of `E`,
  -- is the identity.
  rfl

/-- On a complex normed space `E`, with multiplication by `i` as its almost complex structure,
`∂` on functions is the Wirtinger derivative. -/
@[simp]
theorem SmoothAlmostComplexStructure.delFunction_ofComplexManifold_self_apply (σ : E → F)
    (x v : E) :
    (ofComplexManifold E E).delFunction σ x v = wirtingerDeriv σ x v := by
  refine ((ofComplexManifold E E).delFunction_apply σ x v).trans ?_
  rw [ofComplexManifold_apply, wirtingerDeriv_apply, mvfderiv_eq_fderiv,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.coe_smul]
  -- As for `dbarFunction_ofComplexManifold_self_apply`, `fromTangentSpace` is the identity of `E`.
  rfl

end ComplexNormedSpace

end TauCeti
