/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
import TauCeti.Geometry.Manifold.DifferentialForm.BilinearField
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The covariant derivative of the curvature of a twisted connection

Let `∇` be a smooth connection on a vector bundle `V`, let `J` be a smooth field of endomorphisms
of `V` which is parallel, `∇J = 0`, and let `θ` be a smooth real one-form. The twisted connection
`∇' = ∇ + θ ⊗ J` (`CovariantDerivative.smulRightOneForm`) has curvature
`R'(u, v) = R(u, v) + dθ(u, v) J`
(`CovariantDerivative.curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero`). For a complex
vector bundle with `J` the multiplication by `i`, `∇'` is `∇ + i θ`, and on the spinor bundle of a
`Spinᶜ` structure this is how a change `i b` of the connection on the determinant line, with
`θ = b / 2`, changes the spin connection.

This file computes the covariant derivative of the twisted curvature, with respect to a connection
`∇ᵀ` on the tangent bundle:

`(∇'_v R')(Y, Z) s = (∇_v R)(Y, Z) s + (∇ᵀ_v dθ)(Y, Z) J s`

for smooth vector fields `Y`, `Z` and every fibre vector `s`
(`CovariantDerivative.derivCurvatureTensor_addOneForm_smulRightOneForm`), where
`(∇ᵀ_v dθ)(Y, Z) = v (dθ(Y, Z)) - dθ(∇ᵀ_v Y, Z) - dθ(Y, ∇ᵀ_v Z)` is the covariant derivative of
the two-form `dθ`. Two cancellations give this form. The terms in which `θ(v)` multiplies the
curvature cancel because a parallel `J` commutes with the curvature of `∇`
(`CovariantDerivative.curvatureTensor_clm_apply_of_hom_eq_zero`), and the terms in
`θ(v) dθ(Y, Z) J² s` cancel between the derivative of the curvature and the curvature of the
derivative. So `∇'R'` depends on the twist only through the derivative of its curvature `dθ`, and
not through `θ` itself.

**The derivative of `dθ` as a bilinear field.** Read `dθ` as a field `B` of bilinear forms,
`B(u, w) = dθ(u, w)`. The scalar factor above is then its covariant derivative
(`CovariantDerivative.derivBilinearTensor`), so at every point
`(∇'_v R')(u, w) s = (∇_v R)(u, w) s + (∇ᵀ_v B)(u, w) J s`
(`CovariantDerivative.derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`). For the
Levi-Civita connection, the trace of this identity is
`∑ᵢ (∇'_{eᵢ} R')(a, eᵢ) s = ∑ᵢ (∇_{eᵢ} R)(a, eᵢ) s + (d*dθ)(a) J s`
(`CovariantDerivative.`
`sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_codifferential_smul`).

## Main results

* `CovariantDerivative.derivCurvatureTensor_addOneForm_smulRightOneForm`: the covariant
  derivative of the curvature of `∇ + θ ⊗ J`, for a parallel `J`.
* `CovariantDerivative.derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`: the same, at
  a point, through the covariant derivative of the bilinear field `dθ`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience,
  1963, Chapter II, §5 and Chapter III, §5 (the structure equation and the covariant derivative
  of the curvature).
-/

public section

noncomputable section

open Bundle FiberBundle VectorField TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **The covariant derivative of the curvature of a twisted connection.** Let `∇` be a smooth
connection, `θ` a smooth real one-form and `J` a smooth field of endomorphisms which is parallel,
`∇J = 0`. For smooth vector fields `Y`, `Z`, a tangent vector `v` and a fibre vector `s` at `x`,
the covariant derivative of the curvature of `∇' = ∇ + θ ⊗ J` along `v`, with respect to a
connection `∇ᵀ` on the tangent bundle, is

`(∇'_v R')(Y, Z) s = (∇_v R)(Y, Z) s + (v (dθ(Y, Z)) - dθ(∇ᵀ_v Y, Z) - dθ(Y, ∇ᵀ_v Z)) J s`

at `x`. The scalar factor is the covariant derivative `(∇ᵀ_v dθ)(Y x, Z x)` of the two-form
`dθ`. -/
theorem derivCurvatureTensor_addOneForm_smulRightOneForm (θ : SmoothForm I M ℝ 1)
    {J : Π x : M, V x →L[ℝ] V x}
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJp : ∀ x, cov.hom cov J x = 0) {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) (v : TangentSpace I x) (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor covT x v (Y x) (Z x) s =
      cov.derivCurvatureTensor covT x v (Y x) (Z x) s +
        (mvfderiv I (fun y ↦ mextDeriv θ.val y ![Y y, Z y]) x v -
          mextDeriv θ.val x ![covT Y x v, Z x] - mextDeriv θ.val x ![Y x, covT Z x v]) •
          J x s := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F ∞ s
  set g : M → ℝ := fun y ↦ mextDeriv θ.val y ![Y y, Z y] with hg_def
  -- The coefficient `dθ(Y, Z)` of the twisted curvature is a differentiable function.
  have hg : MDifferentiableAt I 𝓘(ℝ) g x := by
    have h := (mextDerivₗ I 1 θ).mdifferentiableAt_apply_vectorField (V := ![Y, Z]) (x := x)
      fun i ↦ by
        fin_cases i
        · exact (hY x).mdifferentiableAt (by simp)
        · exact (hZ x).mdifferentiableAt (by simp)
    have hvec (y : M) : (fun i ↦ ![Y, Z] i y) = ![Y y, Z y] := by
      funext i
      fin_cases i <;> rfl
    simpa only [hvec, mextDerivₗ_apply] using h
  have hJσ : MDiffAt (T% (fun y ↦ J y (σ y))) x :=
    (hJs.clm_bundle_apply hσ).mdifferentiableAt (by simp)
  have hR : MDiffAt (T% (curvatureOperator cov Y Z σ)) x :=
    (contMDiff_curvatureOperator cov hY hZ hσ).mdifferentiableAt (by simp)
  -- `J` is parallel, so it commutes with `∇` and with the curvature of `∇`.
  have hpar (w : TangentSpace I x) : cov (fun y ↦ J y (σ y)) x w = J x (cov σ x w) :=
    covariantDerivative_clm_apply_of_hom_eq_zero cov cov ((hJs x).mdifferentiableAt (by simp))
      ((hσ x).mdifferentiableAt (by simp)) (hJp x) w
  have hcomm (u w : TangentSpace I x) (t : V x) :
      cov.curvatureTensor x u w (J x t) = J x (cov.curvatureTensor x u w t) :=
    curvatureTensor_clm_apply_of_hom_eq_zero cov cov isOpen_univ (Set.mem_univ x)
      hJs.contMDiffOn (fun y _ ↦ hJp y) u w t
  -- The twisted curvature, as a section, is `R(Y, Z) σ + dθ(Y, Z) J σ`.
  have hR' : curvatureOperator (cov.addOneForm (smulRightOneForm θ J)) Y Z σ =
      curvatureOperator cov Y Z σ + g • fun y ↦ J y (σ y) := by
    funext y
    rw [← curvatureTensor_apply _ y hY hZ hσ,
      curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero cov θ hJs y (hJp y),
      curvatureTensor_apply cov y hY hZ hσ, Pi.add_apply, Pi.smul_apply']
  rw [derivCurvatureTensor_apply _ covT x v hY hZ hσ,
    derivCurvatureTensor_apply cov covT x v hY hZ hσ, hR', addOneForm_smulRightOneForm_apply,
    addOneForm_smulRightOneForm_apply,
    cov.isCovariantDerivativeOnUniv.add hR (hg.smul_section hJσ),
    cov.isCovariantDerivativeOnUniv.leibniz hJσ hg]
  simp only [curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero cov θ hJs x (hJp x),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply',
    hpar, map_add, map_smul, hcomm, ← curvatureTensor_apply cov x hY hZ hσ, hg_def]
  module

/-- **The covariant derivative of the twisted curvature through the derivative of `dθ`.** In the
setting of `CovariantDerivative.derivCurvatureTensor_addOneForm_smulRightOneForm`, let `B` be the
field of bilinear forms `B(u, w) = dθ(u, w)`. Then at every point, for all tangent vectors `v`,
`u`, `w` and every fibre vector `s`,
`(∇'_v R')(u, w) s = (∇_v R)(u, w) s + (∇ᵀ_v B)(u, w) J s`. -/
theorem derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul (θ : SmoothForm I M ℝ 1)
    {J : Π x : M, V x →L[ℝ] V x}
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJp : ∀ x, cov.hom cov J x = 0)
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ∀ y u w, B y u w = mextDeriv θ.val y ![u, w]) (x : M) (v u w : TangentSpace I x)
    (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor covT x v u w s =
      cov.derivCurvatureTensor covT x v u w s + covT.derivBilinearTensor B x u w v • J x s := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  -- `B` is a differentiable bilinear field, since `dθ` is smooth.
  have hBd := (mextDerivₗ I 1 θ).mdifferentiableAt_bilinearField_of_eq (B := B)
    (by simpa only [mextDerivₗ_apply] using hB) x
  have hpair ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x)
      (hτ : MDiffAt (T% τ) x) : MDiffAt (fun y ↦ B y (σ y) (τ y)) x :=
    hBd.clm_bundle_apply₂_trivial hσ hτ
  rw [derivCurvatureTensor_addOneForm_smulRightOneForm cov covT θ hJs hJp hY hZ x v s,
    covT.derivBilinearTensor_apply hpair ((hY x).mdifferentiableAt (by simp))
      ((hZ x).mdifferentiableAt (by simp)) v]
  simp only [hB]

end CovariantDerivative
