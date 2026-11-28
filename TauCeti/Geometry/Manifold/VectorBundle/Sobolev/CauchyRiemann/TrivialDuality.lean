/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.HolomorphicOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Analysis.Complex.Inner
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.AdjointKernel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Duality
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric

/-!
# Sobolev cokernel dimension of the scalar Cauchy–Riemann operator

The antiholomorphic `(0,1)`-forms compute the Sobolev cokernel dimension of the
Cauchy–Riemann operator on complex functions.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Module
open scoped ContDiff ENNReal Manifold RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti.RiemannSurface

open SmoothAlmostComplexStructure

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]

private theorem real_inner_I_smul (u v : ℂ) : ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫ := by
  rw [smul_eq_mul, smul_eq_mul, Complex.real_inner_I_mul_left, ← mul_assoc,
    Complex.I_mul_I, neg_one_mul, inner_neg_right, _root_.neg_neg]

section FormalAdjoint

variable [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x)]

private theorem mem_antiholomorphicZeroOneForms_iff_formalAdjoint_trivial
    (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
      ⟪ofComplexManifold ℂ X x u, ofComplexManifold ℂ X x v⟫ = ⟪u, v⟫)
    (η : Π x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ) :
    η ∈ antiholomorphicZeroOneForms X ↔
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞
        (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) x (η x)) ∧
      (∀ x, (ofComplexManifold ℂ X).IsZeroOneForm (V := Trivial X ℂ) (η x)) ∧
      ∀ x, (CovariantDerivative.trivial ℂ).formalAdjoint
        (leviCivitaConnection 𝓘(ℝ, ℂ) X) η x = 0 := by
  rw [← kerFormalAdjoint_dbarFunction_eq_antiholomorphicZeroOneForms hJ,
    IsRealCauchyRiemannOperator.mem_kerFormalAdjoint]
  simp only [(ofComplexManifold ℂ X).formalAdjoint_dbarFunction]

end FormalAdjoint

section CoefficientModel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]

/-- The real inner product induced by the Hermitian coefficient space. -/
local instance instCoefficientRealInnerProductSpace : InnerProductSpace ℝ F :=
  InnerProductSpace.complexToReal

/-- The constant fibre metric on a trivial Hermitian bundle. -/
private def trivialFibreMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ F (Trivial X F) :=
  { inner := fun _ ↦ innerSL ℝ
    symm := fun _ u v ↦ real_inner_comm v u
    pos := fun _ _ hz ↦ real_inner_self_pos.2 hz
    isVonNBounded := fun _ ↦ by
      refine (NormedSpace.isVonNBounded_of_isBounded ℝ
        (Metric.isBounded_ball (x := (0 : F)) (r := 1))).subset ?_
      intro z hz
      rw [Metric.mem_ball, dist_zero_right]
      change inner ℝ z z < 1 at hz
      rw [real_inner_self_eq_norm_sq] at hz
      nlinarith [norm_nonneg z]
    contMDiff := fun x ↦ by
      simp only [contMDiffAt_section_iff]
      convert! contMDiffAt_const (c := innerSL ℝ)
      ext v w
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates] }

variable [T2Space X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (A : FiniteBundleAtlas ℂ X F (Trivial X F))

private theorem finrank_quotient_range_sobolevL_dbarFunction_eq_trivialModel
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x))
    (hg : ∀ x u v, g.inner x (ofComplexManifold ℂ X x u) (ofComplexManifold ℂ X x v) =
      g.inner x u v)
    (hI : ∀ u v : F, ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    (S : Submodule ℝ (Π x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] F))
    (hS : letI : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
        ⟨g.toRiemannianMetric⟩
      letI := Bundle.instIsContMDiffRiemannianBundle g
      ∀ η, η ∈ S ↔
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞
          (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F) x (η x)) ∧
        (∀ x, (ofComplexManifold ℂ X).IsZeroOneForm (V := Trivial X F) (η x)) ∧
        ∀ x, (CovariantDerivative.trivial F).formalAdjoint
          (leviCivitaConnection 𝓘(ℝ, ℂ) X) η x = 0) :
    finrank ℝ (zeroOneSobolevSections A volume p 0 ⧸
      ((ofComplexManifold ℂ X).isRealCauchyRiemannOperator_dbarFunction.sobolevL A
        ((ofComplexManifold ℂ X).contMDiffCovariantDerivativeOn_dbarFunction le_rfl)
          volume p).range) =
      finrank ℝ S := by
  let := A.compactSpace
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let j := ofComplexManifold ℂ X
  let : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g.toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle g
  let gV := trivialFibreMetric (X := X) (F := F)
  let : RiemannianBundle (Trivial X F) := ⟨gV.toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle gV
  have hD := j.isRealCauchyRiemannOperator_dbarFunction (F := F)
  have hDs := j.contMDiffCovariantDerivativeOn_dbarFunction (F := F) le_rfl
  have hInner (x : X) (u v : F) : gV.inner x u v = ⟪u, v⟫ := innerSL_apply_apply ℝ u v
  have hcov := (gV.isMetricCompatible_iff_inner (by simp) (CovariantDerivative.trivial F)).2
    (by
      intro x Y σ τ _ hσ hτ
      simpa only [hInner, trivial_apply] using mvfderiv_inner_apply (𝕜 := ℝ)
        (Trivial.mdifferentiableAt_section_iff.1 hσ) (Trivial.mdifferentiableAt_section_iff.1 hτ)
        (Y x))
  have hI' (x : X) (u v : F) : gV.inner x (Complex.I • u) (Complex.I • v) = gV.inner x u v := by
    rw [hInner, hInner, hI]
  exact hD.finrank_quotient_range_sobolevL_eq_finrank_of_difference_eq_zero A hDs
    (CovariantDerivative.trivial F) hp hp_top hcov hg hI'
    (j.dbarFunction_difference_trivial_eq_zero (F := F)) S hS

end CoefficientModel

variable [T2Space X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (A : FiniteBundleAtlas ℂ X ℂ (Trivial X ℂ))

/-- For `1 < p < ∞`, the real dimension of the Sobolev cokernel of `∂bar` on complex
functions on a closed Riemann surface is the real dimension of the antiholomorphic
`(0,1)`-forms. -/
theorem finrank_quotient_range_sobolevL_dbarFunction
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    finrank ℝ (zeroOneSobolevSections A volume p 0 ⧸
      ((ofComplexManifold ℂ X).isRealCauchyRiemannOperator_dbarFunction.sobolevL A
        ((ofComplexManifold ℂ X).contMDiffCovariantDerivativeOn_dbarFunction le_rfl)
          volume p).range) =
      finrank ℝ (antiholomorphicZeroOneForms X) := by
  let := A.compactSpace
  obtain ⟨g, hg⟩ := (ofComplexManifold ℂ X).exists_contMDiffRiemannianMetric_compatible (n := ⊤)
  let : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g.toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle g
  exact finrank_quotient_range_sobolevL_dbarFunction_eq_trivialModel A hp hp_top g hg
    real_inner_I_smul (antiholomorphicZeroOneForms X)
    (mem_antiholomorphicZeroOneForms_iff_formalAdjoint_trivial hg)

end TauCeti.RiemannSurface
