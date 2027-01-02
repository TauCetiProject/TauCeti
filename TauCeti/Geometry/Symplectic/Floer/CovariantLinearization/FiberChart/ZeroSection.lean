/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.ConformalJet
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FiberChart
import TauCeti.Analysis.Sobolev.Conformal.APriori

/-!
# The Floer equation in a chart at the zero section

Let `Φ : U × F → M` be a fibre chart along `z ↦ Φ z 0`
(`TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FiberChart`), whose frame along the zero
section carries `i` to the almost complex structure `J`. This file collects what the coefficients of
the Floer equation in the chart are at the zero section, in the orthonormal frame of a conformal
metric `ρ (ds² + dt²)` on `U`.

* `TauCeti.Floer.fiberChartStructure_zero_apply`,
  `TauCeti.Floer.norm_fiberChartStructure_zero_le_one`: the structure of the chart is multiplication
  by `i`, of norm at most `1`.
* `TauCeti.SmoothTwoForm.inv_sqrt_smul_fiberChartZerothOrder_zero`: the zeroth-order term vanishes
  if the zero section solves the Floer equation.
* `TauCeti.SmoothTwoForm.memLp_top_floerFrameConformalJetCoeff_fiberChart`: the coefficients of the
  linearized Floer operator along the zero section are essentially bounded if the zeroth-order term
  is uniformly `C¹`.
-/

public section

open Bundle Filter Function MeasureTheory Metric Set TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal Manifold Topology

attribute [local instance] InnerProductSpace.complexToReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Φ : ℝ × ℝ → F → M} {z : ℝ × ℝ}

namespace TauCeti.Floer

/-- Where the frame carries `i` to `J` along `w ↦ Φ w 0`, the structure of the chart is
multiplication by `i`. -/
theorem fiberChartStructure_zero_apply (hi : (fiberChartFrame I Φ z 0).IsInvertible)
    (hJΦ : ∀ v, J z (Φ z 0) (fiberChartFrame I Φ z 0 v) = fiberChartFrame I Φ z 0 (Complex.I • v))
    (v : F) : fiberChartStructure J Φ z 0 v = Complex.I • v :=
  congr($((fiberChartStructure_eq_iff J hi (T := ContinuousLinearMap.lsmul ℝ ℂ Complex.I)).2 hJΦ) v)

/-- Where the frame carries `i` to `J` along `w ↦ Φ w 0`, the structure of the chart has norm at
most `1`. -/
theorem norm_fiberChartStructure_zero_le_one (hi : (fiberChartFrame I Φ z 0).IsInvertible)
    (hJΦ : ∀ v, J z (Φ z 0) (fiberChartFrame I Φ z 0 v) =
      fiberChartFrame I Φ z 0 (Complex.I • v)) :
    ‖fiberChartStructure J Φ z 0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [fiberChartStructure_zero_apply hi hJΦ, norm_smul, Complex.norm_I]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

variable [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {ρ : ℝ × ℝ → ℝ}

/-- The zeroth-order term in the orthonormal frame vanishes where `w ↦ Φ w 0` solves the Floer
equation. -/
theorem inv_sqrt_smul_fiberChartZerothOrder_zero (hi : (fiberChartFrame I Φ z 0).IsInvertible)
    (hF : ω.floerOperator J Ks Kt (fun w ↦ Φ w 0) z = 0) :
    (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z 0 = 0 := by
  rw [(ω.fiberChartZerothOrder_eq_zero_iff J Ks Kt hi).2 hF, smul_zero]

/-- Let `w ↦ Φ w 0` solve the Floer equation on `U`, for a fibre chart `Φ` of class `C²` with
invertible frame and data differentiable along it. The coefficient field of the linearized operator
along `w ↦ Φ w 0`, for a torsion-free connection, is essentially bounded when the zeroth-order term
in the chart is uniformly `C¹`. -/
theorem memLp_top_floerFrameConformalJetCoeff_fiberChart [FiniteDimensional ℝ E]
    [FiniteDimensional ℂ F] {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (htor : cov.IsTorsionFree) {U : Set (ℝ × ℝ)} (hρ : IsWeight U ρ) {r : ℝ} (hr : 0 < r)
    (hi : ∀ z ∈ U, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible)
    (hJ : ∀ z ∈ U, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (Φ z 0))
    (hXs : ∀ z ∈ U, MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (Φ z 0))
    (hXt : ∀ z ∈ U, MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (Φ z 0))
    (hF : ∀ z ∈ U, ω.floerOperator J Ks Kt (fun w ↦ Φ w 0) z = 0)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (U ×ˢ ball 0 r))
    (hG : IsUniformlyC1On U (ball 0 r)
      fun z y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y) :
    MemLp (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt (fun z ↦ Φ z 0)
      (fun z ↦ fiberChartFrame I Φ z 0)) ∞ (areaMeasure U ρ) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hr
  refine (memLp_top_firstOrderJetCoeff_of_isUniformlyC1On hρ hr (.const U _
    (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ le_rfl) hG).ae_eq ?_
  filter_upwards [ae_areaMeasure_mem hρ.isOpen.measurableSet] with z hz
  rw [floerFrameConformalJetCoeff_def,
    fderiv_const_smul_fiberChartZerothOrder_eq_smul_floerFrameCoeff _ _ _ _ _ htor
      (hΦ.contMDiffAt ((hρ.isOpen.prod isOpen_ball).mem_nhds ⟨hz, h0⟩))
      (eventually_of_mem (isOpen_ball.mem_nhds h0) (hi z hz)) (hJ z hz) (hXs z hz) (hXt z hz)
      (hF z hz)]

end TauCeti.SmoothTwoForm
