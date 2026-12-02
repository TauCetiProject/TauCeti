/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
public import TauCeti.Analysis.PDE.Incompressible.Vorticity
public import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.FDeriv.Hessian.Energy
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.HessianEnergy
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple

/-!
# Stream functions and the solenoidal Sobolev space of the plane

Let `E` be an oriented plane, `J` its rotation by a right angle and `ψ` a compactly supported `C²`
function. The field `u = ∇^⊥ψ = J ∇ψ` with stream function `ψ` belongs to `W^{1,p}_σ(E)` for every
`1 ≤ p ≤ ∞`, and its weak derivative is `J ∘ D²ψ`
(`exists_solenoidalW1p_rightAngleRotation_gradient`). Its scalar vorticity is `Δψ`
(`scalarVorticity_rightAngleRotation_gradient`), and since `J` is an isometry,
`‖∇u‖₂ = ‖D²ψ‖₂ = ‖Δψ‖₂`, with pointwise Hilbert–Schmidt norms
(`integral_sq_hilbertSchmidtNorm_rightAngleRotation_comp_hessianOperator_eq_integral_laplacian_sq`).
In particular `H¹_σ(E)` is not the zero space (`nontrivial_solenoidalW1p_two`).

The last example applies the energy identity for Gelfand triples to
`H¹_σ(E) ↪ L²_σ(E) ↪ (H¹_σ(E))*`, in every dimension.
-/

public section

open MeasureTheory TopologicalSpace ContinuousLinearMap Set TauCeti
open scoped ContDiff ENNReal Gradient Laplacian

namespace TauCeti.Examples.StreamFunction

section Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2)) [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ψ : E → ℝ}

local notation "J" => (o.rightAngleRotation : E →L[ℝ] E)

/-- **Stream functions.** For a compactly supported `C²` function `ψ` on an oriented plane, the
field `J ∇ψ` belongs to `W^{1,p}_σ` for every `1 ≤ p ≤ ∞`, with weak derivative `J ∘ D²ψ`. -/
theorem exists_solenoidalW1p_rightAngleRotation_gradient (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∃ u : SolenoidalW1p E p μ,
      ⇑(WeakDerivStep.prev _ (SolenoidalW1p.subtypeₗᵢ E p μ u)) =ᵐ[μ] (fun x ↦ J (∇ ψ x)) ∧
        ⇑(WeakDerivStep.weakFDeriv _ (SolenoidalW1p.subtypeₗᵢ E p μ u)) =ᵐ[μ]
          fun x ↦ J ∘L hessianOperator ψ x := by
  have hgrad : ContDiff ℝ 1 (∇ ψ) := hψ.gradient_right (by norm_num)
  have hfield : ContDiff ℝ 1 (fun x ↦ J (∇ ψ x)) := (J).contDiff.comp hgrad
  have hfieldc : HasCompactSupport (fun x ↦ J (∇ ψ x)) := hc.gradient.comp_left (map_zero J)
  have hderiv : fderiv ℝ (fun x ↦ J (∇ ψ x)) = fun x ↦ J ∘L hessianOperator ψ x := by
    funext x
    rw [← fderiv_gradient]
    exact ((J).hasFDerivAt.comp x (hgrad.differentiable one_ne_zero x).hasFDerivAt).fderiv
  obtain ⟨w, hw, hdw⟩ :=
    WeakDerivStep.exists_prev_ae_eq_and_weakFDeriv_ae_eq_of_differentiableOn (mu := μ)
      (Omega := ⊤) (p := p) (fun x _ ↦ hfield.differentiable one_ne_zero x)
      (hfield.continuous.memLp_of_hasCompactSupport hfieldc)
      ((hfield.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hfieldc.fderiv ℝ))
  have hsol : w ∈ solenoidalW1pSubmodule E p μ :=
    mem_solenoidalW1pSubmodule_iff_isSolenoidalOn.2
      ((o.isSolenoidalOn_rightAngleRotation_gradient hψ.contDiffOn).congr_ae hw.symm)
  refine ⟨.mk w hsol, ?_, ?_⟩
  · rw [SolenoidalW1p.subtypeₗᵢ_mk]
    exact hw.filter_mono Measure.ae_le_ae_restrict_coe_opens_top
  · rw [SolenoidalW1p.subtypeₗᵢ_mk, ← hderiv]
    exact hdw.filter_mono Measure.ae_le_ae_restrict_coe_opens_top

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The vorticity of a stream-function field is the Laplacian of the stream function.** For a
function `ψ` on an oriented plane, the scalar vorticity of `J ∇ψ` is `Δψ`. Both sides use Mathlib's
totalized derivatives, so no regularity of `ψ` is needed. -/
theorem scalarVorticity_rightAngleRotation_gradient (x : E) :
    o.scalarVorticity (fun y ↦ J (∇ ψ y)) x = Δ ψ x := by
  have hderiv : fderiv ℝ (fun y ↦ J (∇ ψ y)) x = J ∘L fderiv ℝ (∇ ψ) x :=
    o.rightAngleRotation.comp_fderiv
  have hJJ : J ∘L (J ∘L fderiv ℝ (∇ ψ) x) = -fderiv ℝ (∇ ψ) x := by
    ext v
    simp
  rw [o.scalarVorticity_def, hderiv, hJJ, laplacian_eq_trace_iteratedGradientChain_one]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- Composing an operator with the rotation by a right angle does not change its Hilbert–Schmidt
norm. -/
private theorem hilbertSchmidtNorm_rightAngleRotation_comp (A : E →L[ℝ] E) :
    (J ∘L A).hilbertSchmidtNorm = A.hilbertSchmidtNorm :=
  hilbertSchmidtNorm_isometry_comp _ (by simp) _

/-- **The gradient energy of a stream-function field.** For a compactly supported `C²` function
`ψ` on an oriented plane, the derivative `J ∘ D²ψ` of `u = J ∇ψ` satisfies
`‖∇u‖²_{L²} = ‖Δψ‖²_{L²}`, with pointwise Hilbert–Schmidt norms. -/
theorem
    integral_sq_hilbertSchmidtNorm_rightAngleRotation_comp_hessianOperator_eq_integral_laplacian_sq
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, (J ∘L hessianOperator ψ x).hilbertSchmidtNorm ^ 2 ∂μ = ∫ x, Δ ψ x ^ 2 ∂μ := by
  simp only [hilbertSchmidtNorm_rightAngleRotation_comp]
  exact hψ.integral_sq_hilbertSchmidtNorm_hessianOperator_eq_integral_laplacian_sq hc

include o in
/-- The space `H¹_σ` of an oriented plane contains a nonzero field: `J ∇ψ` for a smooth bump
function `ψ`. -/
theorem nontrivial_solenoidalW1p_two : Nontrivial (SolenoidalW1p E 2 μ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [(Fact.out : Module.finrank ℝ E = 2)]; norm_num)
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hne : (f : E → ℝ) ≠ 0 := fun h ↦ by
    simpa [f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] using congrFun h 0
  obtain ⟨u, -, hu⟩ := exists_solenoidalW1p_rightAngleRotation_gradient o (μ := μ) 2 f.contDiff
    f.hasCompactSupport
  refine ⟨u, 0, fun h0 ↦ (f.contDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_pos
    (μ := μ) f.hasCompactSupport hne).ne' (integral_eq_zero_of_ae ?_)⟩
  have hz : ⇑(WeakDerivStep.weakFDeriv _ (SolenoidalW1p.subtypeₗᵢ E 2 μ u)) =ᵐ[μ] 0 := by
    rw [h0, map_zero, ← WeakDerivStep.weakFDerivL_apply, map_zero]
    exact (Lp.coeFn_zero _ _ _).filter_mono Measure.ae_le_ae_restrict_coe_opens_top
  filter_upwards [hu, hz] with x hx hx0
  rw [← hilbertSchmidtNorm_rightAngleRotation_comp o, ← hx, hx0]
  simp

end Plane

/-- The energy identity for Gelfand triples applies to `H¹_σ(E) ↪ L²_σ(E) ↪ (H¹_σ(E))*`: if
`u ∈ L²(a, b; H¹_σ)` has weak time derivative `u' ∈ L²(a, b; (H¹_σ)*)`, then `u` has a
representative `w` continuous into `L²_σ`, and `‖w t‖² - ‖w s‖² = 2 ∫ₛᵗ u'(r)(u r) dr`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {a b : ℝ}
    {u : ℝ → SolenoidalW1p E 2 μ} {u' : ℝ → StrongDual ℝ (SolenoidalW1p E 2 μ)}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (SolenoidalW1p.toLpL E 2 μ).gelfandDual (SolenoidalW1p.toLpL E 2 μ (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b))) :
    ∃ w : ℝ → (solenoidalLp E 2 μ).toSubmodule, ContinuousOn w (Icc a b) ∧
      (fun t ↦ SolenoidalW1p.toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ r in s..t, u' r (u r) := by
  obtain ⟨w, hw, hae⟩ := h.exists_continuousOn_ae_eq_of_gelfandDual hu hu'
  exact ⟨w, hw, hae, fun s hs t ht ↦
    h.norm_sq_sub_norm_sq_eq_of_gelfandDual hu hu' hw hae hs ht⟩

end TauCeti.Examples.StreamFunction
