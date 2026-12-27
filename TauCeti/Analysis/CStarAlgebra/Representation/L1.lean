/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Integrated
public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.Analysis.CStarAlgebra.Representation.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import TauCeti.MeasureTheory.Integral.Bochner.Orbit

/-!
# Integrated representations on Bochner L¹

For a coefficient representation `π` and a strongly continuous, uniformly bounded family `U`,
`NonUnitalStarAlgHom.integratedOperatorBochnerL1` integrates `x ↦ π (f x) (U x v)` in the
Hilbert space for each vector `v`. It agrees with `NonUnitalStarAlgHom.integratedOperator`
on compactly supported continuous functions when the measure is finite on compact sets.

This generalizes the construction in `CovariantRepresentation.integratedOperatorBochnerL1`
to include twisted covariant pairs. Only the orbit continuity and norm bound enter, so the
index space needs no group structure. We use `TauCeti.orbitIntegralCLM` to integrate the
orbits without assuming measurability in the operator norm.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped CompactlySupported CStarAlgebra

namespace NonUnitalStarAlgHom

variable {X A H : Type*} [NonUnitalCStarAlgebra A] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
  {U : X → H →L[ℂ] H}

variable [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
  (hU : ∀ v, Continuous fun x => U x v) (hbdd : ∃ C, ∀ x, ‖U x‖ ≤ C)
  {μ : Measure X} [μ.InnerRegularCompactLTTop]

include hU hbdd in
/-- Integrable coefficients give integrable vector orbits without separability assumptions. -/
theorem integrable_integrand_of_integrable {f : X → A} (hf : Integrable f μ) (v : H) :
    Integrable (fun x => π (f x) (U x v)) μ := by
  have hmeas : AEStronglyMeasurable (fun x => π (f x) (U x v)) μ := by
    simpa only [Function.comp_apply, ContinuousLinearMap.flip_apply,
      coe_toContinuousLinearMap] using
      hf.aefinStronglyMeasurable.aestronglyMeasurable_clm_apply
        (π.toContinuousLinearMap.flip.continuous.comp (hU v))
  obtain ⟨C, hC⟩ := hbdd
  exact ((hf.norm.const_mul C).mul_const ‖v‖).mono' hmeas
    (.of_forall fun x => π.norm_apply_apply_le_of_opNorm_le (hC x) _ v)

private theorem norm_orbitIntegralCLM_integrand_le {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C)
    (f : Lp A 1 μ) :
    ‖orbitIntegralCLM (fun x => π (f x) ∘L U x)
      (π.integrable_integrand_of_integrable hU hbdd (L1.integrable_coeFn f))‖ ≤ C * ‖f‖ := by
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  exact norm_orbitIntegralCLM_le _ _ ((L1.integrable_coeFn f).norm.const_mul C)
    (.of_forall fun x => mul_nonneg ((norm_nonneg _).trans (hC x)) (norm_nonneg _))
    fun v => .of_forall fun x => π.norm_apply_apply_le_of_opNorm_le (hC x) _ v

variable (U μ) in
/-- Integrate a coefficient representation against a strongly continuous, uniformly bounded
operator family by applying the vector integral to each orbit. -/
def integratedOperatorBochnerL1 : Lp A 1 μ →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun f := orbitIntegralCLM (fun x => π (f x) ∘L U x)
        (by simpa only [ContinuousLinearMap.comp_apply] using
          π.integrable_integrand_of_integrable hU hbdd (L1.integrable_coeFn f))
      map_add' f g := by
        ext v
        simp only [orbitIntegralCLM_apply, ContinuousLinearMap.comp_apply, add_apply]
        rw [← integral_add
          (π.integrable_integrand_of_integrable hU hbdd (L1.integrable_coeFn f) v)
          (π.integrable_integrand_of_integrable hU hbdd (L1.integrable_coeFn g) v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, map_add, add_apply]
      map_smul' c f := by
        ext v
        simp only [orbitIntegralCLM_apply, ContinuousLinearMap.comp_apply, RingHom.id_apply,
          smul_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, map_smul, smul_apply] }
    hbdd.choose (π.norm_orbitIntegralCLM_integrand_le hU hbdd hbdd.choose_spec)

/-- The integrated operator acts on each vector by the orbit integral. -/
theorem integratedOperatorBochnerL1_apply (f : Lp A 1 μ) (v : H) :
    π.integratedOperatorBochnerL1 U hU hbdd μ f v = ∫ x, π (f x) (U x v) ∂μ := by
  simp only [integratedOperatorBochnerL1, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, orbitIntegralCLM_apply, ContinuousLinearMap.comp_apply]

/-- Evaluate the vector integral using any integrable representative. -/
@[simp]
theorem integratedOperatorBochnerL1_toL1_apply {f : X → A} (hf : Integrable f μ) (v : H) :
    π.integratedOperatorBochnerL1 U hU hbdd μ (hf.toL1 f) v = ∫ x, π (f x) (U x v) ∂μ := by
  rw [integratedOperatorBochnerL1_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL1] with x hx
  rw [hx]

/-- The Bochner L¹ operator extends the compact-support integrated form. -/
@[simp]
theorem integratedOperatorBochnerL1_toLp [IsFiniteMeasureOnCompacts μ] (f : C_c(X, A)) :
    π.integratedOperatorBochnerL1 U hU hbdd μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f) =
      π.integratedOperator U hU hbdd μ f := by
  ext v
  rw [CompactlySupportedContinuousMap.toLp_apply, integratedOperator_apply]
  exact π.integratedOperatorBochnerL1_toL1_apply hU hbdd f.integrable v

/-- A uniform bound on the operator family scales the L¹ bound for the integrated form. -/
theorem norm_integratedOperatorBochnerL1_apply_le {C : ℝ} (hC : ∀ x, ‖U x‖ ≤ C)
    (f : Lp A 1 μ) : ‖π.integratedOperatorBochnerL1 U hU hbdd μ f‖ ≤ C * ‖f‖ :=
  π.norm_orbitIntegralCLM_integrand_le hU hbdd hC f

variable (μ) in
/-- Every nonnegative uniform bound on the operator family bounds the integration map. -/
theorem norm_integratedOperatorBochnerL1_le {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x, ‖U x‖ ≤ C) :
    ‖π.integratedOperatorBochnerL1 U hU hbdd μ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC₀
    (π.norm_integratedOperatorBochnerL1_apply_le hU hbdd hC)

end NonUnitalStarAlgHom
