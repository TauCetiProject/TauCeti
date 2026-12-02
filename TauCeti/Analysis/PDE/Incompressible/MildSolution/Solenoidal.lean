/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Analysis.PDE.Incompressible.Solenoidal
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Analysis.PDE.Incompressible.OseenKernel.LerayProjection

/-!
# Mild solutions with solenoidal initial data are solenoidal

The integral equation of a mild solution of the Navier–Stokes equations makes sense for every
initial datum. The Duhamel term `∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ v)(s) ds` is always solenoidal, because
convolution with the Oseen kernel is, and the solenoidal fields form a closed subspace. The heat
flow preserves solenoidal fields. A mild solution is therefore solenoidal if its initial datum is.

## Main results

* `TauCeti.oseenDuhamel_mem_solenoidalLp`: the Duhamel term is solenoidal.
* `TauCeti.IsNavierStokesMildSolutionAE.ae_mem_solenoidalLp`,
  `TauCeti.IsNavierStokesMildSolution.mem_solenoidalLp`: mild solutions with solenoidal initial data
  are solenoidal.
-/

public section

namespace TauCeti

open MeasureTheory Semigroups Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p] {ν T t : ℝ}

omit [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p] in
/-- Convolution with the Oseen kernel takes values in the solenoidal fields. -/
theorem oseenConvolutionL_mem_solenoidalLp (hpq : p ≤ q) (t : ℝ)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) :
    oseenConvolutionL hpq t F ∈ solenoidalLp E q volume := by
  rcases le_or_gt t 0 with ht | ht
  · rw [oseenConvolutionL_of_nonpos hpq ht, zero_apply]
    exact zero_mem _
  · exact mem_solenoidalLp_iff.2 ((isSolenoidalOn_oseenKernel_convolution ht Fact.out
      (Lp.memLp F)).congr_ae (ae_restrict_of_ae (coeFn_oseenConvolutionL hpq ht F).symm))

/-- **The Duhamel term is solenoidal.** -/
theorem oseenDuhamel_mem_solenoidalLp (hpq : p ≤ q) (ν : ℝ)
    (u v : ℝ → Lp E r (volume : Measure E)) (t : ℝ) :
    oseenDuhamel hpq ν u v t ∈ solenoidalLp E q volume := by
  rw [mem_solenoidalLp_iff_testGradientPairingCLM_eq_zero]
  intro φ
  by_cases h : IntervalIntegrable (fun s ↦ oseenConvolutionL hpq (ν * (t - s))
    (tensorLpL p (u s) (v s))) volume 0 t
  · rw [oseenDuhamel_def, ← ContinuousLinearMap.intervalIntegral_comp_comm _ h]
    simp [fun s : ℝ ↦ mem_solenoidalLp_iff_testGradientPairingCLM_eq_zero.1
      (oseenConvolutionL_mem_solenoidalLp hpq (ν * (t - s)) (tensorLpL p (u s) (v s))) φ]
  · rw [oseenDuhamel_def, intervalIntegral.integral_undef h, map_zero]

variable {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] {hp₀ : p₀ ≠ ∞} {u₀ : Lp E p₀ (volume : Measure E)}
  {u : ℝ → Lp E r (volume : Measure E)}

/-- A field given by the right-hand side of the integral equation with a solenoidal datum is
solenoidal. -/
private theorem mem_solenoidalLp_of_ae_eq (hu₀ : u₀ ∈ solenoidalLp E p₀ volume)
    {v D : Lp E r (volume : Measure E)} (hD : D ∈ solenoidalLp E r volume) {τ : ℝ}
    (hv : v =ᵐ[volume] ⇑((heatSemigroup hp₀).realOperator τ u₀) - ⇑D) :
    v ∈ solenoidalLp E r volume := by
  have hheat : (heatSemigroup hp₀).realOperator τ u₀ ∈ solenoidalLp E p₀ volume := by
    rw [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    rcases eq_or_ne τ.toNNReal 0 with h | h
    · simpa [h] using hu₀
    · rw [heatSemigroup_apply hp₀ h]
      exact convolutionLp_mem_solenoidalLp hp₀ _ hu₀
  exact mem_solenoidalLp_iff.2 (((mem_solenoidalLp_iff.1 hheat).sub (mem_solenoidalLp_iff.1 hD))
    |>.congr_ae (ae_restrict_of_ae hv.symm))

/-- **Mild solutions at almost every time with solenoidal initial data are solenoidal** at almost
every time. -/
theorem IsNavierStokesMildSolutionAE.ae_mem_solenoidalLp
    (hu : IsNavierStokesMildSolutionAE p hp₀ ν T u₀ u) (hu₀ : u₀ ∈ solenoidalLp E p₀ volume) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t ∈ solenoidalLp E r volume :=
  ((isNavierStokesMildSolutionAE_iff hp₀).1 hu).mono fun _ ht ↦
    mem_solenoidalLp_of_ae_eq hu₀ (oseenDuhamel_mem_solenoidalLp _ ν u u _) ht

/-- **Mild solutions with solenoidal initial data are solenoidal** at every time in `(0, T]`. -/
theorem IsNavierStokesMildSolution.mem_solenoidalLp
    (hu : IsNavierStokesMildSolution p hp₀ ν T u₀ u) (hu₀ : u₀ ∈ solenoidalLp E p₀ volume)
    (ht : t ∈ Ioc 0 T) : u t ∈ solenoidalLp E r volume :=
  mem_solenoidalLp_of_ae_eq hu₀ (oseenDuhamel_mem_solenoidalLp _ ν u u t)
    ((isNavierStokesMildSolution_iff hp₀).1 hu t ht)

end TauCeti
