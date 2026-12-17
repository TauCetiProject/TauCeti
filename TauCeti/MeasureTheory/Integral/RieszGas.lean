/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Integral.ERealTruncation
import TauCeti.MeasureTheory.Integral.NormRpow
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local integrability of Coulomb and Riesz gas potentials

The kernel of a Coulomb or Riesz gas is locally integrable against Haar measure when its exponent
is below the dimension. In positive dimension the condition is sharp. Convolving with a compactly
supported finite measure gives a locally integrable potential, defined in the extended reals so
that its singularities at atoms are retained.

The kernel normalization is that of S. Serfaty, *Lectures on Coulomb and Riesz gases*,
arXiv:2407.21194, (1.1.2).
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace TauCeti

section Measurability

variable {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The real representative of the gas kernel is Borel measurable. -/
theorem measurable_gasKernel_toReal (s : ℝ) :
    Measurable (fun x : E ↦ (gasKernel s x).toReal) := by
  have hnorm : Measurable (norm : E → ℝ) := continuous_norm.measurable
  by_cases hs : s = 0
  · simpa only [gasKernel_toReal, ite_eq_left hs, Function.comp_def] using
      measurable_neg.comp hnorm.log
  · simpa only [gasKernel_toReal, ite_eq_right hs] using
      (hnorm.pow_const (-s)).div_const s

end Measurability

section Potential

variable {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E]

/-- The potential of a finite measure is the integral of the translated gas kernel.
It is defined as the infimum of the integrals of its lower truncations. -/
noncomputable def gasPotential (s : ℝ) (μ : Measure E) (x : E) : EReal :=
  ⨅ a : ℝ, ((∫⁻ y, (gasKernel s (x - y) - a).toENNReal ∂μ : ℝ≥0∞) : EReal) +
    (a * μ.real univ : ℝ)

/-- The formula for the potential as an infimum of lower truncations. -/
theorem gasPotential_def (s : ℝ) (μ : Measure E) (x : E) :
    gasPotential s μ x =
      ⨅ a : ℝ, ((∫⁻ y, (gasKernel s (x - y) - a).toENNReal ∂μ : ℝ≥0∞) : EReal) +
        (a * μ.real univ : ℝ) := (rfl)

/-- The potential of the zero measure vanishes at every point. -/
@[simp]
theorem gasPotential_zero_measure (s : ℝ) (x : E) : gasPotential s (0 : Measure E) x = 0 := by
  simp [gasPotential_def]

/-- When the translated kernel has an integrable real representative, the potential
is its Bochner integral. -/
theorem gasPotential_eq_integral {s : ℝ} {μ : Measure E} [IsFiniteMeasure μ] {x : E}
    (hint : Integrable (fun y ↦ (gasKernel s (x - y)).toReal) μ)
    (hreal : ∀ᵐ y ∂μ, ((gasKernel s (x - y)).toReal : EReal) = gasKernel s (x - y)) :
    gasPotential s μ x = ((∫ y, (gasKernel s (x - y)).toReal ∂μ : ℝ) : EReal) := by
  rw [gasPotential_def]
  exact iInf_coe_lintegral_toENNReal_sub_add_eq_integral hint (hreal.mono fun _ h ↦ h.symm)

/-- A point mass produces the translated kernel, including its value at the pole. -/
@[simp]
theorem gasPotential_dirac [MeasurableSingletonClass E] (s : ℝ) (x y : E) :
    gasPotential s (Measure.dirac y) x = gasKernel s (x - y) := by
  by_cases htop : gasKernel s (x - y) = ⊤
  · simp [gasPotential_def, lintegral_dirac, htop]
  have hcoe : ((gasKernel s (x - y)).toReal : EReal) = gasKernel s (x - y) := by
    by_cases h : x - y = 0
    · have hs : s < 0 :=
        lt_of_not_ge fun hs ↦ htop (h.symm ▸ gasKernel_apply_zero_of_nonneg hs)
      simp [gasKernel_of_neg hs]
    · exact coe_toReal_gasKernel_of_ne_zero s h
  rw [gasPotential_eq_integral (integrable_dirac (by simp)) (by simpa using hcoe),
    integral_dirac, hcoe]

end Potential

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

/-- For an exponent below the dimension, the real representative of the gas kernel is
locally integrable against additive Haar measure. -/
theorem locallyIntegrable_gasKernel {s : ℝ} (hs : s < Module.finrank ℝ E) :
    LocallyIntegrable (fun x : E ↦ (gasKernel s x).toReal) m := by
  by_cases h : s = 0
  · have heq : (fun x : E ↦ (gasKernel s x).toReal) = -(fun x : E ↦ Real.log ‖x‖) := by
      ext x
      simp [gasKernel_toReal, h]
    rw [heq]
    exact locallyIntegrable_log_norm.neg
  · have hp := locallyIntegrable_norm_sub_rpow (mu := m) (s := -s) (by linarith) (0 : E)
    have heq : (fun x : E ↦ (gasKernel s x).toReal) = s⁻¹ • (fun x : E ↦ ‖(0 : E) - x‖ ^ (-s)) := by
      ext x
      simp [gasKernel_toReal, h, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact hp.smul s⁻¹

/-- In positive dimension the gas kernel is locally integrable exactly for exponents below
the dimension. -/
theorem locallyIntegrable_gasKernel_iff [Nontrivial E] (s : ℝ) :
    LocallyIntegrable (fun x : E ↦ (gasKernel s x).toReal) m ↔ s < Module.finrank ℝ E := by
  refine ⟨fun h ↦ ?_, locallyIntegrable_gasKernel⟩
  by_cases hs : s = 0
  · rw [hs, Nat.cast_pos]
    exact Module.finrank_pos
  have hball := (h.integrableOn_isCompact (isCompact_closedBall (0 : E) 1)).mono_set
    ball_subset_closedBall
  have hpow : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-s)) (ball 0 1) m := by
    rw [IntegrableOn]
    simpa only [gasKernel_toReal, ite_eq_right hs, mul_div_cancel₀ _ hs] using hball.const_mul s
  have hexp := (integrableOn_norm_rpow_ball_iff (mu := m) zero_lt_one).mp hpow
  linarith

private theorem integrable_gasKernel_sub_prod_closedBall {s R : ℝ}
    (hs : s < Module.finrank ℝ E) {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) :
    Integrable (fun p : E × E ↦ (gasKernel s (p.1 - p.2)).toReal)
      ((m.restrict (closedBall 0 R)).prod μ) := by
  obtain ⟨S, hS⟩ := hμ.isBounded.subset_closedBall (0 : E)
  have hsupp : ∀ᵐ y ∂μ, y ∈ μ.support := μ.support_mem_ae
  let f : E → ℝ := (closedBall 0 (R + S)).indicator fun x ↦ (gasKernel s x).toReal
  have hf : Integrable f m :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((locallyIntegrable_gasKernel hs).integrableOn_isCompact (isCompact_closedBall _ _))
  -- Translate the first coordinate by the second under the product measure, then restrict.
  have hcut : Integrable (fun p : E × E ↦ f (p.1 - p.2)) (m.prod μ) :=
    (measurePreserving_sub_prod m μ).integrable_comp_of_integrable (hf.comp_fst μ)
  have hmeas : Measurable (fun p : E × E ↦ (gasKernel s (p.1 - p.2)).toReal) :=
    (measurable_gasKernel_toReal s).comp (measurable_fst.sub measurable_snd)
  have hcutMeas : Measurable (fun p : E × E ↦ f (p.1 - p.2)) :=
    ((measurable_gasKernel_toReal s).indicator measurableSet_closedBall).comp
      (measurable_fst.sub measurable_snd)
  refine (hcut.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr
    ((Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hcutMeas hmeas)).2 ?_)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  filter_upwards [hsupp.mono hS] with y hy
  rw [mem_closedBall_zero_iff] at hx hy
  exact indicator_of_mem (mem_closedBall_zero_iff.mpr ((norm_sub_le x y).trans
    (add_le_add hx hy))) _

/-- The potential of a compactly supported finite measure below the dimension threshold
agrees almost everywhere with the real convolution against that measure. -/
theorem gasPotential_ae_eq_integral {s : ℝ} (hs : s < Module.finrank ℝ E)
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    ∀ᵐ x ∂m, gasPotential s μ x = ((∫ y, (gasKernel s (x - y)).toReal ∂μ : ℝ) : EReal) := by
  have hprod (n : ℕ) := integrable_gasKernel_sub_prod_closedBall (m := m) (R := n) hs hμ
  have hint : ∀ᵐ x ∂m, Integrable (fun y ↦ (gasKernel s (x - y)).toReal) μ := by
    rw [← Measure.restrict_univ (μ := m), ← iUnion_closedBall_nat (0 : E), ae_restrict_iUnion_iff]
    exact fun n ↦ (hprod n).prod_right_ae
  rcases subsingleton_or_nontrivial E with hE | hE
  · filter_upwards [hint] with x hx
    refine gasPotential_eq_integral hx (.of_forall fun y ↦ ?_)
    have hs' : s < 0 := by simpa [Module.finrank_zero_of_subsingleton] using hs
    rw [gasKernel_of_neg hs', EReal.toReal_coe]
  · have hne : ∀ᵐ x ∂m, ∀ᵐ y ∂μ, x - y ≠ 0 := by
      have hdiag : MeasurableSet {p : E × E | p.1 - p.2 ≠ 0} :=
        (measurable_fst.sub measurable_snd) (measurableSet_singleton 0).compl
      exact (Measure.ae_ae_comm hdiag).2 (.of_forall fun y ↦
        (m.ae_ne y).mono fun x hx ↦ sub_ne_zero.mpr hx)
    filter_upwards [hint, hne] with x hx hxy
    exact gasPotential_eq_integral hx (hxy.mono fun y hy ↦ coe_toReal_gasKernel_of_ne_zero s hy)

/-- The gas potential of a compactly supported finite measure agrees almost everywhere with
a locally integrable real function for every exponent below the dimension. -/
theorem locallyIntegrable_gasPotential {s : ℝ} (hs : s < Module.finrank ℝ E)
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    ∃ f : E → ℝ, LocallyIntegrable f m ∧ gasPotential s μ =ᵐ[m] fun x ↦ (f x : EReal) := by
  refine ⟨fun x ↦ ∫ y, (gasKernel s (x - y)).toReal ∂μ, ?_, gasPotential_ae_eq_integral hs hμ⟩
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hball : IntegrableOn (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal ∂μ) (closedBall 0 R) m :=
    (integrable_gasKernel_sub_prod_closedBall hs hμ).integral_prod_left
  exact hball.mono_set hR

end Haar

end TauCeti
