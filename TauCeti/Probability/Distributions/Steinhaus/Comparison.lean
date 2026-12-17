/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Steinhaus.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ComplexSign
import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
import TauCeti.Probability.Independence.Sign

/-!
# Comparing independent phases and real signs

For a finite family in a complex normed space, the extended Lᵖ norms of its
independent phase sum and its real sign sum are comparable with factor `π / 2`
in both directions, for `1 ≤ p ≤ ∞`. The sign sum is evaluated on the uniform
cube `ι → ℤˣ`; the phases may be realized on any probability space.

These estimates transfer moment bounds between the two systems without any
completeness assumption on the vector space. They follow by inserting independent
real signs, interchanging the two seminorms, and applying complex contraction
pointwise to the phase coefficients or their inverses.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, comparison of Rademacher and Steinhaus sums.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Real

namespace TauCeti

variable {Ω ι X : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] {μ : Measure Ω} {r : ι → Ω → Circle}

private theorem IndependentPhases.eLpNorm_eLpNorm_sum_units_smul_smul_eq
    (hr : IndependentPhases μ r) (x : ι → X) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • ((r i ω : ℂ) • x i)) p
      (uniformOn Set.univ)) p μ = eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ := by
  have := hr.independent.isProbabilityMeasure
  have hm (i : ι) : AEMeasurable (fun ω ↦ (r i ω : ℂ)) μ :=
    Circle.measurable_coe.comp_aemeasurable (hr.measurable i).aemeasurable
  have hd (i : ι) : AEStronglyMeasurable (fun ω ↦ (r i ω : ℂ) • x i) μ :=
    (hm i).aestronglyMeasurable.smul_const (x i)
  rw [← eLpNorm_prod_eq_eLpNorm_eLpNorm_left
    (aestronglyMeasurable_sum_units_smul_prod _ μ hd),
    ← rademacherELpNorm_eq_eLpNorm_prod _ _ _ hd, rademacherELpNorm_def]
  simp_rw [← smul_assoc, eLpNorm_sum_units_smul_smul_eq_of_map_units_smul_eq
    hm (hr.map_units_smul_eq _) x p]
  simp [eLpNorm_const, ne_of_gt (zero_lt_one.trans_le hp)]

/-- The extended Lᵖ norm of an independent phase sum is at most `π / 2` times
the corresponding real-sign norm, including the essential-supremum endpoint. -/
theorem IndependentPhases.eLpNorm_sum_smul_le_pi_div_two_mul_eLpNorm_sum_units_smul
    (hr : IndependentPhases μ r) (x : ι → X) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ ≤
      ENNReal.ofReal (π / 2) *
        eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ) := by
  have := hr.independent.isProbabilityMeasure
  have hm (i : ι) : AEMeasurable (fun ω ↦ (r i ω : ℂ)) μ :=
    Circle.measurable_coe.comp_aemeasurable (hr.measurable i).aemeasurable
  rw [← hr.eLpNorm_eLpNorm_sum_units_smul_smul_eq x hp]
  refine (eLpNorm_le_of_ae_eNorm_bound (p := p)
    (C := ENNReal.ofReal (π / 2) *
      eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ))
    ((aestronglyMeasurable_sum_units_smul_prod
      (fun i ω ↦ (r i ω : ℂ) • x i) μ
      (fun i ↦ (hm i).aestronglyMeasurable.smul_const (x i))).eLpNorm_prod_left
        (p := p)) ?_).trans_eq (by simp)
  refine .of_forall fun ω ↦ ?_
  have hcomm (i : ι) (ε : ℤˣ) :
      (r i ω : ℂ) • (ε • x i) = ε • ((r i ω : ℂ) • x i) := smul_comm _ _ _
  have h := eLpNorm_sum_smul_le_pi_div_two_mul_of_forall_units_smul_le
    (μ := uniformOn (Set.univ : Set (ι → ℤˣ))) (s := Finset.univ) hp
    (fun i (ε : ι → ℤˣ) ↦ ε i • x i)
    (M := eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ))
    (c := fun i ↦ (r i ω : ℂ)) (fun δ ↦ ?_)
    (fun i _ ↦ (Circle.norm_coe (r i ω)).le)
  · simpa only [eNorm_eq_self, Finset.sum_fn, Pi.smul_apply, hcomm] using h
  · simpa only [Finset.sum_fn, Pi.smul_apply, Function.comp_def, Equiv.coe_mulLeft,
      Pi.mul_apply, mul_smul] using
      (eLpNorm_comp_measurePreserving (g := fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i)
        .of_discrete ((Equiv.mulLeft δ).measurePreserving_uniformOn_univ .of_discrete)
        (p := p)).le

/-- The extended Lᵖ norm of a real-sign sum is at most `π / 2` times
the corresponding independent phase norm, including the essential-supremum endpoint. -/
theorem IndependentPhases.eLpNorm_sum_units_smul_le_pi_div_two_mul_eLpNorm_sum_smul
    (hr : IndependentPhases μ r) (x : ι → X) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ) ≤
      ENNReal.ofReal (π / 2) * eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ := by
  have := hr.independent.isProbabilityMeasure
  rw [← hr.eLpNorm_eLpNorm_sum_units_smul_smul_eq x hp]
  calc
    _ = eLpNorm (fun _ : Ω ↦
        eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ)) p μ := by
      rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hp))
        (IsProbabilityMeasure.ne_zero μ)]
      simp
    _ ≤ _ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p aestronglyMeasurable_const
      (.of_forall fun ω ↦ by
        have hinv (i : ι) (ε : ℤˣ) :
            (r i ω : ℂ)⁻¹ • (ε • ((r i ω : ℂ) • x i)) = ε • x i := by
          rw [smul_comm _ ε, smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]
        have h := eLpNorm_sum_smul_le_pi_div_two_mul_of_forall_units_smul_le
          (μ := uniformOn (Set.univ : Set (ι → ℤˣ))) (s := Finset.univ) hp
          (fun i (ε : ι → ℤˣ) ↦ ε i • ((r i ω : ℂ) • x i))
          (M := eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • ((r i ω : ℂ) • x i)) p
            (uniformOn Set.univ))
          (c := fun i ↦ ((r i ω)⁻¹ : Circle)) (fun δ ↦ ?_)
          (fun i _ ↦ (Circle.norm_coe ((r i ω)⁻¹)).le)
        · simpa only [eNorm_eq_self, Finset.sum_fn, Pi.smul_apply, Circle.coe_inv, hinv]
            using h
        · simpa only [Finset.sum_fn, Pi.smul_apply, Function.comp_def, Equiv.coe_mulLeft,
            Pi.mul_apply, mul_smul] using
            (eLpNorm_comp_measurePreserving
              (g := fun ε : ι → ℤˣ ↦ ∑ i, ε i • ((r i ω : ℂ) • x i)) .of_discrete
              ((Equiv.mulLeft δ).measurePreserving_uniformOn_univ .of_discrete) (p := p)).le)

end TauCeti
