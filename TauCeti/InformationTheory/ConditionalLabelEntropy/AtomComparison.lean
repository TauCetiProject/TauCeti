/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Lebesgue.Coboundary
public import TauCeti.InformationTheory.ConditionalLabelEntropy

/-!
# Entropy comparison by the logarithm inequality

Here `p` is the probability of the observed atom and `q` is its comparison
weight. We assume that the ratio has mean at most one. If the mean comparison
information is finite, equality holds
exactly when the weights agree almost everywhere. A zero probability has
infinite information.

The comparison and the volume calculation follow G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), Lemmas 9.4–9.5 and Proposition 9.6, pp. 383–385.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {p q : ℝ≥0∞}

/-- The tangent bound for the logarithm gives the atom estimate and
its equality case. -/
private theorem atomInformation_add_one_le_and_eq_iff_of_le_one
    (hp : p ≠ 0) (hp1 : p ≤ 1) (hq : q ≠ 0) (hq1 : q ≤ 1) :
    atomInformation p + 1 ≤ atomInformation q + q / p ∧
    (atomInformation p + 1 = atomInformation q + q / p ↔ p = q) := by
  have hpf := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hqf := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  have hIp := mt atomInformation_eq_top_iff.mp hp
  have hIq := mt atomInformation_eq_top_iff.mp hq
  have h₁ := ENNReal.add_ne_top.mpr ⟨hIp, ENNReal.one_ne_top⟩
  have h₂ := ENNReal.add_ne_top.mpr ⟨hIq, ENNReal.div_ne_top hqf hp⟩
  have hp' := ENNReal.toReal_pos hp hpf
  have hq' := ENNReal.toReal_pos hq hqf
  rw [← ENNReal.toReal_le_toReal h₁ h₂, ← ENNReal.toReal_eq_toReal_iff' h₁ h₂]
  simp only [ENNReal.toReal_add hIp ENNReal.one_ne_top,
    ENNReal.toReal_add hIq (ENNReal.div_ne_top hqf hp), ENNReal.toReal_one,
    ENNReal.toReal_div, toReal_atomInformation hp1, toReal_atomInformation hq1]
  have hlog := Real.log_div hq'.ne' hp'.ne'
  constructor
  · linarith [Real.log_le_sub_one_of_pos (div_pos hq' hp')]
  constructor
  · intro he
    by_contra hne
    have hne' : q.toReal / p.toReal ≠ 1 := fun h ↦
      hne ((ENNReal.toReal_eq_toReal_iff' hpf hqf).mp
        (div_eq_one_iff_eq hp'.ne' |>.mp h).symm)
    linarith [Real.log_lt_sub_one_of_pos (div_pos hq' hp') hne']
  · rintro rfl
    rw [div_self hp'.ne']

/-- For 0 < p ≤ 1 and any comparison weight q, the information satisfies
I(p) + 1 ≤ I(q) + q / p. Equality holds exactly when p = q. -/
theorem atomInformation_add_one_le_and_eq_iff (hp : p ≠ 0) (hp1 : p ≤ 1) (q : ℝ≥0∞) :
    atomInformation p + 1 ≤ atomInformation q + q / p ∧
    (atomInformation p + 1 = atomInformation q + q / p ↔ p = q) := by
  by_cases hq : q = 0
  · have hf := ENNReal.add_ne_top.mpr
      ⟨mt atomInformation_eq_top_iff.mp hp, ENNReal.one_ne_top⟩
    simp [hq, hf, hp]
  rcases le_or_gt q 1 with hq1 | hq1
  · exact atomInformation_add_one_le_and_eq_iff_of_le_one hp hp1 hq hq1
  have hpf := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hlt : 1 / p < q / p := ENNReal.div_lt_div_right hp hpf hq1
  have h₁ := (atomInformation_add_one_le_and_eq_iff_of_le_one hp hp1 one_ne_zero le_rfl).1
  rw [atomInformation_one, zero_add] at h₁
  have h : atomInformation p + 1 < atomInformation q + q / p :=
    (h₁.trans_lt hlt).trans_le le_add_self
  exact ⟨h.le, iff_of_false h.ne (hp1.trans_lt hq1).ne⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {P Q : X → ℝ≥0∞}

/-- A finite integral of information implies that the weights are nonzero
almost everywhere. -/
theorem ae_ne_zero_of_lintegral_atomInformation_ne_top (hQ : AEMeasurable Q μ)
    (hfin : (∫⁻ x, atomInformation (Q x) ∂μ) ≠ ∞) : ∀ᵐ x ∂μ, Q x ≠ 0 := by
  filter_upwards [ae_lt_top' (measurable_atomInformation.comp_aemeasurable hQ) hfin] with x hx
  exact mt atomInformation_eq_top_iff.mpr hx.ne

variable [IsProbabilityMeasure μ]

/-- Integrated logarithm inequality. The comparison weights can leave
some probability unassigned. If the mean information of `Q` is finite, equality
forces agreement almost everywhere. -/
theorem lintegral_atomInformation_le_and_eq_iff
    (hP : AEMeasurable P μ) (hQ : AEMeasurable Q μ)
    (hP1 : ∀ᵐ x ∂μ, P x ≤ 1)
    (hr : ∫⁻ x, Q x / P x ∂μ ≤ 1) (hfin : (∫⁻ x, atomInformation (Q x) ∂μ) ≠ ∞) :
    (∫⁻ x, atomInformation (P x) ∂μ) ≤ (∫⁻ x, atomInformation (Q x) ∂μ) ∧
      ((∫⁻ x, atomInformation (P x) ∂μ) = (∫⁻ x, atomInformation (Q x) ∂μ) ↔ P =ᵐ[μ] Q) := by
  have hm : AEMeasurable (fun x ↦ Q x / P x) μ := hQ.div hP
  have hQ0 := ae_ne_zero_of_lintegral_atomInformation_ne_top hQ hfin
  have hP0 : ∀ᵐ x ∂μ, P x ≠ 0 := by
    filter_upwards [hQ0, ae_lt_top' hm (ne_top_of_le_ne_top ENNReal.one_ne_top hr)]
      with x hx hrx
    intro hz
    rw [hz, ENNReal.div_zero hx] at hrx
    exact lt_irrefl _ hrx
  have hle : (fun x ↦ atomInformation (P x) + 1) ≤ᵐ[μ]
      (fun x ↦ atomInformation (Q x) + Q x / P x) := by
    filter_upwards [hP0, hP1] with x hp hp1
    exact (atomInformation_add_one_le_and_eq_iff hp hp1 (Q x)).1
  have hlo : (∫⁻ x, atomInformation (P x) + 1 ∂μ) = (∫⁻ x, atomInformation (P x) ∂μ) + 1 := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hhi : (∫⁻ x, atomInformation (Q x) + Q x / P x ∂μ) ≤
      (∫⁻ x, atomInformation (Q x) ∂μ) + 1 := by
    rw [lintegral_add_right' _ hm]
    exact add_le_add_right hr _
  constructor
  · apply ENNReal.le_of_add_le_add_right ENNReal.one_ne_top
    rw [← hlo]
    exact (lintegral_mono_ae hle).trans hhi
  constructor
  · intro he
    have hgi : AEMeasurable (fun x ↦ atomInformation (Q x) + Q x / P x) μ :=
      (measurable_atomInformation.comp_aemeasurable hQ).add hm
    have hge := ae_eq_of_ae_le_of_lintegral_le hle
      (by rw [hlo, he]; exact ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.one_ne_top⟩)
      hgi (by rw [hlo, he]; exact hhi)
    filter_upwards [hP0, hP1, hge] with x hp hp1 hx
    exact (atomInformation_add_one_le_and_eq_iff hp hp1 (Q x)).2.mp hx
  · exact fun he ↦ lintegral_congr_ae (he.fun_comp atomInformation)

/-- Jensen's inequality for information. The information of the mean weight is at most the
mean information, with infinite information allowed at zero weight. -/
theorem atomInformation_lintegral_le_lintegral_atomInformation {q : X → ℝ≥0∞}
    (hq : AEMeasurable q μ) :
    atomInformation (∫⁻ x, q x ∂μ) ≤ ∫⁻ x, atomInformation (q x) ∂μ := by
  set p := ∫⁻ x, q x ∂μ
  rcases le_or_gt p 1 with hp | hp
  · by_cases hfin : (∫⁻ x, atomInformation (q x) ∂μ) = ∞
    · simp [hfin]
    have hr : ∫⁻ x, q x / p ∂μ ≤ 1 := by
      simp only [div_eq_mul_inv, lintegral_mul_const'' _ hq]
      exact ENNReal.div_self_le_one
    simpa using (lintegral_atomInformation_le_and_eq_iff (P := fun _ ↦ p)
      aemeasurable_const hq (.of_forall fun _ ↦ hp) hr hfin).1
  · exact (atomInformation_antitone hp.le).trans (by simp)

/-- Suppose that T preserves a probability measure and w is positive and
finite almost everywhere. If Q = (w ∘ T) / (a * w) and Q ≤ 1 almost everywhere
for a finite constant a, then Q is nonzero almost everywhere and its mean
information is log a. The logarithm of w need not be integrable. -/
theorem lintegral_atomInformation_eq_of_volume_ratio
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0)
    (hwf : ∀ᵐ x ∂μ, w x ≠ ∞) {a : ℝ≥0∞} (haf : a ≠ ∞)
    (he : ∀ᵐ x ∂μ, Q x = w (T x) / (a * w x)) (hQ1 : ∀ᵐ x ∂μ, Q x ≤ 1) :
    (∀ᵐ x ∂μ, Q x ≠ 0) ∧
      ∫⁻ x, atomInformation (Q x) ∂μ = ENNReal.ofReal (Real.log a.toReal) := by
  have ha0 : 0 < a := by
    obtain ⟨x, hx, ht, hq⟩ := (he.and ((hT.quasiMeasurePreserving.ae hw0).and hQ1)).exists
    apply pos_iff_ne_zero.mpr
    intro h
    rw [hx, h, zero_mul, ENNReal.div_zero ht] at hq
    exact ENNReal.one_lt_top.not_ge hq
  have hQ0 : ∀ᵐ x ∂μ, Q x ≠ 0 := by
    filter_upwards [he, hT.quasiMeasurePreserving.ae hw0, hwf] with x hx hx₁ hx₂
    rw [hx]
    exact (ENNReal.div_pos hx₁ (ENNReal.mul_ne_top haf hx₂)).ne'
  have hl : ∀ᵐ x ∂μ, -Real.log (Q x).toReal =
      Real.log a.toReal + Real.log (w x).toReal - Real.log (w (T x)).toReal := by
    filter_upwards [he, hw0, hwf, hT.quasiMeasurePreserving.ae hw0,
      hT.quasiMeasurePreserving.ae hwf] with x hx hwx hfx ht hft
    have hw' := ENNReal.toReal_pos hwx hfx
    have ht' := ENNReal.toReal_pos ht hft
    have ha'' := ENNReal.toReal_pos ha0.ne' haf
    rw [hx, ENNReal.toReal_div, ENNReal.toReal_mul,
      Real.log_div ht'.ne' (mul_pos ha'' hw').ne', Real.log_mul ha''.ne' hw'.ne', neg_sub]
  refine ⟨hQ0, ?_⟩
  have hp : ∀ᵐ x ∂μ, 0 ≤ Real.log a.toReal + Real.log (w x).toReal -
      Real.log (w (T x)).toReal := by
    filter_upwards [hQ1, hl] with x h₁ h₂
    rw [← h₂, ← toReal_atomInformation h₁]
    exact ENNReal.toReal_nonneg
  rw [← hT.lintegral_coboundary hw.ennreal_toReal.log hp]
  apply lintegral_congr_ae
  filter_upwards [hQ0, hl] with x hx hlog
  rw [atomInformation_of_ne_zero hx, hlog]

end TauCeti
