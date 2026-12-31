/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Convexity of relative entropy

For a fixed finite reference measure `ρ`, relative entropy is convex in the measure being compared
to `ρ`, and in both finite measures jointly it is sublinear and hence jointly convex
(`MeasureTheory.Measure.convexOn_klDiv_left`, `TauCeti.klDiv_add_le` and
`TauCeti.klDiv_smul_add_smul_smul_add_smul_le`). On its finite-value domain in the first argument
it is strictly convex: mixing two distinct finite measures with positive weights gives strictly
less than their weighted entropies. This is the uniqueness mechanism for entropy minimization over
convex sets of measures, in particular sets with prescribed marginals
(`TauCeti.eq_of_klDiv_le_of_le_klDiv_smul_add_smul`).

The statements use Mathlib's finite-measure I-divergence `InformationTheory.klDiv`, including
its mass correction. Neither normalization nor a topology on the measurable carrier is needed.
Infinite values are retained in the convexity inequality; strictness requires both endpoint
values to be finite. Equality for an interior mixture holds exactly when the measures agree.

For absolutely continuous measures, relative entropy is the integral of
`InformationTheory.klFun` of the Radon–Nikodym density. Strict convexity of this integrand
on `[0, ∞)` forces those densities to agree almost everywhere in the equality case.
`TauCeti.mul_klDiv_add_mul_klDiv_eq_lintegral_klFun` writes a weighted sum of two relative entropies
from the same measure as a single integral of this form.

`MeasureTheory.Measure.integral_log_sum_le` gives an integral log-sum inequality for a.e.
nonnegative integrable densities when the first vanishes almost everywhere where the second does
and the weighted logarithmic difference is integrable. The equivalent split-log form is
`MeasureTheory.Measure.integral_log_sum_split_le`.

Strict convexity also holds quantitatively. The midpoint convexity defect of `klFun` at two
nonnegative reals bounds the square of their distance relative to their sum, and integrating
this bound shows that the convexity defect of relative entropy at the midpoint of two measures
controls the `L¹(ρ)` distance of their densities, that is, their total variation distance. This
is the estimate that makes a minimizing sequence of an entropy minimization problem over a
convex set of measures a Cauchy sequence.

## References

* Mathlib, `InformationTheory.klDiv_eq_lintegral_klFun_of_ac` and
  `InformationTheory.strictConvexOn_klFun`.
* I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Ann. Probability 3 (1975), 146–158. The quantitative midpoint estimate plays the role of the
  parallelogram identity in the proof of his Theorem 2.1.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Theorem 2.7.2, for the log-sum inequality and joint convexity of relative entropy.
-/

public section

open MeasureTheory InformationTheory Set Real
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- For `A = ∫ f dμ` and `B = ∫ h dμ`, the log-sum inequality is
`A log (A / B) ≤ ∫ (f log f - f log h) dμ`. A zero of `h` must also be a zero of `f` almost
everywhere. Integrability is required for the difference, not for each logarithmic term. -/
theorem integral_log_sum_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f h : α → ℝ} (hf : 0 ≤ᵐ[μ] f) (hh : 0 ≤ᵐ[μ] h)
    (hzero : ∀ᵐ x ∂μ, h x = 0 → f x = 0)
    (hfi : Integrable f μ) (hhi : Integrable h μ)
    (hdiff : Integrable (fun x ↦ f x * Real.log (f x) - f x * Real.log (h x)) μ) :
    (∫ x, f x ∂μ) * Real.log ((∫ x, f x ∂μ) / (∫ x, h x ∂μ)) ≤
      ∫ x, f x * Real.log (f x) - f x * Real.log (h x) ∂μ := by
  let ρ := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  let η := μ.withDensity fun x ↦ ENNReal.ofReal (h x)
  have hfm : AEMeasurable f μ := hfi.aestronglyMeasurable.aemeasurable
  have hhm : AEMeasurable h μ := hhi.aestronglyMeasurable.aemeasurable
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hfi.2
  have : IsFiniteMeasure η := isFiniteMeasure_withDensity_ofReal hhi.2
  have hac : ρ ≪ η := by
    apply Measure.ae_le_iff_absolutelyContinuous.mp
    intro s hs
    have hs' := (ae_withDensity_iff' hhm.ennreal_ofReal).mp hs
    apply (ae_withDensity_iff' hfm.ennreal_ofReal).mpr
    filter_upwards [hs', hh, hzero] with x hx hnonneg hz hfpos
    apply hx
    have hhne : h x ≠ 0 := by
      intro heq
      apply hfpos
      simp [hz heq]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hnonneg (Ne.symm hhne)))
  have hllr := TauCeti.llr_withDensity_ofReal_ae_eq hfm hhm hac
  have hint_base : Integrable (fun x ↦ Real.log (f x) - Real.log (h x)) ρ := by
    dsimp [ρ]
    apply (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hfm hf).2
    simpa only [smul_eq_mul, mul_sub] using hdiff
  have hint : Integrable (llr ρ η) ρ := hint_base.congr hllr.symm
  have hint_eq : (∫ x, llr ρ η x ∂ρ) =
      ∫ x, f x * Real.log (f x) - f x * Real.log (h x) ∂μ := by
    calc
      _ = ∫ x, Real.log (f x) - Real.log (h x) ∂ρ := integral_congr_ae hllr
      _ = _ := by
        simpa only [ρ, smul_eq_mul, mul_sub] using
          (TauCeti.MeasureTheory.integral_withDensity_ofReal hfm hf
            (fun x ↦ Real.log (f x) - Real.log (h x)))
  have hmass {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hgm : AEMeasurable g μ) :
      (μ.withDensity fun x ↦ ENNReal.ofReal (g x)).real univ = ∫ x, g x ∂μ := by
    simpa only [Measure.restrict_univ, setIntegral_univ] using
      (TauCeti.MeasureTheory.measureReal_withDensity_ofReal (s := univ)
        (by simpa using hg) MeasurableSet.univ.nullMeasurableSet (by simpa using hgm))
  have hbound := InformationTheory.mul_log_le_toReal_klDiv hac hint
  rw [InformationTheory.toReal_klDiv hac hint, hint_eq, hmass hf hfm, hmass hh hhm] at hbound
  linarith

/-- The split-log form of the integral log-sum inequality, including zero total masses. -/
theorem integral_log_sum_split_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f h : α → ℝ} (hf : 0 ≤ᵐ[μ] f) (hh : 0 ≤ᵐ[μ] h)
    (hzero : ∀ᵐ x ∂μ, h x = 0 → f x = 0)
    (hfi : Integrable f μ) (hhi : Integrable h μ)
    (hdiff : Integrable (fun x ↦ f x * Real.log (f x) - f x * Real.log (h x)) μ) :
    (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ) -
        (∫ x, f x ∂μ) * Real.log (∫ x, h x ∂μ) ≤
      ∫ x, f x * Real.log (f x) - f x * Real.log (h x) ∂μ := by
  have hsum := integral_log_sum_le μ hf hh hzero hfi hhi hdiff
  have hBzero : (∫ x, h x ∂μ) = 0 → (∫ x, f x ∂μ) = 0 := by
    intro hB
    have hhzero : h =ᵐ[μ] fun _ ↦ 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hh hhi).mp hB
    have hfzero : f =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hzero, hhzero] with x hx hhx
      exact hx hhx
    rw [integral_congr_ae hfzero]
    simp
  rw [← Real.mul_log_div_of_zero_imp _ _ hBzero]
  exact hsum

end MeasureTheory.Measure

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ ν ρ : Measure α} {a b : ℝ≥0}

section Densities

variable [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]

/-- The entropy integrand of a mixture is the entropy integrand of the mixture of densities. -/
private theorem klFun_rnDeriv_smul_add_smul :
    (fun x ↦ klFun ((a • μ + b • ν).rnDeriv ρ x).toReal) =ᵐ[ρ]
      fun x ↦ klFun (a * (μ.rnDeriv ρ x).toReal + b * (ν.rnDeriv ρ x).toReal) :=
  (Measure.toReal_rnDeriv_smul_add_smul μ ν ρ a b).fun_comp klFun

/-- The pointwise convexity inequality for the entropy density of a mixture. -/
private theorem klFun_rnDeriv_smul_add_smul_le (hab : a + b = 1) :
    (fun x ↦ klFun ((a • μ + b • ν).rnDeriv ρ x).toReal) ≤ᵐ[ρ]
      fun x ↦ a * klFun (μ.rnDeriv ρ x).toReal + b * klFun (ν.rnDeriv ρ x).toReal := by
  filter_upwards [klFun_rnDeriv_smul_add_smul (μ := μ) (ν := ν) (ρ := ρ) (a := a) (b := b)]
    with x hx
  rw [hx]
  exact convexOn_klFun.2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg a.coe_nonneg b.coe_nonneg
    (by exact_mod_cast hab)

end Densities

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

/-- A weighted sum of two relative entropies from the same finite measure is the integral of the
weighted sum of the entropy densities. Absolute continuity is needed only for a measure whose weight
is not `0`. -/
theorem mul_klDiv_add_mul_klDiv_eq_lintegral_klFun (hμac : a ≠ 0 → μ ≪ ρ) (hνac : b ≠ 0 → ν ≪ ρ) :
    a * klDiv μ ρ + b * klDiv ν ρ = ∫⁻ x, ENNReal.ofReal
      (a * klFun (μ.rnDeriv ρ x).toReal + b * klFun (ν.rnDeriv ρ x).toReal) ∂ρ := by
  have key (c : ℝ≥0) (η : Measure α) [IsFiniteMeasure η] (h : c ≠ 0 → η ≪ ρ) :
      c * klDiv η ρ = c * ∫⁻ x, ENNReal.ofReal (klFun (η.rnDeriv ρ x).toReal) ∂ρ := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [klDiv_eq_lintegral_klFun_of_ac (h hc)]
  rw [key a μ hμac, key b ν hνac]
  simp_rw [ENNReal.ofReal_add
    (mul_nonneg a.coe_nonneg (klFun_nonneg ENNReal.toReal_nonneg))
    (mul_nonneg b.coe_nonneg (klFun_nonneg ENNReal.toReal_nonneg)),
    ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop)]

/-- **Convexity of relative entropy.** For finite measures and nonnegative weights summing to
one, the entropy of their mixture against a fixed finite reference is at most the weighted
sum of their entropies. This includes infinite endpoint values and zero weights. -/
theorem klDiv_smul_add_smul_le (hab : a + b = 1) :
    klDiv (a • μ + b • ν) ρ ≤ a * klDiv μ ρ + b * klDiv ν ρ := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa using hab
    simp [hb]
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : a = 1 := by simpa using hab
    simp [ha]
  by_cases hμ : klDiv μ ρ = ∞
  · simp [hμ, ha]
  by_cases hν : klDiv ν ρ = ∞
  · simp [hν, hb]
  have hμac := (klDiv_ne_top_iff.1 hμ).1
  have hνac := (klDiv_ne_top_iff.1 hν).1
  rw [klDiv_eq_lintegral_klFun_of_ac ((hμac.smul_left a).add_left (hνac.smul_left b)),
    mul_klDiv_add_mul_klDiv_eq_lintegral_klFun (fun _ ↦ hμac) (fun _ ↦ hνac)]
  exact lintegral_mono_ae ((klFun_rnDeriv_smul_add_smul_le hab).mono fun _ hx ↦
    ENNReal.ofReal_le_ofReal hx)

/-- Relative entropy with respect to a fixed finite measure is a convex function on the convex set
of finite measures, with values in `ℝ≥0∞`. -/
theorem _root_.MeasureTheory.Measure.convexOn_klDiv_left (ρ : Measure α) [IsFiniteMeasure ρ] :
    ConvexOn ℝ≥0 {μ : Measure α | IsFiniteMeasure μ} fun μ ↦ klDiv μ ρ := by
  refine ⟨fun μ (_ : IsFiniteMeasure μ) ν (_ : IsFiniteMeasure ν) a b _ _ _ ↦
    (inferInstance : IsFiniteMeasure (a • μ + b • ν)), ?_⟩
  intro μ (_ : IsFiniteMeasure μ) ν (_ : IsFiniteMeasure ν) a b _ _ hab
  simpa only [ENNReal.smul_def, smul_eq_mul] using
    klDiv_smul_add_smul_le (μ := μ) (ν := ν) (ρ := ρ) hab

/-- Relative entropy with respect to a fixed finite measure is a convex function on the convex set
of probability measures, with values in `ℝ≥0∞`. -/
theorem _root_.MeasureTheory.Measure.convexOn_klDiv_left_isProbabilityMeasure (ρ : Measure α)
    [IsFiniteMeasure ρ] :
    ConvexOn ℝ≥0 {μ : Measure α | IsProbabilityMeasure μ} fun μ ↦ klDiv μ ρ := by
  refine ρ.convexOn_klDiv_left.subset (fun μ (_ : IsProbabilityMeasure μ) ↦
    (inferInstance : IsFiniteMeasure μ)) ?_
  intro μ (_ : IsProbabilityMeasure μ) ν (_ : IsProbabilityMeasure ν) a b _ _ hab
  exact ⟨by simp [← ENNReal.coe_add, hab]⟩

/-- **Strict convexity of relative entropy on its finite-value domain.** Two distinct finite
measures with finite entropy against a finite reference have a strict convexity inequality
for every mixture with positive weights. The measures need not have equal mass. -/
theorem klDiv_smul_add_smul_lt (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hμ : klDiv μ ρ ≠ ∞) (hν : klDiv ν ρ ≠ ∞) (hne : μ ≠ ν) :
    klDiv (a • μ + b • ν) ρ < a * klDiv μ ρ + b * klDiv ν ρ := by
  have hμac := (klDiv_ne_top_iff.1 hμ).1
  have hνac := (klDiv_ne_top_iff.1 hν).1
  have hac := (hμac.smul_left a).add_left (hνac.smul_left b)
  have hle := klDiv_smul_add_smul_le (μ := μ) (ν := ν) (ρ := ρ) hab
  have hfin : (∫⁻ x, ENNReal.ofReal (klFun ((a • μ + b • ν).rnDeriv ρ x).toReal) ∂ρ) ≠ ∞ := by
    rw [← klDiv_eq_lintegral_klFun_of_ac hac]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨by finiteness, by finiteness⟩) hle
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  rw [klDiv_eq_lintegral_klFun_of_ac hac,
    mul_klDiv_add_mul_klDiv_eq_lintegral_klFun (fun _ ↦ hμac) (fun _ ↦ hνac)] at heq
  have heqae := (lintegral_eq_iff_ae_eq_of_ae_le hfin (by fun_prop)
    ((klFun_rnDeriv_smul_add_smul_le hab).mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)).1 heq
  have hdens : μ.rnDeriv ρ =ᵐ[ρ] ν.rnDeriv ρ := by
    filter_upwards [heqae, klFun_rnDeriv_smul_add_smul (μ := μ) (ν := ν) (ρ := ρ)
      (a := a) (b := b), Measure.rnDeriv_lt_top μ ρ, Measure.rnDeriv_lt_top ν ρ]
      with x hx hmixeq hμfin hνfin
    have hreal : (μ.rnDeriv ρ x).toReal = (ν.rnDeriv ρ x).toReal := by
      by_contra hdiff
      have hs := strictConvexOn_klFun.2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg hdiff
        (NNReal.coe_pos.2 ha) (NNReal.coe_pos.2 hb) (by exact_mod_cast hab)
      simp only [smul_eq_mul] at hs
      rw [hmixeq] at hx
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (klFun_nonneg (add_nonneg (mul_nonneg a.coe_nonneg ENNReal.toReal_nonneg)
          (mul_nonneg b.coe_nonneg ENNReal.toReal_nonneg)))).2 hs).ne hx
    exact (ENNReal.toReal_eq_toReal_iff' hμfin.ne hνfin.ne).1 hreal
  rw [← Measure.withDensity_rnDeriv_eq μ ρ hμac, ← Measure.withDensity_rnDeriv_eq ν ρ hνac,
    withDensity_congr_ae hdens]

/-- **Uniqueness of minimizers of relative entropy.** Let `μ`, `ν` and `ρ` be finite measures. If
the relative entropies of `μ` and `ν` with respect to `ρ` are at most a finite number `m`, and that
of some mixture of `μ` and `ν` with positive weights of sum `1` is at least `m`, then `μ = ν`. -/
theorem eq_of_klDiv_le_of_le_klDiv_smul_add_smul (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {m : ℝ≥0∞} (hm : m ≠ ∞) (hμ : klDiv μ ρ ≤ m) (hν : klDiv ν ρ ≤ m)
    (hmix : m ≤ klDiv (a • μ + b • ν) ρ) : μ = ν := by
  by_contra hne
  refine (klDiv_smul_add_smul_lt ha hb hab (ne_top_of_le_ne_top hm hμ)
    (ne_top_of_le_ne_top hm hν) hne).not_ge (le_trans ?_ hmix)
  calc a * klDiv μ ρ + b * klDiv ν ρ ≤ a * m + b * m := by gcongr
    _ = m := by rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]

/-- For positive mixture weights and finite endpoint entropies, equality in the entropy
convexity inequality holds exactly when the measures are equal. -/
@[simp] theorem klDiv_smul_add_smul_eq_iff (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hμ : klDiv μ ρ ≠ ∞) (hν : klDiv ν ρ ≠ ∞) :
    klDiv (a • μ + b • ν) ρ = a * klDiv μ ρ + b * klDiv ν ρ ↔ μ = ν := by
  refine ⟨fun h ↦ by
    by_contra hne
    exact (klDiv_smul_add_smul_lt ha hb hab hμ hν hne).ne h, fun h ↦ ?_⟩
  subst ν
  rw [← add_smul, hab, one_smul, ← add_mul]
  simp [← ENNReal.coe_add, hab]

/-- The finite-entropy domain consists of a convex set of finite measures. -/
theorem convex_setOf_isFiniteMeasure_klDiv_ne_top :
    Convex ℝ≥0 {μ : Measure α | IsFiniteMeasure μ ∧ klDiv μ ρ ≠ ∞} := by
  rintro μ ⟨hμfin, hμ⟩ ν ⟨hνfin, hν⟩ a b _ _ hab
  let := hμfin
  let := hνfin
  exact ⟨inferInstance, ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨by finiteness, by finiteness⟩) (klDiv_smul_add_smul_le hab)⟩

/-- Relative entropy, read as a real-valued function on its finite-value domain, is strictly
convex. This allows the usual `StrictConvexOn.eq_of_isMinOn` uniqueness theorem to be used. -/
theorem strictConvexOn_toReal_klDiv :
    StrictConvexOn ℝ≥0 {μ : Measure α | IsFiniteMeasure μ ∧ klDiv μ ρ ≠ ∞}
      (fun μ ↦ (klDiv μ ρ).toReal) := by
  refine ⟨convex_setOf_isFiniteMeasure_klDiv_ne_top, ?_⟩
  rintro μ ⟨hμfin, hμ⟩ ν ⟨hνfin, hν⟩ hne a b ha hb hab
  let := hμfin
  let := hνfin
  have h := ENNReal.toReal_strict_mono
    (ENNReal.add_ne_top.2 ⟨by finiteness, by finiteness⟩)
    (klDiv_smul_add_smul_lt ha hb hab hμ hν hne)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  simpa only [NNReal.smul_def, smul_eq_mul] using h

/-! ### Quantitative strict convexity -/

/-- **Quantitative strict convexity of the entropy integrand.** The midpoint convexity defect
of `InformationTheory.klFun` at two nonnegative reals bounds the square of their distance,
relative to their sum. -/
theorem sq_sub_le_mul_klFun_add_klFun_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 ≤ 4 * (x + y) * (klFun x + klFun y - 2 * klFun (2⁻¹ * x + 2⁻¹ * y)) := by
  set m := 2⁻¹ * x + 2⁻¹ * y with hm
  rcases (show 0 ≤ m by positivity).eq_or_lt with hm0 | hm0
  · obtain rfl : x = 0 := by linarith
    obtain rfl : y = 0 := by linarith
    simp
  -- The defect is the sum of the gaps of `u ↦ u * log u` above its supporting line at `m`,
  -- and each gap dominates a squared difference of square roots.
  have hdef : klFun x + klFun y - 2 * klFun m =
      (x * log x - m * log m - (x - m) * (log m + 1)) +
        (y * log y - m * log m - (y - m) * (log m + 1)) := by
    simp only [klFun, hm]
    ring
  have hJ := add_le_add (sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hm0 hx)
    (sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hm0 hy)
  rw [← hdef] at hJ
  have hxy : (x - y) ^ 2 = (√x - √y) ^ 2 * (√x + √y) ^ 2 := by
    rw [← sq_abs (x - y), ← abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt x y hx hy, mul_pow, sq_abs]
  have h1 : (√x + √y) ^ 2 ≤ 2 * (x + y) := by
    nlinarith [sq_sqrt hx, sq_sqrt hy, sq_nonneg (√x - √y)]
  have h2 : (√x - √y) ^ 2 ≤ 2 * (klFun x + klFun y - 2 * klFun m) := by
    nlinarith [sq_nonneg (√x + √y - 2 * √m)]
  rw [hxy]
  calc (√x - √y) ^ 2 * (√x + √y) ^ 2 ≤ (2 * (klFun x + klFun y - 2 * klFun m)) * (2 * (x + y)) :=
        mul_le_mul h2 h1 (sq_nonneg _) (by nlinarith [sq_nonneg (√x - √y)])
    _ = _ := by ring

/-- The linear form of `TauCeti.sq_sub_le_mul_klFun_add_klFun_sub`, with a free scale `t`. -/
private theorem mul_abs_sub_add_two_mul_klFun_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {t : ℝ}
    (ht : 0 ≤ t) :
    t * |x - y| + 2 * klFun (2⁻¹ * x + 2⁻¹ * y) ≤ t ^ 2 * (x + y) + klFun x + klFun y := by
  have h := sq_sub_le_mul_klFun_add_klFun_sub hx hy
  set J := klFun x + klFun y - 2 * klFun (2⁻¹ * x + 2⁻¹ * y) with hJdef
  have hJ : 0 ≤ J := by
    have := convexOn_klFun.2 hx hy (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)
    simp only [smul_eq_mul] at this
    linarith
  suffices t * |x - y| ≤ t ^ 2 * (x + y) + J by linarith [hJdef]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (t ^ 2 * (x + y) - J), mul_le_mul_of_nonneg_left h (sq_nonneg t)]

/-- The pointwise `ℝ≥0∞` form of `TauCeti.mul_abs_sub_add_two_mul_klFun_le`, with the
entropy integrand and the densities read through `ENNReal.ofReal`. -/
private theorem mul_enorm_sub_add_two_mul_ofReal_klFun_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (t : ℝ≥0) :
    (t : ℝ≥0∞) * ‖x - y‖ₑ + 2 * ENNReal.ofReal (klFun (2⁻¹ * x + 2⁻¹ * y)) ≤
      t ^ 2 * (ENNReal.ofReal x + ENNReal.ofReal y) + ENNReal.ofReal (klFun x) +
        ENNReal.ofReal (klFun y) := by
  have hm : 0 ≤ klFun (2⁻¹ * x + 2⁻¹ * y) := klFun_nonneg (by positivity)
  calc _ = ENNReal.ofReal (t * |x - y| + 2 * klFun (2⁻¹ * x + 2⁻¹ * y)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul t.coe_nonneg,
          ENNReal.ofReal_mul zero_le_two, Real.eNorm_eq_ofReal_abs]
        simp
    _ ≤ ENNReal.ofReal (t ^ 2 * (x + y) + klFun x + klFun y) :=
        ENNReal.ofReal_le_ofReal (mul_abs_sub_add_two_mul_klFun_le hx hy t.coe_nonneg)
    _ = _ := by
        rw [ENNReal.ofReal_add (add_nonneg (by positivity) (klFun_nonneg hx)) (klFun_nonneg hy),
          ENNReal.ofReal_add (by positivity) (klFun_nonneg hx), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add hx hy, ENNReal.ofReal_pow t.coe_nonneg]
        simp

/-- **Quantitative strict convexity of relative entropy.** For finite measures `μ`, `ν` and a
finite reference `ρ`, the convexity defect of relative entropy at the midpoint of `μ` and `ν`
controls the `L¹(ρ)` distance of their densities: for every scale `t ≥ 0`,
`t * ‖dμ/dρ - dν/dρ‖₁ + 2 * klDiv (μ/2 + ν/2) ρ ≤ t² * (μ(univ) + ν(univ)) + klDiv μ ρ +
klDiv ν ρ`. Choosing `t` as the square root of the defect bounds the distance by a multiple of
that square root. The inequality holds trivially when an endpoint entropy is infinite. -/
theorem mul_lintegral_enorm_sub_add_two_mul_klDiv_le (t : ℝ≥0) :
    t * ∫⁻ x, ‖(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal‖ₑ ∂ρ +
        2 * klDiv ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) ρ ≤
      t ^ 2 * (μ univ + ν univ) + klDiv μ ρ + klDiv ν ρ := by
  by_cases hμ : klDiv μ ρ = ∞
  · simp [hμ]
  by_cases hν : klDiv ν ρ = ∞
  · simp [hν]
  have hμac := (klDiv_ne_top_iff.1 hμ).1
  have hνac := (klDiv_ne_top_iff.1 hν).1
  have hac := (hμac.smul_left (2⁻¹ : ℝ≥0)).add_left (hνac.smul_left (2⁻¹ : ℝ≥0))
  -- Both sides are integrals against `ρ` of expressions in the densities.
  have hmix : klDiv ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) ρ =
      ∫⁻ x, ENNReal.ofReal
        (klFun (2⁻¹ * (μ.rnDeriv ρ x).toReal + 2⁻¹ * (ν.rnDeriv ρ x).toReal)) ∂ρ := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    refine lintegral_congr_ae ?_
    filter_upwards [klFun_rnDeriv_smul_add_smul (μ := μ) (ν := ν) (ρ := ρ) (a := 2⁻¹)
      (b := 2⁻¹)] with x hx
    rw [hx, NNReal.coe_inv, NNReal.coe_ofNat]
  have hlhs : t * ∫⁻ x, ‖(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal‖ₑ ∂ρ +
        2 * klDiv ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) ρ =
      ∫⁻ x, (t * ‖(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal‖ₑ +
        2 * ENNReal.ofReal
          (klFun (2⁻¹ * (μ.rnDeriv ρ x).toReal + 2⁻¹ * (ν.rnDeriv ρ x).toReal))) ∂ρ := by
    rw [hmix, lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop)]
  have hrhs : t ^ 2 * (μ univ + ν univ) + klDiv μ ρ + klDiv ν ρ =
      ∫⁻ x, (t ^ 2 * (μ.rnDeriv ρ x + ν.rnDeriv ρ x) +
        ENNReal.ofReal (klFun (μ.rnDeriv ρ x).toReal) +
          ENNReal.ofReal (klFun (ν.rnDeriv ρ x).toReal)) ∂ρ := by
    rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
      Measure.lintegral_rnDeriv hμac, Measure.lintegral_rnDeriv hνac,
      klDiv_eq_lintegral_klFun_of_ac hμac, klDiv_eq_lintegral_klFun_of_ac hνac]
  rw [hlhs, hrhs]
  refine lintegral_mono_ae ?_
  -- Pointwise, the densities are finite, so they are the `ENNReal.ofReal` of their real parts.
  filter_upwards [Measure.rnDeriv_lt_top μ ρ, Measure.rnDeriv_lt_top ν ρ] with x hμx hνx
  simpa only [ENNReal.ofReal_toReal hμx.ne, ENNReal.ofReal_toReal hνx.ne] using
    mul_enorm_sub_add_two_mul_ofReal_klFun_le (μ.rnDeriv ρ x).toReal_nonneg
      (ν.rnDeriv ρ x).toReal_nonneg t

/-- **Near-minimizers of relative entropy have close densities.** Suppose that the relative
entropies of finite measures `μ` and `ν` with respect to a finite measure `ρ` exceed a finite
number `m` by at most `t ^ 2`, and that the relative entropy of their midpoint is at least
`m - c * t ^ 2`. Then the densities of `μ` and `ν` with respect to `ρ` are within
`t * (μ univ + ν univ + 2 + 2 * c)` of each other in `L¹(ρ)`. -/
theorem lintegral_enorm_toReal_rnDeriv_sub_le_of_klDiv_le {m : ℝ≥0∞} (hm : m ≠ ∞) {t c : ℝ≥0}
    (hμ : klDiv μ ρ ≤ m + t ^ 2) (hν : klDiv ν ρ ≤ m + t ^ 2)
    (hmid : m ≤ klDiv ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) ρ + c * t ^ 2) :
    ∫⁻ x, ‖(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal‖ₑ ∂ρ ≤
      t * (μ univ + ν univ + 2 + 2 * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · -- Both entropies are at most that of the midpoint, so the measures agree by strict convexity.
    simp only [ENNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_zero] at hμ hν hmid
    obtain rfl : μ = ν := eq_of_klDiv_le_of_le_klDiv_smul_add_smul (by simp) (by simp)
      (by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]) hm hμ hν hmid
    simp
  set E := ∫⁻ x, ‖(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal‖ₑ ∂ρ
  set ζ := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
  -- Bound the midpoint below and the endpoints above, then cancel `2 * m` and `t`.
  have hE : (t : ℝ≥0∞) * E + 2 * m ≤ t * (t * (μ univ + ν univ + 2 + 2 * c)) + 2 * m :=
    calc (t : ℝ≥0∞) * E + 2 * m ≤ t * E + 2 * (klDiv ζ ρ + c * t ^ 2) := by gcongr
      _ = t * E + 2 * klDiv ζ ρ + 2 * c * t ^ 2 := by ring
      _ ≤ t ^ 2 * (μ univ + ν univ) + (m + t ^ 2) + (m + t ^ 2) + 2 * c * t ^ 2 :=
          add_le_add_left ((mul_lintegral_enorm_sub_add_two_mul_klDiv_le t).trans (by gcongr)) _
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right (by simpa using ht) (by simp)).1
    (ENNReal.le_of_add_le_add_right (by finiteness) hE)

/-! ### Subadditivity and joint convexity -/

/-- When `μ ≪ ν ≪ ξ`, the relative entropy `klDiv μ ν` is the `ξ`-integral of the perspective
`(dν/dξ) * klFun ((dμ/dξ) / (dν/dξ))`. -/
private theorem klDiv_eq_lintegral_rnDeriv_mul_klFun_div {ξ : Measure α} [IsFiniteMeasure ξ]
    (hμν : μ ≪ ν) (hνξ : ν ≪ ξ) :
    klDiv μ ν = ∫⁻ x, ν.rnDeriv ξ x *
      ENNReal.ofReal (klFun ((μ.rnDeriv ξ x).toReal / (ν.rnDeriv ξ x).toReal)) ∂ξ := by
  have hμξ : μ ≪ ξ := hμν.trans hνξ
  rw [klDiv_eq_lintegral_klFun_of_ac hμν]
  refine (lintegral_congr_ae ?_).trans (lintegral_rnDeriv_mul hνξ (by fun_prop)).symm
  filter_upwards [Measure.rnDeriv_eq_div hμξ hνξ] with x hx
  rw [hx, ENNReal.toReal_div]

/-- Normalized log-sum inequality for `InformationTheory.klFun`: when `v₁ + v₂ = 1` and
`vᵢ = 0 → uᵢ = 0`, the perspective sum bounds `klFun (u₁ + u₂)`. -/
private theorem klFun_add_le_of_add_eq_one {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hvsum : v₁ + v₂ = 1) (h₁ : v₁ = 0 → u₁ = 0)
    (h₂ : v₂ = 0 → u₂ = 0) :
    klFun (u₁ + u₂) ≤ v₁ * klFun (u₁ / v₁) + v₂ * klFun (u₂ / v₂) := by
  have hmul {u v : ℝ} (h : v = 0 → u = 0) : v * (u / v) = u :=
    (eq_or_ne v 0).elim (fun hv ↦ by simp [hv, h hv]) (mul_div_cancel₀ u)
  conv_lhs => rw [← hmul h₁, ← hmul h₂]
  simpa only [smul_eq_mul] using
    convexOn_klFun.2 (div_nonneg hu₁ hv₁) (div_nonneg hu₂ hv₂) hv₁ hv₂ hvsum

/-- **Subadditivity of relative entropy.** For finite measures `μ₁, μ₂, ν₁, ν₂`, the relative
entropy of `μ₁ + μ₂` against `ν₁ + ν₂` is at most `klDiv μ₁ ν₁ + klDiv μ₂ ν₂`. -/
theorem klDiv_add_le {μ₁ μ₂ ν₁ ν₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    klDiv (μ₁ + μ₂) (ν₁ + ν₂) ≤ klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
  by_cases h₁ : klDiv μ₁ ν₁ = ∞; · simp [h₁]
  by_cases h₂ : klDiv μ₂ ν₂ = ∞; · simp [h₂]
  have hμ₁ν₁ := (klDiv_ne_top_iff.1 h₁).1
  have hμ₂ν₂ := (klDiv_ne_top_iff.1 h₂).1
  set ξ := ν₁ + ν₂
  have hν₁ξ : ν₁ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right ν₂
  have hν₂ξ : ν₂ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' ν₁
  rw [klDiv_eq_lintegral_klFun_of_ac ((hμ₁ν₁.trans hν₁ξ).add_left (hμ₂ν₂.trans hν₂ξ)),
    klDiv_eq_lintegral_rnDeriv_mul_klFun_div hμ₁ν₁ hν₁ξ,
    klDiv_eq_lintegral_rnDeriv_mul_klFun_div hμ₂ν₂ hν₂ξ, ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.rnDeriv_add' μ₁ μ₂ ξ, Measure.rnDeriv_add' ν₁ ν₂ ξ, ξ.rnDeriv_self,
    Measure.ae_toReal_rnDeriv_eq_zero_imp (κ := ξ) hμ₁ν₁,
    Measure.ae_toReal_rnDeriv_eq_zero_imp (κ := ξ) hμ₂ν₂,
    Measure.rnDeriv_lt_top μ₁ ξ, Measure.rnDeriv_lt_top μ₂ ξ,
    Measure.rnDeriv_lt_top ν₁ ξ, Measure.rnDeriv_lt_top ν₂ ξ]
    with x hμadd hνadd hξself hzero₁ hzero₂ hμ₁fin hμ₂fin hν₁fin hν₂fin
  have hvsum : (ν₁.rnDeriv ξ x).toReal + (ν₂.rnDeriv ξ x).toReal = 1 := by
    have h := congrArg ENNReal.toReal (hνadd.symm.trans hξself)
    rwa [Pi.add_apply, ENNReal.toReal_add hν₁fin.ne hν₂fin.ne, ENNReal.toReal_one] at h
  have hconv := klFun_add_le_of_add_eq_one ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hvsum hzero₁ hzero₂
  rw [hμadd, Pi.add_apply, ENNReal.toReal_add hμ₁fin.ne hμ₂fin.ne]
  refine (ENNReal.ofReal_le_ofReal hconv).trans_eq ?_
  have hnn : ∀ μ' ν' : Measure α,
      0 ≤ klFun ((μ'.rnDeriv ξ x).toReal / (ν'.rnDeriv ξ x).toReal) :=
    fun _ _ ↦ klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (hnn μ₁ ν₁))
      (mul_nonneg ENNReal.toReal_nonneg (hnn μ₂ ν₂)),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hν₁fin.ne, ENNReal.ofReal_toReal hν₂fin.ne]

/-- **Joint convexity and sublinearity of relative entropy.** For finite measures `μ₁, μ₂, ν₁, ν₂`
and nonnegative weights `a, b : ℝ≥0`, the relative entropy of `a • μ₁ + b • μ₂` against
`a • ν₁ + b • ν₂` is at most `a * klDiv μ₁ ν₁ + b * klDiv μ₂ ν₂`. -/
theorem klDiv_smul_add_smul_smul_add_smul_le {μ₁ μ₂ ν₁ ν₂ : Measure α} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (a b : ℝ≥0) :
    klDiv (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤ a * klDiv μ₁ ν₁ + b * klDiv μ₂ ν₂ :=
  klDiv_add_le.trans_eq (by rw [klDiv_smul_same, klDiv_smul_same])

end TauCeti
