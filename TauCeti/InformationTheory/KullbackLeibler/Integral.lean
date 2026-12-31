/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.MeasureTheory.Integral.EReal.Log
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Measure.WithDensity.Lintegral
import TauCeti.Probability.ConditionalProbability

/-!
# The Kullback–Leibler integral and its duality with expected logarithms

For measures `P` and `μ`, the integral `klIntegral P μ = ∫ log (dP/dμ) dP` of the log-likelihood
ratio is `⊤` if `P` is not absolutely continuous with respect to `μ` or if the ratio is not
integrable. It has values in `EReal`. For finite measures, Mathlib's divergence
`InformationTheory.klDiv P μ` adds the correction `μ(𝓧) - P(𝓧)`, which makes it nonnegative. The two
are infinite together, and they agree if the masses are equal. If the masses are different and the
integral is finite, they differ, and the integral without correction is the one which is dual to the
expected logarithm: for finite measures,

`klIntegral P μ = sup {∫ log X dP : ∫ X dμ ≤ P(𝓧)}`,

where `X` ranges over the measurable functions with values in `[0, ∞]`. In hypothesis testing with
e-values, `μ` is a law of the null hypothesis, `P` is the alternative, and `X` is a bet against `μ`.

For a finite measure `P` and a set `𝓔` of bets, almost everywhere measurable for `P`, which contains
`1`, suppose that `X ∈ 𝓔` satisfies `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`. Then `X` maximizes the
expected logarithm in `𝓔`, the measure with density `X⁻¹` with respect to `P` minimizes
`klIntegral P` over the measures `μ` such that `∫ Y dμ ≤ P(𝓧)` for every `Y ∈ 𝓔`, and the two values
are equal.

This condition on `X` is sufficient for the duality, and it is weaker than being a numeraire. A
numeraire satisfies the stronger bound `∫ Y / X dP ≤ P(0 < X < ∞)` for every `Y ∈ 𝓔`, and the
reverse information projection is the measure with density `X⁻¹` for a numeraire `X`. The two bounds
are the same if `X` is finite `P`-almost everywhere. If `X` is infinite on a set of positive
measure, both values of the duality are `⊤`, and `X` need not be a numeraire.

## Main definitions

* `MeasureTheory.Measure.klIntegral`: the integral of the log-likelihood ratio, in `EReal`.

## Main statements

* `MeasureTheory.Measure.klIntegral_eq_boltzmannEntropy`: for σ-finite `P` and finite `μ`,
  `klIntegral P μ` is the Boltzmann entropy of `P` relative to `μ`.
* `MeasureTheory.Measure.coe_klDiv_add_measure_univ_eq_klIntegral_add`,
  `MeasureTheory.Measure.klIntegral_eq_klDiv`: comparison with Mathlib's `klDiv`, for finite
  measures.
* `MeasureTheory.Measure.klDiv_lt_klIntegral`: for finite `P`, if `μ(𝓧) < P(𝓧)` and `klIntegral P μ`
  is finite, then `klDiv P μ` is strictly smaller than `klIntegral P μ`.
* `MeasureTheory.Measure.klIntegral_eq_erealIntegral_log_inv_rnDeriv`: for σ-finite `P` and finite
  `μ`, `klIntegral P μ` is the integral of `log (dμ/dP)⁻¹`, with no absolute continuity or
  integrability assumption.
* `MeasureTheory.Measure.klIntegral_withDensity_inv`: for σ-finite `P`, `klIntegral P (X⁻¹ P)` is
  the integral of `log X`, if `X` is almost everywhere measurable for `P` and `X⁻¹` has finite
  integral with respect to `P`.
* `MeasureTheory.Measure.klIntegral_cond_restrict`,
  `MeasureTheory.Measure.klDiv_cond_restrict_lt_klIntegral`: the integral from the conditional law
  `Q[|A]` to the restriction of `Q` to `A` is `-log Q(A)` if `0 < Q(A) < ∞`, and `klDiv` is strictly
  smaller if `0 < Q(A) < 1`.
* `MeasureTheory.Measure.erealIntegral_log_le_klIntegral`: weak duality, for finite `P`, arbitrary
  `μ` and a function which is almost everywhere measurable for `P`.
* `MeasureTheory.Measure.iSup_erealIntegral_log_eq_klIntegral`: the variational formula for finite
  measures `P` and `μ`, with a supremum over measurable functions.
* `MeasureTheory.Measure.mul_log_le_klIntegral`, `MeasureTheory.Measure.klIntegral_nonneg`: lower
  bounds from the masses.
* `TauCeti.isGreatest_erealIntegral_log`, `TauCeti.isLeast_klIntegral`,
  `TauCeti.iSup_erealIntegral_log_eq_iInf_klIntegral`: strong duality for a finite measure `P` and a
  set `𝓔` of functions, almost everywhere measurable for `P`, which contains `1`, if some `X ∈ 𝓔`
  satisfies `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/EValues/RIPr.lean` by Rémy Degenne, declarations `klIntegral`, `klIntegral_eq_klDiv`,
`klIntegral_eq_eintegral_log_inv_rnDeriv`, `maxUtility_eq_klIntegral_ripr`,
`maxUtility_le_klIntegral_of_mem_effectiveSet`, `maxUtility_eq_iInf_klIntegral_effectiveSet` and
`maxUtility_singleton_eq_klDiv`. The statements are given here for sets of functions instead of
e-variables, and for finite measures.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P μ : Measure 𝓧} {X : 𝓧 → ℝ≥0∞}

namespace MeasureTheory.Measure

/-! ### Definition and comparison with the Kullback–Leibler divergence -/

open scoped Classical in
/-- The integral `∫ log (dP/dμ) dP` of the log-likelihood ratio, in `EReal`. It is `⊤` if `P` is not
absolutely continuous with respect to `μ`, or if the log-likelihood ratio is not integrable. Unlike
Mathlib's `klDiv`, it has no correction for the difference of the masses, and it may be negative. -/
noncomputable def klIntegral (P μ : Measure 𝓧) : EReal :=
  if P ≪ μ ∧ Integrable (llr P μ) P then ((∫ x, llr P μ x ∂P : ℝ) : EReal) else ⊤

open scoped Classical in
/-- The defining equation of the Kullback–Leibler integral. -/
theorem klIntegral_def (P μ : Measure 𝓧) :
    klIntegral P μ =
      if P ≪ μ ∧ Integrable (llr P μ) P then ((∫ x, llr P μ x ∂P : ℝ) : EReal) else ⊤ := (rfl)

theorem klIntegral_of_ac_of_integrable (h_ac : P ≪ μ) (h_int : Integrable (llr P μ) P) :
    klIntegral P μ = ((∫ x, llr P μ x ∂P : ℝ) : EReal) := by
  simp [klIntegral, h_ac, h_int]

@[simp]
theorem klIntegral_of_not_ac (h : ¬ P ≪ μ) : klIntegral P μ = ⊤ := by
  simp [klIntegral, h]

@[simp]
theorem klIntegral_of_not_integrable (h : ¬ Integrable (llr P μ) P) : klIntegral P μ = ⊤ := by
  simp [klIntegral, h]

theorem klIntegral_ne_top_iff : klIntegral P μ ≠ ⊤ ↔ P ≪ μ ∧ Integrable (llr P μ) P := by
  by_cases h : P ≪ μ ∧ Integrable (llr P μ) P <;> simp [klIntegral, h]

/-- The Kullback–Leibler integral is infinite exactly when the divergence `klDiv` is. -/
theorem klIntegral_eq_top_iff_klDiv_eq_top : klIntegral P μ = ⊤ ↔ klDiv P μ = ∞ := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, klIntegral_ne_top_iff, klDiv_ne_top_iff]

@[simp]
theorem klIntegral_ne_bot : klIntegral P μ ≠ ⊥ := by
  by_cases h : P ≪ μ ∧ Integrable (llr P μ) P <;> simp [klIntegral, h]

@[simp]
theorem klIntegral_self (P : Measure 𝓧) [SigmaFinite P] : klIntegral P P = 0 := by
  have h := llr_self P
  rw [klIntegral_of_ac_of_integrable .rfl ((integrable_congr h).2 (integrable_zero _ _ _)),
    integral_congr_ae h]
  simp

@[simp]
theorem klIntegral_zero_left (μ : Measure 𝓧) : klIntegral 0 μ = 0 := by
  rw [klIntegral_of_ac_of_integrable (.zero μ) integrable_zero_measure]
  simp

@[simp]
theorem klIntegral_zero_right [NeZero P] : klIntegral P 0 = ⊤ :=
  klIntegral_of_not_ac (Measure.absolutelyContinuous_zero_iff.not.2 (NeZero.ne P))

/-- For σ-finite `P` and finite `μ`, the Kullback–Leibler integral `klIntegral P μ` is the Boltzmann
entropy of `P` relative to `μ`, which is defined by integrals with respect to `μ` instead of `P`. -/
theorem klIntegral_eq_boltzmannEntropy [SigmaFinite P] [IsFiniteMeasure μ] :
    klIntegral P μ = TauCeti.boltzmannEntropy μ P := by
  by_cases h_ac : P ≪ μ
  swap
  · rw [klIntegral_of_not_ac h_ac, TauCeti.boltzmannEntropy_of_not_absolutelyContinuous h_ac]
  have h_eq := TauCeti.boltzmannEntropy_eq_potentialEnergy_llr h_ac
  by_cases h_int : Integrable (llr P μ) P
  · rw [klIntegral_of_ac_of_integrable h_ac h_int, h_eq,
      TauCeti.potentialEnergy_of_integrable h_int]
  · rw [klIntegral_of_not_integrable h_int]
    by_contra h_top
    exact h_int ((TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot
      (stronglyMeasurable_llr P μ).aestronglyMeasurable).2
      ⟨h_eq ▸ Ne.symm h_top, h_eq ▸ TauCeti.boltzmannEntropy_ne_bot⟩)

/-- For finite measures, Mathlib's divergence `klDiv P μ` is the Kullback–Leibler integral corrected
by the masses: `klDiv P μ + P(𝓧) = klIntegral P μ + μ(𝓧)`. -/
theorem coe_klDiv_add_measure_univ_eq_klIntegral_add [IsFiniteMeasure P] [IsFiniteMeasure μ] :
    (klDiv P μ : EReal) + P univ = klIntegral P μ + μ univ := by
  rw [TauCeti.klDiv_eq_boltzmannEntropy_add_sub, ← klIntegral_eq_boltzmannEntropy,
    ← EReal.coe_ennreal_toReal (measure_ne_top P univ), ← measureReal_def, EReal.sub_add_cancel,
    measureReal_def, EReal.coe_ennreal_toReal (measure_ne_top μ univ)]

/-- For finite measures of equal mass, the Kullback–Leibler integral is Mathlib's `klDiv`. -/
theorem klIntegral_eq_klDiv [IsFiniteMeasure P] (h : P univ = μ univ) :
    klIntegral P μ = klDiv P μ := by
  have : IsFiniteMeasure μ := ⟨h ▸ measure_lt_top P univ⟩
  rw [klIntegral_eq_boltzmannEntropy, TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq h]

/-- If `P` is finite, `μ` has a strictly smaller mass and `klIntegral P μ` is finite, then Mathlib's
`klDiv P μ` is strictly smaller than `klIntegral P μ`. -/
theorem klDiv_lt_klIntegral [IsFiniteMeasure P] (h : μ univ < P univ)
    (h_top : klIntegral P μ ≠ ⊤) : (klDiv P μ : EReal) < klIntegral P μ := by
  have : IsFiniteMeasure μ := ⟨h.trans (measure_lt_top P univ)⟩
  have h_eq := coe_klDiv_add_measure_univ_eq_klIntegral_add (P := P) (μ := μ)
  have h_div : (klDiv P μ : EReal) ≠ ⊤ := by
    simpa using klIntegral_eq_top_iff_klDiv_eq_top.not.1 h_top
  -- Otherwise the side of `h_eq` with the smaller mass is strictly smaller.
  by_contra! h_le
  exact (EReal.add_lt_add_of_lt_of_le (EReal.coe_ennreal_lt_coe_ennreal_iff.2 h) h_le
    klIntegral_ne_bot h_div).ne (by rw [add_comm, ← h_eq, add_comm])

/-! ### The integral as an expected logarithm -/

/-- For σ-finite `P` and finite `μ`, the Kullback–Leibler integral `klIntegral P μ` is the extended
integral of `log (dμ/dP)⁻¹` with respect to `P`. No absolute continuity is needed: on the part of
`P` which is singular to `μ`, the density `dμ/dP` vanishes, and the logarithm is `⊤`. -/
theorem klIntegral_eq_erealIntegral_log_inv_rnDeriv [SigmaFinite P] [IsFiniteMeasure μ] :
    klIntegral P μ = erealIntegral P (fun x ↦ ENNReal.log (μ.rnDeriv P x)⁻¹) := by
  have hbot : erealIntegral P (fun x ↦ ENNReal.log (μ.rnDeriv P x)⁻¹) ≠ ⊥ :=
    erealIntegral_log_ne_bot (by simpa using (Measure.lintegral_rnDeriv_lt_top μ P).ne)
  have hmeas : Measurable fun x ↦ ENNReal.log (μ.rnDeriv P x)⁻¹ := by fun_prop
  by_cases h_ac : P ≪ μ
  · have hllr : (fun x ↦ ENNReal.log (μ.rnDeriv P x)⁻¹) =ᵐ[P] fun x ↦ (llr P μ x : EReal) := by
      filter_upwards [TauCeti.llr_ae_eq_neg_log_rnDeriv h_ac,
        toReal_rnDeriv_pos' h_ac] with x hx hpos
      rw [hx, ENNReal.log_inv, ENNReal.log_pos_real' hpos, EReal.coe_neg]
    by_cases h_int : Integrable (llr P μ) P
    · rw [klIntegral_of_ac_of_integrable h_ac h_int, erealIntegral_congr_ae hllr,
        erealIntegral_coe h_int]
    · rw [klIntegral_of_not_integrable h_int]
      by_contra htop
      refine h_int ((integrable_toReal_of_erealIntegral_ne_bot_of_ne_top hmeas.aemeasurable hbot
        (Ne.symm htop)).congr ?_)
      filter_upwards [hllr] with x hx
      rw [hx, EReal.toReal_coe]
  · -- The density `dμ/dP` vanishes on a set of positive measure for `P`.
    have h0 : P {x | ENNReal.log (μ.rnDeriv P x)⁻¹ = ⊤} ≠ 0 := by
      refine fun h ↦ h_ac (absolutelyContinuous_iff_ae_rnDeriv_pos.2 ?_)
      simpa [ae_iff, pos_iff_ne_zero] using h
    rw [klIntegral_of_not_ac h_ac, eq_comm, erealIntegral_eq_top_iff]
    refine ⟨lintegral_eq_top_of_measure_eq_top_ne_zero hmeas.ereal_toENNReal.aemeasurable ?_,
      erealIntegral_eq_bot_iff.not.1 hbot⟩
    simpa only [EReal.toENNReal_eq_top_iff] using h0

/-- Let `P` be σ-finite and let `X` be almost everywhere measurable for `P`. If `X⁻¹` has finite
integral with respect to `P`, then the Kullback–Leibler integral from `P` to the measure with
density `X⁻¹` with respect to `P` is the integral of `log X`. If `X` is a numeraire, this measure is
the reverse information projection of `P`. The function `X` may be infinite on a set of positive
measure: under the hypothesis on `X⁻¹`, both sides are then `⊤`. -/
theorem klIntegral_withDensity_inv [SigmaFinite P] (hX : AEMeasurable X P)
    (hX_inv : ∫⁻ x, (X x)⁻¹ ∂P ≠ ∞) :
    klIntegral P (P.withDensity fun x ↦ (X x)⁻¹) =
      erealIntegral P (fun x ↦ ENNReal.log (X x)) := by
  have := isFiniteMeasure_withDensity hX_inv
  rw [klIntegral_eq_erealIntegral_log_inv_rnDeriv]
  refine erealIntegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ P (f := fun x ↦ (X x)⁻¹) hX.inv] with x hx
  rw [hx, inv_inv]

/-- If `0 < Q(A) < ∞`, the Kullback–Leibler integral from the conditional law `Q[|A]` to the
restriction of `Q` to `A` is `-log Q(A)`. -/
theorem klIntegral_cond_restrict (Q : Measure 𝓧) {A : Set 𝓧} (hA : Q A ≠ 0) (hA_top : Q A ≠ ∞) :
    klIntegral Q[|A] (Q.restrict A) = -ENNReal.log (Q A) := by
  have : IsProbabilityMeasure Q[|A] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hA hA_top
  have hQA : Q.restrict A = Q[|A].withDensity fun _ ↦ ((Q A)⁻¹)⁻¹ := by
    rw [withDensity_const, inv_inv, ProbabilityTheory.measure_smul_cond hA_top]
  rw [hQA, klIntegral_withDensity_inv aemeasurable_const (by simp [hA_top])]
  simp [ENNReal.log_inv]

/-- If `0 < Q(A) < 1`, Mathlib's `klDiv` from the conditional law `Q[|A]` to the restriction of `Q`
to `A` is strictly smaller than `klIntegral`. For a null event, both are `0`. -/
theorem klDiv_cond_restrict_lt_klIntegral (Q : Measure 𝓧) {A : Set 𝓧} (hA : Q A ≠ 0)
    (hA_lt : Q A < 1) :
    (klDiv Q[|A] (Q.restrict A) : EReal) < klIntegral Q[|A] (Q.restrict A) := by
  have hA_top : Q A ≠ ∞ := hA_lt.ne_top
  have : IsProbabilityMeasure Q[|A] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hA hA_top
  exact klDiv_lt_klIntegral (by simpa using hA_lt)
    (by simp [klIntegral_cond_restrict Q hA hA_top, hA])

/-! ### Weak duality and the variational formula -/

/-- **Weak duality.** Let `P` be finite. If `X` is almost everywhere measurable for `P` and has
integral at most `P(𝓧)` with respect to `μ`, then the expected logarithm of `X` under `P` is at most
`klIntegral P μ`. The measure `μ` is arbitrary. -/
theorem erealIntegral_log_le_klIntegral [IsFiniteMeasure P] (hX : AEMeasurable X P)
    (hX_le : ∫⁻ x, X x ∂μ ≤ P univ) :
    erealIntegral P (fun x ↦ ENNReal.log (X x)) ≤ klIntegral P μ := by
  by_cases h : P ≪ μ ∧ Integrable (llr P μ) P
  swap
  · rw [← klIntegral_ne_top_iff, not_ne_iff] at h
    simp [h]
  obtain ⟨h_ac, h_int⟩ := h
  rcases eq_or_ne (erealIntegral P fun x ↦ ENNReal.log (X x)) ⊥ with hbot | hbot
  · simp [hbot]
  have hX_zero : ∀ᵐ x ∂P, X x ≠ 0 := by
    filter_upwards [ae_ne_bot_of_erealIntegral_ne_bot (by fun_prop) hbot] with x hx
    simpa using hx
  -- `P` has a density with respect to `μ`, since `X` is positive and has finite integral.
  have := haveLebesgueDecomposition_of_lintegral_ne_top hX hX_zero
    (ne_top_of_le_ne_top (measure_ne_top P univ) hX_le)
  -- `Z = X / (dP/dμ)` has integral at most `P(𝓧)` with respect to `P`.
  set Z : 𝓧 → ℝ≥0∞ := fun x ↦ X x / P.rnDeriv μ x
  have hZ : AEMeasurable Z P := hX.div (P.measurable_rnDeriv μ).aemeasurable
  have hZ_le : ∫⁻ x, Z x ∂P ≤ P univ := calc
    ∫⁻ x, Z x ∂P = ∫⁻ x, Z x ∂μ.withDensity (P.rnDeriv μ) := by
      rw [Measure.withDensity_rnDeriv_eq P μ h_ac]
    _ ≤ ∫⁻ x, P.rnDeriv μ x * Z x ∂μ :=
      lintegral_withDensity_le_lintegral_mul μ (P.measurable_rnDeriv μ) Z
    _ ≤ ∫⁻ x, X x ∂μ := lintegral_mono fun _ ↦ ENNReal.mul_div_le
    _ ≤ P univ := hX_le
  have hZ_top : ∫⁻ x, Z x ∂P ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top P univ) hZ_le
  have hZ_int : Integrable (fun x ↦ (Z x).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hZ hZ_top
  have hZ_real : ∫ x, ((Z x).toReal - 1) ∂P ≤ 0 := by
    rw [integral_sub hZ_int (integrable_const 1), integral_toReal hZ (ae_lt_top' hZ hZ_top)]
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top P univ) hZ_le
  -- `log X = log (dP/dμ) + log Z ≤ log (dP/dμ) + (Z - 1)`.
  have hlog : (fun x ↦ ENNReal.log (X x)) ≤ᵐ[P]
      fun x ↦ ((llr P μ x + ((Z x).toReal - 1) : ℝ) : EReal) := by
    filter_upwards [hX_zero, Measure.rnDeriv_pos h_ac, h_ac.ae_le (P.rnDeriv_lt_top μ),
      ae_lt_top' hZ hZ_top] with x h0 hd hd_top hZx
    have hX_top : X x ≠ ∞ := fun h ↦ by simp [Z, h, ENNReal.top_div_of_ne_top hd_top.ne] at hZx
    have hle := Real.log_le_mul_sub_log_sub_one (ENNReal.toReal_pos h0 hX_top)
      (inv_pos.2 (ENNReal.toReal_pos hd.ne' hd_top.ne))
    rw [ENNReal.log_pos_real h0 hX_top, EReal.coe_le_coe_iff, llr, ENNReal.toReal_div]
    rw [Real.log_inv, inv_mul_eq_div] at hle
    linarith
  calc erealIntegral P (fun x ↦ ENNReal.log (X x))
    _ ≤ ((∫ x, llr P μ x + ((Z x).toReal - 1) ∂P : ℝ) : EReal) :=
      (erealIntegral_mono_ae hlog).trans_eq
        (erealIntegral_coe (h_int.add (hZ_int.sub (integrable_const 1))))
    _ ≤ klIntegral P μ := by
      rw [klIntegral_of_ac_of_integrable h_ac h_int, EReal.coe_le_coe_iff,
        integral_add (g := fun x ↦ (Z x).toReal - 1) h_int (hZ_int.sub (integrable_const 1))]
      linarith

/-- For σ-finite `P` and finite `μ`, some measurable function `X` with integral at most `P(𝓧)` with
respect to `μ` has expected logarithm `klIntegral P μ` under `P`: the likelihood ratio `(dμ/dP)⁻¹`,
modified to be `0` on a set which is null for `P` and carries the part of `μ` singular to `P`. -/
theorem exists_erealIntegral_log_eq_klIntegral (P μ : Measure 𝓧) [SigmaFinite P]
    [IsFiniteMeasure μ] :
    ∃ X : 𝓧 → ℝ≥0∞, Measurable X ∧ ∫⁻ x, X x ∂μ ≤ P univ ∧
      erealIntegral P (fun x ↦ ENNReal.log (X x)) = klIntegral P μ := by
  obtain ⟨s, hs, hμs, hPs⟩ := μ.mutuallySingular_singularPart P
  have hmeas : Measurable fun x ↦ (μ.rnDeriv P x)⁻¹ := (μ.measurable_rnDeriv P).inv
  have hμ : μ.restrict s = (P.withDensity (μ.rnDeriv P)).restrict s := by
    conv_lhs => rw [μ.haveLebesgueDecomposition_add P]
    rw [Measure.restrict_add, Measure.restrict_eq_zero.2 hμs, zero_add]
  refine ⟨s.indicator fun x ↦ (μ.rnDeriv P x)⁻¹, hmeas.indicator hs, ?_, ?_⟩
  · calc ∫⁻ x, s.indicator (fun x ↦ (μ.rnDeriv P x)⁻¹) x ∂μ
      _ = ∫⁻ x in s, (μ.rnDeriv P x)⁻¹ ∂P.withDensity (μ.rnDeriv P) := by
        rw [lintegral_indicator hs, hμ]
      _ ≤ ∫⁻ x, (μ.rnDeriv P x)⁻¹ ∂P.withDensity (μ.rnDeriv P) := setLIntegral_le_lintegral _ _
      _ ≤ P univ := by
        simpa [withDensity_apply] using
          le_iff.1 (withDensity_inv_same_le (μ.measurable_rnDeriv P).aemeasurable) univ .univ
  · rw [klIntegral_eq_erealIntegral_log_inv_rnDeriv]
    refine erealIntegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPs] with x hx
    rw [indicator_of_mem (not_notMem.1 hx)]

/-- **The variational formula for the Kullback–Leibler integral.** For finite measures `P` and `μ`,
`klIntegral P μ` is the greatest expected logarithm under `P` of a measurable function with values
in `[0, ∞]` whose integral with respect to `μ` is at most `P(𝓧)`. If `P` and `μ` are probability
measures, it is `klDiv P μ` by `MeasureTheory.Measure.klIntegral_eq_klDiv`. -/
theorem iSup_erealIntegral_log_eq_klIntegral (P μ : Measure 𝓧) [IsFiniteMeasure P]
    [IsFiniteMeasure μ] :
    ⨆ (X : 𝓧 → ℝ≥0∞) (_ : Measurable X ∧ ∫⁻ x, X x ∂μ ≤ P univ),
      erealIntegral P (fun x ↦ ENNReal.log (X x)) = klIntegral P μ := by
  refine le_antisymm
    (iSup₂_le fun X hX ↦ erealIntegral_log_le_klIntegral hX.1.aemeasurable hX.2) ?_
  obtain ⟨X, hX, hX_le, h_eq⟩ := exists_erealIntegral_log_eq_klIntegral P μ
  exact h_eq.symm.trans_le (le_iSup₂_of_le X ⟨hX, hX_le⟩ le_rfl)

/-- **The log-sum inequality.** For finite `P`, the Kullback–Leibler integral is at least the value
`P(𝓧) log (P(𝓧) / μ(𝓧))` given by the total masses. -/
theorem mul_log_le_klIntegral (P μ : Measure 𝓧) [IsFiniteMeasure P] :
    (P.real univ : EReal) * ENNReal.log (P univ / μ univ) ≤ klIntegral P μ := by
  rw [← erealIntegral_const]
  refine erealIntegral_log_le_klIntegral (X := fun _ ↦ P univ / μ univ) aemeasurable_const ?_
  rw [lintegral_const, mul_comm]
  exact ENNReal.mul_div_le

/-- For finite `P`, the Kullback–Leibler integral is nonnegative if the mass of `μ` is at most that
of `P`. -/
theorem klIntegral_nonneg [IsFiniteMeasure P] (h : μ univ ≤ P univ) : 0 ≤ klIntegral P μ := by
  simpa using erealIntegral_log_le_klIntegral (P := P) (μ := μ) (X := fun _ ↦ 1)
    aemeasurable_const (by simpa using h)

end MeasureTheory.Measure

/-! ### Strong duality for a set of functions -/

namespace TauCeti

variable {𝓔 : Set (𝓧 → ℝ≥0∞)}

/-- Let `P` be a finite measure and let `𝓔` be a set of functions with values in `[0, ∞]`, almost
everywhere measurable for `P`. If `X ∈ 𝓔` satisfies `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔` and `X⁻¹`
has finite integral with respect to `P`, then `X` has the greatest expected logarithm under `P`
among the elements of `𝓔`. If `𝓔` contains `1`, the hypothesis on `X⁻¹` is a consequence of the
bound for `Y = 1`. -/
theorem isGreatest_erealIntegral_log [IsFiniteMeasure P] (h𝓔 : ∀ Y ∈ 𝓔, AEMeasurable Y P)
    (hX_inv : ∫⁻ x, (X x)⁻¹ ∂P ≠ ∞) (hX : X ∈ 𝓔)
    (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) :
    IsGreatest ((fun Y ↦ erealIntegral P fun x ↦ ENNReal.log (Y x)) '' 𝓔)
      (erealIntegral P fun x ↦ ENNReal.log (X x)) := by
  refine ⟨mem_image_of_mem _ hX, forall_mem_image.2 fun Y hY ↦ ?_⟩
  rw [← Measure.klIntegral_withDensity_inv (h𝓔 X hX) hX_inv]
  exact Measure.erealIntegral_log_le_klIntegral (h𝓔 Y hY)
    ((lintegral_withDensity_inv_le_lintegral_div (h𝓔 X hX) Y).trans (h_num Y hY))

/-- Let `P` be a finite measure and let `𝓔` be a set of functions with values in `[0, ∞]` which
contains `1`. If `X ∈ 𝓔` is almost everywhere measurable for `P` and satisfies `∫ Y / X dP ≤ P(𝓧)`
for every `Y ∈ 𝓔`, then the expected logarithm of `X` under `P` is the least value of `klIntegral P`
over the measures `μ` such that `∫ Y dμ ≤ P(𝓧)` for every `Y ∈ 𝓔`. It is attained at the measure
with density `X⁻¹` with respect to `P` (`MeasureTheory.Measure.klIntegral_withDensity_inv`). The
other elements of `𝓔` need not be measurable. -/
theorem isLeast_klIntegral [IsFiniteMeasure P] (hX_meas : AEMeasurable X P) (h_one : 1 ∈ 𝓔)
    (hX : X ∈ 𝓔) (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) :
    IsLeast (P.klIntegral '' {μ | ∀ Y ∈ 𝓔, ∫⁻ x, Y x ∂μ ≤ P univ})
      (erealIntegral P fun x ↦ ENNReal.log (X x)) := by
  have hX_inv : ∫⁻ x, (X x)⁻¹ ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top P univ) (by simpa using h_num 1 h_one)
  refine ⟨⟨P.withDensity fun x ↦ (X x)⁻¹, fun Y hY ↦
    (lintegral_withDensity_inv_le_lintegral_div hX_meas Y).trans (h_num Y hY),
    Measure.klIntegral_withDensity_inv hX_meas hX_inv⟩,
    forall_mem_image.2 fun μ hμ ↦ ?_⟩
  exact Measure.erealIntegral_log_le_klIntegral hX_meas (hμ X hX)

/-- **Strong duality** between expected logarithms and Kullback–Leibler integrals. Let `P` be a
finite measure and let `𝓔` be a set of functions with values in `[0, ∞]`, almost everywhere
measurable for `P`, which contains `1`, and let `X ∈ 𝓔` satisfy `∫ Y / X dP ≤ P(𝓧)` for every
`Y ∈ 𝓔`. The supremum of the expected logarithms under `P` over `𝓔` is the infimum of `klIntegral P`
over the measures `μ` such that `∫ Y dμ ≤ P(𝓧)` for every `Y ∈ 𝓔`. Both are attained: see
`TauCeti.isGreatest_erealIntegral_log` and `TauCeti.isLeast_klIntegral`. -/
theorem iSup_erealIntegral_log_eq_iInf_klIntegral [IsFiniteMeasure P]
    (h𝓔 : ∀ Y ∈ 𝓔, AEMeasurable Y P) (h_one : 1 ∈ 𝓔) (hX : X ∈ 𝓔)
    (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) :
    ⨆ Y ∈ 𝓔, erealIntegral P (fun x ↦ ENNReal.log (Y x)) =
      ⨅ (μ : Measure 𝓧) (_ : ∀ Y ∈ 𝓔, ∫⁻ x, Y x ∂μ ≤ P univ), P.klIntegral μ := by
  have hX_inv : ∫⁻ x, (X x)⁻¹ ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top P univ) (by simpa using h_num 1 h_one)
  have h_sup := (isGreatest_erealIntegral_log h𝓔 hX_inv hX h_num).isLUB.sSup_eq
  have h_inf := (isLeast_klIntegral (h𝓔 X hX) h_one hX h_num).isGLB.sInf_eq
  rw [sSup_image] at h_sup
  rw [sInf_image] at h_inf
  exact h_sup.trans h_inf.symm

end TauCeti
