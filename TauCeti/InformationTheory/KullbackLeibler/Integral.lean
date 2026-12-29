/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.MeasureTheory.Integral.EReal.Log
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio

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

For a set `𝓔` of bets which contains `1` and a finite measure `P`, suppose that `X ∈ 𝓔` satisfies
`∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`. Then `X` maximizes the expected logarithm in `𝓔`, the
measure with density `X⁻¹` with respect to `P` minimizes `klIntegral P` over the measures `μ` such
that `∫ Y dμ ≤ P(𝓧)` for every `Y ∈ 𝓔`, and the two values are equal.

This condition on `X` is sufficient for the duality, and it is weaker than being a numeraire. A
numeraire satisfies the stronger bound `∫ Y / X dP ≤ P(0 < X < ∞)` for every `Y ∈ 𝓔`, and the
reverse information projection is the measure with density `X⁻¹` for a numeraire `X`. The two bounds
are the same if `X` is finite `P`-almost everywhere. If `X` is infinite on a set of positive
measure, both values of the duality are `⊤`, and `X` need not be a numeraire.

## Main definitions

* `TauCeti.klIntegral`: the integral of the log-likelihood ratio, in `EReal`.

## Main statements

* `TauCeti.coe_klDiv_add_measure_univ_eq_klIntegral_add`, `TauCeti.klIntegral_eq_klDiv`: comparison
  with Mathlib's `klDiv`.
* `TauCeti.klIntegral_eq_erealIntegral_log_inv_rnDeriv`: `klIntegral P μ` is the integral of
  `log (dμ/dP)⁻¹`, with no absolute continuity or integrability assumption.
* `TauCeti.klIntegral_withDensity_inv`: `klIntegral P (X⁻¹ P)` is the integral of `log X`.
* `TauCeti.erealIntegral_log_le_klIntegral`: weak duality.
* `TauCeti.iSup_erealIntegral_log_eq_klIntegral`: the variational formula for one measure `μ`.
* `TauCeti.mul_log_le_klIntegral`, `TauCeti.klIntegral_nonneg`: lower bounds from the masses.
* `TauCeti.isGreatest_erealIntegral_log`, `TauCeti.isLeast_klIntegral`,
  `TauCeti.iSup_erealIntegral_log_eq_iInf_klIntegral`: strong duality for a set `𝓔` of functions,
  if some `X ∈ 𝓔` satisfies `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`.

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
open scoped ENNReal

namespace TauCeti

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P μ : Measure 𝓧} {X : 𝓧 → ℝ≥0∞}
  {𝓔 : Set (𝓧 → ℝ≥0∞)}

/-! ### Definition and comparison with the Kullback–Leibler divergence -/

open scoped Classical in
/-- The integral `∫ log (dP/dμ) dP` of the log-likelihood ratio, in `EReal`. It is `⊤` if `P` is not
absolutely continuous with respect to `μ`, or if the log-likelihood ratio is not integrable. Unlike
Mathlib's `klDiv`, it has no correction for the difference of the masses, and it may be negative. -/
noncomputable def klIntegral (P μ : Measure 𝓧) : EReal :=
  if P ≪ μ ∧ Integrable (llr P μ) P then ((∫ x, llr P μ x ∂P : ℝ) : EReal) else ⊤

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
theorem klIntegral_eq_top_iff : klIntegral P μ = ⊤ ↔ klDiv P μ = ∞ := by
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

/-- Mathlib's divergence `klDiv P μ` is the Kullback–Leibler integral corrected by the masses:
`klDiv P μ + P(𝓧) = klIntegral P μ + μ(𝓧)`. -/
theorem coe_klDiv_add_measure_univ_eq_klIntegral_add [IsFiniteMeasure P] [IsFiniteMeasure μ] :
    (klDiv P μ : EReal) + P univ = klIntegral P μ + μ univ := by
  by_cases h : P ≪ μ ∧ Integrable (llr P μ) P
  · rw [← EReal.coe_ennreal_toReal (klDiv_ne_top h.1 h.2),
      ← EReal.coe_ennreal_toReal (measure_ne_top P univ),
      ← EReal.coe_ennreal_toReal (measure_ne_top μ univ), toReal_klDiv h.1 h.2,
      klIntegral_of_ac_of_integrable h.1 h.2, ← EReal.coe_add, ← EReal.coe_add]
    simp [measureReal_def]
  · have hP : (P univ : EReal) ≠ ⊥ := EReal.coe_ennreal_ne_bot _
    have hμ : (μ univ : EReal) ≠ ⊥ := EReal.coe_ennreal_ne_bot _
    rw [← klIntegral_ne_top_iff, not_ne_iff] at h
    rw [h, klIntegral_eq_top_iff.1 h, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot hP,
      EReal.top_add_of_ne_bot hμ]

/-- For finite measures of equal mass, the Kullback–Leibler integral is Mathlib's `klDiv`. -/
theorem klIntegral_eq_klDiv [IsFiniteMeasure P] (h : P univ = μ univ) :
    klIntegral P μ = klDiv P μ := by
  have : IsFiniteMeasure μ := ⟨h ▸ measure_lt_top P univ⟩
  have key := coe_klDiv_add_measure_univ_eq_klIntegral_add (P := P) (μ := μ)
  rw [← h, ← EReal.coe_ennreal_toReal (measure_ne_top P univ)] at key
  simpa [EReal.add_sub_cancel_right] using congrArg (· - ((P univ).toReal : EReal)) key.symm

/-! ### The integral as an expected logarithm -/

/-- For finite `μ`, the Kullback–Leibler integral `klIntegral P μ` is the extended integral of
`log (dμ/dP)⁻¹` with respect to `P`. No absolute continuity is needed: on the part of `P` which is
singular to `μ`, the density `dμ/dP` vanishes, and the logarithm is `⊤`. -/
theorem klIntegral_eq_erealIntegral_log_inv_rnDeriv [SigmaFinite P] [IsFiniteMeasure μ] :
    klIntegral P μ = erealIntegral P (fun x ↦ ENNReal.log (μ.rnDeriv P x)⁻¹) := by
  have hbot : erealIntegral P (fun x ↦ ENNReal.log (μ.rnDeriv P x)⁻¹) ≠ ⊥ :=
    erealIntegral_log_ne_bot (by simpa using (Measure.lintegral_rnDeriv_lt_top μ P).ne)
  have hmeas : Measurable fun x ↦ ENNReal.log (μ.rnDeriv P x)⁻¹ := by fun_prop
  by_cases h_ac : P ≪ μ
  · have hllr : (fun x ↦ ENNReal.log (μ.rnDeriv P x)⁻¹) =ᵐ[P] fun x ↦ (llr P μ x : EReal) := by
      filter_upwards [llr_ae_eq_neg_log_rnDeriv h_ac, Measure.rnDeriv_pos' h_ac,
        μ.rnDeriv_ne_top P] with x hx hpos htop
      rw [hx, ENNReal.log_inv, ENNReal.log_pos_real hpos.ne' htop, EReal.coe_neg]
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
      refine fun h ↦ h_ac ((withDensity_absolutelyContinuous'
        (μ.measurable_rnDeriv P).aemeasurable ?_).trans
        (Measure.withDensity_rnDeriv_le μ P).absolutelyContinuous)
      simpa [ae_iff] using h
    rw [klIntegral_of_not_ac h_ac, eq_comm, erealIntegral_eq_top_iff]
    refine ⟨lintegral_eq_top_of_measure_eq_top_ne_zero hmeas.ereal_toENNReal.aemeasurable ?_,
      erealIntegral_eq_bot_iff.not.1 hbot⟩
    simpa only [EReal.toENNReal_eq_top_iff] using h0

/-- The Kullback–Leibler integral from `P` to the measure with density `X⁻¹` with respect to `P` is
the integral of `log X`. If `X` is a numeraire, this measure is the reverse information projection
of `P`. The function `X` may be infinite on a set of positive measure, and both sides are then
`⊤`. -/
theorem klIntegral_withDensity_inv [SigmaFinite P] (hX : AEMeasurable X P)
    (hX_inv : ∫⁻ x, (X x)⁻¹ ∂P ≠ ∞) :
    klIntegral P (P.withDensity fun x ↦ (X x)⁻¹) =
      erealIntegral P (fun x ↦ ENNReal.log (X x)) := by
  have := isFiniteMeasure_withDensity hX_inv
  rw [klIntegral_eq_erealIntegral_log_inv_rnDeriv]
  refine erealIntegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ P (f := fun x ↦ (X x)⁻¹) hX.inv] with x hx
  rw [hx, inv_inv]

/-! ### Weak duality and the variational formula -/

/-- **Weak duality.** If `X` has integral at most `P(𝓧)` with respect to `μ`, then the expected
logarithm of `X` under `P` is at most `klIntegral P μ`. -/
theorem erealIntegral_log_le_klIntegral [IsFiniteMeasure P] [SigmaFinite μ]
    (hX : AEMeasurable X μ) (hX_le : ∫⁻ x, X x ∂μ ≤ P univ) :
    erealIntegral P (fun x ↦ ENNReal.log (X x)) ≤ klIntegral P μ := by
  by_cases h : P ≪ μ ∧ Integrable (llr P μ) P
  swap
  · rw [← klIntegral_ne_top_iff, not_ne_iff] at h
    simp [h]
  obtain ⟨h_ac, h_int⟩ := h
  have hXP : AEMeasurable X P := hX.mono_ac h_ac
  -- `Z = dμ/dP * X` has integral at most `P(𝓧)` with respect to `P`.
  set Z : 𝓧 → ℝ≥0∞ := fun x ↦ μ.rnDeriv P x * X x
  have hZ : AEMeasurable Z P := (μ.measurable_rnDeriv P).aemeasurable.mul hXP
  have hZ_le : ∫⁻ x, Z x ∂P ≤ P univ := calc
    ∫⁻ x, Z x ∂P = ∫⁻ x, X x ∂P.withDensity (μ.rnDeriv P) :=
      (lintegral_withDensity_eq_lintegral_mul₀ (μ.measurable_rnDeriv P).aemeasurable hXP).symm
    _ ≤ ∫⁻ x, X x ∂μ := lintegral_mono' (Measure.withDensity_rnDeriv_le μ P) le_rfl
    _ ≤ P univ := hX_le
  have hZ_top : ∫⁻ x, Z x ∂P ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top P univ) hZ_le
  have hZ_int : Integrable (fun x ↦ (Z x).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hZ hZ_top
  have hZ_real : ∫ x, (Z x).toReal ∂P ≤ P.real univ := by
    rw [integral_toReal hZ (ae_lt_top' hZ hZ_top)]
    exact ENNReal.toReal_mono (measure_ne_top P univ) hZ_le
  -- `log X = log (dP/dμ) + log Z ≤ log (dP/dμ) + (Z - 1)`.
  have hlog : (fun x ↦ ENNReal.log (X x)) ≤ᵐ[P]
      fun x ↦ ((llr P μ x + ((Z x).toReal - 1) : ℝ) : EReal) := by
    filter_upwards [llr_ae_eq_neg_log_rnDeriv h_ac, Measure.rnDeriv_pos' h_ac,
      μ.rnDeriv_ne_top P, ae_lt_top' hZ hZ_top] with x hx hpos htop hZx
    rcases eq_or_ne (X x) 0 with h0 | h0
    · simp [h0]
    have hX_top : X x ≠ ∞ := fun h ↦ by simp [Z, h, ENNReal.mul_top hpos.ne'] at hZx
    have hd : 0 < (μ.rnDeriv P x).toReal := ENNReal.toReal_pos hpos.ne' htop
    have hXpos : 0 < (X x).toReal := ENNReal.toReal_pos h0 hX_top
    have hle := Real.log_le_sub_one_of_pos (mul_pos hd hXpos)
    rw [Real.log_mul hd.ne' hXpos.ne'] at hle
    rw [ENNReal.log_pos_real h0 hX_top, EReal.coe_le_coe_iff, hx, ENNReal.toReal_mul]
    linarith
  calc erealIntegral P (fun x ↦ ENNReal.log (X x))
    _ ≤ ((∫ x, llr P μ x + ((Z x).toReal - 1) ∂P : ℝ) : EReal) :=
      (erealIntegral_mono_ae hlog).trans_eq
        (erealIntegral_coe (h_int.add (hZ_int.sub (integrable_const 1))))
    _ ≤ klIntegral P μ := by
      have hsub : ∫ x, ((Z x).toReal - 1) ∂P = ∫ x, (Z x).toReal ∂P - P.real univ := by
        simp [integral_sub hZ_int (integrable_const 1)]
      rw [klIntegral_of_ac_of_integrable h_ac h_int, EReal.coe_le_coe_iff,
        integral_add (g := fun x ↦ (Z x).toReal - 1) h_int (hZ_int.sub (integrable_const 1)), hsub]
      linarith

/-- Weak duality is an equality for some function `X`: the likelihood ratio `(dμ/dP)⁻¹`, modified to
be `0` on a set which is null for `P` and carries the part of `μ` singular to `P`. -/
theorem exists_erealIntegral_log_eq_klIntegral (P μ : Measure 𝓧) [SigmaFinite P]
    [IsFiniteMeasure μ] :
    ∃ X : 𝓧 → ℝ≥0∞, Measurable X ∧ ∫⁻ x, X x ∂μ ≤ P univ ∧
      erealIntegral P (fun x ↦ ENNReal.log (X x)) = klIntegral P μ := by
  obtain ⟨s, hs, hμs, hPs⟩ := μ.mutuallySingular_singularPart P
  have hmeas : Measurable fun x ↦ (μ.rnDeriv P x)⁻¹ := (μ.measurable_rnDeriv P).inv
  refine ⟨s.indicator fun x ↦ (μ.rnDeriv P x)⁻¹, hmeas.indicator hs, ?_, ?_⟩
  · calc ∫⁻ x, s.indicator (fun x ↦ (μ.rnDeriv P x)⁻¹) x ∂μ
      _ = ∫⁻ x in s, (μ.rnDeriv P x)⁻¹ ∂P.withDensity (μ.rnDeriv P) := by
        nth_rw 1 [lintegral_indicator hs, μ.haveLebesgueDecomposition_add P]
        rw [Measure.restrict_add, Measure.restrict_eq_zero.2 hμs, zero_add]
      _ ≤ ∫⁻ x, (μ.rnDeriv P x)⁻¹ ∂P.withDensity (μ.rnDeriv P) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, μ.rnDeriv P x * (μ.rnDeriv P x)⁻¹ ∂P :=
        lintegral_withDensity_eq_lintegral_mul _ (μ.measurable_rnDeriv P) hmeas
      _ ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun x ↦ ENNReal.mul_inv_le_one _
      _ = P univ := lintegral_one
  · rw [klIntegral_eq_erealIntegral_log_inv_rnDeriv]
    refine erealIntegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPs] with x hx
    rw [indicator_of_mem (not_notMem.1 hx)]

/-- **The variational formula for the Kullback–Leibler integral.** For finite measures `P` and `μ`,
`klIntegral P μ` is the greatest expected logarithm under `P` of a function with values in `[0, ∞]`
whose integral with respect to `μ` is at most `P(𝓧)`. If `P` and `μ` are probability measures, it is
`klDiv P μ` by `TauCeti.klIntegral_eq_klDiv`. -/
theorem iSup_erealIntegral_log_eq_klIntegral (P μ : Measure 𝓧) [IsFiniteMeasure P]
    [IsFiniteMeasure μ] :
    ⨆ (X : 𝓧 → ℝ≥0∞) (_ : Measurable X ∧ ∫⁻ x, X x ∂μ ≤ P univ),
      erealIntegral P (fun x ↦ ENNReal.log (X x)) = klIntegral P μ := by
  refine le_antisymm
    (iSup₂_le fun X hX ↦ erealIntegral_log_le_klIntegral hX.1.aemeasurable hX.2) ?_
  obtain ⟨X, hX, hX_le, h_eq⟩ := exists_erealIntegral_log_eq_klIntegral P μ
  exact h_eq.symm.trans_le (le_iSup₂_of_le X ⟨hX, hX_le⟩ le_rfl)

/-- **The log-sum inequality.** The Kullback–Leibler integral is at least the value
`P(𝓧) log (P(𝓧) / μ(𝓧))` given by the total masses. -/
theorem mul_log_le_klIntegral (P μ : Measure 𝓧) [IsFiniteMeasure P] [SigmaFinite μ] :
    (P.real univ : EReal) * ENNReal.log (P univ / μ univ) ≤ klIntegral P μ := by
  rw [← erealIntegral_const]
  refine erealIntegral_log_le_klIntegral (X := fun _ ↦ P univ / μ univ) aemeasurable_const ?_
  rw [lintegral_const, mul_comm]
  exact ENNReal.mul_div_le

/-- The Kullback–Leibler integral is nonnegative if the mass of `μ` is at most that of `P`. -/
theorem klIntegral_nonneg [IsFiniteMeasure P] (h : μ univ ≤ P univ) : 0 ≤ klIntegral P μ := by
  have : IsFiniteMeasure μ := ⟨h.trans_lt (measure_lt_top P univ)⟩
  simpa using erealIntegral_log_le_klIntegral (P := P) (μ := μ) (X := fun _ ↦ 1)
    aemeasurable_const (by simpa using h)

/-! ### Strong duality for a set of functions -/

/-- If `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`, then `X⁻¹` has finite integral, since the constant `1`
is in `𝓔`. -/
private theorem lintegral_inv_ne_top [IsFiniteMeasure P] (h_one : 1 ∈ 𝓔)
    (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) : ∫⁻ x, (X x)⁻¹ ∂P ≠ ∞ :=
  ne_top_of_le_ne_top (measure_ne_top P univ) (by simpa using h_num 1 h_one)

/-- The measure with density `X⁻¹` with respect to `P` satisfies the constraints of the dual
problem. -/
private theorem lintegral_withDensity_inv_le (h𝓔 : ∀ Y ∈ 𝓔, Measurable Y) (hX : X ∈ 𝓔)
    (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) {Y : 𝓧 → ℝ≥0∞} (hY : Y ∈ 𝓔) :
    ∫⁻ x, Y x ∂P.withDensity (fun x ↦ (X x)⁻¹) ≤ P univ := by
  refine le_of_eq_of_le ?_ (h_num Y hY)
  refine (lintegral_withDensity_eq_lintegral_mul P (h𝓔 X hX).inv (h𝓔 Y hY)).trans ?_
  simp [ENNReal.div_eq_inv_mul]

/-- Let `𝓔` be a set of measurable functions with values in `[0, ∞]` which contains `1`. If `X ∈ 𝓔`
satisfies `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`, then `X` has the greatest expected logarithm under
`P` among the elements of `𝓔`. -/
theorem isGreatest_erealIntegral_log [IsFiniteMeasure P] (h𝓔 : ∀ Y ∈ 𝓔, Measurable Y)
    (h_one : 1 ∈ 𝓔) (hX : X ∈ 𝓔) (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) :
    IsGreatest ((fun Y ↦ erealIntegral P fun x ↦ ENNReal.log (Y x)) '' 𝓔)
      (erealIntegral P fun x ↦ ENNReal.log (X x)) := by
  have hX_inv := lintegral_inv_ne_top h_one h_num
  have := isFiniteMeasure_withDensity hX_inv
  refine ⟨mem_image_of_mem _ hX, forall_mem_image.2 fun Y hY ↦ ?_⟩
  rw [← klIntegral_withDensity_inv (h𝓔 X hX).aemeasurable hX_inv]
  exact erealIntegral_log_le_klIntegral (h𝓔 Y hY).aemeasurable
    (lintegral_withDensity_inv_le h𝓔 hX h_num hY)

/-- Let `𝓔` be a set of measurable functions with values in `[0, ∞]` which contains `1`. If `X ∈ 𝓔`
satisfies `∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`, then the expected logarithm of `X` under `P` is the
least value of `klIntegral P` over the measures `μ` such that `∫ Y dμ ≤ P(𝓧)` for every `Y ∈ 𝓔`. It
is attained at the measure with density `X⁻¹` with respect to `P`
(`TauCeti.klIntegral_withDensity_inv`). -/
theorem isLeast_klIntegral [IsFiniteMeasure P] (h𝓔 : ∀ Y ∈ 𝓔, Measurable Y)
    (h_one : 1 ∈ 𝓔) (hX : X ∈ 𝓔) (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) :
    IsLeast (klIntegral P '' {μ | ∀ Y ∈ 𝓔, ∫⁻ x, Y x ∂μ ≤ P univ})
      (erealIntegral P fun x ↦ ENNReal.log (X x)) := by
  refine ⟨⟨P.withDensity fun x ↦ (X x)⁻¹, fun Y ↦ lintegral_withDensity_inv_le h𝓔 hX h_num,
    klIntegral_withDensity_inv (h𝓔 X hX).aemeasurable (lintegral_inv_ne_top h_one h_num)⟩,
    forall_mem_image.2 fun μ hμ ↦ ?_⟩
  have : IsFiniteMeasure μ :=
    ⟨(by simpa using hμ 1 h_one : μ univ ≤ P univ).trans_lt (measure_lt_top P univ)⟩
  exact erealIntegral_log_le_klIntegral (h𝓔 X hX).aemeasurable (hμ X hX)

/-- **Strong duality** between expected logarithms and Kullback–Leibler integrals. Let `𝓔` be a set
of measurable functions with values in `[0, ∞]` which contains `1`, and let `X ∈ 𝓔` satisfy
`∫ Y / X dP ≤ P(𝓧)` for every `Y ∈ 𝓔`. The supremum of the expected logarithms under `P` over `𝓔` is
the infimum of `klIntegral P` over the measures `μ` such that `∫ Y dμ ≤ P(𝓧)` for every `Y ∈ 𝓔`.
Both are attained: see `TauCeti.isGreatest_erealIntegral_log` and `TauCeti.isLeast_klIntegral`. -/
theorem iSup_erealIntegral_log_eq_iInf_klIntegral [IsFiniteMeasure P]
    (h𝓔 : ∀ Y ∈ 𝓔, Measurable Y) (h_one : 1 ∈ 𝓔) (hX : X ∈ 𝓔)
    (h_num : ∀ Y ∈ 𝓔, ∫⁻ x, Y x / X x ∂P ≤ P univ) :
    ⨆ Y ∈ 𝓔, erealIntegral P (fun x ↦ ENNReal.log (Y x)) =
      ⨅ (μ : Measure 𝓧) (_ : ∀ Y ∈ 𝓔, ∫⁻ x, Y x ∂μ ≤ P univ), klIntegral P μ := by
  have h_sup := (isGreatest_erealIntegral_log h𝓔 h_one hX h_num).isLUB.sSup_eq
  have h_inf := (isLeast_klIntegral h𝓔 h_one hX h_num).isGLB.sInf_eq
  rw [sSup_image] at h_sup
  rw [sInf_image] at h_inf
  exact h_sup.trans h_inf.symm

end TauCeti
