/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# The intensity measure of a random measure

A random measure on `X` is a map `N : Ω → Measure X` on a measure space `(Ω, P)`. Its
**intensity** is the mixture `P.bind N`, which gives a measurable set `B` the mean mass `𝔼 N(B)`.

## Main definitions

* `MeasureTheory.Measure.intensity P N`: the intensity measure `P.bind N`.

## Main results

* `AEMeasurable.intensity_apply_eq_zero_iff`: a null-measurable set has zero intensity if and
  only if almost every `N ω` gives it mass `0`.
* `MeasureTheory.Measure.lintegral_intensity`: Campbell's formula
  `∫ f d(intensity) = 𝔼 ∫ f dN`.
* `MeasureTheory.Measure.integrable_intensity_iff`: `f` is integrable against the intensity if and
  only if `𝔼 ∫ ‖f‖ dN` is finite.
* `MeasureTheory.Measure.integral_intensity`: Campbell's formula for Bochner integrals.
* `MeasureTheory.Measure.integral_integral_eq_lintegral_pos_part_sub_lintegral_neg_part`: for real
  `f`, `𝔼 ∫ f dN` is the difference of `𝔼 ∫ f⁺ dN` and `𝔼 ∫ f⁻ dN`.
* `MeasureTheory.Measure.integrable_integral_intensity`: `ω ↦ ∫ f d(N ω)` is integrable for `f`
  integrable against the intensity.
* `MeasureTheory.Measure.intensity_sum_ite_dirac`: the intensity of an enumerated point measure
  `∑_{n < κ} δ_{Y n}` is the sum of the laws of the points on the events `{n < κ}`.
* `MeasureTheory.Measure.exists_partition_intensity_ne_top`: for σ-finite intensity, a countable
  measurable partition of `X` into sets of finite intensity on each of which almost every `N ω`
  is finite.

## References

* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, 2024, Lemma 3.1.1.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N N' : Ω → Measure X}

/-- The **intensity measure** of a random measure `N` on `(Ω, P)`: the mixture `P.bind N`, so
that `intensity P N B = 𝔼 N(B)` for measurable `B` and measurable `N`. -/
def intensity (P : Measure Ω) (N : Ω → Measure X) : Measure X :=
  P.bind N

theorem intensity_def (P : Measure Ω) (N : Ω → Measure X) : intensity P N = P.bind N :=
  (rfl)

/-- The intensity of a measurable set is the mean mass `𝔼 N(B)`. -/
theorem intensity_apply (hN : AEMeasurable N P) {B : Set X} (hB : MeasurableSet B) :
    intensity P N B = ∫⁻ ω, N ω B ∂P :=
  bind_apply hB hN

/-- For an a.e. measurable random measure `N`, a null-measurable set has zero intensity if and only
if almost every `N ω` gives it mass `0`. -/
theorem _root_.AEMeasurable.intensity_apply_eq_zero_iff (hN : AEMeasurable N P) {B : Set X}
    (hB : NullMeasurableSet B (intensity P N)) :
    intensity P N B = 0 ↔ ∀ᵐ ω ∂P, N ω B = 0 := by
  refine ⟨fun h ↦ (ae_ae_of_ae_bind hN (measure_eq_zero_iff_ae_notMem.1 h)).mono
    fun _ ↦ measure_eq_zero_iff_ae_notMem.2, fun h ↦ ?_⟩
  exact (bind_apply₀ hB hN).trans (lintegral_eq_zero_of_ae_eq_zero h)

/-- Finite intensity on a measurable set makes its real mass integrable. -/
theorem _root_.AEMeasurable.integrable_measureReal_of_intensity_ne_top
    (hN : AEMeasurable N P) {B : Set X}
    (hB : MeasurableSet B) (hfin : intensity P N B ≠ ∞) :
    Integrable (fun ω ↦ (N ω B).toReal) P := by
  rw [intensity_apply hN hB] at hfin
  exact integrable_toReal_of_lintegral_ne_top ((measurable_coe hB).comp_aemeasurable hN) hfin

/-- If a measurable set has finite intensity, its real intensity is the mean real mass
`𝔼 N(B)`. -/
theorem _root_.AEMeasurable.toReal_intensity_apply (hN : AEMeasurable N P) {B : Set X}
    (hB : MeasurableSet B) (hfin : intensity P N B ≠ ∞) :
    (intensity P N B).toReal = ∫ ω, (N ω B).toReal ∂P := by
  have hNB := (measurable_coe hB).comp_aemeasurable hN
  rw [intensity_apply hN hB] at hfin
  rw [intensity_def, ← measureReal_def]
  exact bind_apply_real hN hB ((ae_lt_top' hNB hfin).mono fun _ h ↦ h.ne)

/-- **Campbell's formula**: `∫ f d(intensity P N) = 𝔼 ∫ f dN` for `f ≥ 0`, an identity in
`ℝ≥0∞` with no integrability assumption. -/
theorem lintegral_intensity (hN : AEMeasurable N P) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f (intensity P N)) :
    ∫⁻ x, f x ∂intensity P N = ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P :=
  lintegral_bind hN hf

/-- A function is integrable against the intensity of a random measure `N` if and only if the
expected integral `𝔼 ∫ ‖f‖ dN` of its norm is finite. -/
theorem integrable_intensity_iff {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (hN : AEMeasurable N P) {f : X → ε} (hf : AEStronglyMeasurable f (intensity P N)) :
    Integrable f (intensity P N) ↔ ∫⁻ ω, ∫⁻ x, ‖f x‖ₑ ∂N ω ∂P ≠ ∞ := by
  rw [← lintegral_intensity hN hf.eNorm, ← lt_top_iff_ne_top, ← hasFiniteIntegral_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf, h⟩⟩

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Campbell's formula** for Bochner integrals: `∫ f d(intensity P N) = 𝔼 ∫ f dN` for `f`
integrable against the intensity. -/
theorem integral_intensity (hN : AEMeasurable N P) {f : X → E}
    (hf : Integrable f (intensity P N)) :
    ∫ x, f x ∂intensity P N = ∫ ω, ∫ x, f x ∂N ω ∂P :=
  integral_bind hN hf

/-- For `f` integrable against the intensity of a random measure `N`, the integral
`ω ↦ ∫ f d(N ω)` is integrable. -/
theorem integrable_integral_intensity (hN : AEMeasurable N P) {f : X → E}
    (hf : Integrable f (intensity P N)) : Integrable (fun ω ↦ ∫ x, f x ∂N ω) P :=
  integrable_integral_bind hN hf

/-- For a real function `f` integrable against the intensity of a random measure `N`, the expected
integral `𝔼 ∫ f dN` is the difference of the expected integrals of the positive and negative parts
of `f`. -/
theorem integral_integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hN : AEMeasurable N P)
    {f : X → ℝ} (hf : Integrable f (intensity P N)) :
    ∫ ω, ∫ x, f x ∂N ω ∂P =
      (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂N ω ∂P).toReal -
        (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (-f x) ∂N ω ∂P).toReal := by
  rw [← integral_intensity hN hf, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    lintegral_intensity hN hf.aemeasurable.ennreal_ofReal,
    lintegral_intensity (f := fun x ↦ ENNReal.ofReal (-f x)) hN
      hf.aemeasurable.neg.ennreal_ofReal]

end Integral

/-- Almost everywhere equal random measures have the same intensity. -/
theorem intensity_congr (h : N =ᵐ[P] N') : intensity P N = intensity P N' :=
  bind_congr_right h

/-- For σ-finite intensity there is a countable measurable partition of `X` into sets of finite
intensity on each of which almost every `N ω` is finite. -/
theorem exists_partition_intensity_ne_top (hN : AEMeasurable N P)
    [SigmaFinite (intensity P N)] :
    ∃ C : ℕ → Set X, (∀ n, MeasurableSet (C n)) ∧ Pairwise (Disjoint on C) ∧
      ⋃ n, C n = univ ∧ (∀ n, intensity P N (C n) ≠ ∞) ∧ ∀ᵐ ω ∂P, ∀ n, N ω (C n) ≠ ∞ := by
  set C := disjointed (spanningSets (intensity P N))
  have hcm : ∀ n, MeasurableSet (C n) := .disjointed (measurableSet_spanningSets _)
  have hfin (n : ℕ) : intensity P N (C n) ≠ ∞ :=
    ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top _ n)).ne
  exact ⟨C, hcm, disjoint_disjointed _, iUnion_disjointed.trans (iUnion_spanningSets _), hfin,
    (ae_forall_measure_lt_top_of_bind hN fun n ↦ (hfin n).lt_top).mono fun _ h n ↦ (h n).ne⟩

/-- The intensity of an enumerated point measure `∑_{n < κ} δ_{Y n}` is the sum over `n` of the
laws of the points `Y n` on the events `{n < κ}`. In particular it is s-finite whenever `P` is. -/
theorem intensity_sum_ite_dirac {κ : Ω → ℕ∞} {Y : Ω → ℕ → X} (hκ : AEMeasurable κ P)
    (hY : ∀ n, AEMeasurable (fun ω ↦ Y ω n) P) :
    intensity P (fun ω ↦ sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then dirac (Y ω n) else 0) =
      sum fun n : ℕ ↦ (P.restrict {ω | (n : ℕ∞) < κ ω}).map fun ω ↦ Y ω n := by
  have hκn (n : ℕ) : NullMeasurableSet {ω | (n : ℕ∞) < κ ω} P :=
    hκ.nullMeasurableSet_preimage (.of_discrete (s := Ioi (n : ℕ∞)))
  have hterm (n : ℕ) :
      AEMeasurable (fun ω ↦ if (n : ℕ∞) < κ ω then dirac (Y ω n) else 0) P := by
    have hm : Measurable fun p : ℕ∞ × X ↦ if (n : ℕ∞) < p.1 then dirac p.2 else 0 :=
      Measurable.ite (measurable_fst (.of_discrete (s := Ioi (n : ℕ∞))))
        (measurable_dirac.comp measurable_snd) measurable_const
    exact hm.comp_aemeasurable (hκ.prodMk (hY n))
  have hN := measurable_sum.comp_aemeasurable (AEMeasurable.of_eval hterm)
  simp only [Function.comp_def] at hN
  ext B hB
  rw [intensity_apply hN hB, Measure.sum_apply _ hB]
  simp only [Measure.sum_apply _ hB]
  rw [lintegral_tsum]
  swap
  · exact fun n ↦ (measurable_coe hB).comp_aemeasurable (hterm n)
  refine tsum_congr fun n ↦ ?_
  rw [map_apply_of_aemeasurable (hY n).restrict hB, restrict_apply₀' (hκn n),
    ← lintegral_indicator_one₀ (((hY n).nullMeasurableSet_preimage hB).inter (hκn n))]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hn : (n : ℕ∞) < κ ω <;> by_cases hYB : Y ω n ∈ B <;>
    simp [hn, hYB, indicator, dirac_apply' _ hB]

end MeasureTheory.Measure
