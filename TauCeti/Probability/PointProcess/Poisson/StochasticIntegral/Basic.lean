/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.PointProcess.Poisson.StochasticIntegral.Elementary
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Martingale.Uniform.Limit

/-!
# The compensated integral against a Poisson random measure

Let `N` be a Poisson random measure on `ℝ≥0 × E` of intensity `ds ⊗ ν` relative to a filtration `ℱ`,
with `ν` σ-finite. A process `I` is a compensated integral of a predictable field `g` against `N` if
almost every path of `I` is càdlàg and, at every time `t`, some elementary fields converge to `g` on
`(0, t] × E` in energy, in probability, while their compensated sums at `t` converge to `I t` in
probability.

If `g` has finite mean energy `E ∫_{(0, t] × E} g² ds dν` for every `t`, it has a compensated
integral which is a square-integrable martingale and whose second moment at `t` is this energy. The
integral `∫ g dN` need not converge: the points of `N` may accumulate, and only the centring makes
the limit exist. Neither completeness nor right-continuity of the filtration is assumed.

The construction is the one of the Itô integral against Brownian motion
(`TauCeti.Probability.IsItoIntegral`) and of the Walsh integral against white noise
(`TauCeti.IsWalshIntegral`), with càdlàg instead of continuous paths.

## Main definitions

* `TauCeti.Probability.IsCompensatedPoissonIntegral ℱ P N ν g I`: the process `I` is a compensated
  integral of the field `g` against `N`.

## Main results

* `IsPoissonRandomMeasure.isCompensatedPoissonIntegral_compensatedSum`: the compensated sum of an
  elementary field is a compensated integral of it.
* `IsFilteredPoissonRandomMeasure.exists_isCompensatedPoissonIntegral_of_lintegral_lt_top`:
  a predictable field of finite mean energy has a compensated integral which is a martingale and
  satisfies the isometry.

## References

* J. Poisat, *Lecture notes on jump processes*, §5.1, Propositions 5.1 and 5.2.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} {f g : ℝ≥0 → E → Ω → ℝ}
  {I J : ℝ≥0 → Ω → ℝ}

/-- `I` is a **compensated integral** of the random field `g` against the random measure `N`, whose
compensator is `ds ⊗ ν`: the field `g` is predictable, almost every path of `I` is càdlàg, and at
every time `t` some elementary fields converge to `g` on `(0, t] × E` in energy, in probability,
while their compensated sums at `t` converge to `I t` in probability. -/
structure IsCompensatedPoissonIntegral (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (I : ℝ≥0 → Ω → ℝ) :
    Prop where
  /-- The integrand is predictable. -/
  isPredictableField : IsPredictableField ℱ g
  /-- Almost every path of the integral is càdlàg. -/
  ae_isCadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ I t ω
  /-- At each time, elementary fields converge to the integrand in energy, in probability, and their
  compensated sums converge to the integral in probability. -/
  exists_approx : ∀ t : ℝ≥0, ∃ K : ℕ → ℝ≥0 → E → Ω → ℝ, (∀ k, K k ∈ elementaryField ℱ ν) ∧
    TendstoInFieldEnergy P ν t K atTop g ∧
    TendstoInMeasure P (fun k ↦ compensatedSum N ν (K k) t) atTop (I t)

/-- A compensated integral may be replaced by an indistinguishable process. -/
theorem IsCompensatedPoissonIntegral.congr (hI : IsCompensatedPoissonIntegral ℱ P N ν g I)
    (hIJ : ∀ᵐ ω ∂P, ∀ t, I t ω = J t ω) : IsCompensatedPoissonIntegral ℱ P N ν g J where
  isPredictableField := hI.isPredictableField
  ae_isCadlag := by
    filter_upwards [hI.ae_isCadlag, hIJ] with ω hω h
    simpa only [h] using hω
  exists_approx t := by
    obtain ⟨K, hK, hKg, hKI⟩ := hI.exists_approx t
    exact ⟨K, hK, hKg, hKI.congr_right (hIJ.mono fun ω h ↦ h t)⟩

/-- The compensated sum of an elementary field is a compensated integral of it. -/
theorem IsPoissonRandomMeasure.isCompensatedPoissonIntegral_compensatedSum [SFinite ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hg : g ∈ elementaryField ℱ ν) :
    IsCompensatedPoissonIntegral ℱ P N ν g (compensatedSum N ν g) where
  isPredictableField := elementaryField.isPredictableField hg
  ae_isCadlag := hN.ae_isCadlag_compensatedSum hg
  exists_approx _ := ⟨fun _ ↦ g, fun _ ↦ hg, tendstoInFieldEnergy_const g, tendstoInMeasure_const _⟩

namespace IsFilteredPoissonRandomMeasure

/-- The distance in `L²(P)` of the compensated sums of two elementary fields is at most the sum of
the distances of the fields to a third field in `L²((0, T] × Ω × E)`. -/
private theorem eLpNorm_compensatedSum_sub_le [SFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) {f' : ℝ≥0 → E → Ω → ℝ}
    (hf : f ∈ elementaryField ℱ ν) (hf' : f' ∈ elementaryField ℱ ν) (g : ℝ≥0 → E → Ω → ℝ)
    (T : ℝ≥0) :
    eLpNorm (compensatedSum N ν f T - compensatedSum N ν f' T) 2 P ≤
      eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ (f - g) z.1.1 z.2 z.1.2) 2
        (((timeMeasure T).prod P).prod ν) +
      eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ (f' - g) z.1.1 z.2 z.1.2) 2
        (((timeMeasure T).prod P).prod ν) := by
  have hsub : compensatedSum N ν f T - compensatedSum N ν f' T =ᵐ[P]
      compensatedSum N ν (f - f') T :=
    (hN.isPoissonRandomMeasure.ae_forall_compensatedSum_sub hf hf').mono fun ω hω ↦ (hω T).symm
  rw [eLpNorm_congr_ae hsub, hN.eLpNorm_compensatedSum (sub_mem hf hf'),
    ← sub_sub_sub_cancel_right f f' g]
  exact eLpNorm_sub_le one_le_two

/-- The compensated sums of elementary fields that converge in mean energy up to every horizon
converge, in `L²(P)` at each time, to a martingale with almost surely càdlàg paths. -/
private theorem exists_martingale_tendsto_eLpNorm_compensatedSum_sub [SFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) (hg : IsPredictableField ℱ g)
    {K : ℕ → ℝ≥0 → E → Ω → ℝ} (hK : ∀ n, K n ∈ elementaryField ℱ ν)
    (hKg : ∀ T, Tendsto (fun n ↦ ∫⁻ ω, ν.fieldEnergy (K n - g) T ω ∂P) atTop (𝓝 0)) :
    ∃ I : ℝ≥0 → Ω → ℝ, Martingale I ℱ P ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ I t ω) ∧
      ∀ T, MemLp (I T) 2 P ∧
        Tendsto (fun n ↦ eLpNorm (compensatedSum N ν (K n) T - I T) 2 P) atTop (𝓝 0) := by
  have := hN.isProbabilityMeasure
  choose M hM hMK using fun n ↦ hN.exists_martingale_indist_compensatedSum (hK n)
  have hMT (n : ℕ) (T : ℝ≥0) : M n T =ᵐ[P] compensatedSum N ν (K n) T :=
    (hMK n).mono fun ω h ↦ h T
  have hmem (n : ℕ) (T : ℝ≥0) : MemLp (M n T) 2 P :=
    (hN.memLp_two_compensatedSum (hK n) T).ae_eq (hMT n T).symm
  have hcad (n : ℕ) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M n t ω := by
    filter_upwards [hMK n, hN.isPoissonRandomMeasure.ae_isCadlag_compensatedSum (hK n)]
      with ω h hω
    simpa only [h] using hω
  have hcau (T : ℝ≥0) : CauchySeq fun n ↦ (hmem n T).toLp (M n T) := by
    have hL := tendsto_eLpNorm_sub_of_tendsto_lintegral_fieldEnergy (.of_forall fun n ↦
      ((elementaryField.isPredictableField (hK n)).sub hg).measurable.aemeasurable) (hKg T)
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      fun n ↦ (eLpNorm_congr_ae (((hmem n.1 T).coeFn_toLp.trans (hMT n.1 T)).sub
        ((hmem n.2 T).coeFn_toLp.trans (hMT n.2 T)))).trans_le
          (hN.eLpNorm_compensatedSum_sub_le (hK n.1) (hK n.2) g T)
    rw [← prod_atTop_atTop_eq]
    simpa using (hL.comp tendsto_fst).add (hL.comp tendsto_snd)
  obtain ⟨I, hI, hIc, hlim, -⟩ := exists_isCadlag_martingale_of_cauchySeq_Lp hM hcad hmem hcau
  exact ⟨I, hI, hIc, fun T ↦ ⟨(hlim T).1, (hlim T).2.congr fun n ↦
    eLpNorm_congr_ae ((hMT n T).sub .rfl)⟩⟩

/-- **Existence of the compensated integral and its isometry.** Let `N` be a Poisson random measure
relative to `ℱ` whose mark measure `ν` is σ-finite, and let `g` be a predictable field with
`E ∫_{(0, t] × E} g² ds dν < ∞` for every `t`. Then `g` has a compensated integral `I` against `N`
which is a square-integrable martingale, with `E I_t² = E ∫_{(0, t] × E} g² ds dν`. The filtration
need not be complete or right-continuous. -/
theorem exists_isCompensatedPoissonIntegral_of_lintegral_lt_top [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) (hg : IsPredictableField ℱ g)
    (hfin : ∀ t, ∫⁻ ω, ν.fieldEnergy g t ω ∂P < ∞) :
    ∃ I, IsCompensatedPoissonIntegral ℱ P N ν g I ∧ Martingale I ℱ P ∧
      ∀ t, MemLp (I t) 2 P ∧ ∫ ω, I t ω ^ 2 ∂P = (∫⁻ ω, ν.fieldEnergy g t ω ∂P).toReal := by
  have := hN.isProbabilityMeasure
  obtain ⟨K, hK, hKg⟩ :=
    elementaryField.exists_seq_forall_tendsto_lintegral_fieldEnergy_sub hg fun t ↦ (hfin t).ne
  obtain ⟨I, hI, hIc, hlim⟩ := hN.exists_martingale_tendsto_eLpNorm_compensatedSum_sub hg hK hKg
  have hKm (n : ℕ) := (elementaryField.isPredictableField (hK n)).sub hg
  refine ⟨I, ⟨hg, hIc, fun t ↦ ⟨K, hK, ?_, ?_⟩⟩, hI, fun t ↦ ⟨(hlim t).1, ?_⟩⟩
  · exact tendstoInFieldEnergy_of_tendsto_lintegral (.of_forall fun n ↦
      (((hKm n).measurable_fieldEnergy t).mono (ℱ.le t) le_rfl).aemeasurable) (hKg t)
  · exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hlim t).2
  -- the norms of the compensated sums converge to the norm of `I t` and to that of `g`
  have h₁ : Tendsto (fun n ↦ eLpNorm (compensatedSum N ν (K n) t) 2 P) atTop
      (𝓝 (eLpNorm (I t) 2 P)) := by
    simpa using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0)
      ((hlim t).2.congr fun n ↦ eLpNorm_sub_comm _ _ _ _)
  have h₂ := tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0)
    (U := fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2)
    (X := fun n (z : (ℝ≥0 × Ω) × E) ↦ K n z.1.1 z.2 z.1.2)
    ((tendsto_eLpNorm_sub_of_tendsto_lintegral_fieldEnergy
      (.of_forall fun n ↦ (hKm n).measurable.aemeasurable) (hKg t)).congr fun n ↦
        eLpNorm_sub_comm _ _ _ _)
  simp only [sub_zero] at h₂
  have hnorm := tendsto_nhds_unique h₁
    (h₂.congr fun n ↦ (hN.eLpNorm_compensatedSum (hK n) t).symm)
  rw [integral_sq_eq_toReal_lintegral_enorm (hlim t).1.aestronglyMeasurable,
    ← eLpNorm_two_sq_eq_lintegral (hlim t).1.aestronglyMeasurable, hnorm,
    eLpNorm_two_sq_eq_lintegral_fieldEnergy hg.measurable.aemeasurable]

end IsFilteredPoissonRandomMeasure

end TauCeti.Probability
