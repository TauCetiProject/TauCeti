/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Probability.Process.Predictable.Integrand
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Mul
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Kernel.Finite
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Uniqueness of predictable random measures

Let `𝓕` be a filtration on `Ω` indexed by a linear order `ι` with least element `⊥`, and let `P` be
a measure on `Ω` that is σ-finite on the initial σ-algebra. Let `κ` and `η` be random measures on
`ι × E`, that is, kernels from `Ω`, whose masses of `(⊥, t] × B` are predictable processes in `t`.
If `κ` has finite mass on every `(⊥, t] × E` and the two measures give the same expected integral
over the times after `⊥` to every nonnegative predictable integrand, then almost surely they agree
after the initial time. The masses need not have finite expectations.

## Main results

* `ProbabilityTheory.Kernel.ae_restrict_Ioi_bot_eq_of_lintegral_predictable_eq`: uniqueness for
  random measures on `ι`.
* `ProbabilityTheory.Kernel.ae_restrict_Ioi_bot_prod_eq_of_lintegral_predictable_eq`: uniqueness
  for random measures on `ι × E` with a countably generated mark space `E`.
* `TauCeti.IsPredictableIntegrand.ae_eq_of_forall_lintegral_mul_eq`: two predictable densities with
  respect to a product measure `ν ⊗ ρ` that give the same expected integrals of predictable
  integrands agree almost everywhere.

## Proof

For finite random measures `K` and `L` on `ι`, Tonelli's theorem gives the integration by parts
`∫ L (-∞, s] dK + ∫ K (-∞, s) dL = K univ * L univ`. If `K` and `L` give the same expectations to
the integrands `K (-∞, s]`, `K (-∞, s)`, `L (-∞, s]` and `L (-∞, s)`, then the expectations of
`(K univ) ^ 2`, `(L univ) ^ 2` and `K univ * L univ` agree, so `K univ = L univ` almost surely.
For `κ` and `η` this is applied to their restrictions to the predictable set of times up to `t` at
which the sum of the masses of `(⊥, s]` is at most `n`, on a set of finite measure in the initial
σ-algebra. The bound `n` includes the jump at the current time, because the masses of `(⊥, s]`, and
not only those of `(⊥, s)`, are predictable.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes, Volume II*,
  second edition, Springer, 2008, Theorem 14.1.VII and Proposition 14.2.V.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace ProbabilityTheory.Kernel

section TotalMass

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [MeasurableSpace ι]

/-- Two random finite measures `K` and `L` almost surely have the same total mass if they give the
same expected integral to `s ↦ K (-∞, s] + K (-∞, s)`, and also to `s ↦ L (-∞, s] + L (-∞, s)`.
The order is assumed to be jointly measurable. -/
private lemma ae_measure_univ_eq_of_lintegral_eq {K L : Ω → FiniteMeasure ι} {P : Measure Ω}
    (hA : MeasurableSet {p : ι × ι | p.2 ≤ p.1})
    (hK : Measurable fun ω ↦ (K ω : Measure ι)) (hL : Measurable fun ω ↦ (L ω : Measure ι))
    (hfin : ∫⁻ ω, (K ω : Measure ι) univ * (L ω : Measure ι) univ ∂P ≠ ∞)
    (h : ∫⁻ ω, ∫⁻ s, ((K ω : Measure ι) (Iic s) + (K ω : Measure ι) (Iio s)) ∂K ω ∂P =
      ∫⁻ ω, ∫⁻ s, ((K ω : Measure ι) (Iic s) + (K ω : Measure ι) (Iio s)) ∂L ω ∂P)
    (h' : ∫⁻ ω, ∫⁻ s, ((L ω : Measure ι) (Iic s) + (L ω : Measure ι) (Iio s)) ∂K ω ∂P =
      ∫⁻ ω, ∫⁻ s, ((L ω : Measure ι) (Iic s) + (L ω : Measure ι) (Iio s)) ∂L ω ∂P) :
    ∀ᵐ ω ∂P, (K ω : Measure ι) univ = (L ω : Measure ι) univ := by
  obtain ⟨K', hK'⟩ : ∃ K' : Kernel Ω ι, ∀ ω, K' ω = K ω := ⟨⟨_, hK⟩, congrFun (Kernel.coe_mk _ hK)⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Kernel Ω ι, ∀ ω, L' ω = L ω := ⟨⟨_, hL⟩, congrFun (Kernel.coe_mk _ hL)⟩
  have (ω : Ω) : IsFiniteMeasure (K' ω) := hK' ω ▸ inferInstance
  have (ω : Ω) : IsFiniteMeasure (L' ω) := hL' ω ▸ inferInstance
  have := K'.isSFiniteKernel_of_isFiniteMeasure
  have := L'.isSFiniteKernel_of_isFiniteMeasure
  simp only [← hK', ← hL'] at hfin h h' ⊢
  have hc (M N : Kernel Ω ι) [IsSFiniteKernel M] [IsSFiniteKernel N] (ω : Ω) :
      ∫⁻ s, N ω (Iic s) ∂M ω = (M ×ₖ N) ω {p | p.2 ≤ p.1} := by
    rw [prod_apply, Measure.prod_apply hA]
    simp [preimage_ofPred_eq, Iic_def]
  have ho (M N : Kernel Ω ι) [IsSFiniteKernel M] [IsSFiniteKernel N] (ω : Ω) :
      ∫⁻ s, M ω (Iio s) ∂N ω = (M ×ₖ N) ω {p | p.2 ≤ p.1}ᶜ := by
    rw [prod_apply, Measure.prod_apply_symm hA.compl]
    simp [compl_ofPred, preimage_ofPred_eq, Iio_def]
  -- Integration by parts: the pairs `(s, r)` with `r ≤ s` and with `s < r` make up the square.
  have parts (M N : Kernel Ω ι) [IsSFiniteKernel M] [IsSFiniteKernel N] :
      ∫⁻ ω, ∫⁻ s, N ω (Iic s) ∂M ω ∂P + ∫⁻ ω, ∫⁻ s, M ω (Iio s) ∂N ω ∂P =
        ∫⁻ ω, M ω univ * N ω univ ∂P := by
    simp only [hc, ho]
    rw [← lintegral_add_left (Kernel.measurable_coe _ hA)]
    simp only [measure_add_measure_compl hA, prod_apply, ← univ_prod_univ, Measure.prod_prod]
  have hadd (M N : Kernel Ω ι) [IsSFiniteKernel M] [IsSFiniteKernel N] :
      ∫⁻ ω, ∫⁻ s, (N ω (Iic s) + N ω (Iio s)) ∂M ω ∂P =
        ∫⁻ ω, ∫⁻ s, N ω (Iic s) ∂M ω ∂P + ∫⁻ ω, ∫⁻ s, N ω (Iio s) ∂M ω ∂P := by
    have hmeas (ω : Ω) : Measurable fun s ↦ N ω (Iic s) := measurable_measure_prodMk_left hA
    simp only [lintegral_add_left (hmeas _), hc M N]
    exact lintegral_add_left (Kernel.measurable_coe _ hA) _
  rw [hadd, hadd] at h h'
  refine ae_eq_of_lintegral_mul_self_add_le (K'.measurable_coe .univ).aemeasurable
    (L'.measurable_coe .univ).aemeasurable hfin (le_of_eq ?_)
  have hLK := parts L' K'
  simp only [mul_comm (L' _ univ)] at hLK
  rw [← parts K' K', ← parts L' L', two_mul, h, ← h']
  nth_rw 1 [← parts K' L']
  rw [← hLK]
  ring

end TotalMass

section Localization

variable {ι Ω : Type*} {φ : ι × Ω → ℝ≥0∞} {S : Set Ω} {n : ℕ} {t : ι}

/-- The times up to `t` at which `φ` is at most `n`, on the event `S`. -/
private def levelSet [LE ι] (φ : ι × Ω → ℝ≥0∞) (S : Set Ω) (n : ℕ) (t : ι) : Set (ι × Ω) :=
  {p | p.1 ≤ t ∧ p.2 ∈ S ∧ φ p ≤ n}

private lemma mem_levelSet [LE ι] {p : ι × Ω} :
    p ∈ levelSet φ S n t ↔ p.1 ≤ t ∧ p.2 ∈ S ∧ φ p ≤ n :=
  Iff.rfl

private lemma isLowerSet_levelSet [Preorder ι] {ω : Ω} (hφ : Monotone fun s ↦ φ (s, ω)) :
    IsLowerSet {s | (s, ω) ∈ levelSet φ S n t} := fun _ _ hba ha ↦
  have h := mem_levelSet.1 ha
  mem_levelSet.2 ⟨hba.trans h.1, h.2.1, (hφ hba).trans h.2.2⟩

private lemma measurableSet_levelSet {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    {𝓕 : Filtration ι mΩ} (hφ : Measurable[𝓕.predictable] φ) (hS : MeasurableSet[𝓕 ⊥] S)
    (n : ℕ) (t : ι) : MeasurableSet[𝓕.predictable] (levelSet φ S n t) := by
  have hn : MeasurableSet[𝓕.predictable] {p | φ p ≤ n} := hφ measurableSet_Iic
  convert (measurableSet_predictable_Iic_prod (i := t) hS).inter hn using 1
  ext p
  simp [mem_levelSet, and_assoc]

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι]

/-- If the masses `μ (⊥, s]` are bounded by `φ (s, ω)`, then the section of the level set at `ω`
has mass at most `n` after the initial time, and none for `ω ∉ S`. -/
private lemma measure_levelSet_inter_Ioi_le {ω : Ω} {μ : Measure ι}
    (hμ : ∀ s, μ (Ioc ⊥ s) ≤ φ (s, ω)) :
    μ ({s | (s, ω) ∈ levelSet φ S n t} ∩ Ioi ⊥) ≤ S.indicator (fun _ ↦ (n : ℝ≥0∞)) ω := by
  have hlow : IsLowerSet {r | ∃ s, (s, ω) ∈ levelSet φ S n t ∧ r ≤ s} :=
    fun _ _ hba ⟨s, hs, has⟩ ↦ ⟨s, hs, hba.trans has⟩
  have hsub : {s | (s, ω) ∈ levelSet φ S n t} ⊆
      {r | ∃ s, (s, ω) ∈ levelSet φ S n t ∧ r ≤ s} :=
    fun s hs ↦ ⟨s, hs, le_rfl⟩
  refine (measure_mono (inter_subset_inter_left _ hsub)).trans ?_
  rw [← setLIntegral_one, hlow.setLIntegral_inter_Ioi_eq_iSup]
  refine iSup₂_le fun r ⟨s, hs, hrs⟩ ↦ ?_
  have h := mem_levelSet.1 hs
  rw [setLIntegral_one, indicator_of_mem h.2.1]
  exact ((measure_mono (Ioc_subset_Ioc_right hrs)).trans (hμ s)).trans h.2.2

end Localization

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {κ η : Kernel Ω ι}

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [BorelSpace ι] in
/-- The expected mass of the sections of a set, as the expected integral of its indicator. -/
private lemma lintegral_measure_eq (κ : Kernel Ω ι) {D : Set (ι × Ω)}
    (hD : ∀ ω, MeasurableSet {s | (s, ω) ∈ D}) :
    ∫⁻ ω, ∫⁻ s in Ioi ⊥, D.indicator 1 (s, ω) ∂κ ω ∂P =
      ∫⁻ ω, κ ω ({s | (s, ω) ∈ D} ∩ Ioi ⊥) ∂P := by
  refine lintegral_congr fun ω ↦ ?_
  rw [← Measure.restrict_apply (hD ω), ← lintegral_indicator_one (hD ω)]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : (s, ω) ∈ D <;> simp [hs]

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] in
/-- The initial sets exhausting `Ω` along which the localization is done. -/
private lemma exists_levelSet_section_eq [SigmaFiniteFiltration P 𝓕] {φ : ι × Ω → ℝ≥0∞} {t : ι}
    {ω : Ω} (hφ : Monotone fun s ↦ φ (s, ω)) (hfin : φ (t, ω) ≠ ∞) :
    ∃ n : ℕ, ω ∈ spanningSets (P.trim (𝓕.le ⊥)) n ∧ φ (t, ω) ≤ n ∧
      {s | (s, ω) ∈ levelSet φ (spanningSets (P.trim (𝓕.le ⊥)) n) n t} = Iic t := by
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hfin
  obtain ⟨n, hn, hnm⟩ :=
    ((eventually_mem_spanningSets (P.trim (𝓕.le ⊥)) ω).and (Filter.eventually_ge_atTop m)).exists
  have hle : φ (t, ω) ≤ n := hm.le.trans (mod_cast hnm)
  refine ⟨n, hn, hle, Set.ext fun s ↦ ?_⟩
  exact ⟨fun hs ↦ (mem_levelSet.1 hs).1, fun hs ↦ mem_levelSet.2 ⟨hs, hn, (hφ hs).trans hle⟩⟩

/-- If one of two predictable random measures with the same expected integrals of predictable
integrands is finite up to time `t`, then so is the other. -/
private lemma ae_measure_Ioc_ne_top [SigmaFiniteFiltration P 𝓕]
    (hκ : Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioc ⊥ p.1))
    {t : ι} (hfin : ∀ᵐ ω ∂P, κ ω (Ioc ⊥ t) ≠ ∞)
    (h : ∀ H : ι × Ω → ℝ≥0∞, Measurable[𝓕.predictable] H →
      ∫⁻ ω, ∫⁻ s in Ioi ⊥, H (s, ω) ∂κ ω ∂P = ∫⁻ ω, ∫⁻ s in Ioi ⊥, H (s, ω) ∂η ω ∂P) :
    ∀ᵐ ω ∂P, η ω (Ioc ⊥ t) ≠ ∞ := by
  set S : ℕ → Set Ω := spanningSets (P.trim (𝓕.le ⊥))
  set φ : ι × Ω → ℝ≥0∞ := fun p ↦ κ p.2 (Ioc ⊥ p.1)
  have hφ (ω : Ω) : Monotone fun s ↦ φ (s, ω) := fun _ _ hst ↦
    measure_mono (Ioc_subset_Ioc_right hst)
  have hS (n : ℕ) : MeasurableSet[𝓕 ⊥] (S n) := measurableSet_spanningSets _ n
  have hD (n : ℕ) := measurableSet_levelSet hκ (hS n) n t
  have hDs (n : ℕ) (ω : Ω) : MeasurableSet {s | (s, ω) ∈ levelSet φ (S n) n t} :=
    measurable_prodMk_right (𝓕.predictable_le_prod _ (hD n))
  have key (n : ℕ) :
      ∀ᵐ ω ∂P, ω ∈ S n ∩ {ω | κ ω (Ioc ⊥ t) ≤ n} → η ω (Ioc ⊥ t) ≠ ∞ := by
    have hA : MeasurableSet (S n ∩ {ω | κ ω (Ioc ⊥ t) ≤ n}) :=
      (𝓕.le ⊥ _ (hS n)).inter (κ.measurable_coe measurableSet_Ioc measurableSet_Iic)
    rw [← ae_restrict_iff' hA]
    refine (ae_lt_top (η.measurable_coe measurableSet_Ioc) (ne_of_lt ?_)).mono fun _ ↦ LT.lt.ne
    calc ∫⁻ ω in S n ∩ {ω | κ ω (Ioc ⊥ t) ≤ n}, η ω (Ioc ⊥ t) ∂P
        ≤ ∫⁻ ω, η ω ({s | (s, ω) ∈ levelSet φ (S n) n t} ∩ Ioi ⊥) ∂P := by
          refine (setLIntegral_mono' hA fun ω hω ↦ measure_mono fun s hs ↦ ?_).trans
            (setLIntegral_le_lintegral _ _)
          exact ⟨mem_levelSet.2 ⟨hs.2, hω.1, (hφ ω hs.2).trans hω.2⟩, hs.1⟩
      _ = ∫⁻ ω, κ ω ({s | (s, ω) ∈ levelSet φ (S n) n t} ∩ Ioi ⊥) ∂P := by
          rw [← lintegral_measure_eq κ (hDs n), ← lintegral_measure_eq η (hDs n)]
          exact (h _ (measurable_const.indicator (hD n))).symm
      _ ≤ ∫⁻ ω, (S n).indicator (fun _ ↦ (n : ℝ≥0∞)) ω ∂P := lintegral_mono fun ω ↦
          measure_levelSet_inter_Ioi_le fun _ ↦ le_rfl
      _ = n * P (S n) := lintegral_indicator_const (𝓕.le ⊥ _ (hS n)) _
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ((le_trim _).trans_lt
          (measure_spanningSets_lt_top _ n))
  filter_upwards [ae_all_iff.2 key, hfin] with ω hω hωfin
  obtain ⟨n, hn, hle, -⟩ := exists_levelSet_section_eq (P := P) (𝓕 := 𝓕) (hφ ω) hωfin
  exact hω n ⟨hn, hle⟩

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [BorelSpace ι] in
/-- An expected integral for random measures that are almost surely the restrictions of `κ` to the
sections of a set `D`, as an expected integral for `κ`. The integrand matters only on `D`. -/
private lemma lintegral_lintegral_eq_of_restrict {K : Ω → Measure ι} {D : Set (ι × Ω)}
    (hD : ∀ ω, MeasurableSet {s | (s, ω) ∈ D})
    (hK : ∀ᵐ ω ∂P, K ω = (κ ω).restrict ({s | (s, ω) ∈ D} ∩ Ioi ⊥)) {V : ι × Ω → ℝ≥0∞}
    {W : Ω → ι → ℝ≥0∞} (hW : ∀ᵐ ω ∂P, ∀ s, (s, ω) ∈ D → W ω s = V (s, ω)) :
    ∫⁻ ω, ∫⁻ s, W ω s ∂K ω ∂P = ∫⁻ ω, ∫⁻ s in Ioi ⊥, D.indicator V (s, ω) ∂κ ω ∂P := by
  refine lintegral_congr_ae ?_
  filter_upwards [hK, hW] with ω hω hWω
  rw [hω, ← Measure.restrict_restrict (hD ω), setLIntegral_congr_fun (hD ω) hWω,
    ← lintegral_indicator (hD ω)]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : (s, ω) ∈ D <;> simp [hs]

omit [SecondCountableTopology ι] in
/-- The distribution function and its left limit for the restriction of a measure to the part of a
lower set after the initial time. -/
private lemma measure_restrict_section_Iic_Iio {μ ν : Measure ι} {B : Set ι} (hB : IsLowerSet B)
    (hμν : ν = μ.restrict (B ∩ Ioi ⊥)) {s : ι} (hs : s ∈ B) :
    ν (Iic s) = μ (Ioc ⊥ s) ∧ ν (Iio s) = μ (Ioo ⊥ s) := by
  rw [hμν, Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iio]
  constructor <;> congr 1 <;> ext r
  · exact ⟨fun h ↦ ⟨h.2.2, h.1⟩, fun h ↦ ⟨h.2, hB h.2 hs, h.1⟩⟩
  · exact ⟨fun h ↦ ⟨h.2.2, h.1⟩, fun h ↦ ⟨h.2, hB h.2.le hs, h.1⟩⟩

omit [SecondCountableTopology ι] in
/-- Let `κ` be almost surely finite up to time `t`. The restriction of `κ` to the sections of a
level set after the initial time is almost surely a random finite measure `K`, and on
the level set the masses of `(-∞, s]` and `(-∞, s)` for `K` are those of `(⊥, s]` and `(⊥, s)` for
`κ`. -/
private lemma exists_finiteMeasure_ae_eq_restrict_levelSet {t : ι}
    (hfin : ∀ᵐ ω ∂P, κ ω (Ioc ⊥ t) ≠ ∞) {φ : ι × Ω → ℝ≥0∞} (hφm : Measurable φ)
    (hφ : ∀ ω, Monotone fun s ↦ φ (s, ω)) {S : Set Ω} (hS : MeasurableSet S) (n : ℕ) :
    ∃ K : Ω → FiniteMeasure ι, Measurable (fun ω ↦ (K ω : Measure ι)) ∧
      ∀ᵐ ω ∂P, (K ω : Measure ι) = (κ ω).restrict ({s | (s, ω) ∈ levelSet φ S n t} ∩ Ioi ⊥) ∧
        ∀ s, (s, ω) ∈ levelSet φ S n t → (K ω : Measure ι) (Iic s) = κ ω (Ioc ⊥ s) ∧
          (K ω : Measure ι) (Iio s) = κ ω (Ioo ⊥ s) := by
  obtain ⟨K, hKs, hK⟩ := TauCeti.ProbabilityTheory.Kernel.exists_isFiniteMeasure_ae_eq_restrict κ
    measurableSet_Ioc hfin (measurable_swap ((measurable_fst measurableSet_Iic).inter
      ((measurable_snd hS).inter (hφm measurableSet_Iic))))
  refine ⟨fun ω ↦ ⟨K ω, hKs ω⟩, K.measurable, hK.mono fun ω hω ↦ ?_⟩
  have hω' : K ω = (κ ω).restrict ({s | (s, ω) ∈ levelSet φ S n t} ∩ Ioi ⊥) :=
    hω.trans (congrArg _ (Set.ext fun s ↦
      ⟨fun hs ↦ ⟨hs.2, hs.1.1⟩, fun hs ↦ ⟨⟨hs.2, (mem_levelSet.1 hs.1).1⟩, hs.1⟩⟩))
  exact ⟨hω', fun s hs ↦ measure_restrict_section_Iic_Iio (isLowerSet_levelSet (hφ ω)) hω' hs⟩

omit [BorelSpace ι] in
/-- The product of the masses on a level set of a common bound `φ` has finite expectation. -/
private lemma lintegral_measure_levelSet_mul_ne_top {φ : ι × Ω → ℝ≥0∞}
    (hκφ : ∀ s ω, κ ω (Ioc ⊥ s) ≤ φ (s, ω))
    (hηφ : ∀ s ω, η ω (Ioc ⊥ s) ≤ φ (s, ω)) {S : Set Ω} (hPS : P S ≠ ∞) (n : ℕ) (t : ι) :
    ∫⁻ ω, κ ω ({s | (s, ω) ∈ levelSet φ S n t} ∩ Ioi ⊥) *
      η ω ({s | (s, ω) ∈ levelSet φ S n t} ∩ Ioi ⊥) ∂P ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := n * n * P S) (ENNReal.mul_ne_top (by finiteness) hPS) <|
    (lintegral_mono fun ω ↦ ?_).trans (lintegral_indicator_const_le S (n * n : ℝ≥0∞))
  rw [indicator_mul]
  exact mul_le_mul' (measure_levelSet_inter_Ioi_le (hκφ · ω))
    (measure_levelSet_inter_Ioi_le (hηφ · ω))

/-- Two predictable random measures with the same expected integrals of predictable integrands
almost surely have the same finite mass of `(⊥, t]`, for each fixed `t`, if one of these masses is
almost surely finite. -/
private lemma ae_measure_Ioc_eq [SigmaFiniteFiltration P 𝓕]
    (hκ : Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioc ⊥ p.1))
    (hη : Measurable[𝓕.predictable] fun p : ι × Ω ↦ η p.2 (Ioc ⊥ p.1)) {t : ι}
    (hfin : ∀ᵐ ω ∂P, κ ω (Ioc ⊥ t) ≠ ∞)
    (h : ∀ H : ι × Ω → ℝ≥0∞, Measurable[𝓕.predictable] H →
      ∫⁻ ω, ∫⁻ s in Ioi ⊥, H (s, ω) ∂κ ω ∂P = ∫⁻ ω, ∫⁻ s in Ioi ⊥, H (s, ω) ∂η ω ∂P) :
    ∀ᵐ ω ∂P, η ω (Ioc ⊥ t) ≠ ∞ ∧ κ ω (Ioc ⊥ t) = η ω (Ioc ⊥ t) := by
  have hfin' := ae_measure_Ioc_ne_top hκ hfin h
  set S : ℕ → Set Ω := spanningSets (P.trim (𝓕.le ⊥))
  have hS (n : ℕ) : MeasurableSet[𝓕 ⊥] (S n) := measurableSet_spanningSets _ n
  set φ : ι × Ω → ℝ≥0∞ := fun p ↦ κ p.2 (Ioc ⊥ p.1) + η p.2 (Ioc ⊥ p.1)
  have hS' (n : ℕ) : MeasurableSet (S n) := 𝓕.le ⊥ _ (hS n)
  have hφm : Measurable[𝓕.predictable] φ := hκ.add hη
  have hφm' : Measurable φ := hφm.mono 𝓕.predictable_le_prod le_rfl
  have hφ (ω : Ω) : Monotone fun s ↦ φ (s, ω) := fun _ _ hst ↦
    add_le_add (measure_mono (Ioc_subset_Ioc_right hst)) (measure_mono (Ioc_subset_Ioc_right hst))
  have hIoo {κ : Kernel Ω ι} (hκ : Measurable[𝓕.predictable] fun p ↦ κ p.2 (Ioc ⊥ p.1)) :
      Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioo ⊥ p.1) :=
    Adapted.measurable_measure_Ioo_bot_predictable fun t ↦ (IsStronglyPredictable.stronglyAdapted
      (u := fun t ω ↦ κ ω (Ioc ⊥ t)) hκ.stronglyMeasurable t).measurable
  have key (n : ℕ) : ∀ᵐ ω ∂P, κ ω ({s | (s, ω) ∈ levelSet φ (S n) n t} ∩ Ioi ⊥) =
      η ω ({s | (s, ω) ∈ levelSet φ (S n) n t} ∩ Ioi ⊥) := by
    have hD := measurableSet_levelSet hφm (hS n) n t
    obtain ⟨K, hKm, hK⟩ := exists_finiteMeasure_ae_eq_restrict_levelSet hfin hφm' hφ (hS' n) n
    obtain ⟨L, hLm, hL⟩ := exists_finiteMeasure_ae_eq_restrict_levelSet hfin' hφm' hφ (hS' n) n
    -- `K` and `L` give the same expected integrals to predictable integrands on the level set.
    have heq {V : ι × Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] V) {W : Ω → ι → ℝ≥0∞}
        (hW : ∀ᵐ ω ∂P, ∀ s, (s, ω) ∈ levelSet φ (S n) n t → W ω s = V (s, ω)) :
        ∫⁻ ω, ∫⁻ s, W ω s ∂K ω ∂P = ∫⁻ ω, ∫⁻ s, W ω s ∂L ω ∂P := by
      have hDs (ω : Ω) := measurable_prodMk_right (y := ω) (𝓕.predictable_le_prod _ hD)
      rw [lintegral_lintegral_eq_of_restrict hDs (hK.mono fun _ h ↦ h.1) hW,
        lintegral_lintegral_eq_of_restrict hDs (hL.mono fun _ h ↦ h.1) hW]
      exact h _ (hV.indicator hD)
    have hKu := hK.mono fun ω h ↦ (congrArg (· univ) h.1).trans (Measure.restrict_apply_univ _)
    have hLu := hL.mono fun ω h ↦ (congrArg (· univ) h.1).trans (Measure.restrict_apply_univ _)
    have hKL : ∫⁻ ω, (K ω : Measure ι) univ * (L ω : Measure ι) univ ∂P ≠ ∞ := by
      rw [lintegral_congr_ae (hKu.mp (hLu.mono fun ω hL hK ↦ congrArg₂ (· * ·) hK hL))]
      exact lintegral_measure_levelSet_mul_ne_top (fun _ _ ↦ le_self_add)
        (fun _ _ ↦ le_add_self) ((le_trim _).trans_lt (measure_spanningSets_lt_top _ n)).ne n t
    filter_upwards [hKu, hLu, ae_measure_univ_eq_of_lintegral_eq
      (measurableSet_le measurable_snd measurable_fst) hKm hLm hKL
      (heq (hκ.add (hIoo hκ))
        (hK.mono fun ω hω s hs ↦ congrArg₂ (· + ·) (hω.2 s hs).1 (hω.2 s hs).2))
      (heq (hη.add (hIoo hη))
        (hL.mono fun ω hω s hs ↦ congrArg₂ (· + ·) (hω.2 s hs).1 (hω.2 s hs).2))]
      with ω hKω hLω hω
    rwa [hKω, hLω] at hω
  filter_upwards [ae_all_iff.2 key, hfin, hfin'] with ω hω hκω hηω
  obtain ⟨n, -, -, hn⟩ := exists_levelSet_section_eq (P := P) (𝓕 := 𝓕) (hφ ω)
    (ENNReal.add_ne_top.2 ⟨hκω, hηω⟩)
  have h := hω n
  rw [hn, Iic_inter_Ioi] at h
  exact ⟨hηω, h⟩

/-- **Uniqueness of predictable random measures.** Let `κ` and `η` be random measures on `ι` whose
masses of `(⊥, t]` are predictable, with `κ (⊥, t]` finite. If they give the same expected integral
over the times after `⊥` to every nonnegative predictable process, then almost surely they agree
after the initial time. -/
theorem ae_restrict_Ioi_bot_eq_of_lintegral_predictable_eq [SigmaFiniteFiltration P 𝓕]
    (hκ : Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioc ⊥ p.1))
    (hη : Measurable[𝓕.predictable] fun p : ι × Ω ↦ η p.2 (Ioc ⊥ p.1))
    (hfin : ∀ᵐ ω ∂P, ∀ t, κ ω (Ioc ⊥ t) ≠ ∞)
    (h : ∀ H : ι × Ω → ℝ≥0∞, Measurable[𝓕.predictable] H →
      ∫⁻ ω, ∫⁻ s in Ioi ⊥, H (s, ω) ∂κ ω ∂P = ∫⁻ ω, ∫⁻ s in Ioi ⊥, H (s, ω) ∂η ω ∂P) :
    ∀ᵐ ω ∂P, (κ ω).restrict (Ioi ⊥) = (η ω).restrict (Ioi ⊥) := by
  have hmass (t : ι) := ae_measure_Ioc_eq hκ hη (hfin.mono fun _ h ↦ h t) h
  -- The masses are finite along a sequence `v` of times that is cofinal, so at all times.
  obtain ⟨v, -, hv⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop ι
  have hfin' : ∀ᵐ ω ∂P, ∀ t, η ω (Ioc ⊥ t) ≠ ∞ := by
    filter_upwards [ae_all_iff.2 fun n ↦ hmass (v n)] with ω hω t
    obtain ⟨n, hn⟩ := (hv.eventually_ge_atTop t).exists
    exact ne_top_of_le_ne_top (hω n).1 (measure_mono (Ioc_subset_Ioc_right hn))
  -- The masses of `(⊥, t]` are right-continuous in `t`, so they agree at all times together.
  have hrc {κ : Kernel Ω ι} (hfin : ∀ᵐ ω ∂P, ∀ t, κ ω (Ioc ⊥ t) ≠ ∞) :
      ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ κ ω (Ioc ⊥ t) := by
    filter_upwards [hfin] with ω hω t
    rcases (Ioi t).eq_empty_or_nonempty with ht | ⟨b, hb⟩
    · simp [ContinuousWithinAt, ht]
    · rw [ContinuousWithinAt]
      simpa only [setLIntegral_one] using tendsto_setLIntegral_Ioc_nhdsGT (κ ω) (fun _ ↦ 1) ⊥
        ⟨b, hb, by simpa only [setLIntegral_one] using hω b⟩
  filter_upwards [indist_of_ae_isRightContinuous (hrc hfin) (hrc hfin')
    fun t ↦
    (hmass t).mono fun _ h ↦ h.2, hfin] with ω hω hωfin
  have hcover : ⋃ n, Ioc ⊥ (v n) = Ioi ⊥ := by
    simp only [← Ioi_inter_Iic, ← inter_iUnion]
    exact inter_eq_left.2 fun s _ ↦ mem_iUnion.2 (hv.eventually_ge_atTop s).exists
  rw [← hcover, Measure.restrict_iUnion_congr]
  intro n
  have : IsFiniteMeasure ((κ ω).restrict (Ioc ⊥ (v n))) :=
    isFiniteMeasure_restrict.2 (hωfin _)
  refine Measure.ext_of_Iic _ _ fun s ↦ ?_
  simp only [Measure.restrict_apply measurableSet_Iic, inter_comm (Iic s), Ioc_inter_Iic]
  exact hω _

section Marks

variable {E : Type*} [MeasurableSpace E] {κ η : Kernel Ω (ι × E)}

/-- For a fixed set `B` of marks, two predictable marked random measures with the same expected
integrals of predictable integrands almost surely agree on all products `C × B` after `⊥`. -/
private lemma ae_forall_measure_inter_Ioi_prod_eq [SigmaFiniteFiltration P 𝓕] {B : Set E}
    (hB : MeasurableSet B)
    (hκ : Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioc ⊥ p.1 ×ˢ B))
    (hη : Measurable[𝓕.predictable] fun p : ι × Ω ↦ η p.2 (Ioc ⊥ p.1 ×ˢ B))
    (hfin : ∀ᵐ ω ∂P, ∀ t, κ ω (Ioc ⊥ t ×ˢ B) ≠ ∞)
    (h : ∀ H : ι × Ω × E → ℝ≥0∞, IsPredictableIntegrand 𝓕 H →
      ∫⁻ ω, ∫⁻ p in Ioi ⊥ ×ˢ univ, H (p.1, ω, p.2) ∂κ ω ∂P =
        ∫⁻ ω, ∫⁻ p in Ioi ⊥ ×ˢ univ, H (p.1, ω, p.2) ∂η ω ∂P) :
    ∀ᵐ ω ∂P, ∀ C : Set ι, MeasurableSet C →
      κ ω ((C ∩ Ioi ⊥) ×ˢ B) = η ω ((C ∩ Ioi ⊥) ×ˢ B) := by
  have happly (κ : Kernel Ω (ι × E)) (ω : Ω) {C : Set ι} (hC : MeasurableSet C) :
      (κ.restrict (MeasurableSet.univ.prod hB)).map Prod.fst ω C = κ ω (C ×ˢ B) := by
    rw [Kernel.map_apply' _ measurable_fst _ hC, Kernel.restrict_apply,
      Measure.restrict_apply (measurable_fst hC), ← prod_univ, prod_inter_prod, inter_univ,
      univ_inter]
  have hint (κ : Kernel Ω (ι × E)) {H : ι × Ω → ℝ≥0∞} (hH : Measurable[𝓕.predictable] H) (ω : Ω) :
      ∫⁻ s in Ioi ⊥, H (s, ω) ∂(κ.restrict (MeasurableSet.univ.prod hB)).map Prod.fst ω =
        ∫⁻ p in Ioi ⊥ ×ˢ univ, B.indicator (fun _ ↦ H (p.1, ω)) p.2 ∂κ ω := by
    have hHω : Measurable fun s ↦ H (s, ω) :=
      (hH.mono 𝓕.predictable_le_prod le_rfl).comp measurable_prodMk_right
    have hind (p : ι × E) : B.indicator (fun _ ↦ H (p.1, ω)) p.2 =
        (univ ×ˢ B).indicator (fun p ↦ H (p.1, ω)) p := by
      by_cases hp : p.2 ∈ B <;> simp [hp]
    simp only [hind]
    rw [Kernel.map_apply _ measurable_fst, setLIntegral_map measurableSet_Ioi hHω measurable_fst,
      Kernel.restrict_apply, setLIntegral_indicator (MeasurableSet.univ.prod hB),
      Measure.restrict_restrict (measurable_fst measurableSet_Ioi), prod_inter_prod, univ_inter,
      inter_univ, ← prod_univ, prod_inter_prod, inter_univ, univ_inter]
  have := ae_restrict_Ioi_bot_eq_of_lintegral_predictable_eq (P := P) (𝓕 := 𝓕)
    (κ := (κ.restrict (MeasurableSet.univ.prod hB)).map Prod.fst)
    (η := (η.restrict (MeasurableSet.univ.prod hB)).map Prod.fst)
    (by simpa only [happly _ _ measurableSet_Ioc] using hκ)
    (by simpa only [happly _ _ measurableSet_Ioc] using hη)
    (by simpa only [happly _ _ measurableSet_Ioc] using hfin)
    (fun H hH ↦ by
      simp only [hint _ hH]
      exact h (fun q ↦ B.indicator (fun _ ↦ H (q.1, q.2.1)) q.2.2)
        (isPredictableIntegrand_iff.2
          ((hH.comp measurable_fst).indicator (measurable_snd hB))))
  filter_upwards [this] with ω hω C hC
  have hC' := congrArg (· C) hω
  simpa only [Measure.restrict_apply hC, happly _ _ (hC.inter measurableSet_Ioi)] using hC'

/-- **Uniqueness of predictable marked random measures.** Let `κ` and `η` be random measures on
`ι × E`, with `E` countably generated, whose masses of `(⊥, t] × B` are predictable for every
measurable set `B` of marks, with `κ ((⊥, t] × E)` finite. If they give the same expected integral
over the times after `⊥` to every nonnegative marked predictable integrand, then almost surely they
agree after the initial time. -/
theorem ae_restrict_Ioi_bot_prod_eq_of_lintegral_predictable_eq
    [MeasurableSpace.CountablyGenerated E] [SigmaFiniteFiltration P 𝓕]
    (hκ : ∀ B : Set E, MeasurableSet B →
      Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioc ⊥ p.1 ×ˢ B))
    (hη : ∀ B : Set E, MeasurableSet B →
      Measurable[𝓕.predictable] fun p : ι × Ω ↦ η p.2 (Ioc ⊥ p.1 ×ˢ B))
    (hfin : ∀ᵐ ω ∂P, ∀ t, κ ω (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (h : ∀ H : ι × Ω × E → ℝ≥0∞, IsPredictableIntegrand 𝓕 H →
      ∫⁻ ω, ∫⁻ p in Ioi ⊥ ×ˢ univ, H (p.1, ω, p.2) ∂κ ω ∂P =
        ∫⁻ ω, ∫⁻ p in Ioi ⊥ ×ˢ univ, H (p.1, ω, p.2) ∂η ω ∂P) :
    ∀ᵐ ω ∂P, (κ ω).restrict (Ioi ⊥ ×ˢ univ) = (η ω).restrict (Ioi ⊥ ×ˢ univ) := by
  obtain ⟨C, hcount, hpi, huniv, hgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := E)
  have hCm : ∀ B ∈ C, MeasurableSet B :=
    fun B hB ↦ hgen ▸ MeasurableSpace.measurableSet_generateFrom hB
  obtain ⟨v, -, hv⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [(ae_ball_iff hcount).2 fun B hB ↦
    ae_forall_measure_inter_Ioi_prod_eq (hCm B hB) (hκ B (hCm B hB)) (hη B (hCm B hB))
      (hfin.mono fun _ hω t ↦ ne_top_of_le_ne_top (hω t)
        (measure_mono (prod_mono_right (subset_univ B)))) h, hfin] with ω hω hωfin
  refine Measure.ext_of_generateFrom_of_iUnion
    (image2 (· ×ˢ ·) {A : Set ι | MeasurableSet A} C) (fun n ↦ Iic (v n) ×ˢ univ) ?_
    (MeasurableSpace.isPiSystem_measurableSet.prod hpi) ?_
    (fun n ↦ mem_image2_of_mem measurableSet_Iic huniv) (fun n ↦ ?_) ?_
  · rw [← generateFrom_prod_eq isCountablySpanning_measurableSet ⟨fun _ ↦ univ, fun _ ↦ huniv,
      iUnion_const _⟩, ← hgen, MeasurableSpace.generateFrom_measurableSet]
  · rw [← iUnion_prod_const, iUnion_eq_univ_iff.2 fun s ↦ (hv.eventually_ge_atTop s).exists,
      univ_prod_univ]
  · rw [Measure.restrict_apply (measurableSet_Iic.prod .univ), prod_inter_prod, inter_comm,
      Ioi_inter_Iic, inter_self]
    exact hωfin _
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [Measure.restrict_apply (hA.prod (hCm B hB)), Measure.restrict_apply (hA.prod (hCm B hB)),
      prod_inter_prod, inter_univ]
    exact hω B hB A hA

end Marks

end ProbabilityTheory.Kernel

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [MeasurableSpace E] {𝓕 : Filtration ι mΩ} {P : Measure Ω} {ν : Measure ι}
  {ρ : Measure E}

/-- **Uniqueness of predictable densities.** Two nonnegative marked predictable integrands `f` and
`g` are equal almost everywhere for `ν ⊗ P ⊗ ρ` if `f * H` and `g * H` have the same expected
integral with respect to `ν ⊗ ρ` for every nonnegative marked predictable integrand `H`. -/
theorem IsPredictableIntegrand.ae_eq_of_forall_lintegral_mul_eq [SigmaFinite ν]
    [SigmaFiniteFiltration P 𝓕] [SigmaFinite ρ] {f g : ι × Ω × E → ℝ≥0∞}
    (hf : IsPredictableIntegrand 𝓕 f) (hg : IsPredictableIntegrand 𝓕 g)
    (h : ∀ H : ι × Ω × E → ℝ≥0∞, IsPredictableIntegrand 𝓕 H →
      ∫⁻ ω, ∫⁻ p, f (p.1, ω, p.2) * H (p.1, ω, p.2) ∂(ν.prod ρ) ∂P =
        ∫⁻ ω, ∫⁻ p, g (p.1, ω, p.2) * H (p.1, ω, p.2) ∂(ν.prod ρ) ∂P) :
    f =ᵐ[ν.prod (P.prod ρ)] g := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hle := MeasurableSpace.prod_mono 𝓕.predictable_le_prod
    (le_refl (inferInstance : MeasurableSpace E))
  have hσ := 𝓕.sigmaFinite_trim_predictable_prod ν P ρ hle
  -- Integrals over predictable sets for the trimmed product measure, as iterated integrals.
  have hset {f : ι × Ω × E → ℝ≥0∞} (hf : IsPredictableIntegrand 𝓕 f) {s : Set ((ι × Ω) × E)}
      (hs : MeasurableSet[𝓕.predictable.prod inferInstance] s) :
      ∫⁻ q in s, f (q.1.1, q.1.2, q.2) ∂((ν.prod P).prod ρ).trim hle =
        ∫⁻ ω, ∫⁻ p, f (p.1, ω, p.2) * s.indicator (fun _ ↦ 1) ((p.1, ω), p.2) ∂(ν.prod ρ) ∂P := by
    have hfs : Measurable fun q : (ι × Ω) × E ↦
        f (q.1.1, q.1.2, q.2) * s.indicator (fun _ ↦ 1) q :=
      hf.measurable.mul (measurable_const.indicator (hle _ hs))
    rw [restrict_trim hle _ hs, lintegral_trim hle (isPredictableIntegrand_iff.1 hf),
      ← lintegral_prod_symm' (fun q : (ι × E) × Ω ↦
        f (q.1.1, q.2, q.1.2) * s.indicator (fun _ ↦ 1) ((q.1.1, q.2), q.1.2))
        (hfs.comp (measurePreserving_prodRightComm ν ρ P).measurable),
      (measurePreserving_prodRightComm ν ρ P).lintegral_comp hfs, ← lintegral_indicator (hle _ hs)]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ s <;> simp [hq]
  have htrim := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (isPredictableIntegrand_iff.1 hf)
    (isPredictableIntegrand_iff.1 hg) fun s hs _ ↦ (hset hf hs).trans <|
      (h (fun q ↦ s.indicator (fun _ ↦ 1) ((q.1, q.2.1), q.2.2)) <|
        isPredictableIntegrand_iff.2 (measurable_const.indicator hs)).trans (hset hg hs).symm
  rw [← Measure.prodAssoc_prod]
  exact (MeasurableEquiv.prodAssoc.measurableEmbedding.ae_map_iff).2 (ae_eq_of_ae_eq_trim htrim)

end TauCeti
