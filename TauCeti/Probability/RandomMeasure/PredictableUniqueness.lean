/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Probability.Process.Predictable.Integrand
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Mul
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.Kernel.Integral
import TauCeti.Probability.Process.Indistinguishable

/-!
# Uniqueness of predictable random measures

Let `𝓕` be a filtration on `Ω` indexed by a linear order `ι` with least element `⊥`, and let `P` be
a measure on `Ω` that is σ-finite on the initial σ-algebra. Give `ι` its second-countable order
topology and Borel σ-algebra, and assume the mark space `E` is countably generated.
Let `κ` and `η` be random measures on
`ι × E`, that is, kernels from `Ω`, whose masses of `(⊥, t] × B` are predictable processes in `t`.
If `κ` has finite mass on every `(⊥, t] × E` and the two measures give the same expected integral
over the times after `⊥` to every nonnegative predictable integrand, then almost surely they agree
after the initial time. The masses need not have finite expectations.

## Main results

* `Measurable.ae_restrict_Ioi_bot_eq_of_lintegral_predictable_eq`: uniqueness for
  random measures on `ι`.
* `TauCeti.ae_restrict_Ioi_bot_prod_eq_of_lintegral_predictable_eq`: uniqueness
  for random measures on `ι × E` with a countably generated mark space `E`.

## Proof

For finite random measures `K` and `L` on `ι`, Tonelli's theorem gives the integration by parts
`∫ L (-∞, s] dK + ∫ K (-∞, s) dL = K univ * L univ`. If `K` and `L` give the same expectations to
the integrands `K (-∞, s]`, `K (-∞, s)`, `L (-∞, s]` and `L (-∞, s)`, then the expectations of
`(K univ) ^ 2`, `(L univ) ^ 2` and `K univ * L univ` agree. When the expected product is
finite, this implies `K univ = L univ` almost surely.
For `κ` and `η` this is applied to their restrictions to the predictable set of times up to `t` at
which the sum of the masses of `(⊥, s]` is at most `n`, on a set of finite measure in the initial
σ-algebra. This localization makes the expected product finite. The bound `n` includes
the jump at the current time, because the masses of `(⊥, s]`, and
not only those of `(⊥, s)`, are predictable.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes, Volume II*,
  second edition, Springer, 2008, Theorem 14.1.VII and Proposition 14.2.V.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace TauCeti

section TotalMass

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [MeasurableSpace ι]

/-- Two s-finite kernels `K` and `L` almost surely have the same total mass if they give the
same expected integral to `s ↦ K (-∞, s] + K (-∞, s)`, and also to `s ↦ L (-∞, s] + L (-∞, s)`.
The order is jointly measurable and the product of the total masses has finite expectation. -/
theorem _root_.MeasurableSet.ae_measure_univ_eq_of_lintegral_eq {K L : Kernel Ω ι}
    [IsSFiniteKernel K] [IsSFiniteKernel L] {P : Measure Ω}
    (hA : MeasurableSet {p : ι × ι | p.2 ≤ p.1})
    (hfin : ∫⁻ ω, K ω univ * L ω univ ∂P ≠ ∞)
    (h : ∫⁻ ω, ∫⁻ s, (K ω (Iic s) + K ω (Iio s)) ∂K ω ∂P =
      ∫⁻ ω, ∫⁻ s, (K ω (Iic s) + K ω (Iio s)) ∂L ω ∂P)
    (h' : ∫⁻ ω, ∫⁻ s, (L ω (Iic s) + L ω (Iio s)) ∂K ω ∂P =
      ∫⁻ ω, ∫⁻ s, (L ω (Iic s) + L ω (Iio s)) ∂L ω ∂P) :
    ∀ᵐ ω ∂P, K ω univ = L ω univ := by
  have hadd (M N : Kernel Ω ι) [IsSFiniteKernel M] [IsSFiniteKernel N] :
      ∫⁻ ω, ∫⁻ s, (N ω (Iic s) + N ω (Iio s)) ∂M ω ∂P =
        ∫⁻ ω, ∫⁻ s, N ω (Iic s) ∂M ω ∂P + ∫⁻ ω, ∫⁻ s, N ω (Iio s) ∂M ω ∂P := by
    have hmeas (ω : Ω) : Measurable fun s ↦ N ω (Iic s) := measurable_measure_prodMk_left hA
    simp only [lintegral_add_left (hmeas _)]
    apply lintegral_add_left
    simpa [Kernel.prod_apply, Measure.prod_apply hA, preimage_ofPred_eq, Iic_def] using
      (M ×ₖ N).measurable_coe hA
  have parts (M N : Kernel Ω ι) [IsSFiniteKernel M] [IsSFiniteKernel N] :=
    M.lintegral_measure_Iic_add_lintegral_measure_Iio (P := P) N hA
  rw [hadd, hadd] at h h'
  refine (K.measurable_coe .univ).aemeasurable.ae_eq_of_lintegral_mul_self_add_le
    (L.measurable_coe .univ).aemeasurable hfin (le_of_eq ?_)
  have hLK := parts L K
  simp only [mul_comm (L _ univ)] at hLK
  rw [← parts K K, ← parts L L, two_mul, h, ← h']
  nth_rw 1 [← parts K L]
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

private lemma levelSet_inter_Ioc [LinearOrder ι] [OrderBot ι] {ω : Ω} :
    {s | (s, ω) ∈ levelSet φ S n t} ∩ Ioc ⊥ t =
      {s | (s, ω) ∈ levelSet φ S n t} ∩ Ioi ⊥ :=
  Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, (mem_levelSet.1 h.1).1⟩⟩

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
  have hlow := (lowerClosure {s | (s, ω) ∈ levelSet φ S n t}).lower
  refine (measure_mono (inter_subset_inter_left _ subset_lowerClosure)).trans ?_
  rw [← setLIntegral_one, hlow.setLIntegral_inter_Ioi_eq_iSup]
  refine iSup₂_le fun r hr ↦ ?_
  obtain ⟨s, hs, hrs⟩ := mem_lowerClosure.1 hr
  have h := mem_levelSet.1 hs
  rw [setLIntegral_one, indicator_of_mem h.2.1]
  exact ((measure_mono (Ioc_subset_Ioc_right hrs)).trans (hμ s)).trans h.2.2

end Localization

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {κ η : Kernel Ω ι}

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] in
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

section FixedHorizon

variable [OpensMeasurableSpace ι]

/-- Suppose the masses of `(⊥, s]` for `κ` are predictable and almost surely finite at `s = t`.
If `η` gives the same expected integrals to predictable processes on `(⊥, t]`, its
mass of `(⊥, t]` is also almost surely finite. -/
theorem _root_.Measurable.ae_measure_Ioc_ne_top [SigmaFiniteFiltration P 𝓕]
    (hκ : Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioc ⊥ p.1))
    {t : ι} (hfin : ∀ᵐ ω ∂P, κ ω (Ioc ⊥ t) ≠ ∞)
    (h : ∀ H : ι × Ω → ℝ≥0∞, Measurable[𝓕.predictable] H →
      ∫⁻ ω, ∫⁻ s in Ioc ⊥ t, H (s, ω) ∂κ ω ∂P =
        ∫⁻ ω, ∫⁻ s in Ioc ⊥ t, H (s, ω) ∂η ω ∂P) :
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
          have heq := h ((levelSet φ (S n) n t).indicator 1) (measurable_const.indicator (hD n))
          rw [lintegral_measure_eq κ (ae_of_all P (hDs n)),
            lintegral_measure_eq η (ae_of_all P (hDs n))] at heq
          simpa only [levelSet_inter_Ioc] using heq.symm
      _ ≤ ∫⁻ ω, (S n).indicator (fun _ ↦ (n : ℝ≥0∞)) ω ∂P := lintegral_mono fun ω ↦
          measure_levelSet_inter_Ioi_le fun _ ↦ le_rfl
      _ = n * P (S n) := lintegral_indicator_const (𝓕.le ⊥ _ (hS n)) _
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ((le_trim _).trans_lt
          (measure_spanningSets_lt_top _ n))
  filter_upwards [ae_all_iff.2 key, hfin] with ω hω hωfin
  obtain ⟨n, hn, hle, -⟩ := exists_levelSet_section_eq (P := P) (𝓕 := 𝓕) (hφ ω) hωfin
  exact hω n ⟨hn, hle⟩

omit [SecondCountableTopology ι] in
/-- Let `κ` be almost surely finite up to time `t`. The restriction of `κ` to the sections of a
level set after the initial time is almost surely a random finite measure `K`, and on
the level set the masses of `(-∞, s]` and `(-∞, s)` for `K` are those of `(⊥, s]` and `(⊥, s)` for
`κ`. -/
private lemma exists_kernel_ae_eq_restrict_levelSet {t : ι}
    (hfin : ∀ᵐ ω ∂P, κ ω (Ioc ⊥ t) ≠ ∞) {φ : ι × Ω → ℝ≥0∞} (hφm : Measurable φ)
    (hφ : ∀ ω, Monotone fun s ↦ φ (s, ω)) {S : Set Ω} (hS : MeasurableSet S) (n : ℕ) :
    ∃ K : Kernel Ω ι, (∀ ω, IsFiniteMeasure (K ω)) ∧
      ∀ᵐ ω ∂P, K ω = (κ ω).restrict ({s | (s, ω) ∈ levelSet φ S n t} ∩ Ioi ⊥) ∧
        ∀ s, (s, ω) ∈ levelSet φ S n t → K ω (Iic s) = κ ω (Ioc ⊥ s) ∧
          K ω (Iio s) = κ ω (Ioo ⊥ s) := by
  obtain ⟨K, hKs, hK⟩ := κ.measurable.aemeasurable.exists_isFiniteMeasure_ae_eq_restrict
    measurableSet_Ioc hfin (measurable_swap ((measurable_fst measurableSet_Iic).inter
      ((measurable_snd hS).inter (hφm measurableSet_Iic))))
  refine ⟨K, hKs, hK.mono fun ω hω ↦ ?_⟩
  have hω' : K ω = (κ ω).restrict ({s | (s, ω) ∈ levelSet φ S n t} ∩ Ioi ⊥) :=
    hω.trans (congrArg _ (Set.ext fun s ↦
      ⟨fun hs ↦ ⟨hs.2, hs.1.1⟩, fun hs ↦ ⟨⟨hs.2, (mem_levelSet.1 hs.1).1⟩, hs.1⟩⟩))
  refine ⟨hω', fun s hs ↦ ?_⟩
  rw [hω']
  exact (isLowerSet_levelSet (hφ ω)).measure_restrict_inter_Ioi_Iic_Iio _ _ hs

omit [OpensMeasurableSpace ι] in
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

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [OpensMeasurableSpace ι] in
/-- Transfer a test on the localized kernel back to the original time interval. -/
private lemma lintegral_levelSet {φ : ι × Ω → ℝ≥0∞} {S : Set Ω} {n : ℕ} {t : ι}
    {V : ι × Ω → ℝ≥0∞} {W : Ω → ι → ℝ≥0∞} {M : Kernel Ω ι}
    (hD : ∀ ω, MeasurableSet {s | (s, ω) ∈ levelSet φ S n t})
    (hM : ∀ᵐ ω ∂P, M ω = (κ ω).restrict ({s | (s, ω) ∈ levelSet φ S n t} ∩ Ioi ⊥))
    (hW : ∀ᵐ ω ∂P, ∀ s, (s, ω) ∈ levelSet φ S n t → W ω s = V (s, ω)) :
    ∫⁻ ω, ∫⁻ s, W ω s ∂M ω ∂P =
      ∫⁻ ω, ∫⁻ s in Ioc ⊥ t, (levelSet φ S n t).indicator V (s, ω) ∂κ ω ∂P := by
  refine lintegral_lintegral_eq_of_restrict (ae_of_all P hD)
    (by simpa only [levelSet_inter_Ioc] using hM) ?_
  filter_upwards [hM, hW] with ω hMω hWω
  rw [hMω]
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_left
    ((ae_restrict_mem (hD ω)).mono fun s hs ↦ hWω s hs)

/-- Two predictable random measures with the same expected integrals on `(⊥, t]` of predictable
integrands almost surely have the same finite mass there if one of these masses is
almost surely finite. -/
theorem _root_.Measurable.ae_measure_Ioc_eq [SigmaFiniteFiltration P 𝓕]
    (hκ : Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioc ⊥ p.1))
    (hη : Measurable[𝓕.predictable] fun p : ι × Ω ↦ η p.2 (Ioc ⊥ p.1)) {t : ι}
    (hfin : ∀ᵐ ω ∂P, κ ω (Ioc ⊥ t) ≠ ∞)
    (h : ∀ H : ι × Ω → ℝ≥0∞, Measurable[𝓕.predictable] H →
      ∫⁻ ω, ∫⁻ s in Ioc ⊥ t, H (s, ω) ∂κ ω ∂P =
        ∫⁻ ω, ∫⁻ s in Ioc ⊥ t, H (s, ω) ∂η ω ∂P) :
    ∀ᵐ ω ∂P, η ω (Ioc ⊥ t) ≠ ∞ ∧ κ ω (Ioc ⊥ t) = η ω (Ioc ⊥ t) := by
  have hfin' := hκ.ae_measure_Ioc_ne_top hfin h
  set S : ℕ → Set Ω := spanningSets (P.trim (𝓕.le ⊥))
  have hS (n : ℕ) : MeasurableSet[𝓕 ⊥] (S n) := measurableSet_spanningSets _ n
  set φ : ι × Ω → ℝ≥0∞ := fun p ↦ κ p.2 (Ioc ⊥ p.1) + η p.2 (Ioc ⊥ p.1)
  have hφm : Measurable[𝓕.predictable] φ := hκ.add hη
  have hφm' : Measurable φ := hφm.mono 𝓕.predictable_le_prod le_rfl
  have hφ (ω : Ω) : Monotone fun s ↦ φ (s, ω) := fun _ _ hst ↦
    add_le_add (measure_mono (Ioc_subset_Ioc_right hst)) (measure_mono (Ioc_subset_Ioc_right hst))
  have hIoo {κ : Kernel Ω ι} (hκ : Measurable[𝓕.predictable] fun p ↦ κ p.2 (Ioc ⊥ p.1)) :
      Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioo ⊥ p.1) :=
    Adapted.measurable_measure_Ioo_predictable fun t ↦ (IsStronglyPredictable.stronglyAdapted
      (u := fun t ω ↦ κ ω (Ioc ⊥ t)) hκ.stronglyMeasurable t).measurable
  have key (n : ℕ) : ∀ᵐ ω ∂P, κ ω ({s | (s, ω) ∈ levelSet φ (S n) n t} ∩ Ioi ⊥) =
      η ω ({s | (s, ω) ∈ levelSet φ (S n) n t} ∩ Ioi ⊥) := by
    have hD := measurableSet_levelSet hφm (hS n) n t
    obtain ⟨K, hKm, hK⟩ := exists_kernel_ae_eq_restrict_levelSet hfin hφm' hφ (𝓕.le ⊥ _ (hS n)) n
    obtain ⟨L, hLm, hL⟩ := exists_kernel_ae_eq_restrict_levelSet hfin' hφm' hφ (𝓕.le ⊥ _ (hS n)) n
    -- `K` and `L` give the same expected integrals to predictable integrands on the level set.
    have heq {V : ι × Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] V) {W : Ω → ι → ℝ≥0∞}
        (hW : ∀ᵐ ω ∂P, ∀ s, (s, ω) ∈ levelSet φ (S n) n t → W ω s = V (s, ω)) :
        ∫⁻ ω, ∫⁻ s, W ω s ∂K ω ∂P = ∫⁻ ω, ∫⁻ s, W ω s ∂L ω ∂P := by
      have hDs (ω : Ω) : MeasurableSet {s | (s, ω) ∈ levelSet φ (S n) n t} :=
        measurable_prodMk_right (𝓕.predictable_le_prod _ hD)
      rw [lintegral_levelSet hDs (hK.mono fun _ h ↦ h.1) hW,
        lintegral_levelSet hDs (hL.mono fun _ h ↦ h.1) hW]
      exact h _ (hV.indicator hD)
    have hKu := hK.mono fun ω h ↦ (congrArg (· univ) h.1).trans (Measure.restrict_apply_univ _)
    have hLu := hL.mono fun ω h ↦ (congrArg (· univ) h.1).trans (Measure.restrict_apply_univ _)
    have hKL : ∫⁻ ω, K ω univ * L ω univ ∂P ≠ ∞ := by
      rw [lintegral_congr_ae (hKu.mp (hLu.mono fun ω hL hK ↦ congrArg₂ (· * ·) hK hL))]
      exact lintegral_measure_levelSet_mul_ne_top (fun _ _ ↦ le_self_add)
        (fun _ _ ↦ le_add_self) ((le_trim _).trans_lt (measure_spanningSets_lt_top _ n)).ne n t
    have := K.isSFiniteKernel_of_isFiniteMeasure
    have := L.isSFiniteKernel_of_isFiniteMeasure
    filter_upwards [hKu, hLu, MeasurableSet.ae_measure_univ_eq_of_lintegral_eq
      (measurableSet_le measurable_snd measurable_fst) hKL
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

end FixedHorizon

variable [BorelSpace ι]

/-- **Uniqueness of predictable random measures.** Let `κ` and `η` be random measures on `ι` whose
masses of `(⊥, t]` are predictable, with `κ (⊥, t]` finite. If they give the same expected integral
over the times after `⊥` to every nonnegative predictable process, then almost surely they agree
after the initial time. -/
theorem _root_.Measurable.ae_restrict_Ioi_bot_eq_of_lintegral_predictable_eq
    [SigmaFiniteFiltration P 𝓕]
    (hκ : Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioc ⊥ p.1))
    (hη : Measurable[𝓕.predictable] fun p : ι × Ω ↦ η p.2 (Ioc ⊥ p.1))
    (hfin : ∀ᵐ ω ∂P, ∀ t, κ ω (Ioc ⊥ t) ≠ ∞)
    (h : ∀ H : ι × Ω → ℝ≥0∞, Measurable[𝓕.predictable] H →
      ∫⁻ ω, ∫⁻ s in Ioi ⊥, H (s, ω) ∂κ ω ∂P = ∫⁻ ω, ∫⁻ s in Ioi ⊥, H (s, ω) ∂η ω ∂P) :
    ∀ᵐ ω ∂P, (κ ω).restrict (Ioi ⊥) = (η ω).restrict (Ioi ⊥) := by
  have hmass (t : ι) := hκ.ae_measure_Ioc_eq hη (hfin.mono fun _ h ↦ h t) fun H hH ↦ by
    have ht : MeasurableSet[𝓕.predictable] (Iic t ×ˢ (univ : Set Ω)) :=
      measurableSet_predictable_Iic_prod t .univ
    have heq (ω : Ω) (s : ι) : (Iic t ×ˢ (univ : Set Ω)).indicator H (s, ω) =
        (Iic t).indicator (fun s ↦ H (s, ω)) s := by
      by_cases hs : s ≤ t <;> simp [hs]
    simpa only [heq, setLIntegral_indicator measurableSet_Iic, Iic_inter_Ioi] using
      h _ (hH.indicator ht)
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
  refine Measure.ext_of_Iic' _ _ ?_ ?_ <;>
    simp only [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
  · exact hωfin
  · exact hω

section Marks

variable {E : Type*} [MeasurableSpace E] {κ η : Kernel Ω (ι × E)}

/-- Fix a measurable mark set `B`. Suppose the masses of `(⊥, t] × B` are predictable for both
measures and almost surely finite for every `t` for `κ`. If predictable time-sample tests have equal
expected integrals over `(⊥, ∞) × B`, the measures almost surely agree on `C × B` after `⊥` for
every measurable `C`. -/
theorem _root_.MeasurableSet.ae_forall_measure_inter_Ioi_prod_eq
    [SigmaFiniteFiltration P 𝓕] {B : Set E}
    (hB : MeasurableSet B)
    (hκ : Measurable[𝓕.predictable] fun p : ι × Ω ↦ κ p.2 (Ioc ⊥ p.1 ×ˢ B))
    (hη : Measurable[𝓕.predictable] fun p : ι × Ω ↦ η p.2 (Ioc ⊥ p.1 ×ˢ B))
    (hfin : ∀ᵐ ω ∂P, ∀ t, κ ω (Ioc ⊥ t ×ˢ B) ≠ ∞)
    (h : ∀ H : ι × Ω → ℝ≥0∞, Measurable[𝓕.predictable] H →
      ∫⁻ ω, ∫⁻ p in Ioi ⊥ ×ˢ B, H (p.1, ω) ∂κ ω ∂P =
        ∫⁻ ω, ∫⁻ p in Ioi ⊥ ×ˢ B, H (p.1, ω) ∂η ω ∂P) :
    ∀ᵐ ω ∂P, ∀ C : Set ι, MeasurableSet C →
      κ ω ((C ∩ Ioi ⊥) ×ˢ B) = η ω ((C ∩ Ioi ⊥) ×ˢ B) := by
  have happly (κ : Kernel Ω (ι × E)) (ω : Ω) {C : Set ι} (hC : MeasurableSet C) :
      (κ.restrict (MeasurableSet.univ.prod hB)).map Prod.fst ω C = κ ω (C ×ˢ B) := by
    rw [Kernel.map_apply' _ measurable_fst _ hC, Kernel.restrict_apply,
      Measure.restrict_apply (measurable_fst hC)]
    simp only [← prod_univ, prod_inter_prod, inter_univ, univ_inter]
  have hint (κ : Kernel Ω (ι × E)) {H : ι × Ω → ℝ≥0∞} (hH : Measurable[𝓕.predictable] H) (ω : Ω) :
      ∫⁻ s in Ioi ⊥, H (s, ω) ∂(κ.restrict (MeasurableSet.univ.prod hB)).map Prod.fst ω =
        ∫⁻ p in Ioi ⊥ ×ˢ B, H (p.1, ω) ∂κ ω := by
    have hHω : Measurable fun s ↦ H (s, ω) :=
      (hH.mono 𝓕.predictable_le_prod le_rfl).comp measurable_prodMk_right
    rw [Kernel.map_apply _ measurable_fst, setLIntegral_map measurableSet_Ioi hHω measurable_fst,
      Kernel.restrict_apply,
      Measure.restrict_restrict (measurable_fst measurableSet_Ioi)]
    simp only [← prod_univ, prod_inter_prod, inter_univ, univ_inter]
  have := Measurable.ae_restrict_Ioi_bot_eq_of_lintegral_predictable_eq (P := P) (𝓕 := 𝓕)
    (κ := (κ.restrict (MeasurableSet.univ.prod hB)).map Prod.fst)
    (η := (η.restrict (MeasurableSet.univ.prod hB)).map Prod.fst)
    (by simpa only [happly _ _ measurableSet_Ioc] using hκ)
    (by simpa only [happly _ _ measurableSet_Ioc] using hη)
    (by simpa only [happly _ _ measurableSet_Ioc] using hfin)
    (fun H hH ↦ by simpa only [hint _ hH] using h H hH)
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
  have htest {B : Set E} (hB : MeasurableSet B) (H : ι × Ω → ℝ≥0∞)
      (hH : Measurable[𝓕.predictable] H) :
      ∫⁻ ω, ∫⁻ p in Ioi ⊥ ×ˢ B, H (p.1, ω) ∂κ ω ∂P =
        ∫⁻ ω, ∫⁻ p in Ioi ⊥ ×ˢ B, H (p.1, ω) ∂η ω ∂P := by
    have hind (ω : Ω) (p : ι × E) : B.indicator (fun _ ↦ H (p.1, ω)) p.2 =
        (univ ×ˢ B).indicator (fun p ↦ H (p.1, ω)) p := by
      by_cases hp : p.2 ∈ B <;> simp [hp]
    simpa only [hind, setLIntegral_indicator (MeasurableSet.univ.prod hB), prod_inter_prod,
      univ_inter, inter_univ] using h (fun q ↦ B.indicator (fun _ ↦ H (q.1, q.2.1)) q.2.2)
        (isPredictableIntegrand_iff.2 ((hH.comp measurable_fst).indicator (measurable_snd hB)))
  filter_upwards [(ae_ball_iff hcount).2 fun B hB ↦
    (hCm B hB).ae_forall_measure_inter_Ioi_prod_eq (hκ B (hCm B hB)) (hη B (hCm B hB))
      (hfin.mono fun _ hω t ↦ ne_top_of_le_ne_top (hω t)
        (measure_mono (prod_mono_right (subset_univ B)))) (htest (hCm B hB)), hfin] with ω hω hωfin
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

end TauCeti
