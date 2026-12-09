/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.GeometricTail

/-!
# Stopped oscillations of adapted sequences

For a sequence `f` adapted to a filtration `F` indexed by `ℤ`, the oscillation of `f` revealed
from time `k` on is `‖f n - f (k - 1)‖` for `n ≥ k`. This file records the distributional
control of these oscillations at stopping times that drives the adapted John–Nirenberg
inequality.

`TauCeti.StoppedOscillationBound μ F f a η` says that for every time `k`, every `A ∈ F k` and
every stopping time `τ ≥ k` on `A`, the part of `A` where `τ` is finite and
`‖f τ - f (k - 1)‖ > a` has measure at most `η μ(A)`.

* `TauCeti.StoppedOscillationBound.of_deterministic_times`: a bound at deterministic times,
  `μ(A ∩ {‖f n - f (k - 1)‖ > a}) ≤ η μ(A)` for `k ≤ n` and `A ∈ F k`, gives the stopped bound
  at height `2 a` and fraction `2 η`.
* `TauCeti.StoppedOscillationBound.measure_inter_add_lt_iSup_le`: the stopped bound at height `a`
  turns into a recursive tail estimate for the maximal oscillation
  `M = sup_{n ≥ k} ‖f n - f (k - 1)‖`, namely `μ(A ∩ {M > t + a}) ≤ η μ(A ∩ {M > t})`.
  The two times involved are the first time the oscillation from `k` exceeds `t`, and the first
  time after it that the oscillation restarted there exceeds `a`.
* `TauCeti.StoppedOscillationBound.eLpNorm_indicator_iSup_le`: consequently, by
  `TauCeti.eLpNorm_le_of_measure_add_lt_le_mul`, for `η < 1` every moment of the maximal
  oscillation on `A` is bounded: `‖1_A M‖ₚ ≤ (1 - η ^ (1 / p))⁻¹ a μ(A) ^ (1 / p)` for `p ≥ 1`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 187–191.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} [SeminormedAddCommGroup E] {μ : Measure Ω}
  {F : Filtration ℤ m} {f : ℤ → Ω → E}

/-- A distributional bound for the oscillations of `f` tested at stopping times: for every time
`k`, every `A ∈ F k` and every stopping time `τ` with `τ ≥ k` on `A`, the part of `A` where `τ`
is finite and the oscillation `‖f τ - f (k - 1)‖` exceeds `a` has measure at most `η μ(A)`. -/
def StoppedOscillationBound (μ : Measure Ω) (F : Filtration ℤ m) (f : ℤ → Ω → E) (a : ℝ≥0)
    (η : ℝ≥0∞) : Prop :=
  ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → ∀ τ : Ω → WithTop ℤ, IsStoppingTime F τ →
    (∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) →
      μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ (a : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ}) ≤ η * μ A

namespace StoppedOscillationBound

/-- A stopped oscillation bound persists at a larger height and a larger fraction. -/
theorem mono {a a' : ℝ≥0} {η η' : ℝ≥0∞} (h : StoppedOscillationBound μ F f a η) (ha : a ≤ a')
    (hη : η ≤ η') : StoppedOscillationBound μ F f a' η' := by
  intro k A hA τ hτ hkτ
  calc μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ (a' : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ})
      ≤ μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ (a : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ}) :=
        measure_mono <| inter_subset_inter_right _ fun _ ⟨j, hj, hlt⟩ ↦
          ⟨j, hj, lt_of_le_of_lt (by exact_mod_cast ha) hlt⟩
    _ ≤ η * μ A := h k A hA τ hτ hkτ
    _ ≤ η' * μ A := by gcongr

/-- The truncation at a deterministic horizon `n` of the event in
`TauCeti.StoppedOscillationBound.of_deterministic_times`. On `A ∩ {τ = j}` with `j ≤ n`, an
oscillation above `2 a` at time `j` forces either `‖f n - f (k - 1)‖ > a` or `‖f n - f j‖ > a`,
and the second alternative is controlled by the deterministic bound started at time `j + 1`. -/
private theorem measure_inter_le_two_mul_of_deterministic_times {a : ℝ≥0} {η : ℝ≥0∞}
    (h : ∀ k n : ℤ, k ≤ n → ∀ A, MeasurableSet[F k] A →
      μ (A ∩ {ω | (a : ℝ≥0∞) < ‖f n ω - f (k - 1) ω‖ₑ}) ≤ η * μ A)
    {k n : ℤ} (hkn : k ≤ n) {A : Set Ω} (hA : MeasurableSet[F k] A) {τ : Ω → WithTop ℤ}
    (hτ : IsStoppingTime F τ) (hkτ : ∀ ω ∈ A, (k : WithTop ℤ) ≤ τ ω) :
    μ (A ∩ {ω | ∃ j : ℤ, j ≤ n ∧ τ ω = j ∧ ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ}) ≤
      2 * η * μ A := by
  have hAτ (j : ℤ) (hj : k ≤ j) : MeasurableSet[F j] (A ∩ {ω | τ ω = j}) :=
    (F.mono hj _ hA).inter (hτ.measurableSet_eq_of_countable j)
  have hsub : A ∩ {ω | ∃ j : ℤ, j ≤ n ∧ τ ω = j ∧
      ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ} ⊆
      (A ∩ {ω | (a : ℝ≥0∞) < ‖f n ω - f (k - 1) ω‖ₑ}) ∪ ⋃ j ∈ Finset.Ico k n,
        A ∩ {ω | τ ω = j} ∩ {ω | (a : ℝ≥0∞) < ‖f n ω - f (j + 1 - 1) ω‖ₑ} := by
    rintro ω ⟨hωA, j, hjn, hτj, hlt⟩
    by_cases hn : (a : ℝ≥0∞) < ‖f n ω - f (k - 1) ω‖ₑ
    · exact Or.inl ⟨hωA, hn⟩
    rw [not_lt] at hn
    push_cast at hlt
    -- Since `‖f j - f (k - 1)‖ ≤ ‖f n - f j‖ + ‖f n - f (k - 1)‖`, the increment is large.
    have hinc : (a : ℝ≥0∞) < ‖f n ω - f j ω‖ₑ := by
      refine lt_of_not_ge fun hj ↦ absurd hlt (not_lt.2 ?_)
      calc ‖f j ω - f (k - 1) ω‖ₑ = ‖-(f n ω - f j ω) + (f n ω - f (k - 1) ω)‖ₑ := by
            congr 1; abel
        _ ≤ ‖f n ω - f j ω‖ₑ + ‖f n ω - f (k - 1) ω‖ₑ :=
            (eNorm_add_le _ _).trans_eq (by rw [eNorm_neg])
        _ ≤ 2 * a := by rw [two_mul]; gcongr
    have hkj : k ≤ j := by exact_mod_cast hτj ▸ hkτ ω hωA
    have hjn' : j < n := lt_of_le_of_ne hjn fun hjn' ↦ by simp [hjn'] at hinc
    exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_Ico.2 ⟨hkj, hjn'⟩, ⟨hωA, hτj⟩,
      by rwa [add_sub_cancel_right]⟩)
  calc _ ≤ μ (A ∩ {ω | (a : ℝ≥0∞) < ‖f n ω - f (k - 1) ω‖ₑ}) +
          ∑ j ∈ Finset.Ico k n, μ (A ∩ {ω | τ ω = j} ∩
            {ω | (a : ℝ≥0∞) < ‖f n ω - f (j + 1 - 1) ω‖ₑ}) :=
        (measure_mono hsub).trans <| (measure_union_le _ _).trans <| by
          gcongr; exact measure_biUnion_finset_le _ _
    _ ≤ η * μ A + ∑ j ∈ Finset.Ico k n, η * μ (A ∩ {ω | τ ω = j}) := by
        gcongr with j hj
        · exact h k n hkn A hA
        · have hj' := Finset.mem_Ico.1 hj
          exact h (j + 1) n (by omega) _ (F.mono (by omega) _ (hAτ j hj'.1))
    _ = η * μ A + η * μ (⋃ j ∈ Finset.Ico k n, A ∩ {ω | τ ω = j}) := by
        rw [← Finset.mul_sum, measure_biUnion_finset]
        · intro i _ j _ hij
          exact Disjoint.mono inf_le_right inf_le_right <|
            disjoint_left.2 fun ω hi hj ↦ hij (WithTop.coe_injective (hi.symm.trans hj))
        · exact fun j hj ↦ F.le j _ (hAτ j (Finset.mem_Ico.1 hj).1)
    _ ≤ η * μ A + η * μ A := by
        gcongr
        exact iUnion₂_subset fun _ _ ↦ inter_subset_left
    _ = 2 * η * μ A := by ring

/-- **Stopped oscillations from deterministic times.** If for all `k ≤ n` and `A ∈ F k` the
oscillation `‖f n - f (k - 1)‖` exceeds `a` on at most a fraction `η` of `A`, then the same holds
at stopping times with height `2 a` and fraction `2 η`. -/
theorem of_deterministic_times {a : ℝ≥0} {η : ℝ≥0∞}
    (h : ∀ k n : ℤ, k ≤ n → ∀ A, MeasurableSet[F k] A →
      μ (A ∩ {ω | (a : ℝ≥0∞) < ‖f n ω - f (k - 1) ω‖ₑ}) ≤ η * μ A) :
    StoppedOscillationBound μ F f (2 * a) (2 * η) := by
  intro k A hA τ hτ hkτ
  -- Truncate the event at the horizons `k + N` and let `N` tend to infinity.
  set B : ℕ → Set Ω := fun N ↦ A ∩ {ω | ∃ j : ℤ, j ≤ k + N ∧ τ ω = j ∧
    ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ}
  have hmono : Monotone B := by
    rintro M N hMN ω ⟨hωA, j, hj, hrest⟩
    exact ⟨hωA, j, hj.trans (by omega), hrest⟩
  have hU : A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ ((2 * a : ℝ≥0) : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ} ⊆
      ⋃ N, B N := by
    rintro ω ⟨hωA, j, hτj, hlt⟩
    exact mem_iUnion.2 ⟨(j - k).toNat, hωA, j, by omega, hτj, hlt⟩
  exact (measure_mono hU).trans <| hmono.measure_iUnion.trans_le <| iSup_le fun N ↦
    measure_inter_le_two_mul_of_deterministic_times h (by omega) hA hτ hkτ

/-- Pathwise step of `TauCeti.StoppedOscillationBound.measure_inter_add_lt_iSup_le`. If the
oscillation from `k` exceeds `t + a` at some time `j ≥ k`, then it first exceeds `t` at a finite
time `i`, and the oscillation restarted at `i` first exceeds `a` at a finite time `j'`. -/
private theorem exists_hittingAfter_restart {t a : ℝ≥0∞} {k j : ℤ} {ω : Ω} (hkj : k ≤ j)
    (hj : t + a < ‖f j ω - f (k - 1) ω‖ₑ) :
    ∃ i : ℤ, hittingAfter (fun l ω ↦ ‖f l ω - f (k - 1) ω‖ₑ) (Ioi t) k ω = i ∧
      ∃ j' : ℤ, hittingAfter (fun l ω ↦ ‖f l ω - f (i - 1) ω‖ₑ) (Ioi a) i ω = j' ∧
        a < ‖f j' ω - f (i - 1) ω‖ₑ := by
  obtain ⟨i, hτi, hki, -⟩ :=
    exists_hittingAfter_eq_int (u := fun l ω ↦ ‖f l ω - f (k - 1) ω‖ₑ) (s := Ioi t)
      ⟨j, hkj, lt_of_le_of_lt le_self_add hj⟩
  have hij : i ≤ j := by
    by_contra hji
    exact notMem_of_lt_hittingAfter (hτi ▸ WithTop.coe_lt_coe.2 (not_le.1 hji)) hkj
      (lt_of_le_of_lt le_self_add hj)
  -- Before time `i` the oscillation from `k` stays at most `t`.
  have hprev : ‖f (i - 1) ω - f (k - 1) ω‖ₑ ≤ t := by
    rcases eq_or_lt_of_le hki with rfl | hki'
    · simp
    · have := notMem_of_lt_hittingAfter (u := fun l ω ↦ ‖f l ω - f (k - 1) ω‖ₑ) (s := Ioi t)
        (hτi ▸ WithTop.coe_lt_coe.2 (sub_one_lt i)) (by omega : k ≤ i - 1)
      exact not_lt.1 (mem_Ioi.not.1 this)
  have hja : a < ‖f j ω - f (i - 1) ω‖ₑ := by
    refine lt_of_add_lt_add_left (a := t) ?_
    calc t + a < ‖f j ω - f (k - 1) ω‖ₑ := hj
      _ = ‖(f j ω - f (i - 1) ω) + (f (i - 1) ω - f (k - 1) ω)‖ₑ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖f j ω - f (i - 1) ω‖ₑ + t := (eNorm_add_le _ _).trans (by gcongr)
      _ = t + ‖f j ω - f (i - 1) ω‖ₑ := add_comm _ _
  obtain ⟨j', hσj', -, hj'⟩ :=
    exists_hittingAfter_eq_int (u := fun l ω ↦ ‖f l ω - f (i - 1) ω‖ₑ) (s := Ioi a) ⟨j, hij, hja⟩
  exact ⟨i, hτi, j', hσj', hj'⟩

/-- **Tail recursion from stopped oscillations.** If the oscillations of a strongly adapted `f`
satisfy the stopped bound at height `a` with fraction `η`, then on every `A ∈ F k` the maximal
oscillation `M = sup_{n ≥ k} ‖f n - f (k - 1)‖` satisfies
`μ(A ∩ {M > t + a}) ≤ η μ(A ∩ {M > t})` for every level `t`. -/
theorem measure_inter_add_lt_iSup_le (hf : StronglyAdapted F f) {a : ℝ≥0} {η : ℝ≥0∞}
    (h : StoppedOscillationBound μ F f a η) {k : ℤ} {A : Set Ω} (hA : MeasurableSet[F k] A)
    (t : ℝ≥0∞) :
    μ (A ∩ {ω | t + a < ⨆ (n : ℤ) (_ : k ≤ n), ‖f n ω - f (k - 1) ω‖ₑ}) ≤
      η * μ (A ∩ {ω | t < ⨆ (n : ℤ) (_ : k ≤ n), ‖f n ω - f (k - 1) ω‖ₑ}) := by
  -- Oscillation events restarted at time `i` are measurable at every time `l ≥ i`.
  have hmeas (i : ℤ) (c : ℝ≥0∞) (l : ℤ) (hl : i ≤ l) :
      MeasurableSet[F l] {ω | ‖f l ω - f (i - 1) ω‖ₑ ∈ Ioi c} :=
    measurableSet_lt measurable_const
      ((hf l).sub ((hf (i - 1)).mono (F.mono (by omega)))).eNorm
  -- `τ` is the first time the oscillation from `k` exceeds `t`; `A` splits along its values.
  set τ := hittingAfter (fun l ω ↦ ‖f l ω - f (k - 1) ω‖ₑ) (Ioi t) k
  have hτ : IsStoppingTime F τ := isStoppingTime_hittingAfter_int (hmeas k t)
  set Aτ : ℤ → Set Ω := fun i ↦ A ∩ {ω | τ ω = i}
  have hAτ (i : ℤ) : MeasurableSet[F i] (Aτ i) := by
    rcases le_or_gt k i with hki | hik
    · exact (F.mono hki _ hA).inter (hτ.measurableSet_eq_of_countable i)
    · convert @MeasurableSet.empty Ω (F i)
      refine eq_empty_of_forall_notMem fun ω hω ↦ not_le.2 hik ?_
      exact WithTop.coe_le_coe.1 ((le_hittingAfter ω).trans_eq hω.2)
  -- On `Aτ i`, apply the stopped bound from time `i` to the first time at which the oscillation
  -- restarted at `i` exceeds `a`.
  have hsub : A ∩ {ω | t + a < ⨆ (n : ℤ) (_ : k ≤ n), ‖f n ω - f (k - 1) ω‖ₑ} ⊆
      ⋃ i, Aτ i ∩ {ω | ∃ j : ℤ, hittingAfter (fun l ω ↦ ‖f l ω - f (i - 1) ω‖ₑ) (Ioi a) i ω = j ∧
        (a : ℝ≥0∞) < ‖f j ω - f (i - 1) ω‖ₑ} := by
    rintro ω ⟨hωA, hω⟩
    simp only [mem_ofPred_eq, lt_iSup_iff] at hω
    obtain ⟨j, hkj, hj⟩ := hω
    obtain ⟨i, hτi, hrest⟩ := exists_hittingAfter_restart hkj hj
    exact mem_iUnion.2 ⟨i, ⟨hωA, hτi⟩, hrest⟩
  have hcover : ⋃ i, Aτ i ⊆ A ∩ {ω | t < ⨆ (n : ℤ) (_ : k ≤ n), ‖f n ω - f (k - 1) ω‖ₑ} := by
    refine iUnion_subset fun i ω ⟨hωA, hτi⟩ ↦ ⟨hωA, ?_⟩
    obtain ⟨l, hkl, hl⟩ : ∃ l, k ≤ l ∧ ‖f l ω - f (k - 1) ω‖ₑ ∈ Ioi t := by
      by_contra hne
      exact WithTop.coe_ne_top <| (hτi : τ ω = i).symm.trans <|
        hittingAfter_eq_top_iff.2 fun l hl hmem ↦ hne ⟨l, hl, hmem⟩
    exact lt_of_lt_of_le (mem_Ioi.1 hl) (le_iSup₂_of_le l hkl le_rfl)
  have hdisj : Pairwise (Function.onFun Disjoint Aτ) := fun i j hij ↦
    Disjoint.mono inf_le_right inf_le_right <|
      disjoint_left.2 fun ω hi hj ↦ hij (WithTop.coe_injective (hi.symm.trans hj))
  calc _ ≤ ∑' i, μ (Aτ i ∩ {ω | ∃ j : ℤ,
          hittingAfter (fun l ω ↦ ‖f l ω - f (i - 1) ω‖ₑ) (Ioi a) i ω = j ∧
            (a : ℝ≥0∞) < ‖f j ω - f (i - 1) ω‖ₑ}) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' i, η * μ (Aτ i) := tsum_le_tsum fun i ↦ h i (Aτ i) (hAτ i) _
        (isStoppingTime_hittingAfter_int (hmeas i a)) fun ω _ ↦ le_hittingAfter ω
    _ = η * μ (⋃ i, Aτ i) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdisj fun i ↦ F.le i _ (hAτ i)]
    _ ≤ _ := by gcongr

/-- **Moments of the maximal oscillation.** If the oscillations of a strongly adapted `f` satisfy
the stopped bound at height `a > 0` with fraction `η`, then on every `A ∈ F k` the maximal
oscillation `M = sup_{n ≥ k} ‖f n - f (k - 1)‖` satisfies, for every `1 ≤ p`,
`‖1_A M‖ₚ ≤ (1 - η ^ (1 / p))⁻¹ a μ(A) ^ (1 / p)`. The bound is finite when `η < 1`, `p < ∞` and
`μ A < ∞`. -/
theorem eLpNorm_indicator_iSup_le (hf : StronglyAdapted F f) {a : ℝ≥0} {η : ℝ≥0∞}
    (h : StoppedOscillationBound μ F f a η) (ha : 0 < a) {k : ℤ} {A : Set Ω}
    (hA : MeasurableSet[F k] A) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (A.indicator fun ω ↦ ⨆ (n : ℤ) (_ : k ≤ n), ‖f n ω - f (k - 1) ω‖ₑ) p μ ≤
      (1 - η ^ (1 / p.toReal))⁻¹ * a * μ A ^ (1 / p.toReal) := by
  set M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ (n : ℤ) (_ : k ≤ n), ‖f n ω - f (k - 1) ω‖ₑ
  have hM : Measurable M := Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦
    ((hf n).mono (F.le n)).sub ((hf (k - 1)).mono (F.le (k - 1))) |>.eNorm
  -- Positive superlevel sets of `1_A M` are those of `M` inside `A`.
  have hlevel (c : ℝ≥0∞) : {ω | c < A.indicator M ω} = A ∩ {ω | c < M ω} := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  refine eLpNorm_le_of_measure_add_lt_le_mul (hM.indicator (F.le k _ hA)).aemeasurable
    (ae_of_all _ fun ω hω ↦ indicator_of_notMem hω _) ha (fun t _ ↦ ?_) hp
  rw [hlevel, hlevel]
  exact h.measure_inter_add_lt_iSup_le hf hA t

end StoppedOscillationBound

end TauCeti
