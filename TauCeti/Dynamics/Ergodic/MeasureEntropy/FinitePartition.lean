/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr
public import TauCeti.InformationTheory.LabelEntropy
public import TauCeti.InformationTheory.PartitionEntropy.Conditional
import TauCeti.InformationTheory.PartitionEntropy.Finite

/-!
# Entropy rates under conditional entropy, and the finite-partition formula

For a measure-preserving map `T` of a probability space and measurable countable labels `a`, `b`,
the entropy rate of `a` exceeds that of `b` by at most the conditional entropy of `a` given `b`:
`h(T, a) ≤ h(T, b) + H(a | b)`. Consequently the entropy rate is continuous on finite labels for
the Rokhlin distance `H(a | b) + H(b | a)`, and truncating a label of finite entropy shows that
the Kolmogorov–Sinai entropy `TauCeti.measureEntropy μ T` is the supremum of the entropy rates of
the measurable finite labels.

## Main results

* `TauCeti.conditionalPartitionEntropy_iteratedPartitionLabel_le_of_forall`: comparison of the
  itineraries of two labels under two maps.
* `TauCeti.conditionalPartitionEntropy_iteratedPartitionLabel_le_mul`: for measure-preserving `T`,
  `H(join_n a | join_n b) ≤ n * H(a | b)`.
* `TauCeti.partitionEntropyRate_le_add_of_forall_conditionalPartitionEntropy_le`: if
  `H(join_n a | join_n b) ≤ C + n * c` for all `n`, then `h(T, a) ≤ h(T, b) + c`.
* `TauCeti.partitionEntropyRate_le_add_conditionalPartitionEntropy`:
  `h(T, a) ≤ h(T, b) + H(a | b)`.
* `TauCeti.abs_toReal_partitionEntropyRate_sub_le`: on finite labels,
  `|h(T, a) - h(T, b)| ≤ H(a | b) + H(b | a)`.
* `TauCeti.measureEntropy_eq_iSup_fin`: `h(T)` is the supremum of the entropy rates of measurable
  labels into `Fin n`, `n : ℕ`; the value `∞` is retained.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, §§4.1–4.3, pp. 103–108; Problems 4.8–4.9,
  p. 130. Entropies there are in base 2; here they use natural logarithms.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {X ι κ : Type*} {mX : MeasurableSpace X} {μ : Measure X} {T : X → X}

section Countable

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ] {a : X → ι} {b : X → κ}

/-- **Comparison of itineraries under two maps.** If each of the first `n` observations of `a`
along `T` has conditional entropy at most `δ` given one of the first `N` observations of `b` along
`S`, then the length-`n` itinerary of `a` under `T` has conditional entropy at most `n * δ` given
the length-`N` itinerary of `b` under `S`. -/
theorem conditionalPartitionEntropy_iteratedPartitionLabel_le_of_forall
    [IsZeroOrProbabilityMeasure μ] {S T : X → X} (hS : Measurable S) (hT : Measurable T)
    {a : X → ι} {b : X → κ} (ha : Measurable a) (hb : Measurable b) {n N : ℕ} {δ : ℝ≥0∞}
    (h : ∀ j < n, ∃ k < N, conditionalPartitionEntropy μ (a ∘ T^[j]) (b ∘ S^[k]) ≤ δ) :
    conditionalPartitionEntropy μ (iteratedPartitionLabel T a n) (iteratedPartitionLabel S b N) ≤
      n * δ := by
  have hb' := measurable_iteratedPartitionLabel hS hb N
  induction n with
  | zero =>
    refine le_of_le_of_eq (conditionalPartitionEntropy_le _ hb') ?_
    rw [iteratedPartitionLabel_zero, countablePartitionEntropy_const, Nat.cast_zero, zero_mul]
  | succ n ih =>
    obtain ⟨k, hk, hδ⟩ := h n n.lt_succ_self
    have hlast : conditionalPartitionEntropy μ (iteratedPartitionLabel T a 1 ∘ T^[n])
        (iteratedPartitionLabel S b N) ≤ δ := by
      rw [iteratedPartitionLabel_one, Function.comp_assoc]
      refine (conditionalPartitionEntropy_comp_le _ _ hb').trans <|
        (conditionalPartitionEntropy_le_comp _ hb' fun w ↦ w ⟨k, hk⟩).trans ?_
      rwa [show (fun w ↦ w ⟨k, hk⟩) ∘ iteratedPartitionLabel S b N = b ∘ S^[k] from
        funext fun x ↦ by simp]
    rw [iteratedPartitionLabel_add T a n 1, Nat.cast_succ, add_mul, one_mul]
    exact (conditionalPartitionEntropy_comp_le _ _ hb').trans <|
      (conditionalPartitionEntropy_pair_left_le_add (measurable_iteratedPartitionLabel hT ha n)
        ((measurable_iteratedPartitionLabel hT ha 1).comp (hT.iterate n)) hb').trans <|
        add_le_add (ih fun j hj ↦ h j (hj.trans n.lt_succ_self)) hlast

/-- For a measure-preserving map under a probability measure (or the zero measure), the
conditional entropy of the length-`n` itinerary of `a` given that of `b` is at most
`n * H(a | b)`. -/
theorem conditionalPartitionEntropy_iteratedPartitionLabel_le_mul [IsZeroOrProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (ha : Measurable a) (hb : Measurable b) (n : ℕ) :
    conditionalPartitionEntropy μ (iteratedPartitionLabel T a n) (iteratedPartitionLabel T b n) ≤
      n * conditionalPartitionEntropy μ a b :=
  conditionalPartitionEntropy_iteratedPartitionLabel_le_of_forall hT.measurable hT.measurable ha hb
    fun j hj ↦ ⟨j, hj,
      (conditionalPartitionEntropy_comp_of_measurePreserving (hT.iterate j) ha hb).le⟩

/-- If the conditional entropy of the length-`n` itinerary of `a` given that of `b` grows at most
like `C + n * c`, then `h(T, a) ≤ h(T, b) + c`. -/
theorem partitionEntropyRate_le_add_of_forall_conditionalPartitionEntropy_le
    [IsZeroOrProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hb : Measurable b) {C c : ℝ}
    (h : ∀ n, conditionalPartitionEntropy μ (iteratedPartitionLabel T a n)
      (iteratedPartitionLabel T b n) ≤ ENNReal.ofReal (C + n * c)) :
    partitionEntropyRate μ T a ≤ partitionEntropyRate μ T b + ENNReal.ofReal c := by
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C / n + c)) atTop (𝓝 (ENNReal.ofReal c)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).add_const c
  refine le_of_tendsto_of_tendsto (tendsto_partitionEntropyRate hT ha)
    ((tendsto_partitionEntropyRate hT hb).add hlim) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpair : countablePartitionEntropy μ (iteratedPartitionLabel T a n) ≤
      countablePartitionEntropy μ (iteratedPartitionLabel T b n) + ENNReal.ofReal (C + n * c) :=
    (countablePartitionEntropy_comp_le (μ := μ) (fun x ↦
      (iteratedPartitionLabel T a n x, iteratedPartitionLabel T b n x)) Prod.fst).trans <|
      (countablePartitionEntropy_pair_eq_add
        (measurable_iteratedPartitionLabel hT.measurable ha n) _).trans_le (by gcongr; exact h n)
  refine (ENNReal.div_le_div_right hpair _).trans_eq ?_
  rw [ENNReal.add_div, show C / n + c = (C + n * c) / n by field_simp,
    ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_natCast]

/-- **Entropy rate and conditional entropy.** For a measure-preserving map of a probability space
(or the zero measure) and measurable countable labels `a`, `b`,
`h(T, a) ≤ h(T, b) + H(a | b)`. -/
theorem partitionEntropyRate_le_add_conditionalPartitionEntropy [IsZeroOrProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (ha : Measurable a) (hb : Measurable b) :
    partitionEntropyRate μ T a ≤
      partitionEntropyRate μ T b + conditionalPartitionEntropy μ a b := by
  rcases eq_or_ne (conditionalPartitionEntropy μ a b) ∞ with htop | htop
  · simp [htop]
  have h := partitionEntropyRate_le_add_of_forall_conditionalPartitionEntropy_le hT ha hb (C := 0)
    (c := (conditionalPartitionEntropy μ a b).toReal) fun n ↦ by
      rw [zero_add, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal htop]
      exact conditionalPartitionEntropy_iteratedPartitionLabel_le_mul hT ha hb n
  rwa [ENNReal.ofReal_toReal htop] at h

end Countable

/-- **Continuity in the Rokhlin distance.** For a measure-preserving map of a probability space
(or the zero measure) and measurable finite labels `a`, `b`, the entropy rates differ by at most
the Rokhlin distance: `|h(T, a) - h(T, b)| ≤ H(a | b) + H(b | a)`. -/
theorem abs_toReal_partitionEntropyRate_sub_le [IsZeroOrProbabilityMeasure μ] [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {a : X → ι} {b : X → κ} (hT : MeasurePreserving T μ μ)
    (ha : Measurable a) (hb : Measurable b) :
    |(partitionEntropyRate μ T a).toReal - (partitionEntropyRate μ T b).toReal| ≤
      (conditionalPartitionEntropy μ a b).toReal + (conditionalPartitionEntropy μ b a).toReal := by
  have hfa : partitionEntropyRate μ T a ≠ ∞ :=
    ne_top_of_le_ne_top (countablePartitionEntropy_ne_top μ a) (partitionEntropyRate_le μ T a)
  have hfb : partitionEntropyRate μ T b ≠ ∞ :=
    ne_top_of_le_ne_top (countablePartitionEntropy_ne_top μ b) (partitionEntropyRate_le μ T b)
  have hab := conditionalPartitionEntropy_ne_top μ a b
  have hba := conditionalPartitionEntropy_ne_top μ b a
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfb, hab⟩)
    (partitionEntropyRate_le_add_conditionalPartitionEntropy hT ha hb)
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfa, hba⟩)
    (partitionEntropyRate_le_add_conditionalPartitionEntropy hT hb ha)
  rw [ENNReal.toReal_add hfb hab] at h₁
  rw [ENNReal.toReal_add hfa hba] at h₂
  have := ENNReal.toReal_nonneg (a := conditionalPartitionEntropy μ a b)
  have := ENNReal.toReal_nonneg (a := conditionalPartitionEntropy μ b a)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **The finite-partition formula.** For a measure-preserving map of a probability space (or the
zero measure), the Kolmogorov–Sinai entropy is the supremum of the entropy rates of the
measurable finite labels `a : X → Fin n`, the value `∞` included (Sarig 2023, Problem 4.9). -/
theorem measureEntropy_eq_iSup_fin [IsZeroOrProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    measureEntropy μ T =
      ⨆ (n : ℕ) (a : X → Fin n) (_ : Measurable a), partitionEntropyRate μ T a := by
  refine le_antisymm (measureEntropy_le_iff.mpr fun a ha hfin ↦ ?_)
    (iSup₂_le fun n a ↦ iSup_le fun ha ↦ partitionEntropyRate_le_measureEntropy_of_finite T ha)
  -- Truncate `a : X → ℕ` to `min a N`: `h(T, a) ≤ h(T, min a N) + H(a | min a N)`, and the
  -- conditional entropy tends to zero.
  set S := ⨆ (n : ℕ) (a : X → Fin n) (_ : Measurable a), partitionEntropyRate μ T a
  have hq (N : ℕ) : partitionEntropyRate μ T a ≤
      S + conditionalPartitionEntropy μ a fun x ↦ min (a x) N := by
    set q : X → Fin (N + 1) :=
      (fun i : ℕ ↦ (⟨min i N, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N + 1))) ∘ a
    have hq : Measurable q := (measurable_of_countable _).comp ha
    have hqN : (fun i : ℕ ↦ min i N) ∘ a = Fin.val ∘ q := rfl
    refine (partitionEntropyRate_le_add_conditionalPartitionEntropy hT ha
      ((measurable_of_countable fun i : ℕ ↦ min i N).comp ha)).trans (add_le_add ?_ le_rfl)
    rw [hqN, partitionEntropyRate_comp_of_injective T q Fin.val_injective]
    exact le_iSup₂_of_le (N + 1) q (le_iSup_of_le hq le_rfl)
  calc partitionEntropyRate μ T a
      ≤ ⨅ N : ℕ, (S + conditionalPartitionEntropy μ a fun x ↦ min (a x) N) := le_iInf hq
    _ = S + ⨅ N : ℕ, conditionalPartitionEntropy μ a fun x ↦ min (a x) N :=
        ENNReal.add_iInf.symm
    _ ≤ S + 0 := add_le_add le_rfl
        (ge_of_tendsto' (tendsto_conditionalPartitionEntropy_min hfin) fun N ↦ iInf_le _ N)
    _ = S := add_zero S

section FiniteRate

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- The real entropy rate of a finite label is bounded by its length-`n` itinerary entropy
divided by `n` for each positive block length. -/
theorem partitionEntropyRate_toReal_le_div_labelEntropy
    [IsZeroOrProbabilityMeasure μ] [Fintype ι] (ζ : X → ι) {n : ℕ} (hn : 0 < n) :
    (partitionEntropyRate μ T ζ).toReal ≤ labelEntropy μ (iteratedPartitionLabel T ζ n) / n := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hfin : countablePartitionEntropy μ (iteratedPartitionLabel T ζ n) / n ≠ ∞ :=
    ENNReal.div_ne_top (countablePartitionEntropy_ne_top _ _) hn'
  have h := ENNReal.toReal_mono hfin (partitionEntropyRate_le_div hn μ T ζ)
  rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, toReal_countablePartitionEntropy] at h

/-- A label into a finite type has finite entropy rate. -/
theorem partitionEntropyRate_ne_top_of_finite [Finite ι] (ζ : X → ι) :
    partitionEntropyRate μ T ζ ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (partitionEntropyRate_le_div (Nat.zero_lt_succ 0) μ T ζ)
  simp only [Nat.cast_one, div_one]
  exact countablePartitionEntropy_ne_top _ _

end FiniteRate

end TauCeti
