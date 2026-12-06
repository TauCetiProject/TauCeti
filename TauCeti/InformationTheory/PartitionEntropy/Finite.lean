/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.LabelEntropy
public import TauCeti.InformationTheory.PartitionEntropy
public import Mathlib.Probability.UniformOn
import TauCeti.InformationTheory.PartitionEntropy.Conditional
import TauCeti.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Partition entropy of labels with finitely many values

On a label with finitely many values, the extended partition entropies
`TauCeti.countablePartitionEntropy` and `TauCeti.conditionalPartitionEntropy` are the real
finite-label entropies `TauCeti.labelEntropy` and `TauCeti.condLabelEntropy`, mapped into `ℝ≥0∞`.
Under a probability (or zero) measure, a label taking values almost everywhere in a finite set `s`
has entropy at most `log (card s)`, and a label taking at most `N` values on each fibre of a
conditioning label has conditional entropy at most `log N`.

## Main results

* `TauCeti.countablePartitionEntropy_eq_ofReal_labelEntropy`: under a probability (or zero)
  measure, `countablePartitionEntropy μ a = ENNReal.ofReal (labelEntropy μ a)`.
* `TauCeti.conditionalPartitionEntropy_eq_ofReal_condLabelEntropy`: for every measure,
  `conditionalPartitionEntropy μ a b = ENNReal.ofReal (condLabelEntropy μ a b)`.
* `TauCeti.conditionalPartitionEntropy_ne_top`: for every measure, the conditional partition
  entropy is finite on finite alphabets, like `TauCeti.countablePartitionEntropy_ne_top`.
* `TauCeti.toReal_countablePartitionEntropy` (under a probability or zero measure) and
  `TauCeti.toReal_conditionalPartitionEntropy` (for every measure): their real parts are the
  finite-label entropies.
* `TauCeti.countablePartitionEntropy_le_ofReal_log_card`: under a probability (or zero) measure, a
  measurable label `a` with `a x ∈ s` for every `x`, for a finite set `s`, has
  `H(a) ≤ log (card s)`.
* `TauCeti.countablePartitionEntropy_le_ofReal_log_card_of_ae`: the same bound when `a x ∈ s`
  holds only for almost every `x`.
* `TauCeti.conditionalPartitionEntropy_le_ofReal_log_card`: under a probability (or zero)
  measure, if a measurable label `a` takes at most `N` values on every fibre of a measurable
  label `b`, then `H(a | b) ≤ log N`; the alphabet of `a` may be infinite.
* `TauCeti.countablePartitionEntropy_uniformOn_of_injOn`: a label injective on a finite set `s` has
  entropy `log (card s)` under the uniform law `uniformOn s`.
* `TauCeti.countablePartitionEntropy_uniformOn_univ_id`: the uniform law `uniformOn univ` on a
  finite alphabet `ι` has identity-label entropy `log (card ι)`.
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace TauCeti

variable {X ι κ : Type*} {mX : MeasurableSpace X} {μ : Measure X} [Fintype ι] [Fintype κ]

/-- On a finite alphabet, under a probability (or zero) measure, the partition entropy of a label
is its finite-label entropy. -/
theorem countablePartitionEntropy_eq_ofReal_labelEntropy [IsZeroOrProbabilityMeasure μ]
    (a : X → ι) : countablePartitionEntropy μ a = ENNReal.ofReal (labelEntropy μ a) := by
  rw [labelEntropy_def, countablePartitionEntropy_def, tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
  exact fun _ _ ↦ negMulLog_nonneg measureReal_nonneg measureReal_le_one

/-- On a finite alphabet, under a probability (or zero) measure, the real part of the partition
entropy of a label is its finite-label entropy. -/
theorem toReal_countablePartitionEntropy [IsZeroOrProbabilityMeasure μ] (a : X → ι) :
    (countablePartitionEntropy μ a).toReal = labelEntropy μ a := by
  rw [countablePartitionEntropy_eq_ofReal_labelEntropy,
    ENNReal.toReal_ofReal (labelEntropy_nonneg a)]

/-- On finite alphabets, for every measure, the conditional partition entropy of `a` given `b` is
the finite-label conditional entropy. -/
theorem conditionalPartitionEntropy_eq_ofReal_condLabelEntropy (μ : Measure X) (a : X → ι)
    (b : X → κ) :
    conditionalPartitionEntropy μ a b = ENNReal.ofReal (condLabelEntropy μ a b) := by
  have h i j := measureReal_inter_mul_log_div_nonneg μ (a ⁻¹' {i}) (b ⁻¹' {j})
  rw [conditionalPartitionEntropy_def, tsum_fintype, Fintype.sum_prod_type, condLabelEntropy_def,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ h i j]
  exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ h i j).symm

/-- On finite alphabets, for every measure, the conditional partition entropy is finite. -/
theorem conditionalPartitionEntropy_ne_top {ι κ : Type*} [Finite ι] [Finite κ] (μ : Measure X)
    (a : X → ι) (b : X → κ) : conditionalPartitionEntropy μ a b ≠ ∞ := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [conditionalPartitionEntropy_eq_ofReal_condLabelEntropy]
  exact ENNReal.ofReal_ne_top

/-- On finite alphabets, for every measure, the real part of the conditional partition entropy is
the finite-label conditional entropy. -/
theorem toReal_conditionalPartitionEntropy (μ : Measure X) (a : X → ι) (b : X → κ) :
    (conditionalPartitionEntropy μ a b).toReal = condLabelEntropy μ a b := by
  rw [conditionalPartitionEntropy_eq_ofReal_condLabelEntropy,
    ENNReal.toReal_ofReal (condLabelEntropy_nonneg μ a b)]

/-- **Support bound.** Under a probability measure (or the zero measure), a measurable label whose
values lie in a finite set `s` has entropy at most `log (card s)`. -/
theorem countablePartitionEntropy_le_ofReal_log_card {ι : Type*} [IsZeroOrProbabilityMeasure μ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {a : X → ι} (ha : Measurable a)
    (s : Finset ι) (hs : ∀ x, a x ∈ s) :
    countablePartitionEntropy μ a ≤ ENNReal.ofReal (Real.log s.card) := by
  set b : X → s := fun x ↦ ⟨a x, hs x⟩
  have hb : Measurable b := ha.subtype_mk
  -- `b` is `a` with its codomain corestricted to `s`, so `a` factors through it by definition.
  have hab : Subtype.val ∘ b = a := rfl
  rw [← hab, countablePartitionEntropy_comp_of_injective b Subtype.val_injective]
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  rw [countablePartitionEntropy_eq_ofReal_labelEntropy]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using (labelEntropy_nonneg_le_log_card hb).2

/-- **Almost-everywhere support bound.** Under a probability measure (or the zero measure), a
measurable label whose values lie almost everywhere in a finite set `s` has entropy at most
`log (card s)`. -/
theorem countablePartitionEntropy_le_ofReal_log_card_of_ae {ι : Type*}
    [IsZeroOrProbabilityMeasure μ] [MeasurableSpace ι] [MeasurableSingletonClass ι] {a : X → ι}
    (ha : Measurable a) (s : Finset ι) (hs : ∀ᵐ x ∂μ, a x ∈ s) :
    countablePartitionEntropy μ a ≤ ENNReal.ofReal (Real.log s.card) := by
  classical
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  obtain ⟨x₀, hx₀⟩ := hs.exists
  -- Redirect the null set of points outside `s` to a value inside `s`.
  set a' : X → ι := fun x ↦ if a x ∈ s then a x else a x₀
  have ha' : Measurable a' := Measurable.ite (ha s.measurableSet) ha measurable_const
  rw [countablePartitionEntropy_congr_ae (a' := a') (hs.mono fun x hx ↦ by simp [a', hx])]
  exact countablePartitionEntropy_le_ofReal_log_card ha' s fun x ↦ by
    by_cases hx : a x ∈ s <;> simp [a', hx, hx₀]

open Set ProbabilityTheory in
/-- **Conditional support bound.** Under a probability measure (or the zero measure), if a
measurable label has at most `N` values on each fibre of a measurable label, its
conditional entropy given that label is at most `log N`. -/
theorem conditionalPartitionEntropy_le_ofReal_log_card {A B : Type*}
    [IsZeroOrProbabilityMeasure μ] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {a : X → A} {b : X → B} (ha : Measurable a) (hb : Measurable b) (N : ℕ)
    (hs : ∀ j, ∃ s : Finset A, s.card ≤ N ∧ ∀ x, b x = j → a x ∈ s) :
    conditionalPartitionEntropy μ a b ≤ ENNReal.ofReal (log N) := by
  rw [conditionalPartitionEntropy_eq_tsum_cond a hb]
  calc
    _ ≤ ∑' j, μ (b ⁻¹' {j}) * ENNReal.ofReal (log N) := by
      refine tsum_le_tsum fun j ↦ ?_
      obtain ⟨s, hcard, hmem⟩ := hs j
      set F := b ⁻¹' {j}
      have hF : MeasurableSet F := hb (measurableSet_singleton j)
      by_cases h0 : μ F = 0
      · simp [h0]
      obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h0
      gcongr
      refine (countablePartitionEntropy_le_ofReal_log_card_of_ae ha s
        ((ae_cond_mem hF).mono fun y hy ↦ hmem y hy)).trans ?_
      exact ENNReal.ofReal_le_ofReal (log_le_log
        (by exact_mod_cast Finset.card_pos.mpr ⟨a x, hmem x hx⟩) (by exact_mod_cast hcard))
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right]
      have hsum : ∑' j, μ (b ⁻¹' {j}) ≤ μ Set.univ :=
        (tsum_meas_le_meas_iUnion_of_disjoint μ (fun j ↦ hb (measurableSet_singleton j))
          fun i j hij ↦ (Set.disjoint_singleton.2 hij).preimage b).trans
          (measure_mono (Set.subset_univ _))
      refine (mul_le_mul_left hsum _).trans ?_
      obtain rfl | _ := eq_zero_or_isProbabilityMeasure (μ := μ) <;> simp

/-- **Entropy of a uniform law.** A label that is injective on a finite set `s` has entropy
`log (card s)` under the uniform law `uniformOn s`. -/
theorem countablePartitionEntropy_uniformOn_of_injOn {Y κ : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {s : Finset Y} {b : Y → κ} (hb : Set.InjOn b s) :
    countablePartitionEntropy (ProbabilityTheory.uniformOn (s : Set Y)) b =
      ENNReal.ofReal (log s.card) := by
  classical
  have hν (i : κ) : (ProbabilityTheory.uniformOn (s : Set Y)).real (b ⁻¹' {i}) =
      (s.filter (b · = i)).card / s.card := by
    rw [measureReal_def, ← ProbabilityTheory.uniformOn_inter_self s.finite_toSet,
      show (s : Set Y) ∩ b ⁻¹' {i} = ↑(s.filter (b · = i)) by ext; simp,
      ProbabilityTheory.uniformOn_apply_finset, Finset.inter_filter, Finset.inter_self,
      ENNReal.toReal_div]
    simp
  have hfilter (x : Y) (hx : x ∈ s) : s.filter (b · = b x) = {x} := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ hb h.1 hx h.2, by rintro rfl; exact ⟨hx, rfl⟩⟩
  rw [countablePartitionEntropy_def, tsum_eq_sum (s := s.image b) fun i hi ↦ by
    have : s.filter (b · = i) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx hxi ↦
      hi (Finset.mem_image.2 ⟨x, hx, hxi⟩)
    simp [hν, this], Finset.sum_image fun x hx x' hx' h ↦ hb hx hx' h]
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hν, hfilter x hx]]
  rcases (s.card).eq_zero_or_pos with h0 | hpos
  · simp [h0]
  simp only [Finset.card_singleton, Nat.cast_one, one_div, Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), negMulLog, log_inv]
  congr 1
  field_simp

/-- The uniform law `uniformOn univ` on a finite alphabet `ι` has identity-label entropy
`log (card ι)`. -/
theorem countablePartitionEntropy_uniformOn_univ_id [MeasurableSpace ι]
    [MeasurableSingletonClass ι] :
    countablePartitionEntropy (ProbabilityTheory.uniformOn (Set.univ : Set ι)) id =
      ENNReal.ofReal (log (Fintype.card ι)) := by
  simpa using countablePartitionEntropy_uniformOn_of_injOn (s := Finset.univ) (b := (id : ι → ι))
    (Set.injOn_id _)

end TauCeti
