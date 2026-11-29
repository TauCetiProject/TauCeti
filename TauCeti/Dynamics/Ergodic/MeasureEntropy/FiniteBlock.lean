/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Dynamics.Ergodic.MeasureOrbitAverage
public import TauCeti.InformationTheory.LabelEntropy
import Mathlib.Analysis.Convex.Jensen
import TauCeti.InformationTheory.PartitionEntropy.Finite

/-!
# Finite-block entropy estimates

Short windows starting at all times bound the entropy of a full itinerary up to a cost for
the initial incomplete windows. The starting probability measure need not be invariant.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype ι] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} {a : X → ι}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem monotone_labelEntropy_iteratedPartitionLabel (T : X → X) (a : X → ι) :
    Monotone fun n ↦ labelEntropy μ (iteratedPartitionLabel T a n) := by
  intro n m hnm
  change labelEntropy μ (iteratedPartitionLabel T a n) ≤
    labelEntropy μ (iteratedPartitionLabel T a m)
  rw [← toReal_countablePartitionEntropy, ← toReal_countablePartitionEntropy]
  apply ENNReal.toReal_mono (countablePartitionEntropy_ne_top _ _)
  rw [iteratedPartitionLabel_eq_comp_of_le T a hnm]
  exact countablePartitionEntropy_comp_le _ _

private theorem labelEntropy_iteratedPartitionLabel_add_le (hT : Measurable T)
    (ha : Measurable a) (j q : ℕ) :
    labelEntropy μ (iteratedPartitionLabel T a (j + q)) ≤
      labelEntropy μ (iteratedPartitionLabel T a j) +
        labelEntropy (μ.map (T^[j])) (iteratedPartitionLabel T a q) := by
  let _ : IsProbabilityMeasure (μ.map (T^[j])) :=
    (Measure.isProbabilityMeasure_map_iff (hT.iterate j).aemeasurable).2 inferInstance
  have h₁ := measurable_iteratedPartitionLabel hT ha j
  have h₂ := measurable_iteratedPartitionLabel hT ha q
  have hh := countablePartitionEntropy_pair_le_add (μ := μ) h₁ (h₂.comp (hT.iterate j))
  change countablePartitionEntropy μ
    (fun x ↦ (iteratedPartitionLabel T a j x, iteratedPartitionLabel T a q (T^[j] x))) ≤ _ at hh
  rw [← countablePartitionEntropy_iteratedPartitionLabel_add] at hh
  have hcomp : countablePartitionEntropy μ (iteratedPartitionLabel T a q ∘ T^[j]) =
      countablePartitionEntropy (μ.map (T^[j])) (iteratedPartitionLabel T a q) :=
    (countablePartitionEntropy_comp_of_measurePreserving
      ⟨hT.iterate j, rfl⟩ h₂)
  change _ ≤ _ + countablePartitionEntropy μ (iteratedPartitionLabel T a q ∘ T^[j]) at hh
  rw [hcomp] at hh
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨countablePartitionEntropy_ne_top _ _, countablePartitionEntropy_ne_top _ _⟩) hh
  rwa [ENNReal.toReal_add (countablePartitionEntropy_ne_top _ _)
    (countablePartitionEntropy_ne_top _ _), toReal_countablePartitionEntropy,
    toReal_countablePartitionEntropy, toReal_countablePartitionEntropy] at hr

/-- The entropies of length-q windows bound q times the entropy of an itinerary of length n,
up to the initial boundary term. The window laws start from the corresponding pushforwards of
the original probability measure. -/
theorem mul_labelEntropy_iteratedPartitionLabel_le_sum (hT : Measurable T)
    (ha : Measurable a) (n q : ℕ) :
    q * labelEntropy μ (iteratedPartitionLabel T a n) ≤
      (∑ j ∈ Finset.range n, labelEntropy (μ.map (T^[j])) (iteratedPartitionLabel T a q)) +
        q * q * Real.log (Fintype.card ι) := by
  let g (j : ℕ) := labelEntropy μ (iteratedPartitionLabel T a (min j n))
  have hstep (j : ℕ) (hj : j ∈ Finset.range n) :
      g (j + q) - g j ≤ labelEntropy (μ.map (T^[j])) (iteratedPartitionLabel T a q) := by
    have hj' := (Finset.mem_range.1 hj).le
    apply sub_le_iff_le_add.2
    change labelEntropy μ (iteratedPartitionLabel T a (min (j + q) n)) ≤ _
    have hG : g j = labelEntropy μ (iteratedPartitionLabel T a j) := by
      dsimp only [g]
      rw [min_eq_left hj']
    rw [hG]
    exact
      (monotone_labelEntropy_iteratedPartitionLabel (μ := μ) T a (min_le_left (j + q) n)).trans
        (labelEntropy_iteratedPartitionLabel_add_le (μ := μ) hT ha j q |>.trans_eq (add_comm _ _))
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_sub_distrib] at hsum
  have htel := Finset.sum_range_add g q n
  have htel' := Finset.sum_range_add g n q
  have htail : ∑ j ∈ Finset.range q, g (n + j) =
      q * labelEntropy μ (iteratedPartitionLabel T a n) := by
    calc
      _ = ∑ _j ∈ Finset.range q, labelEntropy μ (iteratedPartitionLabel T a n) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [g]
        rw [min_eq_right (Nat.le_add_right n j)]
      _ = _ := by simp [nsmul_eq_mul]
  have heq : (∑ j ∈ Finset.range n, g (j + q)) - ∑ j ∈ Finset.range n, g j =
      q * labelEntropy μ (iteratedPartitionLabel T a n) - ∑ j ∈ Finset.range q, g j := by
    rw [Nat.add_comm q n] at htel
    simp only [Nat.add_comm q] at htel
    rw [htail] at htel'
    linarith
  rw [heq] at hsum
  have hshort (j : ℕ) (hj : j ∈ Finset.range q) : g j ≤ q * Real.log (Fintype.card ι) := by
    have hm := (labelEntropy_nonneg_le_log_card
      (μ := μ) (measurable_iteratedPartitionLabel hT ha (min j n))).2
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hm
    have hlog : 0 ≤ Real.log (Fintype.card ι) := by
      obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
      have : Nonempty ι := ⟨a x⟩
      exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    exact hm.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (min_le_left j n).trans (Finset.mem_range.1 hj).le) hlog)
  have hshort' := Finset.sum_le_sum hshort
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hshort'
  linarith

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Entropy is concave under finite averages of the orbit laws. -/
theorem sum_labelEntropy_map_iterate_le_mul_labelEntropy_measureOrbitAverage (hT : Measurable T)
    {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ Finset.range n, labelEntropy (μ.map (T^[j])) a) ≤
      n * labelEntropy (measureOrbitAverage T μ n) a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let u (i : ι) (j : ℕ) := (μ.map (T^[j])).real (a ⁻¹' {i})
  have hprob (j : ℕ) : IsProbabilityMeasure (μ.map (T^[j])) :=
    (Measure.isProbabilityMeasure_map_iff (hT.iterate j).aemeasurable).2 inferInstance
  have hw : (∑ _j ∈ Finset.range n, (n : ℝ)⁻¹) = 1 := by
    simp [nsmul_eq_mul, hn'.ne']
  have he (i : ι) : (measureOrbitAverage T μ n).real (a ⁻¹' {i}) =
      ∑ j ∈ Finset.range n, (n : ℝ)⁻¹ * u i j := by
    rw [measureReal_def, measureOrbitAverage_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_sum, Finset.mul_sum]
    · rfl
    · intro j _
      let _ := hprob j
      exact measure_ne_top _ _
  have hJ (i : ι) := Real.concaveOn_negMulLog.le_map_sum (t := Finset.range n)
    (w := fun _ ↦ (n : ℝ)⁻¹) (p := u i) (fun _ _ ↦ inv_nonneg.2 hn'.le) hw
    (fun j _ ↦ show u i j ∈ Ici 0 from measureReal_nonneg)
  have hm (i : ι) : (∑ j ∈ Finset.range n, Real.negMulLog (u i j)) ≤
      n * Real.negMulLog ((measureOrbitAverage T μ n).real (a ⁻¹' {i})) := by
    rw [mul_comm (n : ℝ)]
    apply (div_le_iff₀ hn').1
    rw [div_eq_inv_mul, Finset.mul_sum, he]
    simpa only [smul_eq_mul] using hJ i
  simp only [labelEntropy_def]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hm i

/-- The full itinerary entropy is bounded by the q-block entropy of the orbit average,
with an explicit boundary error. -/
theorem mul_labelEntropy_iteratedPartitionLabel_le_measureOrbitAverage (hT : Measurable T)
    (ha : Measurable a) {n : ℕ} (hn : 0 < n) (q : ℕ) :
    q * labelEntropy μ (iteratedPartitionLabel T a n) ≤
      n * labelEntropy (measureOrbitAverage T μ n) (iteratedPartitionLabel T a q) +
        q * q * Real.log (Fintype.card ι) :=
  (mul_labelEntropy_iteratedPartitionLabel_le_sum hT ha n q).trans <|
    add_le_add
      (sum_labelEntropy_map_iterate_le_mul_labelEntropy_measureOrbitAverage
        (a := iteratedPartitionLabel T a q) hT hn) le_rfl

end TauCeti
