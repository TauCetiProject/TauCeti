/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.InformationTheory.LabelEntropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Measure.Real

/-!
# Fano's inequality for finite labels

For finite-valued labels `X`, `Y` and an estimate `g (Y ω)` of `X ω`, Fano's inequality bounds
the conditional entropy by `binEntropy p + p * log (Fintype.card A - 1)`, where `p` is the
probability of an incorrect estimate. The bound retains the size of the error alphabet, rather
than replacing it by the size of the whole alphabet. It includes singleton alphabets and error
probabilities zero and one.

The unconditional bound with one distinguished value is also provided. Conditioning on each
value of `Y` and averaging this bound yields the conditional version.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Theorem 3.12, inequality (3.18) in the authors' online draft.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset

namespace TauCeti

variable {Ω A B : Type*} [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] {μ : Measure Ω}

/-- The entropy of a finite label is at most the binary entropy of the probability of missing
a fixed value, plus that probability times the logarithm of the number of other values. -/
theorem labelEntropy_le_binEntropy_add_mul_log [IsProbabilityMeasure μ]
    {X : Ω → A} (hX : Measurable X) (a₀ : A) :
    labelEntropy μ X ≤ binEntropy (μ.real {ω | a₀ ≠ X ω}) +
      μ.real {ω | a₀ ≠ X ω} * log (Fintype.card A - 1) := by
  classical
  let s := univ.erase a₀
  let p := fun a ↦ μ.real (X ⁻¹' {a})
  let e := μ.real {ω | a₀ ≠ X ω}
  have he : e = 1 - p a₀ := by
    have hset : {ω | a₀ ≠ X ω} = (X ⁻¹' {a₀})ᶜ := by ext ω; simp [eq_comm]
    simp only [e, hset, measureReal_compl (hX (measurableSet_singleton a₀)),
      probReal_univ, p]
  have hsum : ∑ a ∈ s, p a = e := by
    have h := sum_erase_add univ p (mem_univ a₀)
    rw [sum_measureReal_preimage_singleton_eq_one (hX <| measurableSet_singleton ·)] at h
    linarith
  have hcard : (#s : ℝ) = Fintype.card A - 1 := by
    have : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨a₀⟩
    simp [s, card_erase_of_mem, Nat.cast_sub this]
  have hlog := sum_mul_log_div_le (s := s) (a := p) (b := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ zero_lt_one)
  simp only [sum_const, nsmul_eq_mul, mul_one, div_one, hsum] at hlog
  have hzero : (#s : ℝ) = 0 → e = 0 := by
    intro hs
    have hs' : s = ∅ := card_eq_zero.mp (Nat.cast_eq_zero.mp hs)
    simpa [hs'] using hsum.symm
  rw [mul_log_div_of_zero_imp e (#s) hzero] at hlog
  have hentropy : labelEntropy μ X = negMulLog (p a₀) + ∑ a ∈ s, negMulLog (p a) := by
    rw [labelEntropy_def, ← sum_erase_add univ (fun a ↦ negMulLog (p a)) (mem_univ a₀)]
    exact add_comm _ _
  rw [hentropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hcard]
  have hpa : 1 - e = p a₀ := by linarith
  rw [hpa]
  simp only [negMulLog_def, neg_mul, sum_neg_distrib] at *
  linarith

/-- **Fano's inequality.** For any estimate `g (Y ω)` of a finite-valued label `X ω`, its
conditional entropy is bounded by the binary entropy of the error probability plus the error
probability times `log (Fintype.card A - 1)`. This includes singleton alphabets. -/
theorem condLabelEntropy_le_binEntropy_add_mul_log [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] [IsProbabilityMeasure μ] {X : Ω → A} {Y : Ω → B}
    (hX : Measurable X) (hY : Measurable Y) (g : B → A) :
    condLabelEntropy μ X Y ≤ binEntropy (μ.real {ω | g (Y ω) ≠ X ω}) +
      μ.real {ω | g (Y ω) ≠ X ω} * log (Fintype.card A - 1) := by
  let E := {ω | g (Y ω) ≠ X ω}
  let q := fun b ↦ μ.real (Y ⁻¹' {b})
  let r := fun b ↦ (μ[|Y ⁻¹' {b}]).real E
  have hYb (b : B) : MeasurableSet (Y ⁻¹' {b}) := hY (measurableSet_singleton b)
  have hmass (b : B) : q b * r b = μ.real (Y ⁻¹' {b} ∩ E) := by
    simpa only [q, r, measureReal_def, ENNReal.toReal_mul, mul_comm] using
      congrArg ENNReal.toReal (cond_mul_eq_inter (hYb b) E μ)
  have hsum : ∑ b, q b * r b = μ.real E := by
    simp only [hmass]
    exact sum_measureReal_preimage_singleton_inter hYb E
  have hbound (b : B) :
      q b * labelEntropy μ[|Y ⁻¹' {b}] X ≤
        q b * (binEntropy (r b) + r b * log (Fintype.card A - 1)) := by
    by_cases hb : μ (Y ⁻¹' {b}) = 0
    · simp [q, measureReal_def, hb]
    have := cond_isProbabilityMeasure (μ := μ) hb
    have herror : (μ[|Y ⁻¹' {b}]).real {ω | g b ≠ X ω} = r b := by
      simp only [r, cond_real_apply (hYb b).nullMeasurableSet]
      congr 2
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, E]
      constructor <;> rintro ⟨hb, he⟩ <;> exact ⟨hb, by simpa [hb] using he⟩
    exact mul_le_mul_of_nonneg_left
      (by simpa only [herror] using
        labelEntropy_le_binEntropy_add_mul_log (μ := μ[|Y ⁻¹' {b}]) hX (g b))
      measureReal_nonneg
  have hJ : ∑ b, q b * binEntropy (r b) ≤ binEntropy (μ.real E) := by
    simpa only [smul_eq_mul, hsum] using
      strictConcave_binEntropy.concaveOn.le_map_sum (t := univ) (w := q) (p := r)
        (fun _ _ ↦ measureReal_nonneg)
        (sum_measureReal_preimage_singleton_eq_one hYb)
        (fun _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  calc
    condLabelEntropy μ X Y = ∑ b, q b * labelEntropy μ[|Y ⁻¹' {b}] X :=
      condLabelEntropy_eq_sum_mul_labelEntropy_cond X Y hYb
    _ ≤ ∑ b, q b * (binEntropy (r b) + r b * log (Fintype.card A - 1)) :=
      sum_le_sum fun b _ ↦ hbound b
    _ = (∑ b, q b * binEntropy (r b)) + μ.real E * log (Fintype.card A - 1) := by
      simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, hsum]
    _ ≤ binEntropy (μ.real E) + μ.real E * log (Fintype.card A - 1) :=
      add_le_add hJ le_rfl

end TauCeti
