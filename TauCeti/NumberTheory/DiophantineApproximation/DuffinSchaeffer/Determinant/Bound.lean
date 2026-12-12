/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.DuffinSchaeffer.Determinant.Count
public import TauCeti.NumberTheory.DiophantineApproximation.DuffinSchaeffer.Determinant.Sieve
public import TauCeti.NumberTheory.DiophantineApproximation.DuffinSchaeffer.Overlap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A sieved determinant-count upper bound for reduced rational overlaps
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace DuffinSchaeffer

/-- A signed determinant window combined with the shorter interval length gives a
gcd-sensitive upper bound for the intersection measure, including beyond the vanishing regime. -/
theorem volume_inter_dsSet_le_coprime_det_count {q r : ℕ} (hne : q ≠ r)
    (ψ : ℕ → ℝ) :
    volume (dsSet ψ q ∩ dsSet ψ r) ≤
      ((q.gcd r * (2 * ((Finset.Icc 1 ⌊(r * ψ q + q * ψ r) / q.gcd r⌋₊).filter
        (fun i ↦ i.Coprime ((q / q.gcd r) * (r / q.gcd r)))).card) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * min (ψ q / q) (ψ r / r)) := by
  classical
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · simp
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · simp
  let D := r * ψ q + q * ψ r
  let unitLevel := fun i : ℕ ↦ i.Coprime ((q / q.gcd r) * (r / q.gcd r))
  let levels := (Finset.Icc 1 ⌊D / q.gcd r⌋₊).filter unitLevel
  let window := fun (a t : ℕ) ↦ {x : ℝ | |x - (a : ℝ) / t| ≤ ψ t / t}
  let pairs := ((Finset.Icc 1 q) ×ˢ (Finset.Icc 1 r)).filter fun p : ℕ × ℕ ↦
    p.1.Coprime q ∧ p.2.Coprime r ∧ |(p.1 : ℝ) * r - p.2 * q| ≤ D
  let B := fun p : ℕ × ℕ ↦ window p.1 q ∩ window p.2 r
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hc : pairs.card ≤ q.gcd r * (2 * levels.card) := by
    apply card_le_of_abs_det_le_filter
    · intro p hp
      obtain ⟨ha, hb, _⟩ := (Finset.mem_filter.mp hp).2
      exact coprime_normalized_det (Nat.gcd_pos_of_pos_left _ hq) ha hb
    · exact fun p hp ↦ Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp he
      obtain ⟨ha, hb, _⟩ := (Finset.mem_filter.mp hp).2
      have hh := gcd_le_abs_det ha hb hne
      have hr0 : (p.1 : ℝ) * r - p.2 * q = 0 := by exact_mod_cast he
      rw [hr0, abs_zero] at hh
      exact (not_le_of_gt (by exact_mod_cast Nat.gcd_pos_of_pos_left r hq)) hh
    · exact fun p hp ↦ (Finset.mem_filter.mp hp).2.2.2
  have hcover : dsSet ψ q ∩ dsSet ψ r ⊆ ⋃ p ∈ pairs, B p := by
    rintro x ⟨⟨_, a, ha₁, haq, ha, hax⟩, ⟨_, b, hb₁, hbr, hb, hbx⟩⟩
    refine mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha₁, haq⟩, Finset.mem_Icc.mpr ⟨hb₁, hbr⟩⟩, ha, hb, ?_⟩, hax, hbx⟩
    exact abs_det_le_scaled_radii hqr hrr hax hbx
  have hvol (p : ℕ × ℕ) : volume (B p) ≤ ENNReal.ofReal (2 * min (ψ q / q) (ψ r / r)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num), ENNReal.ofReal_min]
    have hw (a t : ℕ) : volume (window a t) = ENNReal.ofReal (2 * (ψ t / t)) :=
      Real.volume_closedBall _ _
    exact le_min ((measure_mono inter_subset_left).trans (hw p.1 q).le)
      ((measure_mono inter_subset_right).trans (hw p.2 r).le)
  calc
    _ ≤ volume (⋃ p ∈ pairs, B p) := measure_mono hcover
    _ ≤ ∑ p ∈ pairs, volume (B p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ pairs, ENNReal.ofReal (2 * min (ψ q / q) (ψ r / r)) :=
      Finset.sum_le_sum fun p _ ↦ hvol p
    _ ≤ _ := by simpa [nsmul_eq_mul] using mul_le_mul_left (by exact_mod_cast hc :
      (pairs.card : ℝ≥0∞) ≤ (q.gcd r * (2 * levels.card) : ℕ)) _

/-- Dropping the coprimality condition on levels gives the elementary bound. -/
theorem volume_inter_dsSet_le_det_count {q r : ℕ} (hne : q ≠ r)
    (ψ : ℕ → ℝ) :
    volume (dsSet ψ q ∩ dsSet ψ r) ≤
      ((q.gcd r * (2 * ⌊(r * ψ q + q * ψ r) / q.gcd r⌋₊) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * min (ψ q / q) (ψ r / r)) := by
  refine (volume_inter_dsSet_le_coprime_det_count hne ψ).trans ?_
  gcongr
  simpa using Finset.card_filter_le (Finset.Icc 1 ⌊(r * ψ q + q * ψ r) / q.gcd r⌋₊)
    (fun i ↦ i.Coprime ((q / q.gcd r) * (r / q.gcd r)))

end DuffinSchaeffer
