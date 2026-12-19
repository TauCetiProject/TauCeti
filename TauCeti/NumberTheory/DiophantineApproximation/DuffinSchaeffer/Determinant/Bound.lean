/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ReducedFraction.Determinant
public import TauCeti.NumberTheory.DiophantineApproximation.DuffinSchaeffer.Overlap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A sieved determinant-count upper bound for reduced rational overlaps

Two reduced-fraction windows at distinct denominators can meet only at a nonzero signed
determinant level. Each level has at most gcd(q, r) numerator pairs, and its magnitude after
division by the gcd is coprime to (q / gcd(q, r)) · (r / gcd(q, r)). Each pair contributes
at most the length of the shorter window to the volume of the overlap.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math.
  **192** (2020), 251–307, §5, Lemma 5.3, pp. 264–265.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.DuffinSchaeffer

private theorem det_le_floor {q r : ℕ} (hq : 0 < q) {p : ℕ × ℕ} {D : ℝ}
    (h : |(p.1 : ℝ) * r - p.2 * q| ≤ D) :
    ((p.1 : ℤ) * r - p.2 * q).natAbs ≤ q.gcd r * ⌊D / q.gcd r⌋₊ := by
  have hg := Nat.gcd_pos_of_pos_left r hq
  let z := ((p.1 : ℤ) * r - p.2 * q).natAbs
  have hz : (z : ℝ) ≤ D := by simpa [z, Nat.cast_natAbs] using h
  have hd : q.gcd r ∣ z := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_natAbs, dvd_abs]
    exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_right q r) _)
      (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_left q r) _)
  obtain ⟨i, hi⟩ := hd
  change z ≤ _
  rw [hi]
  apply Nat.mul_le_mul_left
  apply Nat.le_floor
  rw [le_div_iff₀ (by exact_mod_cast hg : (0 : ℝ) < q.gcd r), mul_comm]
  rw [hi, Nat.cast_mul] at hz
  exact hz

/-- For distinct q and r, let g = gcd(q, r) and D = r ψ(q) + q ψ(r). The overlap volume
is at most 2g times the number of positive integers at most D/g coprime to (q/g)(r/g),
times twice the smaller radius. -/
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
  let window (a t : ℕ) := Metric.closedBall ((a : ℝ) / t) (ψ t / t)
  let pairs := ((Finset.Icc 1 q) ×ˢ (Finset.Icc 1 r)).filter fun p : ℕ × ℕ ↦
    p.1.Coprime q ∧ p.2.Coprime r ∧ |(p.1 : ℝ) * r - p.2 * q| ≤ D
  let B := fun p : ℕ × ℕ ↦ window p.1 q ∩ window p.2 r
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hc : pairs.card ≤ q.gcd r * (2 * levels.card) := by
    apply Nat.card_le_gcd_mul_card_filter_of_abs_det_le
    · intro p hp
      obtain ⟨ha, hb, _⟩ := (Finset.mem_filter.mp hp).2
      exact Nat.coprime_normalized_det (Nat.gcd_pos_of_pos_left _ hq) ha hb
    · exact fun p hp ↦ Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp he
      obtain ⟨ha, hb, _⟩ := (Finset.mem_filter.mp hp).2
      have hh := Nat.gcd_le_abs_mul_sub_mul_of_coprime ha hb hne
      rw [he, abs_zero] at hh
      exact (not_le_of_gt (by exact_mod_cast Nat.gcd_pos_of_pos_left r hq)) hh
    · exact fun p hp ↦ det_le_floor hq (Finset.mem_filter.mp hp).2.2.2
  have hcover : dsSet ψ q ∩ dsSet ψ r ⊆ ⋃ p ∈ pairs, B p := by
    rintro x ⟨hxq, hxr⟩
    obtain ⟨_, a, ha₁, haq, ha, hax⟩ := mem_dsSet.mp hxq
    obtain ⟨_, b, hb₁, hbr, hb, hbx⟩ := mem_dsSet.mp hxr
    refine mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha₁, haq⟩, Finset.mem_Icc.mpr ⟨hb₁, hbr⟩⟩, ha, hb, ?_⟩, ?_, ?_⟩
    · exact abs_det_le_scaled_radii hqr hrr hax hbx
    · simpa only [window, Metric.mem_closedBall, Real.dist_eq] using hax
    · simpa only [window, Metric.mem_closedBall, Real.dist_eq] using hbx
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
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr

/-- For distinct q and r, the overlap volume is at most 2g ⌊D/g⌋₊ times twice the smaller
radius, where g = gcd(q, r) and D = r ψ(q) + q ψ(r). -/
theorem volume_inter_dsSet_le_det_count {q r : ℕ} (hne : q ≠ r)
    (ψ : ℕ → ℝ) :
    volume (dsSet ψ q ∩ dsSet ψ r) ≤
      ((q.gcd r * (2 * ⌊(r * ψ q + q * ψ r) / q.gcd r⌋₊) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * min (ψ q / q) (ψ r / r)) := by
  refine (volume_inter_dsSet_le_coprime_det_count hne ψ).trans ?_
  gcongr
  simpa using Finset.card_filter_le (Finset.Icc 1 ⌊(r * ψ q + q * ψ r) / q.gcd r⌋₊)
    (fun i ↦ i.Coprime ((q / q.gcd r) * (r / q.gcd r)))

end TauCeti.DuffinSchaeffer
