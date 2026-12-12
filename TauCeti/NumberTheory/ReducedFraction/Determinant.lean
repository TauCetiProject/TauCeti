/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Determinants of reduced fractions

For two numerators `a, b` and denominators `q, r`, we count pairs with prescribed
determinant `a * r - b * q` or with determinant in a bounded window. The normalization
by `q.gcd r` also gives a coprimality restriction when both fractions are reduced.

Each signed level has at most `q.gcd r` pairs with first numerator in `[1, q]`.
Each allowed positive absolute level accounts for at most two signed levels.
For reduced fractions the absolute normalized determinant is coprime to the product
of the denominators after dividing each by their gcd.

## References

D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
Ann. of Math. 192 (2020), 251–307, §5, Lemma 5.3, pp. 264–265.
-/

public section

/-- Distinct reduced denominators force the absolute determinant of their
numerators and denominators to be at least the gcd of their denominators. -/
theorem Nat.gcd_le_abs_mul_sub_mul_of_coprime {a b q r : ℕ} (ha : a.Coprime q) (hb : b.Coprime r)
    (hne : q ≠ r) : (q.gcd r : ℝ) ≤ |(a : ℝ) * r - b * q| := by
  have hn : a * r ≠ b * q := by
    intro he
    apply hne
    apply Nat.dvd_antisymm
    · exact ha.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
    · exact hb.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  have h₁ : q.gcd r ∣ a * r := dvd_mul_of_dvd_right (Nat.gcd_dvd_right q r) a
  have h₂ : q.gcd r ∣ b * q := dvd_mul_of_dvd_right (Nat.gcd_dvd_left q r) b
  let d : ℤ := (a : ℤ) * r - b * q
  have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  have hdiv : (q.gcd r : ℤ) ∣ d := by
    apply _root_.dvd_sub
    · exact_mod_cast h₁
    · exact_mod_cast h₂
  obtain ⟨z, hz⟩ := hdiv
  have habs : q.gcd r ∣ d.natAbs :=
    ⟨z.natAbs, by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hz⟩
  have hbound := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd)) habs
  calc
    (q.gcd r : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast hbound
    _ = _ := by simp [Nat.cast_natAbs, Int.cast_abs, d]

/-- A normalized determinant of two reduced fractions is coprime to both stripped
denominators; prime factors from their product cannot occur in its absolute value. -/
theorem Nat.coprime_normalized_det {a b q r : ℕ} (hg : 0 < q.gcd r)
    (ha : a.Coprime q) (hb : b.Coprime r) :
    (((a : ℤ) * (r / q.gcd r : ℕ) - b * (q / q.gcd r : ℕ)).natAbs).Coprime
      ((q / q.gcd r) * (r / q.gcd r)) := by
  let g := q.gcd r
  let u := q / g
  let v := r / g
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hau : a.Coprime u := ha.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q r))
  have hbv : b.Coprime v := hb.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q r))
  have h₁ := (Nat.isCoprime_iff_coprime.mpr (hau.mul_left huv.symm)).add_mul_right_left (-(b : ℤ))
  have h₂ := (Nat.isCoprime_iff_coprime.mpr (hbv.mul_left huv)).neg_left.add_mul_right_left (a : ℤ)
  have A : IsCoprime ((a : ℤ) * v - b * u) (u : ℤ) := by
    simpa [sub_eq_add_neg, neg_mul] using h₁
  have B : IsCoprime ((a : ℤ) * v - b * u) (v : ℤ) := by
    simpa [sub_eq_add_neg, add_comm] using h₂
  have H := Int.isCoprime_iff_gcd_eq_one.mp (A.mul_right B)
  apply Nat.coprime_iff_gcd_eq_one.mpr
  simpa only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast] using H

/-- For a fixed signed determinant and first numerator in `[1, q]`, there are at most
`q.gcd r` pairs. The second numerator is unrestricted. -/
theorem Nat.card_le_gcd_of_det_constant {q r : ℕ}
    (s : Finset (ℕ × ℕ)) (ha : ∀ p ∈ s, 1 ≤ p.1 ∧ p.1 ≤ q)
    (hdet : ∀ p ∈ s, ∀ z ∈ s, (p.1 : ℤ) * r - p.2 * q = (z.1 : ℤ) * r - z.2 * q) :
    s.card ≤ q.gcd r := by
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have := ha p hp; omega
    simp [hs]
  let k := q / q.gcd r
  have hkg : k * q.gcd r = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q r)
  have hk : 0 < k := Nat.pos_of_ne_zero fun he ↦ hq.ne' (by simpa [he] using hkg.symm)
  let label := fun p : ℕ × ℕ ↦ (p.1 - 1) / k
  rw [← Finset.card_range (q.gcd r)]
  apply Finset.card_le_card_of_injOn label
  · intro p hp
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    rw [mul_comm, hkg]
    have := ha p hp
    omega
  · intro p hp z hz he
    have H := hdet p hp z hz
    have HH : p.1 * r + z.2 * q = z.1 * r + p.2 * q := by
      exact_mod_cast (show (p.1 : ℤ) * r + z.2 * q = (z.1 : ℤ) * r + p.2 * q by linarith)
    have hm : p.1 * r ≡ z.1 * r [MOD q] := by
      simpa only [Nat.ModEq, Nat.add_mul_mod_self_right] using congrArg (· % q) HH
    have hmk : p.1 ≡ z.1 [MOD k] := Nat.ModEq.cancel_right_div_gcd hq hm
    have hp₁ := (ha p hp).1
    have hz₁ := (ha z hz).1
    have hrm : (p.1 - 1) % k = (z.1 - 1) % k := by
      apply Nat.ModEq.add_right_cancel' 1
      simpa [Nat.sub_add_cancel hp₁, Nat.sub_add_cancel hz₁] using hmk
    have hquo : (p.1 - 1) / k = (z.1 - 1) / k := by simpa only [label] using he
    have hpz : p.1 = z.1 := by
      have e := Nat.mod_add_div (p.1 - 1) k
      rw [hrm, hquo, Nat.mod_add_div] at e
      omega
    apply Prod.ext hpz
    rw [hpz] at H
    exact_mod_cast (show (p.2 : ℤ) = z.2 by
      have h' : (p.2 : ℤ) * q = z.2 * q := by linarith
      exact mul_right_cancel₀ (by exact_mod_cast hq.ne') h')

/-- If all determinants are nonzero and bounded in magnitude by `D`, count their possible
normalized magnitudes satisfying `P`. Each magnitude has two signs and each signed level has
at most `q.gcd r` pairs with first numerator in `[1, q]`. -/
theorem Nat.card_le_gcd_mul_card_filter_of_abs_det_le {q r : ℕ} (s : Finset (ℕ × ℕ))
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ p ∈ s, P (((p.1 : ℤ) * (r / q.gcd r : ℕ) - p.2 * (q / q.gcd r : ℕ)).natAbs))
    (ha : ∀ p ∈ s, 1 ≤ p.1 ∧ p.1 ≤ q) {D : ℝ}
    (hn : ∀ p ∈ s, (p.1 : ℤ) * r - p.2 * q ≠ 0)
    (hbound : ∀ p ∈ s, |(p.1 : ℝ) * r - p.2 * q| ≤ D) :
    s.card ≤ q.gcd r * (2 * ((Finset.Icc 1 ⌊D / q.gcd r⌋₊).filter P).card) := by
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have := ha p hp; omega
    simp [hs]
  let g := q.gcd r
  let k := ⌊D / g⌋₊
  let f := fun p : ℕ × ℕ ↦ (p.1 : ℤ) * (r / g : ℕ) - p.2 * (q / g : ℕ)
  let L := (Finset.Icc 1 k).filter P
  let t := (L.image (fun i : ℕ ↦ (i : ℤ))) ∪ (L.image (fun i : ℕ ↦ -(i : ℤ)))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have H (p : ℕ × ℕ) : f p * g = (p.1 : ℤ) * r - p.2 * q := by
    have hu : ((q / g : ℕ) : ℤ) * g = q := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left q r)
    have hv : ((r / g : ℕ) : ℤ) * g = r := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right q r)
    simp only [f]
    rw [sub_mul, mul_assoc, mul_assoc, hu, hv]
  have hc : t.card ≤ 2 * L.card := by
    rw [two_mul]
    exact (Finset.card_union_le ..).trans (add_le_add Finset.card_image_le Finset.card_image_le)
  refine le_trans (Finset.card_le_mul_card_image_of_maps_to (t := t) (f := f) ?_ _ ?_)
    (Nat.mul_le_mul_left _ hc)
  · intro p hp
    have hf : f p ≠ 0 := fun h ↦ hn p hp (by simpa [h] using (H p).symm)
    have hreal : (f p : ℝ) * g = (p.1 : ℝ) * r - p.2 * q := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (H p)
    have hmag : ((f p).natAbs : ℝ) ≤ D / g := by
      apply (le_div_iff₀ (by exact_mod_cast hg : (0 : ℝ) < g)).mpr
      have hb := hbound p hp
      rw [← hreal, abs_mul, abs_of_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g)] at hb
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hb
    have hD := (abs_nonneg _).trans (hbound p hp)
    have hh : (f p).natAbs ≤ k := (Nat.le_floor_iff (div_nonneg hD (by positivity))).mpr hmag
    have hx : (f p).natAbs ∈ L := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hf), hh⟩, hP p hp⟩
    obtain h | h := Int.natAbs_eq (f p)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hx, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hx, h.symm⟩)
  · intro b _
    apply Nat.card_le_gcd_of_det_constant
    · exact fun p hp ↦ ha p (Finset.mem_filter.mp hp).1
    · intro p hp z hz
      have hh := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hz).2.symm
      exact (H p).symm.trans ((congrArg (· * (g : ℤ)) hh).trans (H z))

/-- Count numerator pairs with first numerator in `[1, q]` and nonzero absolute determinant
at most `D`, allowing all normalized magnitudes up to `⌊D / q.gcd r⌋₊`. -/
theorem Nat.card_le_gcd_mul_of_abs_det_le {q r : ℕ} (s : Finset (ℕ × ℕ))
    (ha : ∀ p ∈ s, 1 ≤ p.1 ∧ p.1 ≤ q) {D : ℝ}
    (hn : ∀ p ∈ s, (p.1 : ℤ) * r - p.2 * q ≠ 0)
    (hbound : ∀ p ∈ s, |(p.1 : ℝ) * r - p.2 * q| ≤ D) :
    s.card ≤ q.gcd r * (2 * ⌊D / q.gcd r⌋₊) := by
  simpa using Nat.card_le_gcd_mul_card_filter_of_abs_det_le s (fun _ ↦ True)
    (fun _ _ ↦ trivial) ha hn hbound
