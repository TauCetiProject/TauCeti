/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed determinant multiplicities and signed determinant windows
-/

public section

namespace DuffinSchaeffer

private def det (q r : ℕ) (p : ℕ × ℕ) : ℤ := p.1 * (r : ℤ) - p.2 * (q : ℤ)

/-- For fixed determinant, there are at most gcd(q,r) possible pairs of numerators. -/
theorem card_le_gcd_of_det_constant {q r : ℕ}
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
    have hquo : (p.1 - 1) / k = (z.1 - 1) / k := he
    have hpz : p.1 = z.1 := by
      have e := Nat.mod_add_div (p.1 - 1) k
      rw [hrm, hquo, Nat.mod_add_div] at e
      omega
    apply Prod.ext hpz
    rw [hpz] at H
    exact_mod_cast (show (p.2 : ℤ) = z.2 by
      have h' : (p.2 : ℤ) * q = z.2 * q := by linarith
      exact mul_right_cancel₀ (by exact_mod_cast hq.ne') h')

/-- Every nonzero determinant is a nonzero multiple of the gcd. In a bounded
window there are at most two signs times the number of positive multiples. -/
theorem card_le_of_abs_det_le {q r : ℕ} (s : Finset (ℕ × ℕ))
    (ha : ∀ p ∈ s, 1 ≤ p.1 ∧ p.1 ≤ q) {D : ℝ}
    (hn : ∀ p ∈ s, (p.1 : ℤ) * r - p.2 * q ≠ 0)
    (hbound : ∀ p ∈ s, |(p.1 : ℝ) * r - p.2 * q| ≤ D) :
    s.card ≤ q.gcd r * (2 * ⌊D / q.gcd r⌋₊) := by
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have := ha p hp; omega
    simp [hs]
  let g := q.gcd r
  let k := ⌊D / g⌋₊
  let f := fun p ↦ det q r p / g
  let t := (Finset.Icc (-(k : ℤ)) k).erase 0
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have H (p : ℕ × ℕ) : f p * g = det q r p := by
    refine Int.ediv_mul_cancel ?_
    have hq' : (g : ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_left q r
    have hr' : (g : ℤ) ∣ r := by exact_mod_cast Nat.gcd_dvd_right q r
    exact dvd_sub (dvd_mul_of_dvd_right hr' _) (dvd_mul_of_dvd_right hq' _)
  have hc : t.card = 2 * k := by
    have he : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) k := by simp
    dsimp [t]
    rw [Finset.card_erase_of_mem he]
    have := Int.card_Icc_of_le _ _ (by omega : -(k : ℤ) ≤ k + 1)
    omega
  rw [← hc]
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) ?_ _ ?_
  · intro p hp
    apply Finset.mem_erase.mpr
    have hf : f p ≠ 0 := fun h ↦ hn p hp (by simpa [h, det] using (H p).symm)
    refine ⟨hf, ?_⟩
    have hreal : (f p : ℝ) * g = (p.1 : ℝ) * r - p.2 * q := by
      simpa [det] using congrArg (Int.cast : ℤ → ℝ) (H p)
    have hmag : ((f p).natAbs : ℝ) ≤ D / g := by
      apply (le_div_iff₀ (by exact_mod_cast hg : (0 : ℝ) < g)).mpr
      rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_nonneg (by positivity : 0 ≤ (g : ℝ)),
        ← abs_mul, hreal]
      exact hbound p hp
    have hD := (abs_nonneg _).trans (hbound p hp)
    have hh : (f p).natAbs ≤ k := (Nat.le_floor_iff (div_nonneg hD (by positivity))).mpr hmag
    have hb : |f p| ≤ (k : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hh
    exact Finset.mem_Icc.mpr (abs_le.mp hb)
  · intro b _
    apply card_le_gcd_of_det_constant
    · exact fun p hp ↦ ha p (Finset.mem_filter.mp hp).1
    · intro p hp z hz
      have hh := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hz).2.symm
      exact (H p).symm.trans ((congrArg (· * (g : ℤ)) hh).trans (H z))

end DuffinSchaeffer
