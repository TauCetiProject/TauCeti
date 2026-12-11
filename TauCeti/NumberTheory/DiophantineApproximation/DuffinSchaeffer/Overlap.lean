/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Overlaps of reduced rational approximation sets

The determinant of two distinct reduced fractions is divisible by the gcd of their
denominators. Consequently a common approximant requires the sum of the scaled radii
to reach this gcd. At equality the intersection consists of endpoints and has zero
measure for every measure that vanishes on singletons.

This is the vanishing part of Koukoulopoulos and Maynard, *On the Duffin–Schaeffer
conjecture*, Lemma 5.3, with the factor two in the maximum-radius obstruction.
-/

public section

open Set MeasureTheory

namespace DuffinSchaeffer

/-- Reduced approximation set at denominator q in the closed unit interval. -/
@[expose] def dsSet (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  Icc 0 1 ∩ {x | ∃ a : ℕ, 1 ≤ a ∧ a ≤ q ∧ a.Coprime q ∧
    |x - (a : ℝ) / q| ≤ ψ q / q}

@[simp] theorem dsSet_zero (ψ : ℕ → ℝ) : dsSet ψ 0 = ∅ := by
  ext x
  simp [dsSet]

/-- Each denominator contributes a closed set, including when its radius is negative. -/
theorem isClosed_dsSet (ψ : ℕ → ℝ) (q : ℕ) : IsClosed (dsSet ψ q) := by
  let s := (Finset.Icc 1 q).filter (fun a ↦ a.Coprime q)
  have he : dsSet ψ q = Icc 0 1 ∩ ⋃ a ∈ s, {x : ℝ | |x - (a : ℝ) / q| ≤ ψ q / q} := by
    ext x
    simp [dsSet, s, and_assoc, and_left_comm, and_comm]
  rw [he]
  refine isClosed_Icc.inter (s.finite_toSet.isClosed_biUnion fun a _ ↦ ?_)
  exact isClosed_le (by fun_prop) continuous_const

/-- Distinct reduced denominators force the absolute determinant of their
numerators and denominators to be at least the gcd of their denominators. -/
theorem gcd_le_abs_det {a b q r : ℕ} (ha : a.Coprime q) (hb : b.Coprime r)
    (hne : q ≠ r) : (q.gcd r : ℝ) ≤ |(a : ℝ) * r - b * q| := by
  have hn : a * r ≠ b * q := by
    intro he
    apply hne
    apply Nat.dvd_antisymm
    · exact ha.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
    · exact hb.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  have h₁ : q.gcd r ∣ a * r := dvd_mul_of_dvd_right (Nat.gcd_dvd_right q r) a
  have h₂ : q.gcd r ∣ b * q := dvd_mul_of_dvd_right (Nat.gcd_dvd_left q r) b
  rcases lt_or_gt_of_ne hn with h | h
  · have hlt : (a : ℝ) * r < b * q := by exact_mod_cast h
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact (show (q.gcd r : ℝ) ≤ ((b * q - a * r : ℕ) : ℝ) by
      exact_mod_cast Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₂ h₁)) |>.trans_eq
        (by simp [Nat.cast_sub h.le])
  · have hlt : (b : ℝ) * q < a * r := by exact_mod_cast h
    rw [abs_of_pos (sub_pos.mpr hlt)]
    exact (show (q.gcd r : ℝ) ≤ ((a * r - b * q : ℕ) : ℝ) by
      exact_mod_cast Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₁ h₂)) |>.trans_eq
        (by simp [Nat.cast_sub h.le])

/-- A point common to two rational windows bounds the absolute determinant. -/
theorem abs_det_le_scaled_radii {a b q r : ℕ} (hq : (0 : ℝ) < q) (hr : (0 : ℝ) < r) {x u v : ℝ}
    (hax : |x - (a : ℝ) / q| ≤ u / q) (hbx : |x - (b : ℝ) / r| ≤ v / r) :
    |(a : ℝ) * r - b * q| ≤ r * u + q * v := by
  have H := abs_sub_le ((a : ℝ) / q) x ((b : ℝ) / r)
  rw [abs_sub_comm ((a : ℝ) / q) x] at H
  have HH := mul_le_mul_of_nonneg_right (H.trans (add_le_add hax hbx)) (mul_nonneg hq.le hr.le)
  rw [← abs_of_nonneg (mul_nonneg hq.le hr.le), ← abs_mul, abs_of_nonneg (mul_nonneg hq.le hr.le)]
    at HH
  convert HH using 1 <;> field_simp

/-- A common approximant forces the sum of the two scaled radii to reach the gcd. -/
theorem gcd_le_add_of_mem_inter {ψ : ℕ → ℝ} {x : ℝ} {q r : ℕ} (hne : q ≠ r)
    (hx : x ∈ dsSet ψ q ∩ dsSet ψ r) : (q.gcd r : ℝ) ≤ r * ψ q + q * ψ r := by
  obtain ⟨⟨_, a, ha₁, haq, ha, hax⟩, ⟨_, b, hb₁, hbr, hb, hbx⟩⟩ := hx
  apply (gcd_le_abs_det ha hb hne).trans
  exact abs_det_le_scaled_radii (by exact_mod_cast (by omega : 0 < q))
    (by exact_mod_cast (by omega : 0 < r)) hax hbx

/-- The factor two in the maximum-radius obstruction is essential. -/
theorem disjoint_dsSet_of_two_mul_max_lt_gcd {ψ : ℕ → ℝ} {q r : ℕ} (hne : q ≠ r)
    (h : 2 * max (r * ψ q) (q * ψ r) < (q.gcd r : ℝ)) : Disjoint (dsSet ψ q) (dsSet ψ r) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have H := gcd_le_add_of_mem_inter hne ⟨hx, hy⟩
  have H₁ := le_max_left (r * ψ q) (q * ψ r)
  have H₂ := le_max_right (r * ψ q) (q * ψ r)
  linarith

/-- At the equality boundary any common point is a left or right endpoint of
a denominator-q interval, so every atomless measure assigns the overlap zero mass. -/
theorem measure_inter_dsSet_eq_zero_of_add_le_gcd (μ : Measure ℝ) [NullSingletonClass μ]
    {ψ : ℕ → ℝ} {q r : ℕ} (hne : q ≠ r) (h : r * ψ q + q * ψ r ≤ (q.gcd r : ℝ)) :
    μ (dsSet ψ q ∩ dsSet ψ r) = 0 := by
  let c := fun a : ℕ ↦ (a : ℝ) / q
  let B := ⋃ a : ℕ, {c a - ψ q / q, c a + ψ q / q}
  have hz : μ B = 0 := measure_iUnion_null fun _ ↦
    ((Set.finite_singleton _).insert _).measure_zero μ
  apply measure_mono_null _ hz
  rintro x ⟨⟨_, a, ha₁, haq, ha, hax⟩, ⟨_, b, hb₁, hbr, hb, hbx⟩⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have ht : |x - (a : ℝ) / q| ≤ q * |x - c a| / q := by simp [c, hq.ne']
  have H := (h.trans (gcd_le_abs_det ha hb hne)).trans (abs_det_le_scaled_radii hq hr ht hbx)
  have he : |x - c a| = ψ q / q := le_antisymm hax ((div_le_iff₀ hq).mpr (by
    have := (mul_le_mul_iff_right₀ hr).mp (le_of_add_le_add_right H)
    linarith))
  apply mem_iUnion.mpr
  refine ⟨a, ?_⟩
  rcases abs_cases (x - c a) with h | h
  · exact Or.inr (show x = c a + ψ q / q by rw [h.1] at he; linarith)
  · exact Or.inl (show x = c a - ψ q / q by rw [h.1] at he; linarith)

end DuffinSchaeffer
