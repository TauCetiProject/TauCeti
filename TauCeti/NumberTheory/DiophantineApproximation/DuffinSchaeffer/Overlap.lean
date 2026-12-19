/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.NumberTheory.ReducedFraction.Determinant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Overlaps of reduced rational approximation sets

The determinant of two distinct reduced fractions is divisible by the gcd of their
denominators. Consequently a common approximant requires the sum of the scaled radii
to reach this gcd. At equality the intersection consists of endpoints and has zero
measure for every measure that vanishes on singletons.

## References

D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
Ann. of Math. 192 (2020), 251–307, §5, Lemma 5.3, pp. 264–265.
The disjointness criterion uses the factor two in the maximum-radius obstruction.
-/

public section

open Set MeasureTheory

namespace TauCeti.DuffinSchaeffer

/-- Reduced approximation set at denominator q in the closed unit interval. -/
def dsSet (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  Icc 0 1 ∩ {x | ∃ a : ℕ, 1 ≤ a ∧ a ≤ q ∧ a.Coprime q ∧
    |x - (a : ℝ) / q| ≤ ψ q / q}

/-- A point belongs to a reduced window when it is in the unit interval and
within the prescribed radius of a reduced fraction of denominator q. -/
@[simp] theorem mem_dsSet {ψ : ℕ → ℝ} {q : ℕ} {x : ℝ} :
    x ∈ dsSet ψ q ↔ x ∈ Icc 0 1 ∧ ∃ a : ℕ, 1 ≤ a ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ) / q| ≤ ψ q / q := Iff.rfl

@[simp] theorem dsSet_zero (ψ : ℕ → ℝ) : dsSet ψ 0 = ∅ := by
  ext x
  simp

/-- A negative approximation parameter gives an empty window at that denominator. -/
theorem dsSet_eq_empty_of_neg {ψ : ℕ → ℝ} {q : ℕ} (h : ψ q < 0) : dsSet ψ q = ∅ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact dsSet_zero ψ
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_, a, _, _, _, ha⟩ := mem_dsSet.mp hx
    exact (not_lt_of_ge ((abs_nonneg _).trans ha))
      (div_neg_of_neg_of_pos h (by exact_mod_cast hq))

/-- All reduced windows lie inside the unit interval. -/
theorem dsSet_subset_Icc (ψ : ℕ → ℝ) (q : ℕ) : dsSet ψ q ⊆ Icc 0 1 :=
  fun _ hx ↦ (mem_dsSet.mp hx).1

/-- The window is the union of the closed reduced-numerator intervals, clipped to [0,1]. -/
theorem dsSet_eq_inter_iUnion_Icc (ψ : ℕ → ℝ) (q : ℕ) :
    dsSet ψ q = Icc 0 1 ∩ ⋃ a ∈ (Finset.Icc 1 q).filter (fun a ↦ a.Coprime q),
      Icc ((a : ℝ) / q - ψ q / q) ((a : ℝ) / q + ψ q / q) := by
  ext x
  have hw (a : ℕ) : |x - (a : ℝ) / q| ≤ ψ q / q ↔
      x ∈ Icc ((a : ℝ) / q - ψ q / q) ((a : ℝ) / q + ψ q / q) := by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp [hw, and_assoc, and_left_comm, and_comm]

/-- Each denominator contributes a closed set, including when its radius is negative. -/
theorem isClosed_dsSet (ψ : ℕ → ℝ) (q : ℕ) : IsClosed (dsSet ψ q) := by
  rw [dsSet_eq_inter_iUnion_Icc]
  exact isClosed_Icc.inter (Finset.finite_toSet _ |>.isClosed_biUnion fun _ _ ↦ isClosed_Icc)

/-- The window for a fixed denominator is measurable. -/
@[measurability] theorem measurableSet_dsSet (ψ : ℕ → ℝ) (q : ℕ) :
    MeasurableSet (dsSet ψ q) := (isClosed_dsSet ψ q).measurableSet

private theorem gcd_le_abs_det_real {a b q r : ℕ} (ha : a.Coprime q) (hb : b.Coprime r)
    (hne : q ≠ r) : (q.gcd r : ℝ) ≤ |(a : ℝ) * r - b * q| := by
  exact_mod_cast Nat.gcd_le_abs_mul_sub_mul_of_coprime ha hb hne

/-- A point common to two rational windows bounds the absolute determinant. -/
theorem abs_det_le_scaled_radii {a b q r : ℕ} (hq : (0 : ℝ) < q) (hr : (0 : ℝ) < r) {x u v : ℝ}
    (hax : |x - (a : ℝ) / q| ≤ u / q) (hbx : |x - (b : ℝ) / r| ≤ v / r) :
    |(a : ℝ) * r - b * q| ≤ r * u + q * v := by
  have H := abs_sub_le ((a : ℝ) / q) x ((b : ℝ) / r)
  rw [abs_sub_comm ((a : ℝ) / q) x] at H
  have hid : (a : ℝ) * r - b * q = (q * r : ℝ) * (a / q - b / r) := by
    field_simp
  rw [hid, abs_mul, abs_of_pos (mul_pos hq hr)]
  calc
    _ ≤ (q * r : ℝ) * (u / q + v / r) :=
      mul_le_mul_of_nonneg_left (H.trans (add_le_add hax hbx)) (mul_nonneg hq.le hr.le)
    _ = _ := by field_simp

/-- A common approximant forces the sum of the two scaled radii to reach the gcd. -/
theorem gcd_le_add_of_mem_inter {ψ : ℕ → ℝ} {x : ℝ} {q r : ℕ} (hne : q ≠ r)
    (hx : x ∈ dsSet ψ q ∩ dsSet ψ r) : (q.gcd r : ℝ) ≤ r * ψ q + q * ψ r := by
  simp only [Set.mem_inter_iff, mem_dsSet] at hx
  obtain ⟨⟨_, a, ha₁, haq, ha, hax⟩, ⟨_, b, hb₁, hbr, hb, hbx⟩⟩ := hx
  apply (gcd_le_abs_det_real ha hb hne).trans
  exact abs_det_le_scaled_radii (by exact_mod_cast (by omega : 0 < q))
    (by exact_mod_cast (by omega : 0 < r)) hax hbx

/-- For distinct denominators, the windows are disjoint if twice the larger
scaled radius is less than the gcd of their denominators. -/
theorem disjoint_dsSet_of_two_mul_max_lt_gcd {ψ : ℕ → ℝ} {q r : ℕ} (hne : q ≠ r)
    (h : 2 * max (r * ψ q) (q * ψ r) < (q.gcd r : ℝ)) : Disjoint (dsSet ψ q) (dsSet ψ r) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have H := gcd_le_add_of_mem_inter hne ⟨hx, hy⟩
  have H₁ := le_max_left (r * ψ q) (q * ψ r)
  have H₂ := le_max_right (r * ψ q) (q * ψ r)
  linarith

/-- For distinct denominators whose scaled radii sum to at most their gcd, the overlap
has zero mass for every measure with null singletons. -/
theorem measure_inter_dsSet_eq_zero_of_add_le_gcd (μ : Measure ℝ) [NullSingletonClass μ]
    {ψ : ℕ → ℝ} {q r : ℕ} (hne : q ≠ r) (h : r * ψ q + q * ψ r ≤ (q.gcd r : ℝ)) :
    μ (dsSet ψ q ∩ dsSet ψ r) = 0 := by
  let c := fun a : ℕ ↦ (a : ℝ) / q
  let B := ⋃ a : ℕ, {c a - ψ q / q, c a + ψ q / q}
  have hz : μ B = 0 := measure_iUnion_null fun _ ↦
    ((Set.finite_singleton _).insert _).measure_zero μ
  apply measure_mono_null _ hz
  intro x hx
  simp only [Set.mem_inter_iff, mem_dsSet] at hx
  obtain ⟨⟨_, a, ha₁, haq, ha, hax⟩, ⟨_, b, hb₁, hbr, hb, hbx⟩⟩ := hx
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  -- Use the actual distance as the first radius. The gcd bound then forces equality
  -- with the prescribed radius, so the common point lies at a window endpoint.
  have ht : |x - (a : ℝ) / q| ≤ q * |x - c a| / q := by simp [c, hq.ne']
  have H := (h.trans (gcd_le_abs_det_real ha hb hne)).trans
    (abs_det_le_scaled_radii hq hr ht hbx)
  have he : |x - c a| = ψ q / q := le_antisymm hax ((div_le_iff₀ hq).mpr (by
    have := (mul_le_mul_iff_right₀ hr).mp (le_of_add_le_add_right H)
    linarith))
  apply mem_iUnion.mpr
  refine ⟨a, ?_⟩
  rcases abs_cases (x - c a) with h | h
  · exact Or.inr (show x = c a + ψ q / q by rw [h.1] at he; linarith)
  · exact Or.inl (show x = c a - ψ q / q by rw [h.1] at he; linarith)

end TauCeti.DuffinSchaeffer
