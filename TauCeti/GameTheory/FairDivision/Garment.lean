/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.GameTheory.FairDivision.Garment.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Instances.Real.Lemmas
/-!
# Uniqueness of the garment-consistent division
For nonnegative claims and an estate between `0` and the total claim, exactly one division is
garment-consistent (Aumann–Maschler), and the Talmud allocation exists and is a division.
## References
* A. Karlin and Y. Peres, *Game Theory, Alive*, Theorem 11.2.3 and its proof (pp. 200–201).
* R. J. Aumann and M. Maschler, Game theoretic analysis of a bankruptcy problem from the Talmud,
  J. Econom. Theory 36 (1985), 195–213.
-/
public section
namespace TauCeti.FairDivision
variable {ι : Type*} [Fintype ι] {d x y : ι → ℝ} {E : ℝ}
/-- Two garment-consistent award vectors with the same total are equal. -/
theorem IsGarmentConsistent.eq_of_sum_eq (hx : IsGarmentConsistent d x)
    (hy : IsGarmentConsistent d y) (hs : ∑ i, x i = ∑ i, y i) : x = y := by
  have key : ∀ x y : ι → ℝ, IsGarmentConsistent d x → IsGarmentConsistent d y →
      ∑ i, x i = ∑ i, y i → ∀ i, x i ≤ y i := fun x y hx hy hs i ↦ le_of_not_gt fun hlt ↦ by
    have hle : ∀ j, y j ≤ x j := fun j ↦ le_of_not_gt fun hj ↦ by
      have hij : i ≠ j := fun e ↦ by subst e; linarith
      rcases le_total (x i + x j) (y i + y j) with h | h
      · have := garmentShare_monotone (d i) (d j) h
        rw [← hx.eq hij, ← hy.eq hij] at this; linarith
      · have := garmentShare_monotone (d j) (d i) (show y j + y i ≤ x j + x i by linarith)
        rw [← hy.eq hij.symm, ← hx.eq hij.symm] at this; linarith
    linarith [Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩]
  exact funext fun i ↦ le_antisymm (key x y hx hy hs i) (key y x hy hx hs.symm i)
/-- A Talmud allocation is garment-consistent. -/
theorem IsTalmudAllocation.isGarmentConsistent (h : IsTalmudAllocation d E x) :
    IsGarmentConsistent d x := by
  obtain ⟨-, l, hl⟩ := isTalmudAllocation_iff.1 h
  refine isGarmentConsistent_iff.2 fun i j _ ↦ ?_; rw [hl i, hl j]; split_ifs
  · exact (garmentShare_min_half_add_min_half (d i) (d j) l).symm
  · exact (garmentShare_sub_min_half_add_sub_min_half (d i) (d j) l).symm
/-- An estate has at most one Talmud allocation. -/
theorem IsTalmudAllocation.eq (hx : IsTalmudAllocation d E x) (hy : IsTalmudAllocation d E y) :
    x = y := hx.isGarmentConsistent.eq_of_sum_eq hy.isGarmentConsistent <|
  (isTalmudAllocation_iff.1 hx).1.trans (isTalmudAllocation_iff.1 hy).1.symm
/-- An estate `E` between `0` and the total claim has a Talmud allocation. -/
theorem exists_isTalmudAllocation (hE : 0 ≤ E) (hED : E ≤ ∑ i, d i) :
    ∃ x, IsTalmudAllocation d E x := by
  have htop : ∀ i, d i / 2 ≤ ∑ j, |d j| := fun i ↦ le_trans
    (by linarith [le_abs_self (d i), neg_le_abs (d i)])
    (Finset.single_le_sum (f := fun j ↦ |d j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨l, hl⟩ := mem_range_of_exists_le_of_exists_ge (f := fun l ↦ ∑ i, min (d i / 2) l)
    (c := min E ((∑ i, d i) - E)) (by fun_prop)
      ⟨0, (Finset.sum_nonpos fun i _ ↦ min_le_right _ _).trans (le_min hE (sub_nonneg.2 hED))⟩
      ⟨∑ j, |d j|, by
        rw [Finset.sum_congr rfl fun i _ ↦ min_eq_left (htop i), ← Finset.sum_div]
        linarith [min_le_left E ((∑ i, d i) - E), min_le_right E ((∑ i, d i) - E)]⟩
  refine ⟨fun i ↦ if 2 * E ≤ ∑ j, d j then min (d i / 2) l else d i - min (d i / 2) l,
    isTalmudAllocation_iff.2 ⟨?_, l, fun i ↦ rfl⟩⟩
  dsimp only at hl; split_ifs with h
  · rw [hl, min_eq_left (by linarith)]
  · rw [Finset.sum_sub_distrib, hl, min_eq_right (by linarith)]; ring
/-- With nonnegative claims and `0 ≤ E ≤ ∑ i, d i`, every Talmud allocation of `E` is a division. -/
theorem IsTalmudAllocation.isDivision (h : IsTalmudAllocation d E x) (hd : ∀ i, 0 ≤ d i)
    (hE : 0 ≤ E) (hED : E ≤ ∑ i, d i) : IsDivision d E x := by
  obtain ⟨hs, l, hl⟩ := isTalmudAllocation_iff.1 h
  refine isDivision_iff.2 ⟨fun i ↦ ?_, hs⟩
  have hl0 : 0 ≤ l := le_of_not_gt fun hneg ↦ by
    have hmin : ∀ j, min (d j / 2) l < 0 := fun j ↦ min_lt_of_right_lt hneg
    by_cases c : 2 * E ≤ ∑ j, d j
    · have := Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun j _ ↦
        show x j < 0 by rw [hl j, ite_eq_left c]; exact hmin j
      rw [hs, Finset.sum_const_zero] at this; linarith
    · have := Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun j _ ↦
        show d j < x j by rw [hl j, ite_eq_right c]; linarith [hmin j]
      linarith
  rw [hl i]; split_ifs <;> constructor <;>
    linarith [hd i, min_le_left (d i / 2) l, le_min (div_nonneg (hd i) zero_le_two) hl0]
/-- **Aumann–Maschler.** For nonnegative claims `d` and an estate `E` between `0` and the total
claim, exactly one division of `E` is pairwise consistent with the contested-garment rule. -/
theorem existsUnique_isDivision_isGarmentConsistent (hd : ∀ i, 0 ≤ d i) (hE : 0 ≤ E)
    (hED : E ≤ ∑ i, d i) : ∃! x : ι → ℝ, IsDivision d E x ∧ IsGarmentConsistent d x := by
  obtain ⟨x, hx⟩ := exists_isTalmudAllocation hE hED; have hD := hx.isDivision hd hE hED
  exact ⟨x, ⟨hD, hx.isGarmentConsistent⟩, fun y ⟨hyD, hyc⟩ ↦
    hyc.eq_of_sum_eq hx.isGarmentConsistent (hyD.sum_eq.trans hD.sum_eq.symm)⟩
end TauCeti.FairDivision
