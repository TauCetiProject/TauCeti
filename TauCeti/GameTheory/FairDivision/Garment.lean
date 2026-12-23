/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.GameTheory.FairDivision.Garment.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uniqueness of the garment-consistent division

For nonnegative claims and an estate between `0` and the total claim, exactly one division is
garment-consistent (Aumann–Maschler).
-/
public section
namespace TauCeti.FairDivision
variable {ι : Type*} [Fintype ι] {d : ι → ℝ}
/-- Some `l ≥ 0` makes the truncated values `min (f i) l` add up to `c`, for `0 ≤ c ≤ ∑ i, f i`. -/
theorem exists_sum_min_eq {f : ι → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ ∑ i, f i) :
    ∃ l, 0 ≤ l ∧ ∑ i, min (f i) l = c := by
  have htop : ∑ i, min (f i) (∑ j, max (f j) 0) = ∑ i, f i :=
    Finset.sum_congr rfl fun i _ ↦ min_eq_left <| (le_max_left _ _).trans
      (Finset.single_le_sum (f := fun j ↦ max (f j) 0) (fun j _ ↦ le_max_right _ _)
        (Finset.mem_univ i))
  obtain ⟨l, hlmem, hl⟩ := intermediate_value_Icc
    (Finset.sum_nonneg fun i _ ↦ le_max_right (f i) 0)
    (by fun_prop : Continuous fun l : ℝ ↦ ∑ i, min (f i) l).continuousOn
    (show c ∈ Set.Icc (∑ i, min (f i) 0) (∑ i, min (f i) (∑ j, max (f j) 0)) by
      rw [htop]; exact ⟨(Finset.sum_nonpos fun i _ ↦ min_le_right _ _).trans hc0, hc⟩)
  exact ⟨l, hlmem.1, hl⟩
/-- Two garment-consistent award vectors with the same total are equal. -/
theorem IsGarmentConsistent.eq_of_sum_eq {x y : ι → ℝ} (hx : IsGarmentConsistent d x)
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
theorem IsTalmudAllocation.isGarmentConsistent {E : ℝ} {x : ι → ℝ}
    (h : IsTalmudAllocation d E x) : IsGarmentConsistent d x := by
  obtain ⟨-, l, hl⟩ := isTalmudAllocation_iff.1 h
  refine isGarmentConsistent_iff.2 fun i j _ ↦ ?_
  rw [hl i, hl j]
  split_ifs
  · exact (garmentShare_min_half_add_min_half (d i) (d j) l).symm
  · exact (garmentShare_sub_min_half_add_sub_min_half (d i) (d j) l).symm
/-- For nonnegative claims `d` and an estate `E` between `0` and the total claim, some Talmud
allocation of `E` is a division of `E`. -/
theorem exists_isTalmudAllocation_isDivision (hd : ∀ i, 0 ≤ d i) (hE : 0 ≤ E)
    (hED : E ≤ ∑ i, d i) : ∃ x, IsTalmudAllocation d E x ∧ IsDivision d E x := by
  obtain ⟨l, hl0, hl⟩ := exists_sum_min_eq (f := fun i ↦ d i / 2) (c := min E ((∑ i, d i) - E))
    (le_min hE (sub_nonneg.2 hED))
    (by simp_rw [div_eq_inv_mul]
        rw [← Finset.mul_sum, ← div_eq_inv_mul, le_div_iff₀ two_pos]
        linarith [min_le_left E ((∑ i, d i) - E), min_le_right E ((∑ i, d i) - E)])
  have hml : ∀ i, 0 ≤ min (d i / 2) l ∧ min (d i / 2) l ≤ d i / 2 :=
    fun i ↦ ⟨le_min (by linarith [hd i]) hl0, min_le_left _ _⟩
  have hsum : ∑ i, (if 2 * E ≤ ∑ j, d j then min (d i / 2) l else d i - min (d i / 2) l) = E := by
    split_ifs with h
    · rw [hl, min_eq_left (by linarith)]
    · rw [Finset.sum_sub_distrib, hl, min_eq_right (by linarith)]; ring
  refine ⟨_, isTalmudAllocation_iff.2 ⟨hsum, l, fun i ↦ rfl⟩, isDivision_iff.2 ⟨fun i ↦ ?_, hsum⟩⟩
  have h1 := (hml i).1; have h2 := (hml i).2
  split_ifs <;> constructor <;> linarith [hd i]
/-- **Aumann–Maschler.** For nonnegative claims `d` and an estate `E` between `0` and the total
claim, exactly one division of `E` is pairwise consistent with the contested-garment rule. -/
theorem existsUnique_isDivision_isGarmentConsistent (hd : ∀ i, 0 ≤ d i) (hE : 0 ≤ E)
    (hED : E ≤ ∑ i, d i) : ∃! x : ι → ℝ, IsDivision d E x ∧ IsGarmentConsistent d x := by
  obtain ⟨x, hT, hD⟩ := exists_isTalmudAllocation_isDivision hd hE hED
  exact ⟨x, ⟨hD, hT.isGarmentConsistent⟩,
    fun y ⟨hyD, hyc⟩ ↦ hyc.eq_of_sum_eq hT.isGarmentConsistent (hyD.sum_eq.trans hD.sum_eq.symm)⟩
end TauCeti.FairDivision
