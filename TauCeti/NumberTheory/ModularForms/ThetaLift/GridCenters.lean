/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sum
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetParameter
public import TauCeti.RepresentationTheory.DiscreteSeries.CenterSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centers of the theta-lift grids

The two grids of discrete-series parameters use positive and negative lift weights as centers.
The ordinary grid uses blocks of length `t`. The enlarged grid raises the doubled stem entries
by one, adds a stem entry, and uses lengths `t + 1` and `t - 1` at the positive and negative
centers, respectively. Both systems satisfy the separation criterion for block insertion.

The center and stem formulas are from `New.Data.gridCentres` in
`grh/src/New/UpperBound/Objects/Parameters.lean` of lsernau/grh-lean
(<https://github.com/lsernau/grh-lean>, commit `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open Finset
open TauCeti.DiscreteSeries

namespace TauCeti.OneSidedBound

/-- The center on the positive side of a theta-lift grid at zero-based index `i`. -/
@[expose] def thetaGridCenter (κ g i : ℕ) : ℤ := (κ : ℤ) + (2 * (i : ℤ) + 3) * g

/-- Consecutive positive-side centers are spaced by twice the half-gap. -/
theorem thetaGridCenter_succ (κ g i : ℕ) :
    thetaGridCenter κ g (i + 1) = thetaGridCenter κ g i + 2 * g := by
  simp only [thetaGridCenter, Nat.cast_succ]
  ring

/-- The center system at one infinite place, with base weight `κ`, half-gap `g`, `m` centers
of each kind and ordinary block length `t`. The left indices are the positive (up) centers;
the right indices are the negative (down) centers. `enlarged` selects the grid with an extra
stem entry and the two shifted block lengths. -/
def thetaGridCenterSystem (k κ g m t : ℕ) (enlarged : Bool) : CenterSystem (Fin m ⊕ Fin m) where
  center := Sum.elim (fun i ↦ thetaGridCenter κ g i) (fun i ↦ -thetaGridCenter κ g i)
  length := Sum.elim (fun _ ↦ t + enlarged.toNat) (fun _ ↦ t - enlarged.toNat)
  kind := Sum.elim (fun _ ↦ .up) (fun _ ↦ .down)
  stem := univ.image fun i : Fin (k - 1 + m + enlarged.toNat) ↦
    2 * targetParameter k κ g i + (enlarged.toNat : ℤ)

variable {k κ g m t : ℕ} {enlarged : Bool}

/-- The positive center at zero-based index `i` is the lift weight at step `i + 1`. -/
@[simp]
theorem thetaGridCenterSystem_center_inl (i : Fin m) :
    (thetaGridCenterSystem k κ g m t enlarged).center (.inl i) = thetaGridCenter κ g i := by rfl

/-- The negative center at index `i` is the negative of the same lift weight. -/
@[simp]
theorem thetaGridCenterSystem_center_inr (i : Fin m) :
    (thetaGridCenterSystem k κ g m t enlarged).center (.inr i) = -thetaGridCenter κ g i := by rfl

/-- Positive centers acquire one additional entry in the enlarged grid. -/
@[simp]
theorem thetaGridCenterSystem_length_inl (i : Fin m) :
    (thetaGridCenterSystem k κ g m t enlarged).length (.inl i) = t + enlarged.toNat := (rfl)

/-- Negative centers lose one entry in the enlarged grid. -/
@[simp]
theorem thetaGridCenterSystem_length_inr (i : Fin m) :
    (thetaGridCenterSystem k κ g m t enlarged).length (.inr i) = t - enlarged.toNat := (rfl)

/-- Positive centers are up centers. -/
@[simp]
theorem thetaGridCenterSystem_kind_inl (i : Fin m) :
    (thetaGridCenterSystem k κ g m t enlarged).kind (.inl i) = .up := (rfl)

/-- Negative centers are down centers. -/
@[simp]
theorem thetaGridCenterSystem_kind_inr (i : Fin m) :
    (thetaGridCenterSystem k κ g m t enlarged).kind (.inr i) = .down := (rfl)

/-- The stem is the doubled row truncated at the base rank, shifted by one in the enlarged grid. -/
@[simp]
theorem mem_thetaGridCenterSystem_stem {y : ℤ} :
    y ∈ (thetaGridCenterSystem k κ g m t enlarged).stem ↔
      ∃ i : Fin (k - 1 + m + enlarged.toNat), y = 2 * targetParameter k κ g i +
        (enlarged.toNat : ℤ) := by
  simp [thetaGridCenterSystem, eq_comm]

private theorem thetaGridStem_injective (hrow : (targetParameter k κ g).Injective) :
    Function.Injective (fun i : Fin (k - 1 + m + enlarged.toNat) ↦
      2 * targetParameter k κ g i + (enlarged.toNat : ℤ)) := by
  intro i j h
  exact Fin.ext (hrow (by dsimp only at h; omega))

/-- With positive half-gap and the shifted weights beyond the end of the initial row,
the entries of the stem are distinct. -/
@[simp]
theorem card_thetaGridCenterSystem_stem (hg : 0 < g) (hk : k ≤ k / 2 + κ + 2 * g) :
    #(thetaGridCenterSystem k κ g m t enlarged).stem = k - 1 + m + enlarged.toNat := by
  have ha : StrictAnti (targetParameter k κ g) :=
    strictAnti_targetParameter_iff.mpr ⟨hg, fun _ ↦ by omega⟩
  rw [thetaGridCenterSystem, card_image_of_injective _ (thetaGridStem_injective ha.injective),
    card_univ, Fintype.card_fin]

/-- Distinct doubled centers are at least twice the gap apart, whether their signs agree or not. -/
theorem le_abs_sub_thetaGridCenterSystem_center {c c' : Fin m ⊕ Fin m} (hne : c ≠ c') :
    (4 : ℤ) * g ≤ |2 * (thetaGridCenterSystem k κ g m t enlarged).center c -
      2 * (thetaGridCenterSystem k κ g m t enlarged).center c'| := by
  have same (i j : Fin m) (hij : i ≠ j) : (4 : ℤ) * g ≤ |4 * g * ((i : ℤ) - j)| := by
    have hval : (i : ℤ) - j ≠ 0 := by
      intro h
      exact hij (Fin.ext (by omega))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * g)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Int.one_le_abs hval) (by positivity : (0 : ℤ) ≤ 4 * g)
  have opposite (i j : Fin m) :
      (4 : ℤ) * g ≤ 2 * thetaGridCenter κ g i + 2 * thetaGridCenter κ g j := by
    unfold thetaGridCenter
    have hi : (0 : ℤ) ≤ (i : ℤ) * g := by positivity
    have hj : (0 : ℤ) ≤ (j : ℤ) * g := by positivity
    nlinarith only [hi, hj, Nat.cast_nonneg (α := ℤ) κ, Nat.cast_nonneg (α := ℤ) g]
  rcases c with i | i <;> rcases c' with j | j
  · simp only [thetaGridCenterSystem_center_inl, thetaGridCenter]
    convert same i j (hne ∘ congrArg Sum.inl) using 2; ring
  · simp only [thetaGridCenterSystem_center_inl, thetaGridCenterSystem_center_inr,
      mul_neg, sub_neg_eq_add]
    exact (opposite i j).trans (le_abs_self _)
  · rw [abs_sub_comm, thetaGridCenterSystem_center_inl, thetaGridCenterSystem_center_inr,
      mul_neg, sub_neg_eq_add]
    exact (opposite j i).trans (le_abs_self _)
  · simp only [thetaGridCenterSystem_center_inr, thetaGridCenter]
    convert same j i (hne.symm ∘ congrArg Sum.inr) using 2; ring

private theorem le_abs_sub_thetaGridCenterSystem_of_mem_stem
    (ht : 0 < t) (htg : t ≤ 2 * g) (hk : k / 2 ≤ κ + 2 * g)
    (c : Fin m ⊕ Fin m) {y : ℤ}
    (hy : y ∈ (thetaGridCenterSystem k κ g m t enlarged).stem) :
    ((2 * g - t : ℕ) + (thetaGridCenterSystem k κ g m t enlarged).length c : ℤ) ≤
      |y - 2 * (thetaGridCenterSystem k κ g m t enlarged).center c| := by
  obtain ⟨i, rfl⟩ := mem_thetaGridCenterSystem_stem.mp hy
  rcases c with j | j
  · simp only [thetaGridCenterSystem_center_inl, thetaGridCenterSystem_length_inl, thetaGridCenter]
    have hrow : targetParameter k κ g i ≤ (κ : ℤ) + 2 * g - 1 := by
      by_cases hi : (i : ℕ) + 1 < k
      · rw [targetParameter_of_succ_lt _ _ hi]
        omega
      · rw [targetParameter_of_le_succ _ _ (by omega)]
        have hmul : (2 : ℤ) * g ≤ (((i : ℕ) : ℤ) + 2 - k) * (2 * g) := by
          have hi' : (1 : ℤ) ≤ (i : ℤ) + 2 - k := by omega
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hi' (by positivity : (0 : ℤ) ≤ 2 * g)
        omega
    refine le_trans ?_ (neg_le_abs _)
    have hj : (0 : ℤ) ≤ (j : ℤ) * g := by positivity
    cases enlarged <;>
      simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] <;>
      push_cast [htg] <;> nlinarith only [hrow, hj, Nat.cast_nonneg (α := ℤ) g]
  · simp only [thetaGridCenterSystem_center_inr, thetaGridCenterSystem_length_inr]
    have hj : k ≤ k / 2 + κ + 2 * ((j : ℕ) + 1) * g + 1 := by
      have hmul : 2 * g ≤ 2 * ((j : ℕ) + 1) * g := by gcongr; omega
      omega
    have h := le_abs_two_mul_targetParameter_add (i := (i : ℕ)) hj
    have hindex : (κ : ℤ) + (2 * (((j : ℕ) + 1 : ℕ) : ℤ) + 1) * g = thetaGridCenter κ g j := by
      simp only [thetaGridCenter, Nat.cast_add, Nat.cast_one]
      ring
    rw [hindex] at h
    simp only [mul_neg, sub_neg_eq_add]
    -- Raising the stem by one can reduce the distance to a down center by at most one.
    let a := 2 * targetParameter k κ g i + 2 * thetaGridCenter κ g j
    have he : |a| - |a + (enlarged.toNat : ℤ)| ≤ |a - (a + (enlarged.toNat : ℤ))| :=
      abs_sub_abs_le_abs_sub _ _
    have hdiff : a - (a + (enlarged.toNat : ℤ)) = -(enlarged.toNat : ℤ) := by omega
    rw [add_right_comm (2 * targetParameter k κ g i)]
    change _ ≤ |a + (enlarged.toNat : ℤ)|
    change (2 : ℤ) * g ≤ |a| at h
    rw [hdiff, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) enlarged.toNat)] at he
    cases enlarged <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.sub_zero,
      Nat.cast_zero, Nat.cast_one, add_zero] at he ⊢ <;> omega

private theorem le_abs_sub_thetaGridCenterSystem_of_mem_block (htg : t < 2 * g)
    (c c' : Fin m ⊕ Fin m) (hne : c ≠ c') (y : ℤ)
    (hy : y ∈ centeredBlock ((thetaGridCenterSystem k κ g m t enlarged).center c')
      ((thetaGridCenterSystem k κ g m t enlarged).length c')) :
    ((2 * g - t : ℕ) + (thetaGridCenterSystem k κ g m t enlarged).length c : ℤ) ≤
      |y - 2 * (thetaGridCenterSystem k κ g m t enlarged).center c| := by
  have hlen (a : Fin m ⊕ Fin m) :
      (thetaGridCenterSystem k κ g m t enlarged).length a ≤ t + 1 := by
    have he : enlarged.toNat ≤ 1 := by cases enlarged <;> decide
    cases a <;> simp only [thetaGridCenterSystem_length_inl, thetaGridCenterSystem_length_inr] <;>
      omega
  have hd := le_abs_sub_thetaGridCenterSystem_center (k := k) (κ := κ) (g := g)
    (t := t) (enlarged := enlarged) hne
  have hb := (mem_doubledBlock.mp (mem_centeredBlock.mp hy)).1
  have hsum := abs_sub_le (2 * (thetaGridCenterSystem k κ g m t enlarged).center c') y
    (2 * (thetaGridCenterSystem k κ g m t enlarged).center c)
  rw [abs_sub_comm (2 * (thetaGridCenterSystem k κ g m t enlarged).center c') y] at hsum
  rw [abs_sub_comm] at hd
  have := hlen c
  have := hlen c'
  omega

/-- The two center systems are separated with bound `2 * g - t`. The ordinary stem and its
blocks have odd length; the enlarged stem and its shifted blocks have even length. The size
condition on `k` separates the initial consecutive part of the row from the positive centers. -/
theorem isSeparated_thetaGridCenterSystem (ht : Odd t) (htg : t < 2 * g)
    (hr : Odd (k - 1 + m)) (hk : k ≤ k / 2 + κ + 2 * g) :
    (thetaGridCenterSystem k κ g m t enlarged).IsSeparated (2 * g - t) := by
  have hcard : #(thetaGridCenterSystem k κ g m t enlarged).stem = k - 1 + m + enlarged.toNat :=
    card_thetaGridCenterSystem_stem (by omega) hk
  refine ⟨?_, ?_, le_abs_sub_thetaGridCenterSystem_of_mem_stem ht.pos htg.le (by omega),
    le_abs_sub_thetaGridCenterSystem_of_mem_block htg⟩
  · intro c
    rw [hcard, Nat.even_iff]
    have ht' := Nat.odd_iff.mp ht
    have hr' := Nat.odd_iff.mp hr
    cases enlarged <;> cases c <;> simp <;> omega
  · intro y hy
    obtain ⟨i, rfl⟩ := mem_thetaGridCenterSystem_stem.mp hy
    rw [hcard, Int.odd_iff]
    have hr' := Nat.odd_iff.mp hr
    cases enlarged <;> simp <;> omega

/-- A weighted sum over either terminal grid splits into the sum over its stem and the sums over
its positive and negative blocks. The distance bounds make these contributions disjoint without
any parity hypotheses. -/
theorem sum_thetaGridCenterSystem_entries {M : Type*} [AddCommMonoid M]
    (htg : t < 2 * g) (hk : k ≤ k / 2 + κ + 2 * g) (f : ℤ → M) :
    ∑ y ∈ (thetaGridCenterSystem k κ g m t enlarged).entries univ, f y =
      (∑ i ∈ range (k - 1 + m + enlarged.toNat),
        f (2 * targetParameter k κ g i + (enlarged.toNat : ℤ))) +
      ((∑ i ∈ range m, ∑ y ∈ centeredBlock (thetaGridCenter κ g i) (t + enlarged.toNat), f y) +
        ∑ i ∈ range m, ∑ y ∈ centeredBlock (-thetaGridCenter κ g i) (t - enlarged.toNat), f y) := by
  have hrow : StrictAnti (targetParameter k κ g) :=
    strictAnti_targetParameter_iff.mpr ⟨by omega, fun _ ↦ by omega⟩
  have hstem (c : Fin m ⊕ Fin m) (y : ℤ)
      (hy : y ∈ (thetaGridCenterSystem k κ g m t enlarged).stem) :
      ((thetaGridCenterSystem k κ g m t enlarged).length c : ℤ) ≤
        |y - 2 * (thetaGridCenterSystem k κ g m t enlarged).center c| := by
    -- With `t = 0`, compare against blocks with ordinary length one; the stem is unchanged.
    have hd := le_abs_sub_thetaGridCenterSystem_of_mem_stem (t := max t 1) (by omega) (by omega)
      (by omega) c hy
    have hle : (thetaGridCenterSystem k κ g m t enlarged).length c ≤
        (thetaGridCenterSystem k κ g m (max t 1) enlarged).length c := by
      cases c with
      | inl i => exact Nat.add_le_add_right (le_max_left t 1) _
      | inr i => exact Nat.sub_le_sub_right (le_max_left t 1) _
    change _ + _ ≤ |y - 2 * (thetaGridCenterSystem k κ g m t enlarged).center c| at hd
    omega
  obtain ⟨hs, hb⟩ := (thetaGridCenterSystem k κ g m t enlarged).entries_disjoint_of_le_abs_sub univ
    (fun c _ ↦ hstem c) (fun c _ c' _ hne y hy ↦ by
      have := le_abs_sub_thetaGridCenterSystem_of_mem_block htg c c' hne y hy
      omega)
  rw [CenterSystem.sum_entries _ _ hs hb]
  have hstem_image : (thetaGridCenterSystem k κ g m t enlarged).stem =
      univ.image (fun i : Fin (k - 1 + m + enlarged.toNat) ↦
        2 * targetParameter k κ g i + (enlarged.toNat : ℤ)) := rfl
  rw [hstem_image, sum_image (thetaGridStem_injective hrow.injective).injOn]
  simp only [Fintype.sum_sum_type, thetaGridCenterSystem_center_inl,
    thetaGridCenterSystem_center_inr, thetaGridCenterSystem_length_inl,
    thetaGridCenterSystem_length_inr]
  simp_rw [← Fin.sum_univ_eq_sum_range]

end TauCeti.OneSidedBound
