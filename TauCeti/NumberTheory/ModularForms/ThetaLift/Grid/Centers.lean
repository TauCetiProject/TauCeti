/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Parameter
public import TauCeti.RepresentationTheory.DiscreteSeries.CenterSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centers of the theta-lift grids

The two grids of discrete-series parameters use positive and negative lift weights as centers.
The ordinary grid uses blocks of length `t`. The enlarged grid raises the doubled stem entries
by one, adds a stem entry, and uses lengths `t + 1` and `t - 1` at the positive and negative
centers, respectively. Both systems satisfy the separation criterion for block insertion.
An up center reverses no stem entry (`thetaGridCenterSystem_not_flips_inl`), and the down center
of index `l` reverses the stem entry of number `n` exactly when `l < n + 1 - k`
(`thetaGridCenterSystem_flips_inr_iff`).

The center and stem formulas are from `New.Data.gridCentres` in
`grh/src/New/UpperBound/Objects/Parameters.lean` of lsernau/grh-lean
(<https://github.com/lsernau/grh-lean>, commit `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open Finset
open TauCeti.DiscreteSeries

namespace TauCeti.OneSidedBound

/-- The center system at one infinite place, with base weight `κ`, half-gap `g`, `m` centers
of each kind and ordinary block length `t`. The left indices are the positive (up) centers;
the right indices are the negative (down) centers. `enlarged` selects the grid with an extra
stem entry and the two shifted block lengths. -/
def thetaGridCenterSystem (k κ g m t : ℕ) (enlarged : Bool) : CenterSystem (Fin m ⊕ Fin m) where
  center := Sum.elim (fun i ↦ (κ : ℤ) + (2 * (i : ℤ) + 3) * g)
    (fun i ↦ -((κ : ℤ) + (2 * (i : ℤ) + 3) * g))
  length := Sum.elim (fun _ ↦ t + enlarged.toNat) (fun _ ↦ t - enlarged.toNat)
  kind := Sum.elim (fun _ ↦ .up) (fun _ ↦ .down)
  stem := univ.image fun i : Fin (k - 1 + m + enlarged.toNat) ↦
    2 * targetParameter k κ g i + (enlarged.toNat : ℤ)

variable {k κ g m t : ℕ} {enlarged : Bool}

/-- The positive center at zero-based index `i` is the lift weight at step `i + 1`. -/
@[simp]
theorem thetaGridCenterSystem_center_inl (i : Fin m) :
    (thetaGridCenterSystem k κ g m t enlarged).center (.inl i) =
      (κ : ℤ) + (2 * (i : ℤ) + 3) * g := (rfl)

/-- The negative center at index `i` is the negative of the same lift weight. -/
@[simp]
theorem thetaGridCenterSystem_center_inr (i : Fin m) :
    (thetaGridCenterSystem k κ g m t enlarged).center (.inr i) =
      -((κ : ℤ) + (2 * (i : ℤ) + 3) * g) := (rfl)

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

/-- With positive half-gap and the shifted weights beyond the end of the initial row,
the entries of the stem are distinct. -/
@[simp]
theorem card_thetaGridCenterSystem_stem (hg : 0 < g) (hk : k ≤ k / 2 + κ + 2 * g) :
    #(thetaGridCenterSystem k κ g m t enlarged).stem = k - 1 + m + enlarged.toNat := by
  have ha : StrictAnti (targetParameter k κ g) :=
    strictAnti_targetParameter_iff.mpr ⟨hg, fun _ ↦ by omega⟩
  rw [thetaGridCenterSystem, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j h
  have he : 2 * targetParameter k κ g i + (enlarged.toNat : ℤ) =
      2 * targetParameter k κ g j + (enlarged.toNat : ℤ) := h
  exact Fin.ext (ha.injective (by omega))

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
      (4 : ℤ) * g ≤ 2 * ((κ : ℤ) + (2 * (i : ℤ) + 3) * g) + 2 * (κ + (2 * (j : ℤ) + 3) * g) := by
    have hi : (0 : ℤ) ≤ (i : ℤ) * g := by positivity
    have hj : (0 : ℤ) ≤ (j : ℤ) * g := by positivity
    nlinarith only [hi, hj, Nat.cast_nonneg (α := ℤ) κ, Nat.cast_nonneg (α := ℤ) g]
  rcases c with i | i <;> rcases c' with j | j
  · simp only [thetaGridCenterSystem_center_inl]
    convert same i j (hne ∘ congrArg Sum.inl) using 2; ring
  · simp only [thetaGridCenterSystem_center_inl, thetaGridCenterSystem_center_inr,
      mul_neg, sub_neg_eq_add]
    exact (opposite i j).trans (le_abs_self _)
  · rw [abs_sub_comm, thetaGridCenterSystem_center_inl, thetaGridCenterSystem_center_inr,
      mul_neg, sub_neg_eq_add]
    exact (opposite j i).trans (le_abs_self _)
  · simp only [thetaGridCenterSystem_center_inr]
    convert same j i (hne.symm ∘ congrArg Sum.inr) using 2; ring

private theorem le_abs_sub_thetaGridCenterSystem_of_mem_stem
    (ht : 0 < t) (htg : t ≤ 2 * g) (hk : k / 2 ≤ κ + 2 * g)
    (c : Fin m ⊕ Fin m) {y : ℤ}
    (hy : y ∈ (thetaGridCenterSystem k κ g m t enlarged).stem) :
    ((2 * g - t : ℕ) + (thetaGridCenterSystem k κ g m t enlarged).length c : ℤ) ≤
      |y - 2 * (thetaGridCenterSystem k κ g m t enlarged).center c| := by
  obtain ⟨i, rfl⟩ := mem_thetaGridCenterSystem_stem.mp hy
  rcases c with j | j
  · simp only [thetaGridCenterSystem_center_inl, thetaGridCenterSystem_length_inl]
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
    have hindex : 2 * ((j : ℤ) + 1) + 1 = 2 * (j : ℤ) + 3 := by omega
    rw [Nat.cast_add, Nat.cast_one, hindex] at h
    simp only [mul_neg, sub_neg_eq_add]
    -- Raising the stem by one can reduce the distance to a down center by at most one.
    have he := abs_sub_abs_le_abs_sub
      (2 * targetParameter k κ g i + 2 * (κ + (2 * (j : ℤ) + 3) * g))
      (2 * targetParameter k κ g i + (enlarged.toNat : ℤ) + 2 * (κ + (2 * (j : ℤ) + 3) * g))
    have hdiff : (2 * targetParameter k κ g i + 2 * (κ + (2 * (j : ℤ) + 3) * g)) -
        (2 * targetParameter k κ g i + (enlarged.toNat : ℤ) +
          2 * (κ + (2 * (j : ℤ) + 3) * g)) = -(enlarged.toNat : ℤ) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) enlarged.toNat)] at he
    cases enlarged <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.sub_zero,
      Nat.cast_zero, Nat.cast_one, add_zero] at he ⊢ <;> omega

/-- The two center systems are separated with bound `2 * g - t`. The ordinary stem and its
blocks have odd length; the enlarged stem and its shifted blocks have even length. The size
condition on `k` separates the initial consecutive part of the row from the positive centers. -/
theorem isSeparated_thetaGridCenterSystem (ht : Odd t) (htg : t < 2 * g)
    (hr : Odd (k - 1 + m)) (hk : k ≤ k / 2 + κ + 2 * g) :
    (thetaGridCenterSystem k κ g m t enlarged).IsSeparated (2 * g - t) := by
  have hcard : #(thetaGridCenterSystem k κ g m t enlarged).stem = k - 1 + m + enlarged.toNat :=
    card_thetaGridCenterSystem_stem (by omega) hk
  refine ⟨?_, ?_, le_abs_sub_thetaGridCenterSystem_of_mem_stem ht.pos htg.le (by omega), ?_⟩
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
  · intro c c' hne y hy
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

/-- An up centre `κ_{l+1}` reverses no base entry: no base entry lies above `2 κ_1`. -/
theorem thetaGridCenterSystem_not_flips_inl (hg : 0 < g) (hk : k ≤ k / 2 + κ + 2 * g)
    (l : Fin m) (n : Fin (k - 1 + m + enlarged.toNat)) :
    ¬(thetaGridCenterSystem k κ g m t enlarged).Flips (.inl l)
      (2 * targetParameter k κ g n + enlarged.toNat) := by
  rw [CenterSystem.flips_iff_of_kind_eq_up _ (thetaGridCenterSystem_kind_inl l),
    thetaGridCenterSystem_center_inl, not_lt]
  have he := Bool.toNat_le enlarged
  have hl : (3 : ℤ) * g ≤ (2 * (l : ℤ) + 3) * g := by nlinarith
  by_cases hn : (n : ℕ) + 1 < k
  · -- on the initial row the entry is at most `2 κ + 4 g`
    have h := abs_two_mul_targetParameter_add_one_le_of_succ_lt hk hn
    nlinarith [le_abs_self (2 * targetParameter k κ g n)]
  · rw [targetParameter_of_le_succ _ _ (by omega)]
    nlinarith

/-- A down centre `-κ_{l+1}` reverses the base entry with number `n` exactly when
`l < n + 1 - k`. -/
theorem thetaGridCenterSystem_flips_inr_iff (hg : 0 < g) (hk : k ≤ k / 2 + κ + 2 * g)
    (l : Fin m) (n : Fin (k - 1 + m + enlarged.toNat)) :
    (thetaGridCenterSystem k κ g m t enlarged).Flips (.inr l)
        (2 * targetParameter k κ g n + enlarged.toNat) ↔
      (l : ℕ) < (n : ℕ) + 1 - k := by
  rw [CenterSystem.flips_iff_of_kind_eq_down _ (thetaGridCenterSystem_kind_inr l),
    thetaGridCenterSystem_center_inr]
  have he := Bool.toNat_le enlarged
  have hl : (3 : ℤ) * g ≤ (2 * (l : ℤ) + 3) * g := by nlinarith
  by_cases hn : (n : ℕ) + 1 < k
  · have h0 : (n : ℕ) + 1 - k = 0 := by omega
    rw [h0]
    simp only [Nat.not_lt_zero, iff_false, not_lt]
    -- on the initial row the entry is at least `-(2 κ + 4 g)`
    have h := abs_two_mul_targetParameter_add_one_le_of_succ_lt hk hn
    nlinarith [neg_abs_le (2 * targetParameter k κ g n)]
  · rw [targetParameter_of_le_succ _ _ (by omega)]
    have ha : (((n : ℕ) + 1 - k : ℕ) : ℤ) = (n : ℤ) + 1 - k := by omega
    constructor
    · intro h
      by_contra hla
      have hla' : (((n : ℕ) + 1 - k : ℕ) : ℤ) ≤ l := by exact_mod_cast not_lt.1 hla
      nlinarith [hla']
    · intro hla
      have hla' : (l : ℤ) + 1 ≤ (((n : ℕ) + 1 - k : ℕ) : ℤ) := by exact_mod_cast hla
      nlinarith [hla']

end TauCeti.OneSidedBound
