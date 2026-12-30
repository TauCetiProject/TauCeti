/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.ValMinAbs
import TauCeti.Data.Fin.Crossing
import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.ValMinAbs

/-!
# Periodic cubic lattice geometry on `(ℤ / Lℤ)^D`

This module develops the finite geometry of periodic cubic lattices `Fin D → ZMod L`. Its corner
and boundary-crossing counts are uniform in the system size `L`, controlling finite-volume sums of
local terms passing through a site or crossing a region's boundary, while the integer-box lifts
relate collared periodic cubes to boxes in `ℤ^D`.

* One-dimensional periodic intervals `TauCeti.periodicInterval`, their cardinalities,
  corner counts, collar characterizations, and overlapping/boundary-crossing counts.
* Periodic `ℓ∞` and `ℓ¹` distances (`TauCeti.periodicDistInf`,
  `TauCeti.periodicDistOne`) and diameters (`TauCeti.periodicDiamInf`,
  `TauCeti.periodicDiamOne`), built from `ZMod.valMinAbs`.
* Periodic `D`-dimensional cubes `TauCeti.periodicCube` and `j`-collars
  `TauCeti.periodicCollar`, their volumes, corner counts, diameters, properness
  criteria, and `ℤ^D`-box lifts (`TauCeti.periodicLift`, `TauCeti.intBox`).
* The boundary-crossing corner set `TauCeti.boundaryCrossingCorners` and its uniform
  bound `2 * D * s ^ (D - 1) * p ^ D`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §§2.1, 4.1, 6.2, 7.2.
-/

public section

namespace TauCeti

/-! ### One-dimensional periodic intervals -/

section Interval

variable {L r r₁ r₂ : ℕ} [NeZero L]

/-- The **periodic interval** of corner `x` and length parameter `r` in `ZMod L`: all points `y`
whose forward cyclic offset `(y - x).val` is strictly less than `r`. For `r ≥ L` it is all of
`ZMod L`. -/
def periodicInterval (L r : ℕ) [NeZero L] (x : ZMod L) : Finset (ZMod L) :=
  Finset.univ.filter fun y => (y - x).val < r

theorem periodicInterval_def (L r : ℕ) [NeZero L] (x : ZMod L) :
    periodicInterval L r x = Finset.univ.filter fun y => (y - x).val < r :=
  (rfl)

@[simp]
theorem mem_periodicInterval {x y : ZMod L} :
    y ∈ periodicInterval L r x ↔ (y - x).val < r := by
  simp [periodicInterval]

@[simp]
theorem periodicInterval_zero (x : ZMod L) : periodicInterval L 0 x = ∅ := by
  ext y
  simp

@[simp]
theorem periodicInterval_min_right (x : ZMod L) :
    periodicInterval L (min r L) x = periodicInterval L r x := by
  ext y
  simp [ZMod.val_lt]

theorem periodicInterval_eq_univ_of_le (h : L ≤ r) (x : ZMod L) :
    periodicInterval L r x = Finset.univ := by
  ext y
  simp [(ZMod.val_lt (y - x)).trans_le h]

theorem periodicInterval_mono (h : r₁ ≤ r₂) (x : ZMod L) :
    periodicInterval L r₁ x ⊆ periodicInterval L r₂ x := by
  intro y hy
  exact mem_periodicInterval.2 ((mem_periodicInterval.1 hy).trans_le h)

theorem corner_mem_periodicInterval (hr : 1 ≤ r) (x : ZMod L) :
    x ∈ periodicInterval L r x := by
  simp [show 0 < r by omega]

theorem periodicInterval_eq_image_range (x : ZMod L) :
    periodicInterval L r x = (Finset.range r).image fun k : ℕ => x + (k : ZMod L) := by
  ext y
  constructor
  · intro hy
    exact Finset.mem_image.2 ⟨(y - x).val, Finset.mem_range.2 (mem_periodicInterval.1 hy), by simp⟩
  · intro hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    rw [mem_periodicInterval, add_sub_cancel_left, ZMod.val_natCast]
    exact (Nat.mod_le k L).trans_lt (Finset.mem_range.1 hk)

@[simp]
theorem card_periodicInterval (x : ZMod L) :
    (periodicInterval L r x).card = min r L := by
  rw [← periodicInterval_min_right, periodicInterval_def]
  exact ZMod.card_filter_val_sub_lt x (min_le_right r L)

/-- Exactly `min r L` interval corners `x` have a given point `y` inside `periodicInterval L r x`.
-/
theorem card_corners_mem_periodicInterval (y : ZMod L) :
    (Finset.univ.filter fun x : ZMod L => y ∈ periodicInterval L r x).card = min r L :=
  (Finset.card_equiv (Equiv.subLeft y) (by simp)).trans (card_periodicInterval 0)

/-- The one-dimensional cyclic distance `(a - b).valMinAbs.natAbs` is symmetric. -/
private theorem natAbs_valMinAbs_sub_comm {L : ℕ} (a b : ZMod L) :
    (a - b).valMinAbs.natAbs = (b - a).valMinAbs.natAbs := by
  rw [← neg_sub b a, ZMod.natAbs_valMinAbs_neg]

/-- The one-dimensional cyclic distance `(a - b).valMinAbs.natAbs` satisfies the triangle
inequality. -/
private theorem natAbs_valMinAbs_sub_triangle {L : ℕ} (a b c : ZMod L) :
    (a - c).valMinAbs.natAbs ≤ (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
  calc (a - c).valMinAbs.natAbs
      = ((a - b) + (b - c)).valMinAbs.natAbs := by rw [sub_add_sub_cancel]
    _ ≤ ((a - b).valMinAbs + (b - c).valMinAbs).natAbs := ZMod.natAbs_valMinAbs_add_le _ _
    _ ≤ (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := Int.natAbs_add_le _ _

/-- Any two points in a periodic interval of length parameter `r` have cyclic distance at most
`r - 1`. -/
theorem natAbs_valMinAbs_sub_le_of_mem_periodicInterval {x y₁ y₂ : ZMod L}
    (h₁ : y₁ ∈ periodicInterval L r x) (h₂ : y₂ ∈ periodicInterval L r x) :
    (y₁ - y₂).valMinAbs.natAbs ≤ r - 1 := by
  have hv₁ : (y₁ - x).val < r := mem_periodicInterval.1 h₁
  have hv₂ : (y₂ - x).val < r := mem_periodicInterval.1 h₂
  rw [ZMod.valMinAbs_natAbs_eq_min]
  by_cases hle : (y₂ - x).val ≤ (y₁ - x).val
  · have hsub : (y₁ - y₂).val = (y₁ - x).val - (y₂ - x).val := by
      simpa only [sub_sub_sub_cancel_right] using ZMod.val_sub hle
    exact (min_le_left _ _).trans (by omega)
  · have hlt : (y₁ - x).val < (y₂ - x).val := lt_of_not_ge hle
    have hsub : (y₂ - y₁).val = (y₂ - x).val - (y₁ - x).val := by
      simpa only [sub_sub_sub_cancel_right] using ZMod.val_sub hlt.le
    rw [← ZMod.valMinAbs_natAbs_eq_min, natAbs_valMinAbs_sub_comm, ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans (by omega)

/-- The cyclic `j`-neighbourhood of a nonempty periodic interval of length parameter `r` is the
periodic interval of length parameter `min (r + 2 * j) L` shifted back by `j`. -/
theorem mem_periodicInterval_collar_iff (hr : 1 ≤ r) (j : ℕ) (x y : ZMod L) :
    y ∈ periodicInterval L (min (r + 2 * j) L) (x - (j : ZMod L)) ↔
      ∃ z ∈ periodicInterval L r x, (y - z).valMinAbs.natAbs ≤ j := by
  rw [periodicInterval_min_right]
  constructor
  · intro hy
    set t := (y - (x - (j : ZMod L))).val with ht_def
    have ht : t < r + 2 * j := mem_periodicInterval.1 hy
    have hyeq : y = x - (j : ZMod L) + (t : ZMod L) := by
      rw [ht_def, ZMod.natCast_zmod_val, add_sub_cancel]
    by_cases h1 : t < j
    · refine ⟨x, corner_mem_periodicInterval hr x, ?_⟩
      have hneg : x - y = ((j - t : ℕ) : ZMod L) := by
        rw [hyeq, Nat.cast_sub h1.le]; ring
      rw [natAbs_valMinAbs_sub_comm, hneg, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
      exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
    by_cases h2 : t < r + j
    · refine ⟨y, ?_, by simp⟩
      have hsub : y - x = ((t - j : ℕ) : ZMod L) := by
        rw [hyeq, Nat.cast_sub (by omega)]; ring
      rw [mem_periodicInterval, hsub, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (by omega)
    · refine ⟨x + ((r - 1 : ℕ) : ZMod L), ?_, ?_⟩
      · rw [mem_periodicInterval, add_sub_cancel_left, ZMod.val_natCast]
        exact (Nat.mod_le _ _).trans_lt (by omega)
      · have hd : y - (x + ((r - 1 : ℕ) : ZMod L)) = ((t - j - (r - 1) : ℕ) : ZMod L) := by
          rw [hyeq, Nat.cast_sub (by omega : r - 1 ≤ t - j), Nat.cast_sub (by omega : j ≤ t)]
          ring
        rw [hd, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
        exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  · rintro ⟨z, hz, hd⟩
    have hzv : (z - x).val < r := mem_periodicInterval.1 hz
    set w : ℤ := (y - z).valMinAbs
    have hsum_cast : ((((z - x).val : ℤ) + j + w : ℤ) : ZMod L) = y - (x - (j : ZMod L)) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.coe_valMinAbs]
      ring
    have hnn : 0 ≤ ((z - x).val : ℤ) + j + w := by omega
    have hlt : (((z - x).val : ℤ) + j + w).toNat < r + 2 * j := by omega
    have heq_nat : ((((z - x).val : ℤ) + j + w).toNat : ZMod L) = y - (x - (j : ZMod L)) := by
      rw [← hsum_cast, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    rw [mem_periodicInterval, ← heq_nat, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt hlt

/-- At most `s * p` corners `z` give a `p`-interval meeting a fixed `s`-interval. -/
theorem card_not_disjoint_periodicInterval_le (p s : ℕ) (x : ZMod L) :
    (Finset.univ.filter fun z : ZMod L =>
      ¬ Disjoint (periodicInterval L p z) (periodicInterval L s x)).card ≤ s * p := by
  have hsub : (Finset.univ.filter fun z : ZMod L =>
        ¬ Disjoint (periodicInterval L p z) (periodicInterval L s x)) ⊆
      (periodicInterval L s x).biUnion fun y =>
        Finset.univ.filter fun z : ZMod L => y ∈ periodicInterval L p z := by
    intro z hz
    obtain ⟨y, hyz, hyx⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hz).2
    exact Finset.mem_biUnion.2 ⟨y, hyx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyz⟩⟩
  calc _ ≤ ((periodicInterval L s x).biUnion fun y =>
        Finset.univ.filter fun z : ZMod L => y ∈ periodicInterval L p z).card :=
          Finset.card_le_card hsub
    _ ≤ (periodicInterval L s x).card * min p L :=
          Finset.card_biUnion_le_card_mul _ _ _ fun y _ =>
            (card_corners_mem_periodicInterval y).le
    _ = min s L * min p L := by rw [card_periodicInterval]
    _ ≤ s * p := Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _)

/-- A unit step entering `periodicInterval L s x` lands on its starting corner `x`. -/
private theorem add_one_eq_of_not_mem_of_add_one_mem_periodicInterval {s : ℕ} {x w : ZMod L}
    (h1 : w ∉ periodicInterval L s x) (h2 : w + 1 ∈ periodicInterval L s x) :
    w + 1 = x := by
  have hv1 : s ≤ (w - x).val := Nat.le_of_not_lt (by simpa using h1)
  have hv2 : (w - x + 1).val < s := by
    simpa [show w + 1 - x = w - x + 1 by ring] using h2
  have hwrap : ¬ (w - x).val + 1 < L := fun hlt => by
    rw [ZMod.val_add_one_of_lt hlt] at hv2; omega
  have hlast : w - x = ((L - 1 : ℕ) : ZMod L) := by
    apply ZMod.val_injective L
    rw [ZMod.val_cast_of_lt (by have := Nat.pos_of_ne_zero (NeZero.ne L); omega)]
    have := ZMod.val_lt (w - x)
    omega
  have hzero : w + 1 - x = 0 := by
    calc w + 1 - x = (w - x) + 1 := by ring
      _ = ((L - 1 : ℕ) : ZMod L) + 1 := by rw [hlast]
      _ = 0 := ZMod.natCast_sub_one_add_one (Nat.pos_of_ne_zero (NeZero.ne L))
  exact sub_eq_zero.1 hzero

/-- A unit step leaving a proper `periodicInterval L s x` lands on `x + s`. -/
private theorem add_one_eq_add_of_mem_of_add_one_not_mem_periodicInterval {s : ℕ} {x w : ZMod L}
    (hsL : s < L) (h1 : w ∈ periodicInterval L s x) (h2 : w + 1 ∉ periodicInterval L s x) :
    w + 1 = x + (s : ZMod L) := by
  have hv1 : (w - x).val < s := mem_periodicInterval.1 h1
  have hv2 : s ≤ (w - x + 1).val := by
    have : ¬ (w - x + 1).val < s := by simpa [show w + 1 - x = w - x + 1 by ring] using h2
    omega
  have hmem : w - x ∈ ({a : ZMod L | a.val < s ∧ s ≤ (a + 1).val} : Set (ZMod L)) := ⟨hv1, hv2⟩
  rw [ZMod.setOf_val_lt_and_le_val_add_one_eq_singleton (by omega) hsL] at hmem
  have hcast : w - x = ((s - 1 : ℕ) : ZMod L) := hmem
  have hsub : w + 1 - x = (s : ZMod L) := by
    calc w + 1 - x = (w - x) + 1 := by ring
      _ = ((s - 1 : ℕ) : ZMod L) + 1 := by rw [hcast]
      _ = (s : ZMod L) := by rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  exact eq_add_of_sub_eq' hsub

/-- If a proper `p`-interval crosses the boundary of a proper `s`-interval `[x, x + s)`, then it
contains either `x` or `x + s`. -/
private theorem exists_mem_periodicInterval_boundary_of_crossing {p s : ℕ} {x z : ZMod L}
    (hsL : s < L) (hpL : p < L)
    (hnd : ¬ Disjoint (periodicInterval L p z) (periodicInterval L s x))
    (hns : ¬ periodicInterval L p z ⊆ periodicInterval L s x) :
    x ∈ periodicInterval L p z ∨ x + (s : ZMod L) ∈ periodicInterval L p z := by
  obtain ⟨y₁, hy₁p, hy₁s⟩ := Finset.not_disjoint_iff.1 hnd
  obtain ⟨y₂, hy₂p, hy₂s⟩ := Finset.not_subset.1 hns
  have hk₁ : (y₁ - z).val < p := mem_periodicInterval.1 hy₁p
  have hk₂ : (y₂ - z).val < p := mem_periodicInterval.1 hy₂p
  let P : ℕ → Prop := fun k => z + (k : ZMod L) ∈ periodicInterval L s x
  have hmem (k : ℕ) (hk : k < p) : z + (k : ZMod L) ∈ periodicInterval L p z := by
    rw [mem_periodicInterval, add_sub_cancel_left, ZMod.val_natCast_of_lt (hk.trans hpL)]
    exact hk
  have hP1 : P (y₁ - z).val := by simpa [P] using hy₁s
  have hP2 : ¬ P (y₂ - z).val := by simpa [P] using hy₂s
  have hstep (k : ℕ) : z + ((k + 1 : ℕ) : ZMod L) = z + (k : ZMod L) + 1 := by
    push_cast; ring
  rcases lt_or_gt_of_ne (show (y₁ - z).val ≠ (y₂ - z).val from fun h =>
      hP2 (h ▸ hP1)) with hlt | hgt
  · obtain ⟨k, _, _, h1, h2⟩ := Fin.exists_not_castSucc_and_succ_of_le
      (k := (y₂ - z).val) (fun i => ¬ P i.val)
      (a := ⟨(y₁ - z).val, by omega⟩) (b := ⟨(y₂ - z).val, by omega⟩)
      hlt.le (not_not.2 hP1) hP2
    have heq := add_one_eq_add_of_mem_of_add_one_not_mem_periodicInterval hsL
      (not_not.1 h1) (by rw [← hstep]; exact h2)
    exact Or.inr (by rw [← heq, ← hstep]; exact hmem (k.val + 1) (by omega))
  · obtain ⟨k, _, _, h1, h2⟩ := Fin.exists_not_castSucc_and_succ_of_le
      (k := (y₁ - z).val) (fun i => P i.val)
      (a := ⟨(y₂ - z).val, by omega⟩) (b := ⟨(y₁ - z).val, by omega⟩)
      hgt.le hP2 hP1
    have heq := add_one_eq_of_not_mem_of_add_one_mem_periodicInterval
      h1 (by rw [← hstep]; exact h2)
    exact Or.inl (by rw [← heq, ← hstep]; exact hmem (k.val + 1) (by omega))

/-- At most `2 * p` corners `z` give a `p`-interval that crosses the boundary of a fixed
`s`-interval. -/
theorem card_boundaryCrossing_periodicInterval_le (p s : ℕ) (x : ZMod L) :
    (Finset.univ.filter fun z : ZMod L =>
      ¬ Disjoint (periodicInterval L p z) (periodicInterval L s x) ∧
        ¬ periodicInterval L p z ⊆ periodicInterval L s x).card ≤ 2 * p := by
  by_cases hs : L ≤ s
  · simp [periodicInterval_eq_univ_of_le hs]
  by_cases hp : L ≤ p
  · calc _ ≤ (Finset.univ : Finset (ZMod L)).card := Finset.card_le_univ _
      _ = L := ZMod.card L
      _ ≤ p := hp
      _ ≤ 2 * p := by omega
  have hsub : (Finset.univ.filter fun z : ZMod L =>
        ¬ Disjoint (periodicInterval L p z) (periodicInterval L s x) ∧
          ¬ periodicInterval L p z ⊆ periodicInterval L s x) ⊆
      (Finset.univ.filter fun z : ZMod L => x ∈ periodicInterval L p z) ∪
        (Finset.univ.filter fun z : ZMod L => x + (s : ZMod L) ∈ periodicInterval L p z) := by
    intro z hz
    obtain ⟨hnd, hns⟩ := (Finset.mem_filter.1 hz).2
    rcases exists_mem_periodicInterval_boundary_of_crossing (by omega) (by omega) hnd hns with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  calc _ ≤ ((Finset.univ.filter fun z : ZMod L => x ∈ periodicInterval L p z) ∪
        (Finset.univ.filter fun z : ZMod L => x + (s : ZMod L) ∈ periodicInterval L p z)).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun z : ZMod L => x ∈ periodicInterval L p z).card +
        (Finset.univ.filter fun z : ZMod L => x + (s : ZMod L) ∈ periodicInterval L p z).card :=
          Finset.card_union_le _ _
    _ = min p L + min p L := by
          rw [card_corners_mem_periodicInterval, card_corners_mem_periodicInterval]
    _ ≤ p + p := Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
    _ = 2 * p := by omega

end Interval

/-! ### Periodic `ℓ∞` and `ℓ¹` distances and diameters -/

section Distance

variable {D L : ℕ}

/-- The periodic `ℓ∞` distance on `(ℤ / Lℤ)^D`, built from `ZMod.valMinAbs`. -/
def periodicDistInf (x y : Fin D → ZMod L) : ℕ :=
  Finset.univ.sup fun i => (x i - y i).valMinAbs.natAbs

theorem periodicDistInf_def (x y : Fin D → ZMod L) :
    periodicDistInf x y = Finset.univ.sup fun i => (x i - y i).valMinAbs.natAbs :=
  (rfl)

/-- The periodic `ℓ¹` distance on `(ℤ / Lℤ)^D`, built from `ZMod.valMinAbs`. -/
def periodicDistOne (x y : Fin D → ZMod L) : ℕ :=
  ∑ i : Fin D, (x i - y i).valMinAbs.natAbs

theorem periodicDistOne_def (x y : Fin D → ZMod L) :
    periodicDistOne x y = ∑ i : Fin D, (x i - y i).valMinAbs.natAbs :=
  (rfl)

theorem periodicDistInf_le_iff {x y : Fin D → ZMod L} {k : ℕ} :
    periodicDistInf x y ≤ k ↔ ∀ i, (x i - y i).valMinAbs.natAbs ≤ k := by
  simp [periodicDistInf]

@[simp]
theorem periodicDistInf_self (x : Fin D → ZMod L) : periodicDistInf x x = 0 := by
  simp [periodicDistInf]

theorem periodicDistInf_comm (x y : Fin D → ZMod L) :
    periodicDistInf x y = periodicDistInf y x := by
  simp only [periodicDistInf_def]
  congr 1; ext i
  exact natAbs_valMinAbs_sub_comm (x i) (y i)

@[simp]
theorem periodicDistInf_eq_zero {x y : Fin D → ZMod L} :
    periodicDistInf x y = 0 ↔ x = y := by
  rw [← Nat.le_zero, periodicDistInf_le_iff]
  simp [funext_iff, sub_eq_zero]

theorem periodicDistInf_triangle (x y z : Fin D → ZMod L) :
    periodicDistInf x z ≤ periodicDistInf x y + periodicDistInf y z := by
  rw [periodicDistInf_le_iff]
  intro i
  exact (natAbs_valMinAbs_sub_triangle (x i) (y i) (z i)).trans <|
    Nat.add_le_add
      (Finset.le_sup (f := fun j => (x j - y j).valMinAbs.natAbs) (Finset.mem_univ i))
      (Finset.le_sup (f := fun j => (y j - z j).valMinAbs.natAbs) (Finset.mem_univ i))

@[simp]
theorem periodicDistInf_add_right (x y z : Fin D → ZMod L) :
    periodicDistInf (x + z) (y + z) = periodicDistInf x y := by
  simp [periodicDistInf]

theorem periodicDistInf_le_half [NeZero L] (x y : Fin D → ZMod L) :
    periodicDistInf x y ≤ L / 2 :=
  periodicDistInf_le_iff.2 fun i => ZMod.natAbs_valMinAbs_le (x i - y i)

@[simp]
theorem periodicDistOne_self (x : Fin D → ZMod L) : periodicDistOne x x = 0 := by
  simp [periodicDistOne]

theorem periodicDistOne_comm (x y : Fin D → ZMod L) :
    periodicDistOne x y = periodicDistOne y x := by
  simp only [periodicDistOne_def]
  congr 1; ext i
  exact natAbs_valMinAbs_sub_comm (x i) (y i)

@[simp]
theorem periodicDistOne_eq_zero {x y : Fin D → ZMod L} :
    periodicDistOne x y = 0 ↔ x = y := by
  simp [periodicDistOne, funext_iff, sub_eq_zero]

theorem periodicDistOne_triangle (x y z : Fin D → ZMod L) :
    periodicDistOne x z ≤ periodicDistOne x y + periodicDistOne y z := by
  simp only [periodicDistOne_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => natAbs_valMinAbs_sub_triangle (x i) (y i) (z i)

@[simp]
theorem periodicDistOne_add_right (x y z : Fin D → ZMod L) :
    periodicDistOne (x + z) (y + z) = periodicDistOne x y := by
  simp [periodicDistOne]

theorem periodicDistInf_le_periodicDistOne (x y : Fin D → ZMod L) :
    periodicDistInf x y ≤ periodicDistOne x y :=
  periodicDistInf_le_iff.2 fun i =>
    Finset.single_le_sum (f := fun j => (x j - y j).valMinAbs.natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem periodicDistOne_le_mul_periodicDistInf (x y : Fin D → ZMod L) :
    periodicDistOne x y ≤ D * periodicDistInf x y := by
  calc periodicDistOne x y
      ≤ ∑ _i : Fin D, periodicDistInf x y := Finset.sum_le_sum fun i _ =>
          Finset.le_sup (f := fun j => (x j - y j).valMinAbs.natAbs) (Finset.mem_univ i)
    _ = D * periodicDistInf x y := by simp

/-- The periodic `ℓ∞` diameter of a finite subset of `(ℤ / Lℤ)^D`. -/
def periodicDiamInf (A : Finset (Fin D → ZMod L)) : ℕ :=
  (A ×ˢ A).sup fun p => periodicDistInf p.1 p.2

theorem periodicDiamInf_def (A : Finset (Fin D → ZMod L)) :
    periodicDiamInf A = (A ×ˢ A).sup fun p => periodicDistInf p.1 p.2 :=
  (rfl)

/-- The periodic `ℓ¹` diameter of a finite subset of `(ℤ / Lℤ)^D`. -/
def periodicDiamOne (A : Finset (Fin D → ZMod L)) : ℕ :=
  (A ×ˢ A).sup fun p => periodicDistOne p.1 p.2

theorem periodicDiamOne_def (A : Finset (Fin D → ZMod L)) :
    periodicDiamOne A = (A ×ˢ A).sup fun p => periodicDistOne p.1 p.2 :=
  (rfl)

theorem periodicDiamInf_le_iff {A : Finset (Fin D → ZMod L)} {k : ℕ} :
    periodicDiamInf A ≤ k ↔ ∀ x ∈ A, ∀ y ∈ A, periodicDistInf x y ≤ k := by
  simp only [periodicDiamInf, Finset.sup_le_iff, Finset.mem_product, Prod.forall, and_imp]
  exact ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩

theorem periodicDistInf_le_periodicDiamInf {A : Finset (Fin D → ZMod L)}
    {x y : Fin D → ZMod L} (hx : x ∈ A) (hy : y ∈ A) :
    periodicDistInf x y ≤ periodicDiamInf A :=
  Finset.le_sup (f := fun p : (Fin D → ZMod L) × (Fin D → ZMod L) => periodicDistInf p.1 p.2)
    (b := (x, y)) (Finset.mem_product.2 ⟨hx, hy⟩)

theorem periodicDiamOne_le_iff {A : Finset (Fin D → ZMod L)} {k : ℕ} :
    periodicDiamOne A ≤ k ↔ ∀ x ∈ A, ∀ y ∈ A, periodicDistOne x y ≤ k := by
  simp only [periodicDiamOne, Finset.sup_le_iff, Finset.mem_product, Prod.forall, and_imp]
  exact ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩

theorem periodicDistOne_le_periodicDiamOne {A : Finset (Fin D → ZMod L)}
    {x y : Fin D → ZMod L} (hx : x ∈ A) (hy : y ∈ A) :
    periodicDistOne x y ≤ periodicDiamOne A :=
  Finset.le_sup (f := fun p : (Fin D → ZMod L) × (Fin D → ZMod L) => periodicDistOne p.1 p.2)
    (b := (x, y)) (Finset.mem_product.2 ⟨hx, hy⟩)

theorem periodicDiamOne_le_mul_periodicDiamInf (A : Finset (Fin D → ZMod L)) :
    periodicDiamOne A ≤ D * periodicDiamInf A :=
  periodicDiamOne_le_iff.2 fun x hx y hy =>
    (periodicDistOne_le_mul_periodicDistInf x y).trans
      (Nat.mul_le_mul_left D (periodicDistInf_le_periodicDiamInf hx hy))

end Distance

/-! ### Periodic cubes, collars, and `ℤ^D`-lifts -/

section Cube

variable {D L r r₁ r₂ j : ℕ} [NeZero L]

/-- The **periodic `D`-cube** with corner `x` and side parameter `r` in `(ℤ / Lℤ)^D`: the product
of the one-dimensional periodic intervals of length parameter `r` at each coordinate `x i`. -/
def periodicCube (D L r : ℕ) [NeZero L] (x : Fin D → ZMod L) : Finset (Fin D → ZMod L) :=
  Fintype.piFinset fun i => periodicInterval L r (x i)

theorem periodicCube_def (D L r : ℕ) [NeZero L] (x : Fin D → ZMod L) :
    periodicCube D L r x = Fintype.piFinset fun i => periodicInterval L r (x i) :=
  (rfl)

@[simp]
theorem mem_periodicCube {x y : Fin D → ZMod L} :
    y ∈ periodicCube D L r x ↔ ∀ i, (y i - x i).val < r := by
  simp [periodicCube]

theorem periodicCube_eq_filter (x : Fin D → ZMod L) :
    periodicCube D L r x = Finset.univ.filter fun y => ∀ i, (y i - x i).val < r := by
  ext y
  simp

@[simp]
theorem periodicCube_min_right (x : Fin D → ZMod L) :
    periodicCube D L (min r L) x = periodicCube D L r x := by
  simp [periodicCube]

theorem periodicCube_eq_univ_of_le (h : L ≤ r) (x : Fin D → ZMod L) :
    periodicCube D L r x = Finset.univ := by
  ext y
  simp [(ZMod.val_lt (y _ - x _)).trans_le h]

theorem periodicCube_mono (h : r₁ ≤ r₂) (x : Fin D → ZMod L) :
    periodicCube D L r₁ x ⊆ periodicCube D L r₂ x :=
  fun _ hy => mem_periodicCube.2 fun i => (mem_periodicCube.1 hy i).trans_le h

theorem corner_mem_periodicCube (hr : 1 ≤ r) (x : Fin D → ZMod L) :
    x ∈ periodicCube D L r x :=
  mem_periodicCube.2 fun _ => by simp [show 0 < r by omega]

theorem periodicCube_nonempty (hr : 1 ≤ r) (x : Fin D → ZMod L) :
    (periodicCube D L r x).Nonempty :=
  ⟨x, corner_mem_periodicCube hr x⟩

/-- The cardinality of a periodic `r`-cube in `(ℤ / Lℤ)^D` is `(min r L) ^ D`. -/
@[simp]
theorem card_periodicCube (x : Fin D → ZMod L) :
    (periodicCube D L r x).card = (min r L) ^ D := by
  simp [periodicCube]

theorem card_periodicCube_of_le (h : r ≤ L) (x : Fin D → ZMod L) :
    (periodicCube D L r x).card = r ^ D := by
  simp [min_eq_left h]

theorem card_periodicCube_le (x : Fin D → ZMod L) :
    (periodicCube D L r x).card ≤ r ^ D := by
  rw [card_periodicCube]
  exact Nat.pow_le_pow_left (min_le_left r L) D

/-- A periodic cube of side `r < L` in positive dimension `D ≥ 1` is a proper subset of the
torus. -/
theorem periodicCube_ssubset_univ (hD : 1 ≤ D) (hr : r < L) (x : Fin D → ZMod L) :
    periodicCube D L r x ⊂ Finset.univ := by
  refine (Finset.subset_univ _).ssubset_of_ne fun h => ?_
  have hc := congrArg Finset.card h
  simp only [card_periodicCube, min_eq_left hr.le, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin] at hc
  have hlt : r ^ D < L ^ D := Nat.pow_lt_pow_left hr (by omega)
  omega

/-- Exactly `(min r L) ^ D` cube corners `x` have a given site `y` inside
`periodicCube D L r x`. -/
theorem card_corners_mem_periodicCube (y : Fin D → ZMod L) :
    (Finset.univ.filter fun x : Fin D → ZMod L => y ∈ periodicCube D L r x).card =
      (min r L) ^ D :=
  (Finset.card_equiv (Equiv.subLeft y) (by simp)).trans (card_periodicCube 0)

/-- At most `r ^ D` cube corners `x` have a given site `y` inside `periodicCube D L r x`. -/
theorem card_corners_mem_periodicCube_le (y : Fin D → ZMod L) :
    (Finset.univ.filter fun x : Fin D → ZMod L => y ∈ periodicCube D L r x).card ≤ r ^ D := by
  rw [card_corners_mem_periodicCube]
  exact Nat.pow_le_pow_left (min_le_left r L) D

theorem periodicDistInf_le_of_mem_periodicCube {x y₁ y₂ : Fin D → ZMod L}
    (h₁ : y₁ ∈ periodicCube D L r x) (h₂ : y₂ ∈ periodicCube D L r x) :
    periodicDistInf y₁ y₂ ≤ r - 1 :=
  periodicDistInf_le_iff.2 fun i =>
    natAbs_valMinAbs_sub_le_of_mem_periodicInterval
      (mem_periodicInterval.2 (mem_periodicCube.1 h₁ i))
      (mem_periodicInterval.2 (mem_periodicCube.1 h₂ i))

/-- The periodic `ℓ∞` diameter of a periodic `r`-cube is at most `r - 1`. -/
theorem periodicDiamInf_periodicCube_le (x : Fin D → ZMod L) :
    periodicDiamInf (periodicCube D L r x) ≤ r - 1 :=
  periodicDiamInf_le_iff.2 fun _ h₁ _ h₂ => periodicDistInf_le_of_mem_periodicCube h₁ h₂

theorem periodicDistOne_le_of_mem_periodicCube {x y₁ y₂ : Fin D → ZMod L}
    (h₁ : y₁ ∈ periodicCube D L r x) (h₂ : y₂ ∈ periodicCube D L r x) :
    periodicDistOne y₁ y₂ ≤ D * (r - 1) :=
  (periodicDistOne_le_mul_periodicDistInf y₁ y₂).trans
    (Nat.mul_le_mul_left D (periodicDistInf_le_of_mem_periodicCube h₁ h₂))

/-- The periodic `ℓ¹` diameter of a periodic `r`-cube is at most `D * (r - 1)`. -/
theorem periodicDiamOne_periodicCube_le (x : Fin D → ZMod L) :
    periodicDiamOne (periodicCube D L r x) ≤ D * (r - 1) :=
  (periodicDiamOne_le_mul_periodicDiamInf _).trans
    (Nat.mul_le_mul_left D (periodicDiamInf_periodicCube_le x))

/-- The **`j`-layer collar** around `periodicCube D L r x`: the periodic cube with corner
`x - (j, …, j)` and capped side parameter `min (r + 2 * j) L`. -/
def periodicCollar (D L r j : ℕ) [NeZero L] (x : Fin D → ZMod L) : Finset (Fin D → ZMod L) :=
  periodicCube D L (min (r + 2 * j) L) (x - fun _ => (j : ZMod L))

theorem periodicCollar_def (D L r j : ℕ) [NeZero L] (x : Fin D → ZMod L) :
    periodicCollar D L r j x =
      periodicCube D L (min (r + 2 * j) L) (x - fun _ => (j : ZMod L)) :=
  (rfl)

@[simp]
theorem periodicCollar_zero (x : Fin D → ZMod L) :
    periodicCollar D L r 0 x = periodicCube D L r x := by
  simp [periodicCollar, ← Pi.zero_def]

/-- The one-layer collar around `periodicCube D L r x` is `periodicCube D L (r + 2) (x - 1)`
(which saturates to the full torus when `L ≤ r + 2`). -/
@[simp]
theorem periodicCollar_one (x : Fin D → ZMod L) :
    periodicCollar D L r 1 x = periodicCube D L (r + 2) (x - 1) := by
  simp [periodicCollar, ← Pi.one_def]

/-- For `1 ≤ r`, a site lies in `periodicCollar D L r j x` if and only if its periodic `ℓ∞`
distance to `periodicCube D L r x` is at most `j`. -/
theorem mem_periodicCollar_iff (hr : 1 ≤ r) (x y : Fin D → ZMod L) :
    y ∈ periodicCollar D L r j x ↔ ∃ z ∈ periodicCube D L r x, periodicDistInf y z ≤ j := by
  have hcoord (i : Fin D) := mem_periodicInterval_collar_iff hr j (x i) (y i)
  constructor
  · intro hy
    have hall : ∀ i, ∃ zi ∈ periodicInterval L r (x i), (y i - zi).valMinAbs.natAbs ≤ j :=
      fun i => (hcoord i).1 (mem_periodicInterval.2 (mem_periodicCube.1 hy i))
    choose z hz hd using hall
    exact ⟨z, mem_periodicCube.2 fun i => mem_periodicInterval.1 (hz i),
      periodicDistInf_le_iff.2 hd⟩
  · rintro ⟨z, hz, hd⟩
    refine mem_periodicCube.2 fun i => mem_periodicInterval.1 ((hcoord i).2 ?_)
    exact ⟨z i, mem_periodicInterval.2 (mem_periodicCube.1 hz i), periodicDistInf_le_iff.1 hd i⟩

theorem periodicCube_subset_periodicCollar (x : Fin D → ZMod L) :
    periodicCube D L r x ⊆ periodicCollar D L r j x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro y hy
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · exact mem_periodicCube.2 fun i => i.elim0
    · exact (Nat.not_lt_zero _ (mem_periodicCube.1 hy ⟨0, hD⟩)).elim
  · exact fun y hy => (mem_periodicCollar_iff hr x y).2 ⟨y, hy, by simp⟩

/-- Every periodic `r`-cube is contained in `periodicCube D L (r + 2) (x - 1)`. -/
theorem periodicCube_subset_periodicCube_add_two (x : Fin D → ZMod L) :
    periodicCube D L r x ⊆ periodicCube D L (r + 2) (x - 1) := by
  rw [← periodicCollar_one]
  exact periodicCube_subset_periodicCollar x

/-- The inner cube `periodicCube D L (r - 2) (z + 1)` is contained in `periodicCube D L r z`. -/
theorem periodicCube_sub_two_add_one_subset (z : Fin D → ZMod L) :
    periodicCube D L (r - 2) (z + 1) ⊆ periodicCube D L r z := by
  by_cases h : 2 ≤ r
  · have hsub := periodicCube_subset_periodicCube_add_two (r := r - 2) (z + 1)
    simpa [show r - 2 + 2 = r by omega] using hsub
  · intro y hy
    rw [show r - 2 = 0 by omega] at hy
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · exact mem_periodicCube.2 fun i => i.elim0
    · exact (Nat.not_lt_zero _ (mem_periodicCube.1 hy ⟨0, hD⟩)).elim

theorem periodicCollar_eq_univ_of_le (h : L ≤ r + 2 * j) (x : Fin D → ZMod L) :
    periodicCollar D L r j x = Finset.univ := by
  rw [periodicCollar_def, min_eq_right h, periodicCube_eq_univ_of_le le_rfl]

theorem periodicCollar_ssubset_univ (hD : 1 ≤ D) (h : r + 2 * j < L) (x : Fin D → ZMod L) :
    periodicCollar D L r j x ⊂ Finset.univ := by
  rw [periodicCollar_def, min_eq_left h.le]
  exact periodicCube_ssubset_univ hD h _

/-! ### Integer box lifts -/

omit [NeZero L] in
/-- The covering map `v ↦ x + v (mod L)` from `ℤ^D` onto `(ℤ / Lℤ)^D` anchored at `x`. -/
def periodicLift (x : Fin D → ZMod L) (v : Fin D → ℤ) : Fin D → ZMod L :=
  fun i => x i + (v i : ZMod L)

omit [NeZero L] in
@[simp]
theorem periodicLift_apply (x : Fin D → ZMod L) (v : Fin D → ℤ) (i : Fin D) :
    periodicLift x v i = x i + (v i : ZMod L) :=
  (rfl)

/-- The integer box `[a, b)^D` in `ℤ^D`. -/
def intBox (D : ℕ) (a b : ℤ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico a b

omit [NeZero L] in
@[simp]
theorem mem_intBox {a b : ℤ} {v : Fin D → ℤ} :
    v ∈ intBox D a b ↔ ∀ i, a ≤ v i ∧ v i < b := by
  simp [intBox]

omit [NeZero L] in
/-- `periodicLift x` is injective on any integer box `[a, b)^D` of side length `b - a ≤ L`. -/
theorem injOn_periodicLift_intBox {a b : ℤ} (h : b - a ≤ L) (x : Fin D → ZMod L) :
    Set.InjOn (periodicLift x) (intBox D a b : Set (Fin D → ℤ)) := by
  intro u hu v hv huv
  ext i
  have hui := mem_intBox.1 hu i
  have hvi := mem_intBox.1 hv i
  have hcast : (u i : ZMod L) = (v i : ZMod L) := by
    simpa only [periodicLift_apply, add_right_inj] using congrFun huv i
  exact TauCeti.ZMod.eq_of_intCast_eq_of_natAbs_sub_lt (by omega) hcast

/-- For any integer offset `a` and side parameter `r`, the image of the box `[a, a + r)^D` under
`periodicLift x` is the periodic `r`-cube at corner `x + (a, …, a)`. -/
theorem image_periodicLift_intBox (a : ℤ) (r : ℕ) (x : Fin D → ZMod L) :
    (intBox D a (a + r)).image (periodicLift x) =
      periodicCube D L r (x + fun _ => (a : ZMod L)) := by
  have hlift : periodicLift x = fun v i => x i + (v i : ZMod L) := by
    funext v i; exact periodicLift_apply x v i
  rw [intBox, hlift, ← Fintype.piFinset_image (fun i (v : ℤ) => x i + (v : ZMod L))
    (fun _ : Fin D => Finset.Ico a (a + r)), periodicCube_def]
  refine congrArg Fintype.piFinset (funext fun i => ?_)
  rw [Int.Ico_eq_finset_map, show a + (r : ℤ) - a = (r : ℤ) by omega, Int.toNat_natCast,
    Finset.map_eq_image, Finset.image_image, Pi.add_apply, periodicInterval_eq_image_range]
  exact Finset.image_congr fun k _ => by simp [add_assoc]

/-- The image of the nonnegative integer box `[0, r)^D` under `periodicLift x` is
`periodicCube D L r x`. No upper bound on `r` is required; for `r ≥ L` the image saturates to the
full torus. -/
theorem image_periodicLift_intBox_zero (r : ℕ) (x : Fin D → ZMod L) :
    (intBox D 0 r).image (periodicLift x) = periodicCube D L r x := by
  simpa [← Pi.zero_def] using image_periodicLift_intBox (L := L) 0 r x

/-- The image of the integer box `[-j, r + j)^D` under `periodicLift x` is the `j`-layer collar
`periodicCollar D L r j x`. No upper bound on `r + 2 * j` is required. -/
theorem image_periodicLift_intBox_collar (r j : ℕ) (x : Fin D → ZMod L) :
    (intBox D (-j) (r + j)).image (periodicLift x) = periodicCollar D L r j x := by
  have h := image_periodicLift_intBox (L := L) (-j) (r + 2 * j) x
  have hhi : (-(j : ℤ)) + ((r + 2 * j : ℕ) : ℤ) = (r : ℤ) + j := by push_cast; omega
  have hcorner : x + (fun _ : Fin D => ((-(j : ℤ) : ℤ) : ZMod L)) =
      x - fun _ => (j : ZMod L) := by
    ext i; simp [sub_eq_add_neg]
  rw [hhi, hcorner] at h
  simpa [periodicCollar_def] using h

/-- The image of the integer box `[-1, r + 1)^D` under `periodicLift x` is the one-layer collar
`periodicCube D L (r + 2) (x - 1)`. No upper bound on `r + 2` is required. -/
theorem image_periodicLift_intBox_neg_one (r : ℕ) (x : Fin D → ZMod L) :
    (intBox D (-1) (r + 1)).image (periodicLift x) = periodicCube D L (r + 2) (x - 1) := by
  simpa [periodicCollar_one] using image_periodicLift_intBox_collar (L := L) r 1 x

end Cube

/-! ### Boundary-crossing corners -/

section Boundary

variable {D L : ℕ} [NeZero L]

/-- The corners `z` of periodic `p`-cubes that meet `A` without being contained in `A`. -/
def boundaryCrossingCorners (D L p : ℕ) [NeZero L] (A : Finset (Fin D → ZMod L)) :
    Finset (Fin D → ZMod L) :=
  Finset.univ.filter fun z => ¬ Disjoint (periodicCube D L p z) A ∧ ¬ periodicCube D L p z ⊆ A

theorem boundaryCrossingCorners_def (D L p : ℕ) [NeZero L] (A : Finset (Fin D → ZMod L)) :
    boundaryCrossingCorners D L p A =
      Finset.univ.filter fun z =>
        ¬ Disjoint (periodicCube D L p z) A ∧ ¬ periodicCube D L p z ⊆ A :=
  (rfl)

@[simp]
theorem mem_boundaryCrossingCorners {p : ℕ} {A : Finset (Fin D → ZMod L)}
    {z : Fin D → ZMod L} :
    z ∈ boundaryCrossingCorners D L p A ↔
      ¬ Disjoint (periodicCube D L p z) A ∧ ¬ periodicCube D L p z ⊆ A := by
  simp [boundaryCrossingCorners]

@[simp]
theorem boundaryCrossingCorners_univ (p : ℕ) :
    boundaryCrossingCorners D L p (Finset.univ : Finset (Fin D → ZMod L)) = ∅ := by
  ext z
  simp

theorem boundaryCrossingCorners_periodicCube_eq_empty_of_le {p s : ℕ} (h : L ≤ s)
    (x : Fin D → ZMod L) :
    boundaryCrossingCorners D L p (periodicCube D L s x) = ∅ := by
  rw [periodicCube_eq_univ_of_le h, boundaryCrossingCorners_univ]

/-- Corners whose `p`-cube meets `periodicCube D L s x` in every coordinate and crosses its
boundary in coordinate `i`. -/
private def boundaryCrossingSlice (D L p s : ℕ) [NeZero L]
    (x : Fin D → ZMod L) (i : Fin D) : Finset (Fin D → ZMod L) :=
  Fintype.piFinset fun j : Fin D =>
    if j = i then
      Finset.univ.filter fun c : ZMod L =>
        ¬ Disjoint (periodicInterval L p c) (periodicInterval L s (x j)) ∧
          ¬ periodicInterval L p c ⊆ periodicInterval L s (x j)
    else
      Finset.univ.filter fun c : ZMod L =>
        ¬ Disjoint (periodicInterval L p c) (periodicInterval L s (x j))

private theorem mem_boundaryCrossingSlice {p s : ℕ} {x z : Fin D → ZMod L} {i : Fin D} :
    z ∈ boundaryCrossingSlice D L p s x i ↔
      (∀ j, ¬ Disjoint (periodicInterval L p (z j)) (periodicInterval L s (x j))) ∧
        ¬ periodicInterval L p (z i) ⊆ periodicInterval L s (x i) := by
  constructor
  · intro hz
    have hcoord := Fintype.mem_piFinset.1 hz
    refine ⟨fun j => ?_, ?_⟩
    · specialize hcoord j
      split_ifs at hcoord with hj
      · exact (Finset.mem_filter.1 hcoord).2.1
      · exact (Finset.mem_filter.1 hcoord).2
    · have hi := hcoord i
      simp only [ite_true, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi.2
  · rintro ⟨hnd, hi⟩
    refine Fintype.mem_piFinset.2 fun j => ?_
    by_cases hji : j = i
    · subst hji; simp [hnd j, hi]
    · simp [hji, hnd j]

/-- For a fixed coordinate `i`, at most `2 * s ^ (D - 1) * p ^ D` corners lie in
`boundaryCrossingSlice D L p s x i`. -/
private theorem card_boundaryCrossingSlice_le (D L p s : ℕ) [NeZero L]
    (x : Fin D → ZMod L) (i : Fin D) :
    (boundaryCrossingSlice D L p s x i).card ≤ 2 * s ^ (D - 1) * p ^ D := by
  rw [boundaryCrossingSlice, Fintype.card_piFinset]
  have hprod : ∏ j : Fin D, (if j = i then
        Finset.univ.filter fun c : ZMod L =>
          ¬ Disjoint (periodicInterval L p c) (periodicInterval L s (x j)) ∧
            ¬ periodicInterval L p c ⊆ periodicInterval L s (x j)
      else
        Finset.univ.filter fun c : ZMod L =>
          ¬ Disjoint (periodicInterval L p c) (periodicInterval L s (x j))).card ≤
      ∏ j : Fin D, if j = i then 2 * p else s * p := by
    refine Finset.prod_le_prod fun j _ => ?_
    split_ifs
    · exact card_boundaryCrossing_periodicInterval_le p s (x j)
    · exact card_not_disjoint_periodicInterval_le p s (x j)
  refine hprod.trans_eq ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hcard : (Finset.univ.erase i).card = D - 1 := by simp
  have hrest : ∏ j ∈ Finset.univ.erase i, (if j = i then 2 * p else s * p) =
      (s * p) ^ (D - 1) := by
    calc _ = ∏ _j ∈ Finset.univ.erase i, (s * p) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      _ = (s * p) ^ (D - 1) := by rw [Finset.prod_const, hcard]
  rw [ite_eq_left rfl, hrest, mul_pow]
  have hD1 : D - 1 + 1 = D := Nat.sub_add_cancel (Fin.pos i)
  calc 2 * p * (s ^ (D - 1) * p ^ (D - 1))
      = 2 * s ^ (D - 1) * (p ^ (D - 1) * p) := by ac_rfl
    _ = 2 * s ^ (D - 1) * p ^ D := by rw [← pow_succ, hD1]

/-- Every boundary-crossing corner of a periodic `s`-cube crosses the boundary in at least one
coordinate. -/
private theorem boundaryCrossingCorners_periodicCube_subset_biUnion (D L p s : ℕ) [NeZero L]
    (x : Fin D → ZMod L) :
    boundaryCrossingCorners D L p (periodicCube D L s x) ⊆
      Finset.univ.biUnion (boundaryCrossingSlice D L p s x) := by
  intro z hz
  obtain ⟨hnd, hns⟩ := mem_boundaryCrossingCorners.1 hz
  obtain ⟨y₁, hy₁p, hy₁s⟩ := Finset.not_disjoint_iff.1 hnd
  obtain ⟨y₂, hy₂p, hy₂s⟩ := Finset.not_subset.1 hns
  have hndj (j : Fin D) : ¬ Disjoint (periodicInterval L p (z j)) (periodicInterval L s (x j)) :=
    Finset.not_disjoint_iff.2 ⟨y₁ j,
      mem_periodicInterval.2 (mem_periodicCube.1 hy₁p j),
      mem_periodicInterval.2 (mem_periodicCube.1 hy₁s j)⟩
  have hex : ∃ i : Fin D, ¬ periodicInterval L p (z i) ⊆ periodicInterval L s (x i) := by
    by_contra hall
    push Not at hall
    exact hy₂s (mem_periodicCube.2 fun i =>
      mem_periodicInterval.1 (hall i (mem_periodicInterval.2 (mem_periodicCube.1 hy₂p i))))
  obtain ⟨i, hi⟩ := hex
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, mem_boundaryCrossingSlice.2 ⟨hndj, hi⟩⟩

/-- At most `2 * D * s ^ (D - 1) * p ^ D` corners `z` give a periodic `p`-cube that meets a
fixed periodic `s`-cube without being contained in it. -/
theorem card_boundaryCrossingCorners_periodicCube_le (D L p s : ℕ) [NeZero L]
    (x : Fin D → ZMod L) :
    (boundaryCrossingCorners D L p (periodicCube D L s x)).card ≤ 2 * D * s ^ (D - 1) * p ^ D :=
  calc _ ≤ (Finset.univ.biUnion (boundaryCrossingSlice D L p s x)).card :=
        Finset.card_le_card (boundaryCrossingCorners_periodicCube_subset_biUnion D L p s x)
    _ ≤ (Finset.univ : Finset (Fin D)).card * (2 * s ^ (D - 1) * p ^ D) :=
        Finset.card_biUnion_le_card_mul _ _ _ fun i _ =>
          card_boundaryCrossingSlice_le D L p s x i
    _ = 2 * D * s ^ (D - 1) * p ^ D := by simp; ac_rfl

end Boundary

end TauCeti
