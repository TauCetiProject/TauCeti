/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.ValMinAbs

/-!
# Periodic cubic lattice geometry on `(ℤ / Lℤ)^D`

This module develops the finite geometry of periodic cubic lattices `Fin D → ZMod L` used for
local Hamiltonians and quantum-spin locality estimates:

* One-dimensional periodic intervals `TauCeti.QuantumSpin.periodicInterval`, their cardinalities,
  corner counts, collar characterizations, and overlapping/boundary-crossing counts.
* Periodic `ℓ∞` and `ℓ¹` distances (`TauCeti.QuantumSpin.periodicDistInf`,
  `TauCeti.QuantumSpin.periodicDistOne`) and diameters (`TauCeti.QuantumSpin.periodicDiamInf`,
  `TauCeti.QuantumSpin.periodicDiamOne`), built from `ZMod.valMinAbs`.
* Periodic `D`-dimensional cubes `TauCeti.QuantumSpin.periodicCube` and `j`-collars
  `TauCeti.QuantumSpin.periodicCollar`, their volumes, corner counts, diameters, properness
  criteria, and `ℤ^D`-box lifts (`TauCeti.QuantumSpin.periodicLift`,
  `TauCeti.QuantumSpin.intBox`).
* Uniform scale inequalities for `r ≤ c * L` with `c ≤ 1 / 4` and cutoff `⌊c * L⌋₊`.
* The boundary-crossing corner set `TauCeti.QuantumSpin.boundaryCrossingCorners` and its uniform
  bound `2 * D * s ^ (D - 1) * p ^ D`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §§2.1, 4.1, 6.2, 7.2.
-/

public section

namespace TauCeti.QuantumSpin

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
    periodicInterval L r x =
      (Finset.range (min r L)).image fun k : ℕ => x + (k : ZMod L) := by
  ext y
  constructor
  · intro hy
    refine Finset.mem_image.2 ⟨(y - x).val, Finset.mem_range.2 ?_, by simp⟩
    exact lt_min (mem_periodicInterval.1 hy) (ZMod.val_lt _)
  · intro hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    have hk' := Finset.mem_range.1 hk
    rw [mem_periodicInterval, add_sub_cancel_left,
      ZMod.val_natCast_of_lt (hk'.trans_le (min_le_right r L))]
    exact hk'.trans_le (min_le_left r L)

@[simp]
theorem card_periodicInterval (x : ZMod L) :
    (periodicInterval L r x).card = min r L := by
  rw [periodicInterval_eq_image_range, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' : a < L := (Finset.mem_range.1 ha).trans_le (min_le_right r L)
  have hb' : b < L := (Finset.mem_range.1 hb).trans_le (min_le_right r L)
  have hcast : (a : ZMod L) = (b : ZMod L) := add_left_cancel hab
  simpa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val hcast

/-- Exactly `min r L` interval corners `x` have a given point `y` inside `periodicInterval L r x`.
-/
theorem card_corners_mem_periodicInterval (y : ZMod L) :
    (Finset.univ.filter fun x : ZMod L => y ∈ periodicInterval L r x).card = min r L := by
  have heq : (Finset.univ.filter fun x : ZMod L => y ∈ periodicInterval L r x) =
      (periodicInterval L r 0).image fun d => y - d := by
    ext x
    constructor
    · intro hx
      refine Finset.mem_image.2 ⟨y - x, ?_, sub_sub_cancel y x⟩
      have hx' := (Finset.mem_filter.1 hx).2
      simpa using hx'
    · intro hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hd⟩
  rw [heq, Finset.card_image_of_injective _ sub_right_injective, card_periodicInterval]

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
      rw [show y₁ - y₂ = ((y₁ - x).val - (y₂ - x).val : ℕ) by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring]
      exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt (y₁ - x); omega)
    exact (min_le_left _ _).trans (by omega)
  · have hlt : (y₁ - x).val < (y₂ - x).val := lt_of_not_ge hle
    have hsub : (y₂ - y₁).val = (y₂ - x).val - (y₁ - x).val := by
      rw [show y₂ - y₁ = ((y₂ - x).val - (y₁ - x).val : ℕ) by
        rw [Nat.cast_sub hlt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring]
      exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt (y₂ - x); omega)
    have hsym : (y₁ - y₂).valMinAbs.natAbs = (y₂ - y₁).valMinAbs.natAbs := by
      rw [← neg_sub y₂ y₁, ZMod.natAbs_valMinAbs_neg]
    rw [← ZMod.valMinAbs_natAbs_eq_min, hsym, ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans (by omega)

/-- The cyclic `j`-neighbourhood of `periodicInterval L r x` is
`periodicInterval L (min (r + 2 * j) L) (x - j)`. -/
private theorem mem_periodicInterval_collar_of_ge (hr : 1 ≤ r) (j : ℕ) (hL : L ≤ r + 2 * j)
    (x y : ZMod L) : ∃ z ∈ periodicInterval L r x, (y - z).valMinAbs.natAbs ≤ j := by
  have hyL : (y - x).val < L := ZMod.val_lt _
  by_cases h1 : (y - x).val < r
  · exact ⟨y, mem_periodicInterval.2 h1, by simp⟩
  by_cases h2 : (y - x).val < r + j
  · refine ⟨x + ((r - 1 : ℕ) : ZMod L), ?_, ?_⟩
    · rw [mem_periodicInterval, add_sub_cancel_left,
        ZMod.val_natCast_of_lt (by omega)]
      omega
    · have hd : y - (x + ((r - 1 : ℕ) : ZMod L)) = (((y - x).val - (r - 1) : ℕ) : ZMod L) := by
        rw [Nat.cast_sub (by omega : r - 1 ≤ (y - x).val), ZMod.natCast_zmod_val]; ring
      rw [hd, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast_of_lt (by omega)]
      exact (min_le_left _ _).trans (by omega)
  · refine ⟨x, corner_mem_periodicInterval hr x, ?_⟩
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_right _ _).trans (by omega)

private theorem mem_periodicInterval_collar_of_lt (hr : 1 ≤ r) (j : ℕ) (hL : r + 2 * j < L)
    (x y : ZMod L) :
    y ∈ periodicInterval L (r + 2 * j) (x - (j : ZMod L)) ↔
      ∃ z ∈ periodicInterval L r x, (y - z).valMinAbs.natAbs ≤ j := by
  constructor
  · intro hy
    set t := (y - (x - (j : ZMod L))).val with ht_def
    have ht : t < r + 2 * j := mem_periodicInterval.1 hy
    have hyeq : y = x - (j : ZMod L) + (t : ZMod L) := by
      rw [ht_def, ZMod.natCast_zmod_val]; ring
    by_cases h1 : t < j
    · refine ⟨x, corner_mem_periodicInterval hr x, ?_⟩
      have hneg : x - y = ((j - t : ℕ) : ZMod L) := by
        rw [hyeq, Nat.cast_sub h1.le]; ring
      rw [show (y - x).valMinAbs.natAbs = (x - y).valMinAbs.natAbs by
        rw [← neg_sub x y, ZMod.natAbs_valMinAbs_neg], hneg, ZMod.valMinAbs_natAbs_eq_min,
        ZMod.val_natCast_of_lt (by omega)]
      exact (min_le_left _ _).trans (by omega)
    by_cases h2 : t < r + j
    · refine ⟨y, ?_, by simp⟩
      have : y - x = ((t - j : ℕ) : ZMod L) := by
        rw [hyeq, Nat.cast_sub (by omega)]; ring
      rw [mem_periodicInterval, this, ZMod.val_natCast_of_lt (by omega)]
      omega
    · refine ⟨x + ((r - 1 : ℕ) : ZMod L), ?_, ?_⟩
      · rw [mem_periodicInterval, add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
        omega
      · have hd : y - (x + ((r - 1 : ℕ) : ZMod L)) = ((t - j - (r - 1) : ℕ) : ZMod L) := by
          rw [hyeq, Nat.cast_sub (by omega : r - 1 ≤ t - j), Nat.cast_sub (by omega : j ≤ t)]
          ring
        rw [hd, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast_of_lt (by omega)]
        exact (min_le_left _ _).trans (by omega)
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
    rw [mem_periodicInterval, ← heq_nat, ZMod.val_natCast_of_lt (hlt.trans hL)]
    exact hlt

/-- The cyclic `j`-neighbourhood of a nonempty periodic interval of length parameter `r` is the
periodic interval of length parameter `min (r + 2 * j) L` shifted back by `j`. -/
theorem mem_periodicInterval_collar_iff (hr : 1 ≤ r) (j : ℕ) (x y : ZMod L) :
    y ∈ periodicInterval L (min (r + 2 * j) L) (x - (j : ZMod L)) ↔
      ∃ z ∈ periodicInterval L r x, (y - z).valMinAbs.natAbs ≤ j := by
  by_cases hL : L ≤ r + 2 * j
  · simp only [periodicInterval_min_right, periodicInterval_eq_univ_of_le hL, Finset.mem_univ,
      true_iff]
    exact mem_periodicInterval_collar_of_ge hr j hL x y
  · rw [min_eq_left (by omega)]
    exact mem_periodicInterval_collar_of_lt hr j (by omega) x y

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
    _ ≤ ∑ y ∈ periodicInterval L s x,
        (Finset.univ.filter fun z : ZMod L => y ∈ periodicInterval L p z).card :=
          Finset.card_biUnion_le
    _ = (periodicInterval L s x).card * min p L := by
          simp_rw [card_corners_mem_periodicInterval]
          simp
    _ = min s L * min p L := by rw [card_periodicInterval]
    _ ≤ s * p := Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _)

/-- A discrete intermediate value step: if `Q a` holds and `Q b` fails with `a < b`, then `Q`
switches from true to false at some index `k ∈ [a, b)`. -/
private theorem exists_transition_step {a b : ℕ} (hab : a < b) (Q : ℕ → Prop) (ha : Q a)
    (hb : ¬ Q b) : ∃ k, a ≤ k ∧ k < b ∧ Q k ∧ ¬ Q (k + 1) := by
  classical
  let S := (Finset.Icc a b).filter fun k => ¬ Q k
  have hS : S.Nonempty := ⟨b, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hab.le, le_rfl⟩, hb⟩⟩
  let m := S.min' hS
  have hm_mem := Finset.mem_filter.1 (S.min'_mem hS)
  have hm_Icc := Finset.mem_Icc.1 hm_mem.1
  have hma : a < m := lt_of_le_of_ne hm_Icc.1 fun h =>
    hm_mem.2 (by rwa [show S.min' hS = a from h.symm])
  refine ⟨m - 1, by omega, by omega, ?_, by simpa [show m - 1 + 1 = m by omega] using hm_mem.2⟩
  by_contra hnm
  have := S.min'_le (m - 1) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hnm⟩)
  omega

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
  have step_in (k : ℕ) (h1 : ¬ P k) (h2 : P (k + 1)) : z + ((k + 1 : ℕ) : ZMod L) = x := by
    have hv1 : ¬ (z + (k : ZMod L) - x).val < s := by simpa [P] using h1
    have hv2 : (z + ((k + 1 : ℕ) : ZMod L) - x).val < s := by simpa [P] using h2
    have hsucc : z + ((k + 1 : ℕ) : ZMod L) - x = (z + (k : ZMod L) - x) + 1 := by push_cast; ring
    have hv0 : (z + ((k + 1 : ℕ) : ZMod L) - x).val = 0 := by
      have hlt := ZMod.val_lt (z + (k : ZMod L) - x)
      rw [hsucc] at hv2 ⊢
      rw [ZMod.val_add, ZMod.val_one'' (by omega)] at hv2 ⊢
      by_cases hwrap : (z + (k : ZMod L) - x).val + 1 < L
      · rw [Nat.mod_eq_of_lt hwrap] at hv2; omega
      · rw [show (z + (k : ZMod L) - x).val + 1 = L by omega, Nat.mod_self]
    exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 hv0)
  have step_out (k : ℕ) (h1 : P k) (h2 : ¬ P (k + 1)) :
      z + ((k + 1 : ℕ) : ZMod L) = x + (s : ZMod L) := by
    have hv1 : (z + (k : ZMod L) - x).val < s := by simpa [P] using h1
    have hv2 : ¬ (z + ((k + 1 : ℕ) : ZMod L) - x).val < s := by simpa [P] using h2
    have hsucc : z + ((k + 1 : ℕ) : ZMod L) - x = (z + (k : ZMod L) - x) + 1 := by push_cast; ring
    have hlt_add : (z + (k : ZMod L) - x).val + 1 < L := by omega
    rw [hsucc, ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt hlt_add] at hv2
    have hvs : (z + (k : ZMod L) - x).val + 1 = s := by omega
    have hcast : (((z + (k : ZMod L) - x).val + 1 : ℕ) : ZMod L) = (s : ZMod L) := by rw [hvs]
    have hsub : z + ((k + 1 : ℕ) : ZMod L) - x = (s : ZMod L) := by
      rw [hsucc]
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hcast
    exact eq_add_of_sub_eq' hsub
  rcases lt_or_gt_of_ne (show (y₁ - z).val ≠ (y₂ - z).val from fun h =>
      hP2 (h ▸ hP1)) with hlt | hgt
  · obtain ⟨k, _, hkb, h1, h2⟩ := exists_transition_step hlt P hP1 hP2
    exact Or.inr (step_out k h1 h2 ▸ hmem (k + 1) (by omega))
  · obtain ⟨k, _, hkb, h1, h2⟩ := exists_transition_step hgt (fun k => ¬ P k) hP2 (not_not.2 hP1)
    exact Or.inl (step_in k h1 (not_not.1 h2) ▸ hmem (k + 1) (by omega))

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
  rw [← neg_sub (y i) (x i), ZMod.natAbs_valMinAbs_neg]

@[simp]
theorem periodicDistInf_eq_zero {x y : Fin D → ZMod L} :
    periodicDistInf x y = 0 ↔ x = y := by
  rw [← Nat.le_zero, periodicDistInf_le_iff]
  simp [funext_iff, sub_eq_zero]

theorem periodicDistInf_triangle (x y z : Fin D → ZMod L) :
    periodicDistInf x z ≤ periodicDistInf x y + periodicDistInf y z := by
  rw [periodicDistInf_le_iff]
  intro i
  calc (x i - z i).valMinAbs.natAbs
      = ((x i - y i) + (y i - z i)).valMinAbs.natAbs := by rw [sub_add_sub_cancel]
    _ ≤ ((x i - y i).valMinAbs + (y i - z i).valMinAbs).natAbs := ZMod.natAbs_valMinAbs_add_le _ _
    _ ≤ (x i - y i).valMinAbs.natAbs + (y i - z i).valMinAbs.natAbs := Int.natAbs_add_le _ _
    _ ≤ periodicDistInf x y + periodicDistInf y z :=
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
  rw [← neg_sub (y i) (x i), ZMod.natAbs_valMinAbs_neg]

@[simp]
theorem periodicDistOne_eq_zero {x y : Fin D → ZMod L} :
    periodicDistOne x y = 0 ↔ x = y := by
  simp [periodicDistOne, funext_iff, sub_eq_zero]

theorem periodicDistOne_triangle (x y z : Fin D → ZMod L) :
    periodicDistOne x z ≤ periodicDistOne x y + periodicDistOne y z := by
  simp only [periodicDistOne_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  calc (x i - z i).valMinAbs.natAbs
      = ((x i - y i) + (y i - z i)).valMinAbs.natAbs := by rw [sub_add_sub_cancel]
    _ ≤ ((x i - y i).valMinAbs + (y i - z i).valMinAbs).natAbs := ZMod.natAbs_valMinAbs_add_le _ _
    _ ≤ (x i - y i).valMinAbs.natAbs + (y i - z i).valMinAbs.natAbs := Int.natAbs_add_le _ _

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
      (min r L) ^ D := by
  have heq : (Finset.univ.filter fun x : Fin D → ZMod L => y ∈ periodicCube D L r x) =
      Fintype.piFinset fun i =>
        Finset.univ.filter fun c : ZMod L => y i ∈ periodicInterval L r c := by
    ext x
    simp
  rw [heq, Fintype.card_piFinset]
  simp_rw [card_corners_mem_periodicInterval]
  simp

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

theorem periodicDiamInf_periodicCube_le (x : Fin D → ZMod L) :
    periodicDiamInf (periodicCube D L r x) ≤ r - 1 :=
  periodicDiamInf_le_iff.2 fun _ h₁ _ h₂ => periodicDistInf_le_of_mem_periodicCube h₁ h₂

theorem periodicDistOne_le_of_mem_periodicCube {x y₁ y₂ : Fin D → ZMod L}
    (h₁ : y₁ ∈ periodicCube D L r x) (h₂ : y₂ ∈ periodicCube D L r x) :
    periodicDistOne y₁ y₂ ≤ D * (r - 1) :=
  (periodicDistOne_le_mul_periodicDistInf y₁ y₂).trans
    (Nat.mul_le_mul_left D (periodicDistInf_le_of_mem_periodicCube h₁ h₂))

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
  simp [periodicCollar, show (fun _ : Fin D => (0 : ZMod L)) = 0 from rfl]

theorem periodicCollar_one_of_le (h : r + 2 ≤ L) (x : Fin D → ZMod L) :
    periodicCollar D L r 1 x = periodicCube D L (r + 2) (x - 1) := by
  simp [periodicCollar, min_eq_left h]
  rfl

/-- A site lies in `periodicCollar D L r j x` if and only if its periodic `ℓ∞` distance to
`periodicCube D L r x` is at most `j`. -/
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

theorem periodicCube_subset_periodicCollar (hr : 1 ≤ r) (x : Fin D → ZMod L) :
    periodicCube D L r x ⊆ periodicCollar D L r j x :=
  fun y hy => (mem_periodicCollar_iff hr x y).2 ⟨y, hy, by simp⟩

theorem periodicCube_subset_oneCollar (hr : 1 ≤ r) (h : r + 2 ≤ L) (x : Fin D → ZMod L) :
    periodicCube D L r x ⊆ periodicCube D L (r + 2) (x - 1) := by
  rw [← periodicCollar_one_of_le h]
  exact periodicCube_subset_periodicCollar hr x

theorem periodicCube_subset_oneCollar_right (h1 : 3 ≤ r) (hL : r ≤ L) (z : Fin D → ZMod L) :
    periodicCube D L (r - 2) (z + 1) ⊆ periodicCube D L r z := by
  have h := periodicCube_subset_oneCollar (r := r - 2) (by omega) (by omega) (z + 1)
  simpa [show r - 2 + 2 = r by omega] using h

theorem periodicCollar_eq_univ_of_le (h : L ≤ r + 2 * j) (x : Fin D → ZMod L) :
    periodicCollar D L r j x = Finset.univ := by
  rw [periodicCollar_def, min_eq_right h, periodicCube_eq_univ_of_le le_rfl]

theorem periodicCollar_ssubset_univ (hD : 1 ≤ D) (h : r + 2 * j < L) (x : Fin D → ZMod L) :
    periodicCollar D L r j x ⊂ Finset.univ := by
  rw [periodicCollar_def, min_eq_left h.le]
  exact periodicCube_ssubset_univ hD h _

/-! ### Integer box lifts -/

/-- The covering map `v ↦ x + v (mod L)` from `ℤ^D` onto `(ℤ / Lℤ)^D` anchored at `x`. -/
def periodicLift (x : Fin D → ZMod L) (v : Fin D → ℤ) : Fin D → ZMod L :=
  fun i => x i + (v i : ZMod L)

/-- The integer box `[a, b)^D` in `ℤ^D`. -/
def intBox (D : ℕ) (a b : ℤ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico a b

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
  have hcast : (u i : ZMod L) = (v i : ZMod L) := add_left_cancel (congrFun huv i)
  exact TauCeti.ZMod.eq_of_intCast_eq_of_natAbs_sub_lt (by omega) hcast

theorem image_periodicLift_intBox_zero (h : r ≤ L) (x : Fin D → ZMod L) :
    (intBox D 0 r).image (periodicLift x) = periodicCube D L r x := by
  ext y
  constructor
  · intro hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    refine mem_periodicCube.2 fun i => ?_
    obtain ⟨h0, hr⟩ := mem_intBox.1 hv i
    have hvcast : (v i : ZMod L) = (v i).toNat := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [periodicLift, add_sub_cancel_left, hvcast, ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro hy
    refine Finset.mem_image.2 ⟨fun i => ((y i - x i).val : ℤ), ?_, ?_⟩
    · exact mem_intBox.2 fun i => ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (mem_periodicCube.1 hy i)⟩
    · ext i; simp [periodicLift]

theorem image_periodicLift_intBox_collar (h : r + 2 * j ≤ L) (x : Fin D → ZMod L) :
    (intBox D (-j) (r + j)).image (periodicLift x) = periodicCollar D L r j x := by
  have heq : (intBox D (-j) (r + j)).image (periodicLift x) =
      (intBox D 0 (r + 2 * j)).image (periodicLift (x - fun _ => (j : ZMod L))) := by
    ext y
    constructor
    · rintro hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      refine Finset.mem_image.2 ⟨fun i => v i + j, ?_, ?_⟩
      · exact mem_intBox.2 fun i => by have := mem_intBox.1 hv i; omega
      · ext i; simp [periodicLift]
    · intro hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      refine Finset.mem_image.2 ⟨fun i => w i - j, ?_, ?_⟩
      · exact mem_intBox.2 fun i => by have := mem_intBox.1 hw i; omega
      · ext i; simp [periodicLift]; ring
  rw [heq, show (r : ℤ) + 2 * j = ((r + 2 * j : ℕ) : ℤ) by push_cast; ring,
    image_periodicLift_intBox_zero h, periodicCollar_def, min_eq_left h]

theorem image_periodicLift_intBox_oneCollar (h : r + 2 ≤ L) (x : Fin D → ZMod L) :
    (intBox D (-1) (r + 1)).image (periodicLift x) = periodicCube D L (r + 2) (x - 1) := by
  have h1 := image_periodicLift_intBox_collar (j := 1) (by omega) x
  simpa [periodicCollar_one_of_le h] using h1

end Cube

/-! ### Uniform scale inequalities -/

section Scale

theorem add_two_lt_of_le_mul {r L : ℕ} {c : ℝ} (hc : c ≤ 1 / 4) (hL : 3 ≤ L)
    (hr : (r : ℝ) ≤ c * L) : r + 2 < L := by
  have hLreal : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hmul : c * (L : ℝ) ≤ (1 / 4 : ℝ) * L := mul_le_mul_of_nonneg_right hc (by positivity)
  have hreal : (r : ℝ) + 2 < L := by linarith
  exact_mod_cast hreal

theorem half_mul_le_floor_mul {L : ℕ} {c : ℝ} (hL : 2 ≤ c * L) :
    c / 2 * L ≤ (⌊c * L⌋₊ : ℝ) := by
  have h1 : c * L - 1 < (⌊c * L⌋₊ : ℝ) := Nat.sub_one_lt_floor (c * L)
  linarith

theorem half_mul_le_floor_mul_sub_two {L : ℕ} {c : ℝ} (hL : 6 ≤ c * L) :
    c / 2 * L ≤ ((⌊c * L⌋₊ - 2 : ℕ) : ℝ) := by
  have h1 : c * L - 1 < (⌊c * L⌋₊ : ℝ) := Nat.sub_one_lt_floor (c * L)
  have h2 : 2 ≤ ⌊c * L⌋₊ := Nat.le_floor (by norm_num; linarith)
  rw [Nat.cast_sub h2, Nat.cast_ofNat]
  linarith

end Scale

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

/-- For a fixed coordinate `i`, at most `2 * s ^ (D - 1) * p ^ D` corners `z` have their `p`-cube
meeting the `s`-cube in every coordinate and crossing its boundary in coordinate `i`. -/
private theorem card_boundaryCrossingSlice_le (D L p s : ℕ) [NeZero L]
    (x : Fin D → ZMod L) (i : Fin D) :
    (Fintype.piFinset fun j : Fin D =>
      if j = i then
        Finset.univ.filter fun c : ZMod L =>
          ¬ Disjoint (periodicInterval L p c) (periodicInterval L s (x j)) ∧
            ¬ periodicInterval L p c ⊆ periodicInterval L s (x j)
      else
        Finset.univ.filter fun c : ZMod L =>
          ¬ Disjoint (periodicInterval L p c) (periodicInterval L s (x j))).card ≤
    2 * s ^ (D - 1) * p ^ D := by
  rw [Fintype.card_piFinset]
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
      = 2 * s ^ (D - 1) * (p ^ (D - 1) * p) := by ring
    _ = 2 * s ^ (D - 1) * p ^ D := by rw [← pow_succ, hD1]

/-- At most `2 * D * s ^ (D - 1) * p ^ D` corners `z` give a periodic `p`-cube that meets a
fixed periodic `s`-cube without being contained in it. -/
theorem card_boundaryCrossingCorners_periodicCube_le (D L p s : ℕ) [NeZero L]
    (x : Fin D → ZMod L) :
    (boundaryCrossingCorners D L p (periodicCube D L s x)).card ≤ 2 * D * s ^ (D - 1) * p ^ D := by
  have hsub : boundaryCrossingCorners D L p (periodicCube D L s x) ⊆
      Finset.univ.biUnion fun i : Fin D =>
        Fintype.piFinset fun j : Fin D =>
          if j = i then
            Finset.univ.filter fun c : ZMod L =>
              ¬ Disjoint (periodicInterval L p c) (periodicInterval L s (x j)) ∧
                ¬ periodicInterval L p c ⊆ periodicInterval L s (x j)
          else
            Finset.univ.filter fun c : ZMod L =>
              ¬ Disjoint (periodicInterval L p c) (periodicInterval L s (x j)) := by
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
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; exact by simp [hndj j, hi]
    · simp [hji, hndj j]
  calc _ ≤ ∑ i : Fin D, (Fintype.piFinset fun j : Fin D =>
        if j = i then
          Finset.univ.filter fun c : ZMod L =>
            ¬ Disjoint (periodicInterval L p c) (periodicInterval L s (x j)) ∧
              ¬ periodicInterval L p c ⊆ periodicInterval L s (x j)
        else
          Finset.univ.filter fun c : ZMod L =>
            ¬ Disjoint (periodicInterval L p c) (periodicInterval L s (x j))).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin D, (2 * s ^ (D - 1) * p ^ D) :=
          Finset.sum_le_sum fun i _ => card_boundaryCrossingSlice_le D L p s x i
    _ = 2 * D * s ^ (D - 1) * p ^ D := by simp; ring

end Boundary

end TauCeti.QuantumSpin
