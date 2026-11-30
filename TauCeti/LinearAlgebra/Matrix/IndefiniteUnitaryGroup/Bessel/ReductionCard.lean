/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block
import TauCeti.Data.Fintype.BigOperators
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Orders of split Bessel unitriangular groups

We count the ambient block upper unitriangular subgroup for `splitLevel`, over one ring and
products of rings. Its free entries come from two strict triangular blocks, the rectangle
between the hyperbolic halves, and the two rectangles adjacent to the middle block. The count
applies at split places once the Bessel reduction image is identified with these subgroups;
that identification is not proved here.

The counts correspond to `New.card_freeEntry_level`, `New.Filling.card_freeEntry_besselIndex`,
and the finite matrix part of `New.Filling.card_reducedImage_besselU` in
`grh/src/New/Spanning/Unfolding/ReducedGroups.lean` of [lsernau/grh-lean][source].

[source]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Finset

namespace TauCeti

/-- The number of entries strictly above the block diagonal for the split levels with a
middle block indexed by `μ` and `r` hyperbolic pairs. -/
theorem natCard_subtype_splitLevel_lt (r : ℕ) (μ : Type*) [Finite μ] :
    Nat.card {p : SplitIndex r μ × SplitIndex r μ // splitLevel p.1 < splitLevel p.2} =
      r * (2 * Nat.card μ + 2 * r - 1) := by
  classical
  let := Fintype.ofFinite μ
  rw [Nat.card_eq_fintype_card (α := μ)]
  have hlt : (∑ a : Fin r, ∑ b : Fin r, if a < b then 1 else 0) = r.choose 2 := by
    have hp := Fintype.sum_ite_eq_card_nsmul (p := fun p : Fin r × Fin r ↦ p.1 < p.2)
      (f := fun _ ↦ (1 : ℕ)) (d := 1) fun _ _ ↦ rfl
    rw [Fintype.sum_prod_type, nsmul_eq_mul, mul_one, Nat.cast_id] at hp
    rw [hp]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      (Fintype.natCard_subtype_lt (α := Fin r))
  have hgt : (∑ a : Fin r, ∑ b : Fin r, if b < a then 1 else 0) = r.choose 2 := by
    rw [Finset.sum_comm, hlt]
  have hlow (a : Fin r) : r < 2 * r - a.val := by
    simpa only [splitLevel_eStar] using (lt_splitLevel_eStar (μ := μ) a)
  have hhigh (a b : Fin r) : a.val < 2 * r - b.val := a.isLt.trans (hlow b)
  have hlast (a b : Fin r) : (2 * r - a.val < 2 * r - b.val) ↔ b < a := by
    have ha : a.val ≤ 2 * r := a.isLt.le.trans (Nat.le_mul_of_pos_left _ two_pos)
    rw [Fin.lt_def, tsub_lt_tsub_iff_left_of_le ha]
  -- Split both indices into the first isotropic block, the middle block and its opposite.
  have hcount : Nat.card {p : SplitIndex r μ × SplitIndex r μ // splitLevel p.1 < splitLevel p.2} =
      r.choose 2 + r * Fintype.card μ + r * r + (Fintype.card μ * r + r.choose 2) := by
    have h := Fintype.sum_ite_eq_card_nsmul
      (p := fun p : SplitIndex r μ × SplitIndex r μ ↦ splitLevel p.1 < splitLevel p.2)
      (f := fun _ ↦ (1 : ℕ)) (d := 1) fun _ _ ↦ rfl
    rw [Fintype.sum_prod_type, nsmul_eq_mul, mul_one, Nat.cast_id] at h
    rw [Nat.card_eq_fintype_card, ← h]
    simp only [SplitIndex, Fintype.sum_sum_type, sum_add_distrib]
    simp only [splitLevel_inl, splitLevel_middle, splitLevel_eStar, hlast, hhigh, hlow,
      Fin.isLt, not_lt_of_ge (Fin.isLt _).le, not_lt_of_ge (hlow _).le,
      not_lt_of_ge (hhigh _ _).le, lt_irrefl, ite_true, ite_false]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero,
      add_zero, ← Fin.lt_def, hlt, hgt]
    ac_rfl
  rw [hcount]
  calc
    _ = 2 * r.choose 2 + r * (2 * Fintype.card μ + r) := by ring
    _ = r * (r + (2 * Fintype.card μ + r) - 1) := Nat.two_mul_choose_two_add_mul _ _
    _ = _ := by congr 1; omega

/-- The `Nat.card` of the block upper unitriangular subgroup over `R` in the split Bessel
basis, whose middle block is indexed by `κ ⊕ Unit`. In particular, for a finite residue
field `R`, this gives the order of the subgroup. -/
theorem natCard_unitriangularSubgroup_bessel (r : ℕ) (κ R : Type*) [Fintype κ] [DecidableEq κ]
    [CommRing R] :
    Nat.card (unitriangularSubgroup (splitLevel (ϱ := r) (μ := κ ⊕ Unit)) R) =
      Nat.card R ^ (r * (2 * Fintype.card κ + 2 * r + 1)) := by
  rw [natCard_unitriangularSubgroup, natCard_subtype_splitLevel_lt,
    Nat.card_eq_fintype_card (α := κ ⊕ Unit), Fintype.card_sum, Fintype.card_unit]
  congr 2
  omega

/-- The `Nat.card` of the product of the split Bessel block upper unitriangular subgroups
over the rings `R i`. For residue fields at split places, this gives the order of the product. -/
theorem natCard_pi_unitriangularSubgroup_bessel {w : Type*} [Fintype w] (R : w → Type*)
    [∀ i, CommRing (R i)] (r : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Nat.card (∀ i, unitriangularSubgroup (splitLevel (ϱ := r) (μ := κ ⊕ Unit)) (R i)) =
      (∏ i, Nat.card (R i)) ^ (r * (2 * Fintype.card κ + 2 * r + 1)) := by
  rw [Nat.card_pi, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ natCard_unitriangularSubgroup_bessel r κ (R i)

end TauCeti
