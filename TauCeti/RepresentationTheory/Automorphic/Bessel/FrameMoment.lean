/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Frame-mass bounds in the Bessel second moment

The mass comparison between two ranks has a correction for the nonzero vectors in each
level residue space. The same factor occurs in the exact number of source classes. Using
this count converts the corrected mass comparison into bounds for the two weighted frame
terms of the second moment, with no additional loss in the error factor.

The normalization is that of `New.Data.card_mul_prod_frameMass_le` in
[lsernau/grh-lean, `New/Spanning/Unfolding/FillingAdmissible.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FillingAdmissible.lean
-/

public section

open Finset

namespace TauCeti

/-- Bound both frame terms by `error` times the main second moment
`((C : ℝ) * ∏ v, (d v : ℝ)) ^ 2 / ((∏ v, deg v) * massR)`, where `massR` is the
mass at the target rank. Here `a` is the size of a level residue space, `a - 1` counts its
nonzero vectors, and `H` is the order of the reduced middle group. The source class count
`C` is the product of `H`, the nonzero-vector counts, and the source mass `massK`. At each
place `v`, `d v` counts the Bessel coordinates, `deg v` is their formal degree, and `fr v`
is the frame mass. With `f` places, `hmass` bounds the product of the frame masses times
`massR` and the correction `(a / (a - 1)) ^ (2 * f)` by `error * a ^ f * massK`.
The same `error` bounds both weighted terms relative to the main second moment. -/
theorem card_mul_prod_frameMass_le {ι : Type*} [Fintype ι] (d : ι → ℕ)
    {fr deg : ι → ℝ} {a massK massR error : ℝ} {H C : ℕ} (ha : 1 < a)
    (hfr : 0 ≤ ∏ v, fr v) (hdeg : 0 ≤ ∏ v, deg v) (hmassR : 0 < massR)
    (hC : (C : ℝ) = H * (a - 1) ^ Fintype.card ι * massK)
    (hmass : (∏ v, fr v) * massR * (a / (a - 1)) ^ (2 * Fintype.card ι) ≤
      error * a ^ Fintype.card ι * massK) :
    (H : ℝ) * C * (∏ v, fr v * (d v : ℝ) ^ 2 / deg v) ≤
        error * ((C : ℝ) * ∏ v, (d v : ℝ)) ^ 2 / ((∏ v, deg v) * massR) ∧
      (H : ℝ) ^ 2 * massK * (∏ v, fr v * a * (d v : ℝ) ^ 2 / deg v) ≤
        error * ((C : ℝ) * ∏ v, (d v : ℝ)) ^ 2 / ((∏ v, deg v) * massR) := by
  set f := Fintype.card ι
  set F : ℝ := ∏ v, fr v
  set D : ℝ := (∏ v, (d v : ℝ)) ^ 2 / ∏ v, deg v
  have hD : 0 ≤ D := div_nonneg (sq_nonneg _) hdeg
  have hprod : (∏ v, fr v * (d v : ℝ) ^ 2 / deg v) = F * D := by
    simp only [F, D, prod_div_distrib, prod_mul_distrib, prod_pow, mul_div_assoc]
  have hprod_level : (∏ v, fr v * a * (d v : ℝ) ^ 2 / deg v) = F * a ^ f * D := by
    simp only [F, D, f, prod_div_distrib, prod_mul_distrib, prod_const, card_univ, prod_pow,
      mul_div_assoc]
  set u : ℝ := a ^ f
  set w : ℝ := (a - 1) ^ f
  have hu : 0 < u := pow_pos (zero_lt_one.trans ha) _
  have hw : 0 < w := pow_pos (sub_pos.mpr ha) _
  have hratio : (a / (a - 1)) ^ (2 * f) = u ^ 2 / w ^ 2 := by
    rw [Nat.mul_comm 2 f, pow_mul, div_pow, div_pow]
  -- Clear the residue-space correction before introducing the coordinate weights.
  rw [hratio, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hw)] at hmass
  have hclear : F * u ≤ error * w ^ 2 * massK / massR := by
    rw [le_div_iff₀ hmassR]
    apply le_of_mul_le_mul_right _ hu
    convert hmass using 1 <;> ring
  have hK : 0 ≤ (H : ℝ) * massK := by
    apply nonneg_of_mul_nonneg_left _ hw
    calc (H : ℝ) * massK * w = C := by rw [hC]; ring
      _ ≥ 0 := Nat.cast_nonneg _
  have hwu : w ≤ u := pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (sub_le_self a zero_le_one) f
  rw [hprod, hprod_level]
  have hupper : (H : ℝ) ^ 2 * massK * (F * u * D) ≤
      error * ((C : ℝ) * ∏ v, (d v : ℝ)) ^ 2 / ((∏ v, deg v) * massR) := by
    calc
      _ ≤ (H : ℝ) ^ 2 * massK * (error * w ^ 2 * massK / massR * D) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hclear hD) ?_
        simpa [pow_two, mul_assoc, mul_left_comm] using mul_nonneg (Nat.cast_nonneg H) hK
      _ = _ := by
        rw [hC]
        simp only [D, div_eq_mul_inv, mul_inv_rev]
        ring
  refine ⟨?_, hupper⟩
  calc
    _ = ((H : ℝ) * massK) * ((H : ℝ) * (F * D)) * w := by rw [hC]; ring
    _ ≤ ((H : ℝ) * massK) * ((H : ℝ) * (F * D)) * u :=
      mul_le_mul_of_nonneg_left hwu
        (mul_nonneg hK (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hfr hD)))
    _ = (H : ℝ) ^ 2 * massK * (F * u * D) := by ring
    _ ≤ _ := hupper

end TauCeti
