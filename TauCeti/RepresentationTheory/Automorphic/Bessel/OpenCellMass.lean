/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianMatrix.GramDensity
public import TauCeti.NumberTheory.NumberField.Discriminant.Archimedean

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Frame masses and the open-cell normalization

For a frame with `ρ` hyperbolic planes, the rank increases from `k` to `k + 2ρ + 1`.
`prod_sphereMass_mul_unitaryGroupVolume_div` cancels the consecutive sphere factors
against the ratio of unitary-group volumes. `prod_frameMass_mul_openCellConstant` combines
this cancellation at the infinite places with the absolute- and root-discriminant formulas
for a principal different to give the normalized constant
in the bound for the second moment of the Bessel Poincaré map.

The normalization follows `New.Data.prod_frameMass_mul_openCellConst_eq` in
`New/Spanning/Unfolding/FrameMass.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset Real NumberField
open scoped Nat NNReal NumberField

namespace TauCeti

/-- At an infinite place with different size `d ≥ 0`, the sphere factors in ranks
`k + 1` through `k + 2ρ + 1` cancel against the ratio of unitary-group volumes,
leaving just a power of two and a power of `d`. -/
theorem prod_sphereMass_mul_unitaryGroupVolume_div (k ρ : ℕ) (d : ℝ≥0) :
    (∏ j ∈ range (2 * ρ + 1), (2 * π) ^ (k + j + 1) / (k + j)! /
      (d : ℝ) ^ ((↑(k + j) : ℝ) + 1 / 2)) *
      (unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ρ + 1))) =
    (2 : ℝ) ^ ((2 * ρ + 1) * (k + ρ)) /
      (d : ℝ) ^ ((↑((2 * ρ + 1) * (k + ρ)) : ℝ) + ρ + 1 / 2) := by
  set t := 2 * ρ + 1
  set h := t * (k + ρ)
  have hsum : ∑ j ∈ range t, (k + j) = h := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have htri := sum_range_id_mul_two t
    grind
  have hexp : ∑ j ∈ range t, ((↑(k + j) : ℝ) + 1 / 2) = (h : ℝ) + ρ + 1 / 2 := by
    -- Separate the rank sum from the constant half contributed by each sphere.
    simp only [sum_add_distrib, ← Nat.cast_sum, hsum, sum_const, card_range, nsmul_eq_mul]
    simp only [t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hvol (n : ℕ) : unitaryGroupVolume (k + n) = unitaryGroupVolume k *
      ∏ j ∈ range n, (2 * π ^ (k + j + 1) / (k + j)!) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, unitaryGroupVolume_succ, ih, prod_range_succ, mul_assoc]
  have hfactor (j : ℕ) :
      (2 * π) ^ (k + j + 1) / ((k + j)! : ℝ) =
        2 ^ (k + j) * (2 * π ^ (k + j + 1) / (k + j)!) := by
    rw [mul_pow, pow_succ (2 : ℝ)]
    ring
  -- Collect the powers of two and the different size separately from the unitary volume.
  simp_rw [hfactor]
  rw [prod_div_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, hsum]
  rw [← Real.rpow_sum_of_nonneg d.coe_nonneg (fun j _ ↦ by positivity), hexp]
  have hg : (∏ j ∈ range t, 2 * π ^ (k + j + 1) / ((k + j)! : ℝ)) ≠ 0 :=
    (prod_pos fun j _ ↦ by positivity).ne'
  -- The unitary volume ratio cancels the remaining sphere areas.
  rw [hvol t, div_mul_cancel_left₀ (unitaryGroupVolume_pos k).ne', div_eq_mul_inv,
    mul_right_comm ((2 : ℝ) ^ h), mul_inv_cancel_right₀ hg, ← div_eq_mul_inv]

/-- For a totally complex number field with a principal different, the product of the
archimedean frame masses times the open-cell constant to the number of infinite places,
and times `|disc E|^(ρ/2)`, equals the Siegel normalization times the level and finite
adelic volume factors. The level factors have already been canceled on the right,
so the identity also holds at level zero. -/
theorem prod_frameMass_mul_openCellConstant {E : Type*} [Field E] [_root_.NumberField E]
    [IsTotallyComplex E] {δ : 𝓞 E} (hδ : differentIdeal ℤ (𝓞 E) = Ideal.span {δ})
    (k ρ : ℕ) (N : ℝ) :
    (∏ v : InfinitePlace E, N ^ k * ∏ j ∈ range (2 * ρ + 1),
      (2 * π) ^ (k + j + 1) / (k + j)! / v (δ : E) ^ ((↑(k + j) : ℝ) + 1 / 2)) *
      (unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ρ + 1)) *
        (2 * (π ^ k / (k - 1)!))) ^ Fintype.card (InfinitePlace E) *
      |(discr E : ℝ)| ^ ((ρ : ℝ) / 2) =
    (π ^ k / (k - 1)!) ^ Fintype.card (InfinitePlace E) *
      N ^ (k * Fintype.card (InfinitePlace E)) * |(discr E : ℝ)| ^ (1 / 4 : ℝ) *
      ((2 / rootDiscr E) ^ Fintype.card (InfinitePlace E)) ^ ((2 * ρ + 1) * (k + ρ) + 1) := by
  set f := Fintype.card (InfinitePlace E)
  set h := (2 * ρ + 1) * (k + ρ)
  set c := π ^ k / ((k - 1)! : ℝ)
  let V := ∏ v : InfinitePlace E, v (δ : E)
  have hV : V = rootDiscr E ^ f := NumberField.prod_different_generator_eq_rootDiscr_pow hδ
  have hdisc : V ^ 2 = |(discr E : ℝ)| := by
    simpa only [IsTotallyComplex.mult_eq, prod_pow, V] using
      NumberField.prod_different_generator_pow_mult_eq_abs_discr hδ
  set U := unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ρ + 1))
  have hconst (a : ℝ) : (∏ _ : InfinitePlace E, a) = a ^ f := by rw [prod_const, card_univ]
  have hprod : (∏ v : InfinitePlace E, ∏ j ∈ range (2 * ρ + 1),
        (2 * π) ^ (k + j + 1) / (k + j)! / v (δ : E) ^ ((↑(k + j) : ℝ) + 1 / 2)) * U ^ f =
      (2 ^ h) ^ f / V ^ ((h : ℝ) + ρ + 1 / 2) := by
    rw [← hconst, ← prod_mul_distrib]
    calc
      _ = ∏ v : InfinitePlace E, (2 : ℝ) ^ h / v (δ : E) ^ ((h : ℝ) + ρ + 1 / 2) := by
        refine prod_congr rfl fun v _ ↦ ?_
        exact prod_sphereMass_mul_unitaryGroupVolume_div k ρ ⟨v (δ : E), apply_nonneg v _⟩
      _ = _ := by
        rw [prod_div_distrib, hconst, ← finsetProd_rpow _ _ (fun v _ ↦ apply_nonneg v (δ : E))]
  have hvol : (2 / rootDiscr E) ^ f = 2 ^ f / V := by rw [div_pow, hV]
  have hV₀ : 0 < V := by
    rw [hV, rootDiscr_def, Int.cast_abs]
    exact pow_pos (rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero E))) _) _
  have hdisc_pow (z : ℝ) : |(discr E : ℝ)| ^ z = V ^ (2 * z) := by
    rw [← hdisc]
    simpa only [Nat.cast_ofNat] using (rpow_natCast_mul hV₀.le 2 z).symm
  have hρpow : |(discr E : ℝ)| ^ ((ρ : ℝ) / 2) = V ^ ρ := by
    have h := (mul_div_cancel₀ (ρ : ℝ) (two_ne_zero : (2 : ℝ) ≠ 0))
    rw [hdisc_pow, h, rpow_natCast]
  have hquarter : |(discr E : ℝ)| ^ (1 / 4 : ℝ) = V ^ (1 / 2 : ℝ) := by
    rw [hdisc_pow]
    norm_num
  -- Regroup the local sphere products with the volume ratio, then collect the discriminant powers.
  rw [prod_mul_distrib, hconst, mul_pow, ← pow_mul N, mul_assoc (N ^ (k * f)),
    ← mul_assoc _ _ ((2 * c) ^ f), hprod]
  rw [hvol, hρpow, hquarter, rpow_add hV₀, rpow_add hV₀, rpow_natCast, rpow_natCast, ← sqrt_eq_rpow]
  -- After cancellation, the only real-power relation remaining is `(√V)^2 = V`.
  simp only [mul_pow, div_pow (2 ^ f) V, pow_succ ((2 : ℝ) ^ f), pow_succ V,
    pow_right_comm (2 : ℝ) h f]
  field_simp [hV₀.ne', (sqrt_pos.2 hV₀).ne']
  simp only [sq_sqrt hV₀.le]
  ring

end TauCeti
