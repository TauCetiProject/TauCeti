/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianMatrix.GramDensity
public import TauCeti.NumberTheory.NumberField.Discriminant.Archimedean

import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# Frame masses and the open-cell normalization

For a frame with `ρ` hyperbolic planes, the rank increases from `k` to `k + 2ρ + 1`.
`prod_sphereMass_mul_unitaryGroupVolume_div` cancels the consecutive sphere factors
against the ratio of unitary-group volumes in `GramDensity`.
`prod_frameMass_mul_openCellConstant` combines this cancellation at the infinite places with
`NumberField.prod_different_generator_pow_mult_eq_abs_discr` and
`NumberField.prod_different_generator_eq_rootDiscr_pow`
for a principal different to give the normalized constant
in the bound for the second moment of the Bessel Poincaré map.

The normalization follows `New.Data.prod_frameMass_mul_openCellConst_eq` in
`New/Spanning/Unfolding/FrameMass.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset Real NumberField
open scoped Nat NumberField

namespace TauCeti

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
  set t := 2 * ρ + 1
  set h := t * (k + ρ)
  set c := π ^ k / ((k - 1)! : ℝ)
  let V := ∏ v : InfinitePlace E, v (δ : E)
  have hV : V = rootDiscr E ^ f := NumberField.prod_different_generator_eq_rootDiscr_pow hδ
  have hdisc : V ^ 2 = |(discr E : ℝ)| := by
    simpa only [IsTotallyComplex.mult_eq, prod_pow, V] using
      NumberField.prod_different_generator_pow_mult_eq_abs_discr hδ
  set U := unitaryGroupVolume k / unitaryGroupVolume (k + t)
  have hconst (a : ℝ) : (∏ _ : InfinitePlace E, a) = a ^ f := by rw [prod_const, card_univ]
  have hsum : ∑ j ∈ range t, (k + j) = h := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have htri := sum_range_id_mul_two t
    grind
  have hhalf : (t : ℝ) / 2 = (ρ : ℝ) + 1 / 2 := by grind
  set P : InfinitePlace E → ℝ := fun v ↦ ∏ j ∈ range t,
    (2 * π) ^ (k + j + 1) / (k + j)! / v (δ : E) ^ ((↑(k + j) : ℝ) + 1 / 2)
  have hprod : (∏ v, P v) * U ^ f = (2 ^ h) ^ f / V ^ ((h : ℝ) + ρ + 1 / 2) := by
    rw [← hconst, ← prod_mul_distrib]
    calc
      _ = ∏ v : InfinitePlace E, (2 : ℝ) ^ h / v (δ : E) ^ ((h : ℝ) + ρ + 1 / 2) := by
        refine prod_congr rfl fun v _ ↦ ?_
        have hv := prod_sphereMass_mul_unitaryGroupVolume_div k t (v (δ : E)).toNNReal
        simpa only [hsum, hhalf, add_assoc, Real.coe_toNNReal _ (apply_nonneg v _), P, U] using hv
      _ = _ := by
        rw [prod_div_distrib, hconst, ← finsetProd_rpow _ _ (fun v _ ↦ apply_nonneg v (δ : E))]
  have hvol : (2 / rootDiscr E) ^ f = 2 ^ f / V := by rw [div_pow, hV]
  have hV₀ : 0 < V := by
    rw [hV, rootDiscr_def, Int.cast_abs]
    exact pow_pos (rpow_pos_of_pos (_root_.NumberField.abs_cast_discr_pos E) _) _
  have hdisc_pow (z : ℝ) : |(discr E : ℝ)| ^ z = V ^ (2 * z) := by
    rw [← hdisc]
    simpa only [Nat.cast_ofNat] using (rpow_natCast_mul hV₀.le 2 z).symm
  have hρpow : (2 : ℝ) * ((ρ : ℝ) / 2) = ρ := by ring
  have hquarter : (2 : ℝ) * (1 / 4) = 1 / 2 := by ring
  have hden : V ^ ((h : ℝ) + ρ + 1 / 2) = V ^ (h + 1) * V ^ ρ / V ^ (1 / 2 : ℝ) := by
    rw [eq_div_iff (rpow_pos_of_pos hV₀ _).ne', ← rpow_add hV₀,
      ← rpow_natCast V (h + 1), ← rpow_natCast V ρ, ← rpow_add hV₀]
    congr 1; push_cast; ring
  calc
    _ = N ^ (k * f) * ((∏ v, P v) * U ^ f) * (2 * c) ^ f * |(discr E : ℝ)| ^ ((ρ : ℝ) / 2) := by
      simp only [prod_mul_distrib, hconst, mul_pow, ← pow_mul N, P]
      ring
    _ = _ := by
      rw [hprod, hvol]
      simp only [hdisc_pow, hρpow, hquarter, rpow_natCast, hden, mul_pow,
        div_pow (2 ^ f) V, pow_succ ((2 : ℝ) ^ f), pow_right_comm (2 : ℝ) h f]
      field_simp [hV₀.ne', (rpow_pos_of_pos hV₀ (1 / 2 : ℝ)).ne']

end TauCeti
