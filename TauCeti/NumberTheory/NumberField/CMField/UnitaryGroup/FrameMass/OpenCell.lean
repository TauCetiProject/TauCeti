/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameMass
public import TauCeti.NumberTheory.NumberField.Global.Adeles.StandardFiniteAdeleHaar
import TauCeti.NumberTheory.NumberField.Discriminant.Archimedean

/-!
# Frame masses against the constant of the open cell

For ranks `k ≤ r = k + 2 ϱ + 1`, the archimedean frame mass
`fr = q · sph_{k+1} ⋯ sph_r` (`TauCeti.hermitianFrameMass`) and the constant of the open cell
`c_G = vol U(k) / vol U(r) · 2 π ^ k / (k - 1)!` (`TauCeti.besselOpenCellConstant`) are
explicit products of powers of `2`, `π`, the factorials and the size `D` at which the frame mass
is taken. Their product with `D ^ ϱ` is a single power of `2 / D`, up to the factors
`π ^ k / (k - 1)!`, `q` and `√D`.

Over a totally complex number field `K` with `f` infinite places and a generator `δ` of its
different, this gives
`(∏_v fr_v) · c_G ^ f · |d_K| ^ (ϱ / 2) = (π ^ k / (k - 1)!) ^ f · q ^ f · |d_K| ^ (1 / 4) ·
vol(Ô) ^ (k + ϱ + 1 + 2 ϱ (ϱ + k))`, where `fr_v` is the frame mass at `a = |δ|_v` and `vol(Ô)` is
the volume of the integral finite adeles. For `q = N ^ k` the right side is
`c_S · N ^ (2 k f) · vol(Ô) ^ (ϱ + 1 + 2 ϱ (ϱ + k))` with
`c_S = (π ^ k / ((k - 1)! N ^ k)) ^ f · |d_K| ^ (1 / 4) · vol(Ô) ^ k`, the constant that the source
attaches to filling data.

## Main results

* `TauCeti.hermitianFrameMass_mul_besselOpenCellConstant_eq`: the identity at one place.
* `TauCeti.prod_hermitianFrameMass_mul_besselOpenCellConstant_eq`: the identity over a totally
  complex number field.

## References

* Adapted from `New.Data.prod_frameMass_mul_openCellConst_eq` (with `New.Data.log_prod_frameMass`
  and `New.Data.log_openCellConst`) in `grh/src/New/Spanning/Unfolding/FrameMass.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1` (leanprover-community/
  riemann-hypothesis at `bc0e48a9c6`, `src/New/Spanning/Unfolding/FrameMass.lean`), Apache 2.0,
  Copyright 2026 Anthropic, PBC. There the level normalisation is `q = N ^ k` for the prime `N`
  of the data, the constant of Siegel's formula is the definition `New.Filling.siegelConst`, and
  the identity is proved by comparing logarithms; here `q` is arbitrary, the constant is written
  out, and the proof multiplies the factors place by place.
-/

public section

open Finset Real NumberField NumberField.InfinitePlace
open scoped Nat

namespace TauCeti

/-- The frame mass from rank `k` to `r = k + 2 ϱ + 1` at the size `D`, times the constant `c_G`
of the open cell and `D ^ ϱ`, is `π ^ k / (k - 1)! · q · √D · (2 / D) ^ (k + ϱ + 1 + 2 ϱ (ϱ + k))`.
-/
theorem hermitianFrameMass_mul_besselOpenCellConstant_eq (D q : ℝ) (ϱ k : ℕ) :
    hermitianFrameMass D q k (k + (2 * ϱ + 1)) * (besselOpenCellConstant ϱ k * D ^ ϱ) =
      π ^ k / (k - 1)! * q * √D * (2 / D) ^ (k + ϱ + 1 + 2 * ϱ * (ϱ + k)) := by
  rcases le_or_gt D 0 with hD | hD
  · -- Both sides vanish: the sphere mass at rank `k + 1` and `√D` are `0`.
    have hk : k ∈ Ico k (k + (2 * ϱ + 1)) := by simp
    rw [hermitianFrameMass_def, prod_eq_zero hk (hermitianSphereMass_eq_zero_of_nonpos hD k),
      sqrt_eq_zero'.mpr hD]
    simp
  obtain ⟨s, hs₀, rfl⟩ : ∃ s, 0 < s ∧ D = s ^ 2 := ⟨√D, sqrt_pos.mpr hD, (sq_sqrt hD.le).symm⟩
  rw [sqrt_sq hs₀.le]
  have hs : s ≠ 0 := hs₀.ne'
  -- Each sphere mass is the sphere area `2 π ^ (j + 1) / j!` times `(2 / D) ^ j / √D`.
  have hsph (j : ℕ) :
      hermitianSphereMass (s ^ 2) j = 2 * π ^ (j + 1) / j ! * ((2 / s ^ 2) ^ j / s) := by
    rw [hermitianSphereMass_def, rpow_add (by positivity), rpow_natCast, ← sqrt_eq_rpow,
      sqrt_sq hs₀.le, div_pow, mul_pow]
    field_simp
    ring
  -- The sphere areas from rank `k + 1` to `r` make up `vol U(r) / vol U(k)`.
  have hU : unitaryGroupVolume (k + (2 * ϱ + 1)) =
      unitaryGroupVolume k * ∏ j ∈ Ico k (k + (2 * ϱ + 1)), 2 * π ^ (j + 1) / j ! := by
    rw [unitaryGroupVolume_add, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  -- The exponents `j` for `k ≤ j < r` add up to `(2 ϱ + 1) (k + ϱ)`.
  have hsum : ∑ j ∈ Ico k (k + (2 * ϱ + 1)), j = (2 * ϱ + 1) * (k + ϱ) := by
    have hgauss := sum_range_id_mul_two (2 * ϱ + 1)
    rw [Nat.add_sub_cancel] at hgauss
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_add_distrib, sum_const, card_range,
      smul_eq_mul, Nat.eq_of_mul_eq_mul_right two_pos (hgauss.trans (by ring) :
        (∑ x ∈ range (2 * ϱ + 1), x) * 2 = (2 * ϱ + 1) * ϱ * 2)]
    ring
  have hP : ∏ j ∈ Ico k (k + (2 * ϱ + 1)), (2 / s ^ 2) ^ j / s =
      (2 / s ^ 2) ^ ((2 * ϱ + 1) * (k + ϱ)) / s ^ (2 * ϱ + 1) := by
    rw [prod_div_distrib, prod_pow_eq_pow_sum, hsum, prod_const, Nat.card_Ico,
      Nat.add_sub_cancel_left]
  have hexp : k + ϱ + 1 + 2 * ϱ * (ϱ + k) = (2 * ϱ + 1) * (k + ϱ) + 1 := by ring
  have hUk := (unitaryGroupVolume_pos k).ne'
  rw [hermitianFrameMass_def, prod_congr rfl fun j _ ↦ hsph j, prod_mul_distrib, hP, hexp,
    besselOpenCellConstant_def, hU]
  simp only [div_pow]
  field_simp
  ring

/-- **Frame masses against the constant of the open cell.** Let `K` be a totally complex number
field with `f` infinite places, `δ` a generator of its different and `fr_v` the frame mass from
rank `k` to `r = k + 2 ϱ + 1` at `|δ|_v`, with level normalisation `q`. Then
`(∏_v fr_v) · c_G ^ f · |d_K| ^ (ϱ / 2)` is
`(π ^ k / (k - 1)!) ^ f · q ^ f · |d_K| ^ (1 / 4) · vol(Ô) ^ (k + ϱ + 1 + 2 ϱ (ϱ + k))`, where
`c_G` is the constant of the open cell and `vol(Ô)` the volume of the integral finite adeles. -/
theorem prod_hermitianFrameMass_mul_besselOpenCellConstant_eq {K : Type*} [Field K]
    [NumberField K] [IsTotallyComplex K] {δ : 𝓞 K}
    (hδ : differentIdeal ℤ (𝓞 K) = Ideal.span {δ}) (q : ℝ) (ϱ k : ℕ) :
    (∏ v : InfinitePlace K, hermitianFrameMass (v (δ : K)) q k (k + (2 * ϱ + 1))) *
        (besselOpenCellConstant ϱ k ^ Fintype.card (InfinitePlace K) *
          √|(discr K : ℝ)| ^ ϱ) =
      (π ^ k / (k - 1)!) ^ Fintype.card (InfinitePlace K) * q ^ Fintype.card (InfinitePlace K) *
        √√|(discr K : ℝ)| *
          (GlobalNumberFields.volIntegralAdeles K : ℝ) ^ (k + ϱ + 1 + 2 * ϱ * (ϱ + k)) := by
  have hD : 0 ≤ rootDiscr K := by rw [rootDiscr_def]; positivity
  have hcard : Fintype.card (InfinitePlace K) = nrComplexPlaces K := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  -- `|d_K| = D ^ (2 f)` and `vol(Ô) = (2 / D) ^ f` for the root discriminant `D`.
  have hdisc : |(discr K : ℝ)| = (rootDiscr K ^ Fintype.card (InfinitePlace K)) ^ 2 := by
    rw [← pow_mul, hcard, mul_comm, ← IsTotallyComplex.finrank, rootDiscr_def,
      Int.cast_abs, rpow_inv_natCast_pow (abs_nonneg _) Module.finrank_pos.ne']
  have hsqrt : √|(discr K : ℝ)| = rootDiscr K ^ Fintype.card (InfinitePlace K) := by
    rw [hdisc, sqrt_sq (pow_nonneg hD _)]
  have hsqrt₄ : √√|(discr K : ℝ)| = √(rootDiscr K) ^ Fintype.card (InfinitePlace K) := by
    rw [hsqrt, ← sqrt_sq (pow_nonneg (sqrt_nonneg _) _), ← pow_mul, mul_comm, pow_mul,
      sq_sqrt hD]
  have hvol : (GlobalNumberFields.volIntegralAdeles K : ℝ) =
      (2 / rootDiscr K) ^ Fintype.card (InfinitePlace K) := by
    rw [GlobalNumberFields.volIntegralAdeles_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_two,
      Real.coe_sqrt, coe_nnNorm, Real.norm_eq_abs, hsqrt, ← hcard, div_pow]
  rw [prod_hermitianFrameMass_eq_pow (fun v ↦ apply_nonneg v _) hD
    (TauCeti.NumberField.prod_different_generator_eq_rootDiscr_pow hδ), hsqrt₄, hsqrt, hvol]
  calc
    _ = (hermitianFrameMass (rootDiscr K) q k (k + (2 * ϱ + 1)) *
          (besselOpenCellConstant ϱ k * rootDiscr K ^ ϱ)) ^ Fintype.card (InfinitePlace K) := by
      ring
    _ = _ := by
      rw [hermitianFrameMass_mul_besselOpenCellConstant_eq]
      ring

end TauCeti
