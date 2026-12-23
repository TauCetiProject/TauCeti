/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameMass
public import TauCeti.NumberTheory.NumberField.Global.Adeles.StandardFiniteAdeleHaar
import TauCeti.Analysis.Real.Sqrt
import TauCeti.NumberTheory.NumberField.Discriminant.Archimedean
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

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
  -- The exponents `k + j` for `j < 2 ϱ + 1` add up to `(2 ϱ + 1) (k + ϱ)`.
  have hsum : ∑ j ∈ range (2 * ϱ + 1), (k + j) = (2 * ϱ + 1) * (k + ϱ) := by
    have hgauss := sum_range_id_mul_two (2 * ϱ + 1)
    rw [Nat.add_sub_cancel] at hgauss
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, Nat.eq_of_mul_eq_mul_right two_pos
      (hgauss.trans (by ring) : (∑ x ∈ range (2 * ϱ + 1), x) * 2 = (2 * ϱ + 1) * ϱ * 2)]
    ring
  -- The sphere masses times `vol U(k) / vol U(r)` leave `2 ^ S / D ^ (S + (2 ϱ + 1) / 2)`.
  have hcancel := prod_sphereMass_mul_unitaryGroupVolume_div k (2 * ϱ + 1) D.toNNReal
  rw [coe_toNNReal _ hD.le, hsum] at hcancel
  have hsph : ∏ j ∈ Ico k (k + (2 * ϱ + 1)), hermitianSphereMass D j =
      ∏ j ∈ range (2 * ϱ + 1), (2 * π) ^ (k + j + 1) / (k + j)! /
        D ^ ((↑(k + j) : ℝ) + 1 / 2) := by
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    exact prod_congr rfl fun j _ ↦ by rw [hermitianSphereMass_def, div_div, mul_comm (D ^ _)]
  have hpow : D ^ ((↑((2 * ϱ + 1) * (k + ϱ)) : ℝ) + (↑(2 * ϱ + 1) : ℝ) / 2) =
      D ^ ((2 * ϱ + 1) * (k + ϱ)) * D ^ ϱ * √D := by
    rw [show (↑(2 * ϱ + 1) : ℝ) / 2 = (ϱ : ℝ) + 1 / 2 by push_cast; ring, rpow_add hD,
      rpow_add hD, rpow_natCast, rpow_natCast, ← sqrt_eq_rpow, mul_assoc]
  have hexp : k + ϱ + 1 + 2 * ϱ * (ϱ + k) = (2 * ϱ + 1) * (k + ϱ) + 1 := by ring
  rw [hermitianFrameMass_def, hsph, besselOpenCellConstant_def, hexp, div_pow]
  calc _ = q * ((∏ j ∈ range (2 * ϱ + 1), (2 * π) ^ (k + j + 1) / (k + j)! /
        D ^ ((↑(k + j) : ℝ) + 1 / 2)) *
          (unitaryGroupVolume k / unitaryGroupVolume (k + (2 * ϱ + 1)))) *
        (2 * (π ^ k / (k - 1)!)) * D ^ ϱ := by ring
    _ = _ := by
      rw [hcancel, hpow]
      field_simp
      rw [sq_sqrt hD.le]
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
  -- `√|d_K| = D ^ f` and `vol(Ô) = (2 / D) ^ f` for the root discriminant `D`.
  have hsqrt := TauCeti.NumberField.sqrt_abs_discr_eq_rootDiscr_pow K
  have hsqrt₄ : √√|(discr K : ℝ)| = √(rootDiscr K) ^ Fintype.card (InfinitePlace K) := by
    rw [hsqrt, Real.sqrt_pow hD]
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
