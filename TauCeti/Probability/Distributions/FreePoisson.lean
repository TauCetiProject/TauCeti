/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Moments
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
import TauCeti.Algebra.GroupWithZero.Units.PowSubOne
import TauCeti.Probability.Distributions.QuarterCircle

/-!
# The free Poisson law

For a rate `r ≥ 0` and a jump size `c ∈ ℝ`, the *free Poisson law* `π_{r,c}` is the dilation by
`r c` of the Marchenko–Pastur law of aspect ratio `r⁻¹`. Under Lean's convention `0⁻¹ = 0` and
`marchenkoPastur 0 = δ₁`, the same formula gives `π_{0,c} = δ₀`. It is a compactly supported
probability measure on `ℝ` with the moments

`∫ x ^ n dπ_{r,c} = c ^ n ∑_{π ∈ NC(n)} r ^ |π|`.

In free probability these say that its free cumulants are `κ_n = r c ^ n` for `n ≥ 1`. The free
cumulants, the semigroup property under free additive convolution, and the identification with
the laws of free Poisson elements are in `TauCeti.Probability.FreeProbability.FreePoisson.Law`.

## Main definitions

* `TauCeti.Probability.freePoissonReal r c`: the free Poisson law of rate `r` and jump size `c`.

## Main results

* `TauCeti.Probability.freePoissonReal_eq_withDensity`: `π_{r,1}` is the atom
  `(1 - r)₊ δ₀` plus the density `√((b - t) (t - a)) / (2 π t)` on `[a, b]`,
  `a = (1 - √r) ²`, `b = (1 + √r) ²`.
* `TauCeti.Probability.support_freePoissonReal`,
  `TauCeti.Probability.support_freePoissonReal_of_pos`: the support of `π_{r,c}` is the image of
  the support of `marchenkoPastur r⁻¹` under `x ↦ r c x`; for `r > 0` it is the image under
  `x ↦ c x` of `[a, b]`, together with the atom `0` when `r < 1`.
* `TauCeti.Probability.integral_pow_card_freePoissonReal`,
  `TauCeti.Probability.integral_pow_freePoissonReal`: the moments of `π_{r,c}`.
* `TauCeti.Probability.integral_id_freePoissonReal`,
  `TauCeti.Probability.integral_sq_freePoissonReal`: its mean `r c` and second moment
  `r c ² + (r c) ²`.
* `TauCeti.Probability.marchenkoPastur_eq_freePoissonReal`: `MP_y = π_{y⁻¹,y}` for `y ≠ 0`.
* `TauCeti.Probability.map_sq_semicircleReal`: the square of a centred semicircular variable of
  variance `v` has the free Poisson law of rate `1` and jump size `v`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Proposition 12.11 and
  Lecture 12.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, §5.3.3.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped NNReal

namespace TauCeti.Probability

/-- The **free Poisson law** `π_{r,c}` of rate `r ≥ 0` and jump size `c`: the pushforward of the
Marchenko–Pastur law `marchenkoPastur r⁻¹` along `x ↦ r c x`. Its free cumulants are `r c ^ n`
(`freeCumulant_freePoissonReal`). For `r = 0` or `c = 0` it is `δ₀`. -/
def freePoissonReal (r : ℝ≥0) (c : ℝ) : Measure ℝ :=
  (marchenkoPastur r⁻¹).map (((r : ℝ) * c) * ·)

/-- The free Poisson law is the dilation by `r c` of the Marchenko–Pastur law of ratio `r⁻¹`. -/
theorem freePoissonReal_def (r : ℝ≥0) (c : ℝ) :
    freePoissonReal r c = (marchenkoPastur r⁻¹).map (((r : ℝ) * c) * ·) :=
  (rfl)

instance isProbabilityMeasure_freePoissonReal (r : ℝ≥0) (c : ℝ) :
    IsProbabilityMeasure (freePoissonReal r c) := by
  rw [freePoissonReal_def]
  infer_instance

/-- The topological support of the free Poisson law `π_{r,c}` is the image of the support of
`marchenkoPastur r⁻¹` under `x ↦ r c x`. This holds for every jump size, negative or zero, and
for the rate `0`, where both sides are `{0}`. -/
theorem support_freePoissonReal (r : ℝ≥0) (c : ℝ) :
    (freePoissonReal r c).support = (((r : ℝ) * c) * ·) '' (marchenkoPastur r⁻¹).support := by
  rw [freePoissonReal_def]
  simpa only [zero_add] using
    support_map_affine (μ := marchenkoPastur r⁻¹) (a := 0) (b := (r : ℝ) * c)

/-- For a positive rate `r`, the topological support of the free Poisson law `π_{r,c}` is the
image under `x ↦ c x` of the bulk interval `[(1 - √r) ², (1 + √r) ²]`, together with the atom `0`
when `r < 1`. -/
theorem support_freePoissonReal_of_pos {r : ℝ≥0} (hr : 0 < r) (c : ℝ) :
    (freePoissonReal r c).support = (c * ·) ''
      if 1 ≤ r then Set.Icc ((1 - √(r : ℝ)) ^ 2) ((1 + √(r : ℝ)) ^ 2)
      else insert 0 (Set.Icc ((1 - √(r : ℝ)) ^ 2) ((1 + √(r : ℝ)) ^ 2)) := by
  have hr' : (0 : ℝ) < r := hr
  set s := √(r : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 hr'
  have hrs : (r : ℝ) = s ^ 2 := (Real.sq_sqrt r.coe_nonneg).symm
  have hinv : √((r⁻¹ : ℝ≥0) : ℝ) = s⁻¹ := by rw [NNReal.coe_inv, Real.sqrt_inv]
  have hI : ((r : ℝ) * ·) '' Set.Icc ((1 - √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2)
      ((1 + √((r⁻¹ : ℝ≥0) : ℝ)) ^ 2) = Set.Icc ((1 - s) ^ 2) ((1 + s) ^ 2) := by
    rw [Set.image_mul_left_Icc' hr', hinv, hrs]
    congr 1 <;> field_simp <;> ring
  have hcomp : (((r : ℝ) * c) * ·) = (c * ·) ∘ ((r : ℝ) * ·) := by
    funext x
    simp only [Function.comp_apply]
    ring
  rw [support_freePoissonReal, support_marchenkoPastur, hcomp, Set.image_comp]
  simp only [inv_le_one₀ hr]
  split_ifs
  · rw [hI]
  · rw [Set.image_insert_eq, hI, mul_zero]

/-- The free Poisson law has compact support. -/
theorem isCompact_support_freePoissonReal (r : ℝ≥0) (c : ℝ) :
    IsCompact (freePoissonReal r c).support := by
  rw [support_freePoissonReal]
  exact (isCompact_support_marchenkoPastur r⁻¹).image (by fun_prop)

/-- **The density of the free Poisson law.** The free Poisson law of rate `r` and jump size `1` is
the atom `(1 - r)₊ δ₀` plus the density `√((b - t) (t - a)) / (2 π t)`, where `a = (1 - √r) ²` and
`b = (1 + √r) ²`. The real square root vanishes outside `[a, b]`, so for `r = 0` the density is
zero, and the value of the density at `t = 0` is immaterial. -/
theorem freePoissonReal_eq_withDensity (r : ℝ≥0) :
    freePoissonReal r 1 = ENNReal.ofReal (1 - r) • Measure.dirac 0 +
      volume.withDensity fun t ↦ ENNReal.ofReal
        (√(((1 + √(r : ℝ)) ^ 2 - t) * (t - (1 - √(r : ℝ)) ^ 2)) / (2 * Real.pi * t)) := by
  rcases eq_or_ne r 0 with rfl | hr0'
  · -- At rate `0` the radicand `-(1 - t) ²` is nonpositive, so the density vanishes.
    have h0 (t : ℝ) : √((1 - t) * (t - 1)) = 0 :=
      Real.sqrt_eq_zero'.2 (by nlinarith [sq_nonneg (t - 1)])
    simp [h0, freePoissonReal_def]
  have hr : 0 < r := pos_iff_ne_zero.2 hr0'
  have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hr0'
  have hlin : (fun x : ℝ => (r : ℝ) * 1 * x) = fun x => 0 + (r : ℝ) * x := by
    funext x
    ring
  rw [freePoissonReal_def, marchenkoPastur_eq_withDensity (inv_pos.2 hr),
    Measure.map_add _ _ (measurable_const_mul _),
    Measure.map_smul _ (measurable_const_mul _).aemeasurable, hlin,
    map_affine_withDensity_volume _ hr0]
  congr 2
  · rw [NNReal.coe_inv]
    field_simp
  · simp
  · funext t
    rw [affineDensity_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    set s := √(r : ℝ)
    have hs : 0 < s := Real.sqrt_pos.2 (NNReal.coe_pos.2 hr)
    have hrs : (r : ℝ) = s ^ 2 := (Real.sq_sqrt r.coe_nonneg).symm
    have hinv : √((r⁻¹ : ℝ≥0) : ℝ) = s⁻¹ := by rw [NNReal.coe_inv, Real.sqrt_inv]
    rw [hinv, NNReal.coe_inv, hrs, sub_zero, abs_of_pos (by positivity)]
    have hprod : ((1 + s⁻¹) ^ 2 - t / s ^ 2) * (t / s ^ 2 - (1 - s⁻¹) ^ 2) =
        ((1 + s) ^ 2 - t) * (t - (1 - s) ^ 2) / (s ^ 2) ^ 2 := by
      field_simp
      ring
    rw [hprod, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp

/-- The free Poisson law of rate `0` is the point mass at `0`. -/
@[simp]
theorem freePoissonReal_zero_left (c : ℝ) : freePoissonReal 0 c = Measure.dirac 0 := by
  simp [freePoissonReal_def]

/-- The free Poisson law of jump size `0` is the point mass at `0`. -/
@[simp]
theorem freePoissonReal_zero_right (r : ℝ≥0) : freePoissonReal r 0 = Measure.dirac 0 := by
  simp [freePoissonReal_def, Measure.map_const]

/-- Dilating the free Poisson law of jump size `c` by `d` gives jump size `d c`. -/
@[simp]
theorem map_const_mul_freePoissonReal (r : ℝ≥0) (c d : ℝ) :
    (freePoissonReal r c).map (d * ·) = freePoissonReal r (d * c) := by
  have h := map_affine_map_affine (μ := marchenkoPastur r⁻¹) 0 ((r : ℝ) * c) 0 d
  simp only [zero_add, mul_zero] at h
  rw [freePoissonReal_def, freePoissonReal_def, h, mul_left_comm d]

/-- **Moment–cumulant formula for the free Poisson law.** For any finite set `s` in a linear
order, `∫ x ^ |s| dπ_{r,c}` is the sum over noncrossing partitions `π` of `s` of
`∏_{B ∈ π} r c ^ |B|`. -/
theorem integral_pow_card_freePoissonReal {α : Type*} [LinearOrder α] (r : ℝ≥0) (c : ℝ)
    (s : Finset α) :
    ∫ x, x ^ #s ∂freePoissonReal r c =
      ∑ π : NoncrossingPartition s, ∏ B ∈ π.val.parts, (r : ℝ) * c ^ #B := by
  rw [freePoissonReal_def, integral_map (measurable_const_mul _).aemeasurable (by fun_prop)]
  simp_rw [mul_pow ((r : ℝ) * c)]
  rw [integral_const_mul, integral_pow_card_marchenkoPastur_eq_sum_prod, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [← π.val.sum_card_parts, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, NNReal.coe_inv]
  exact prod_congr rfl fun B hB =>
    mul_pow_mul_inv_pow_sub_one₀ _ _ (π.val.nonempty_of_mem_parts hB).card_ne_zero

/-- **The moments of the free Poisson law**:
`∫ x ^ n dπ_{r,c} = c ^ n ∑_{π ∈ NC(n)} r ^ |π|`. -/
theorem integral_pow_freePoissonReal (r : ℝ≥0) (c : ℝ) (n : ℕ) :
    ∫ x, x ^ n ∂freePoissonReal r c =
      c ^ n * ∑ π : NoncrossingPartition (univ : Finset (Fin n)), (r : ℝ) ^ #π.val.parts := by
  have h := integral_pow_card_freePoissonReal r c (univ : Finset (Fin n))
  rwa [NoncrossingPartition.sum_prod_mul_pow_card, card_univ, Fintype.card_fin] at h

/-- The free Poisson law `π_{r,c}` has mean `r c`. -/
@[simp]
theorem integral_id_freePoissonReal (r : ℝ≥0) (c : ℝ) :
    ∫ x, x ∂freePoissonReal r c = r * c := by
  rw [freePoissonReal_def, integral_map (measurable_const_mul _).aemeasurable (by fun_prop),
    integral_const_mul, integral_id_marchenkoPastur, mul_one]

/-- The free Poisson law `π_{r,c}` has second moment `r c ² + (r c) ²`, so its variance is
`r c ²`. -/
@[simp]
theorem integral_sq_freePoissonReal (r : ℝ≥0) (c : ℝ) :
    ∫ x, x ^ 2 ∂freePoissonReal r c = r * c ^ 2 + (r * c) ^ 2 := by
  rw [freePoissonReal_def, integral_map (measurable_const_mul _).aemeasurable (by fun_prop)]
  simp_rw [mul_pow ((r : ℝ) * c)]
  rw [integral_const_mul, integral_sq_marchenkoPastur, NNReal.coe_inv, mul_add, mul_one, add_comm]
  simpa using mul_pow_mul_inv_pow_sub_one₀ (r : ℝ) c two_ne_zero

/-- For a positive aspect ratio `y`, the Marchenko–Pastur law `MP_y` is the free Poisson law of
rate `y⁻¹` and jump size `y`. -/
theorem marchenkoPastur_eq_freePoissonReal {y : ℝ≥0} (hy : y ≠ 0) :
    marchenkoPastur y = freePoissonReal y⁻¹ y := by
  rw [freePoissonReal_def, inv_inv, NNReal.coe_inv, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hy)]
  simp

/-- **The square of a semicircular variable is free Poisson.** The image of the centred semicircle
law of variance `v` under `x ↦ x ²` is the free Poisson law of rate `1` and jump size `v`. -/
@[simp]
theorem map_sq_semicircleReal (v : ℝ≥0) :
    (semicircleReal 0 v).map (· ^ 2) = freePoissonReal 1 v := by
  -- Scale the standard semicircle, whose square is `marchenkoPastur 1` via the quarter circle.
  have hv : semicircleReal 0 v = (semicircleReal 0 1).map (fun x ↦ 0 + √(v : ℝ) * x) := by
    rw [map_affine_semicircleReal]
    simp [Real.sq_sqrt v.coe_nonneg]
  have h1 : (semicircleReal 0 1).map (· ^ 2) = marchenkoPastur 1 := by
    rw [← map_sq_quarterCircle, quarterCircle_def, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  rw [hv, Measure.map_map (by fun_prop) (by fun_prop), freePoissonReal_def, inv_one, ← h1,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [mul_pow, Real.sq_sqrt v.coe_nonneg]

end TauCeti.Probability
