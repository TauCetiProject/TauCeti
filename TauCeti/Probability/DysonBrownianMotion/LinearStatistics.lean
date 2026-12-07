/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.Probability.DysonBrownianMotion.Lyapunov
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Basic.Complex.OfRealSub

/-!
# The Dyson generator on linear statistics of the empirical measure

For a configuration `x : Fin n → ℝ` with empirical measure `L_x = n⁻¹ ∑ᵢ δ_{xᵢ}` and a test
function `f`, the drift that Itô's formula attaches to the linear statistic
`⟨f, L_x⟩ = n⁻¹ ∑ᵢ f (xᵢ)` along the Dyson system is `dysonGenerator β n ⟨f, L_·⟩`. This file
computes it. In divided-difference form it is
`(β n²)⁻¹ ∑ᵢ f'' (xᵢ) + n⁻² ∑_{i < j} (f' (xᵢ) - f' (xⱼ)) / (xᵢ - xⱼ)`
(`dysonGenerator_integral_empiricalMeasureOfFintype`), for every configuration, coincident
coordinates included. The double sum is half the integral of the divided difference of `f'` over
the off-diagonal part of `L_x ⊗ L_x`, the form in which it enters the limiting weak equation.

For the resolvent kernel `f (t) = (t - z)⁻¹` with `z` off the real axis, the statistic is the
resolvent transform `m_x (z) = ∫ (t - z)⁻¹ dL_x (t)`, and at a configuration with distinct
coordinates the partial-fraction identity
`((xⱼ - z)⁻² - (xᵢ - z)⁻²) / (xᵢ - xⱼ) = ((xᵢ - z)⁻¹ + (xⱼ - z)⁻¹) (xᵢ - z)⁻¹ (xⱼ - z)⁻¹`
turns the drift into
`m_x (z) ∂_z m_x (z) + (2 / β - 1) n⁻¹ ∫ (t - z)⁻³ dL_x (t)`
(`dysonGenerator_resolventTransform_empiricalMeasureOfFintype`). The first term is the drift of the
complex Burgers equation `∂_t m = m ∂_z m` of `TauCeti.Probability.IsBurgersFlow`. The second
vanishes for `β = 2` and its norm is at most `|2 / β - 1| n⁻¹ |Im z|⁻³`
(`abs_dysonGenerator_resolventTransform_empiricalMeasureOfFintype_sub_le`), so the drift of the
empirical resolvent transform is the Burgers drift up to an error of order `n⁻¹`, uniformly in the
configuration. Since the generator takes real values, these statements are made after applying an
arbitrary real-linear functional `ℓ : ℂ →L[ℝ] ℝ`, such as the real or imaginary part.

## Main results

* `TauCeti.Probability.dysonGenerator_integral_empiricalMeasureOfFintype`: the generator of a
  linear statistic, in divided-difference form.
* `TauCeti.Probability.dysonGenerator_resolventTransform_empiricalMeasureOfFintype`: the generator
  of the empirical resolvent transform is the Burgers drift plus a correction of order `n⁻¹`.
* `TauCeti.Probability.abs_dysonGenerator_resolventTransform_empiricalMeasureOfFintype_sub_le`:
  the bound `‖ℓ‖ |2 / β - 1| n⁻¹ |Im z|⁻³` on that correction after applying `ℓ`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.3.2.
* L. C. G. Rogers, Z. Shi, *Interacting Brownian particles and the Wigner law*, Probab. Theory
  Related Fields 95 (1993), 555–570.
-/

public section

open MeasureTheory Filter Topology
open ContinuousLinearMap (proj)

namespace TauCeti.Probability

variable {β : ℝ} {n : ℕ}

/-- The partial-fraction identity behind the Burgers drift: for distinct coordinates, summing
`((xⱼ - z)⁻² - (xᵢ - z)⁻²) / (xᵢ - xⱼ)` over the pairs `i < j` gives
`(∑ᵢ (xᵢ - z)⁻¹) (∑ᵢ (xᵢ - z)⁻²) - ∑ᵢ (xᵢ - z)⁻³`. -/
private theorem sum_sum_Ioi_smul_inv_sq_sub_inv_sq {z : ℂ} (hz : z.im ≠ 0) {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    ∑ i, ∑ j ∈ Finset.Ioi i,
        (x i - x j)⁻¹ • ((((x j : ℂ) - z)⁻¹) ^ 2 - (((x i : ℂ) - z)⁻¹) ^ 2) =
      (∑ i, ((x i : ℂ) - z)⁻¹) * (∑ i, (((x i : ℂ) - z)⁻¹) ^ 2) -
        ∑ i, (((x i : ℂ) - z)⁻¹) ^ 3 := by
  set r : Fin n → ℂ := fun i ↦ ((x i : ℂ) - z)⁻¹ with hr
  have hne (i : Fin n) : (x i : ℂ) - z ≠ 0 := Complex.ofReal_sub_ne_zero_of_im_ne_zero hz (x i)
  have hpair (i j : Fin n) (hij : i ≠ j) :
      (x i - x j)⁻¹ • (r j ^ 2 - r i ^ 2) = (r i + r j) * r i * r j := by
    have hxij : (x i : ℂ) - x j ≠ 0 := by exact_mod_cast sub_ne_zero.2 (hx.ne hij)
    have hi := hne i
    have hj := hne j
    rw [Complex.real_smul, hr]
    push_cast
    field_simp
    ring
  have hsum : ∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j)⁻¹ • (r j ^ 2 - r i ^ 2) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (r i + r j) * r i * r j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      hpair i j (Finset.mem_Ioi.1 hj).ne
  have hoff : ∑ i, ∑ j ∈ Finset.univ.erase i, (r i + r j) * r i * r j =
      2 * ((∑ i, r i) * (∑ i, r i ^ 2) - ∑ i, r i ^ 3) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h₁ : ∑ i, ∑ j ∈ Finset.univ.erase i, r i * r i * r j =
        ∑ i, r i ^ 2 * ((∑ k, r k) - r i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h₂ : ∑ i, ∑ j ∈ Finset.univ.erase i, r j * r i * r j =
        ∑ i, r i * ((∑ k, r k ^ 2) - r i ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h₁, h₂, ← Finset.sum_add_distrib]
    have h₃ (i : Fin n) : r i ^ 2 * ((∑ k, r k) - r i) + r i * ((∑ k, r k ^ 2) - r i ^ 2) =
        (∑ k, r k) * r i ^ 2 + (∑ k, r k ^ 2) * r i - 2 * r i ^ 3 := by
      ring
    simp_rw [h₃, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsum]
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  rw [← hoff, Finset.sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi _ fun i j ↦ by ring,
    two_nsmul, two_mul]

variable [NeZero n]

/-- **The Dyson generator on a linear statistic of the empirical measure.** If `f` has derivative
`f'` near each coordinate of `x` and `f'` has derivative `f'' (xᵢ)` at `xᵢ`, then the generator of
`y ↦ ∫ f dL_y = n⁻¹ ∑ᵢ f (yᵢ)` at `x` is
`(β n²)⁻¹ ∑ᵢ f'' (xᵢ) + n⁻² ∑_{i < j} (f' (xᵢ) - f' (xⱼ)) / (xᵢ - xⱼ)`. Coincident coordinates are
allowed: their pairs contribute `0`, as they do to `dysonDrift`. -/
theorem dysonGenerator_integral_empiricalMeasureOfFintype {f f' f'' : ℝ → ℝ} {x : Fin n → ℝ}
    (hf : ∀ i, ∀ᶠ y in 𝓝 (x i), HasDerivAt f (f' y) y)
    (hf' : ∀ i, HasDerivAt f' (f'' (x i)) (x i)) :
    dysonGenerator β n (fun y ↦ ∫ t, f t ∂(empiricalMeasureOfFintype y : Measure ℝ)) x =
      (β * n ^ 2)⁻¹ * ∑ i, f'' (x i) +
        ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, (f' (x i) - f' (x j)) * (x i - x j)⁻¹ := by
  have hF : (fun y : Fin n → ℝ ↦ ∫ t, f t ∂(empiricalMeasureOfFintype y : Measure ℝ)) =
      fun y ↦ (n : ℝ)⁻¹ * ∑ i, f (y i) := by
    funext y
    rw [integral_empiricalMeasureOfFintype_of_measurableSingletonClass]
    simp
  have hev : ∀ᶠ y in 𝓝 x, ∀ i, HasDerivAt f (f' (y i)) (y i) :=
    eventually_all.2 fun i ↦ ((continuous_apply i).tendsto x).eventually (hf i)
  rw [hF, dysonGenerator_eq_of_hasFDerivAt (g := fun i y ↦ (n : ℝ)⁻¹ * f' (y i))
    (g' := fun i ↦ ((n : ℝ)⁻¹ * f'' (x i)) • (proj i : (Fin n → ℝ) →L[ℝ] ℝ))
    (hev.mono fun y hy ↦ ?_) fun i ↦ ?_]
  · have hdrift : ∑ i, dysonDrift n x i * ((n : ℝ)⁻¹ * f' (x i)) =
        (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ *
          ∑ i, ∑ j ∈ Finset.Ioi i, (f' (x i) - f' (x j)) * (x i - x j)⁻¹) := by
      simp_rw [mul_comm (dysonDrift n x _), mul_assoc, ← Finset.mul_sum,
        sum_mul_dysonDrift_eq_sum_Ioi]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, ← Finset.mul_sum, hdrift]
    ring
  · refine ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ HasDerivAt.comp_hasFDerivAt y (hy i)
      (hasFDerivAt_apply (𝕜 := ℝ) i y)).const_mul (n : ℝ)⁻¹).congr_fderiv ?_
    simp [Finset.smul_sum, smul_smul]
  · exact (HasDerivAt.comp_hasFDerivAt x (hf' i)
      (hasFDerivAt_apply (𝕜 := ℝ) i x)).const_mul (n : ℝ)⁻¹ |>.congr_fderiv (by rw [smul_smul])

/-- **The Dyson generator on the empirical resolvent transform.** For `z` off the real axis, a
configuration `x` with distinct coordinates and any real-linear functional `ℓ` on `ℂ`, the
generator of `y ↦ ℓ (m_y (z))`, where `m_y` is the resolvent transform of the empirical measure
`L_y`, is `ℓ` of the Burgers drift `m_x (z) ∂_z m_x (z)` plus the correction
`(2 / β - 1) n⁻¹ ∫ (t - z)⁻³ dL_x (t)`, which vanishes for `β = 2`. -/
theorem dysonGenerator_resolventTransform_empiricalMeasureOfFintype (ℓ : ℂ →L[ℝ] ℝ) {z : ℂ}
    (hz : z.im ≠ 0) {x : Fin n → ℝ} (hx : Function.Injective x) :
    dysonGenerator β n
        (fun y ↦ ℓ (resolventTransform (empiricalMeasureOfFintype y : Measure ℝ) z)) x =
      ℓ (resolventTransform (empiricalMeasureOfFintype x : Measure ℝ) z *
          deriv (resolventTransform (empiricalMeasureOfFintype x : Measure ℝ)) z +
        ((2 / β - 1) / n) • ∫ t, resolvent z t ^ 3 ∂(empiricalMeasureOfFintype x : Measure ℝ)) := by
  set r : ℝ → ℂ := fun t ↦ ((t : ℂ) - z)⁻¹ with hr_def
  have hne := Complex.ofReal_sub_ne_zero_of_im_ne_zero hz
  have hres (t : ℝ) : resolvent z t = r t := Complex.resolvent_real_eq_inv z t
  have hr (t : ℝ) : HasDerivAt r (-r t ^ 2) t := by
    have := HasDerivAt.comp_ofReal (HasDerivAt.inv ((hasDerivAt_id (t : ℂ)).sub_const z) (hne t))
    simpa [hr_def, div_eq_mul_inv, inv_pow] using this
  have hr' (t : ℝ) : HasDerivAt (fun s ↦ -r s ^ 2) (2 * r t ^ 3) t := by
    convert HasDerivAt.fun_neg (HasDerivAt.fun_pow (hr t) 2) using 1
    ring
  have hfun : (fun y : Fin n → ℝ ↦
      ℓ (resolventTransform (empiricalMeasureOfFintype y : Measure ℝ) z)) =
      fun y ↦ ∫ t, ℓ (r t) ∂(empiricalMeasureOfFintype y : Measure ℝ) := by
    funext y
    rw [resolventTransform_apply, integral_empiricalMeasureOfFintype_of_measurableSingletonClass,
      integral_empiricalMeasureOfFintype_of_measurableSingletonClass]
    simp_rw [hres]
    rw [map_smul, map_sum, smul_eq_mul]
  rw [hfun, dysonGenerator_integral_empiricalMeasureOfFintype (f := fun t ↦ ℓ (r t))
    (f' := fun t ↦ ℓ (-r t ^ 2))
    (f'' := fun t ↦ ℓ (2 * r t ^ 3))
    (fun i ↦ .of_forall fun t ↦ HasFDerivAt.comp_hasDerivAt t ℓ.hasFDerivAt (hr t))
    (fun i ↦ HasFDerivAt.comp_hasDerivAt (x i) ℓ.hasFDerivAt (hr' (x i))),
    (hasDerivAt_resolventTransform_of_im_ne_zero hz).deriv, resolventTransform_apply]
  simp only [integral_empiricalMeasureOfFintype_of_measurableSingletonClass, hres,
    Fintype.card_fin]
  have key : ∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j)⁻¹ • (r (x j) ^ 2 - r (x i) ^ 2) =
      (∑ i, r (x i)) * (∑ i, r (x i) ^ 2) - ∑ i, r (x i) ^ 3 :=
    sum_sum_Ioi_smul_inv_sq_sub_inv_sq hz hx
  have e₁ : ∑ i, ℓ (2 * r (x i) ^ 3) = ℓ (2 * ∑ i, r (x i) ^ 3) := by
    rw [Finset.mul_sum, map_sum]
  have e₂ : ∑ i, ∑ j ∈ Finset.Ioi i, (ℓ (-r (x i) ^ 2) - ℓ (-r (x j) ^ 2)) * (x i - x j)⁻¹ =
      ℓ (∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j)⁻¹ • (r (x j) ^ 2 - r (x i) ^ 2)) := by
    simp only [map_sum, map_smul, map_sub, map_neg, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e₁, e₂, key, ← smul_eq_mul (a := (β * n ^ 2)⁻¹), ← map_smul,
    ← smul_eq_mul (a := ((n : ℝ) ^ 2)⁻¹), ← map_smul, ← map_add]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  ring

/-- **The drift of the empirical resolvent transform is the Burgers drift up to `O(n⁻¹)`.** For
`z` off the real axis and a configuration with distinct coordinates, the generator of
`y ↦ ℓ (m_y (z))` differs from `ℓ (m_x (z) ∂_z m_x (z))` by at most
`‖ℓ‖ |2 / β - 1| n⁻¹ |Im z|⁻³`, uniformly in the configuration. -/
theorem abs_dysonGenerator_resolventTransform_empiricalMeasureOfFintype_sub_le (ℓ : ℂ →L[ℝ] ℝ)
    {z : ℂ} (hz : z.im ≠ 0) {x : Fin n → ℝ} (hx : Function.Injective x) :
    |dysonGenerator β n
        (fun y ↦ ℓ (resolventTransform (empiricalMeasureOfFintype y : Measure ℝ) z)) x -
      ℓ (resolventTransform (empiricalMeasureOfFintype x : Measure ℝ) z *
        deriv (resolventTransform (empiricalMeasureOfFintype x : Measure ℝ)) z)| ≤
      ‖ℓ‖ * |2 / β - 1| / n * (|z.im|⁻¹) ^ 3 := by
  rw [dysonGenerator_resolventTransform_empiricalMeasureOfFintype ℓ hz hx, map_add,
    add_sub_cancel_left, ← Real.norm_eq_abs]
  have hint : ‖∫ t, resolvent z t ^ 3 ∂(empiricalMeasureOfFintype x : Measure ℝ)‖ ≤
      (|z.im|⁻¹) ^ 3 := by
    have hle : ∀ t : ℝ, ‖resolvent z t ^ 3‖ ≤ (|z.im|⁻¹) ^ 3 := fun t ↦ by
      rw [norm_pow]
      gcongr
      exact Complex.norm_resolvent_real_le z t hz
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hle)).trans_eq
      (by rw [probReal_univ, mul_one])
  calc _ ≤ ‖ℓ‖ * ‖((2 / β - 1) / n) • ∫ t, resolvent z t ^ 3
        ∂(empiricalMeasureOfFintype x : Measure ℝ)‖ := ℓ.le_opNorm _
    _ ≤ ‖ℓ‖ * (|(2 / β - 1) / n| * (|z.im|⁻¹) ^ 3) := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
    _ = _ := by
      rw [abs_div, Nat.abs_cast]
      ring

end TauCeti.Probability
