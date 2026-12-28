/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.CauchyProblem.CompactInverse.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Comparing homogeneous evolutions through their elliptic inverses

For continuous evolutions `T x' + x = 0` and `U y' + y = 0`, with compact positive
semidefinite symmetric inverses, the crossed endpoint pairing
`⟪x(t), y(0)⟫ - ⟪x(0), y(t)⟫` is bounded by
`16 ‖T - U‖ ‖x(0)‖ ‖y(0)‖ / t` for `t > 0`.
At the midpoint one can switch which factor carries the two time derivatives: at least one
factor has evolved for at least half of the total time.

If `x` starts at `T g`, it satisfies the equation with `U` in place of `T` up to the defect
`(T - U) x'`. The bounds on the defect and on its derivative, for any continuous linear map in
place of `T - U`, are `ContinuousLinearMap.differentiableAt_apply_deriv_and_norm_le_of_eq_apply`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.2 for spectral smoothing and Theorem 3.2 for the nonsmooth-data error estimate.
* The finite-dimensional exponential comparison is stated as
  `NASC.exists_parabolic_smoothing_constant` in
  [lean-NASC](https://github.com/bjbraams/lean-NASC/blob/92a6dba/NASC/TimeDependentGalerkin.lean).
-/

public section

open Set
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T U : H →L[ℝ] H} {x y : ℝ → H}

-- Combining the two pairings cancels the derivative of the solution near time zero.
private theorem hasDerivAt_inner_sub_inner_deriv (hU : (U : H →ₗ[ℝ] H).IsSymmetric)
    {s t : ℝ} (hxd : DifferentiableAt ℝ x s) (hyd : DifferentiableAt ℝ y (t - s))
    (hydd : DifferentiableAt ℝ (deriv y) (t - s))
    (hex : T (deriv x s) + x s = 0) (hey : U (deriv y (t - s)) + y (t - s) = 0) :
    HasDerivAt (fun r ↦ ⟪x r, y (t - r)⟫_ℝ - ⟪(T - U) (x r), deriv y (t - r)⟫_ℝ)
      ⟪(T - U) (x s), deriv (deriv y) (t - s)⟫_ℝ s := by
  have hx' := hxd.hasDerivAt
  have hy' := hyd.hasDerivAt.comp_const_sub t s
  have hy'' := hydd.hasDerivAt.comp_const_sub t s
  have hg := hx'.inner ℝ hy'
  have hw := ((T - U).hasFDerivAt.comp_hasDerivAt s hx').inner ℝ hy''
  refine (hg.sub hw).congr_deriv ?_
  simp only [Function.comp_apply, inner_neg_right, sub_apply]
  have hde : ⟪deriv x s, y (t - s)⟫_ℝ - ⟪x s, deriv y (t - s)⟫_ℝ =
      ⟪T (deriv x s) - U (deriv x s), deriv y (t - s)⟫_ℝ := by
    rw [eq_neg_of_add_eq_zero_right hex,
      eq_neg_of_add_eq_zero_right hey]
    simp only [inner_sub_left, inner_neg_right, inner_neg_left]
    have hsymmetric := hU (deriv x s) (deriv y (t - s))
    simp only [ContinuousLinearMap.coe_coe] at hsymmetric
    rw [hsymmetric]
    ring
  linarith only [hde]

private theorem abs_inner_sub_inner_midpoint_le (hU : (U : H →ₗ[ℝ] H).IsSymmetric)
    {t : ℝ} (ht : 0 < t) (hxc : ContinuousOn x (Ici 0))
    (hxd : ∀ s > 0, DifferentiableAt ℝ x s) (hyd : ∀ s > 0, DifferentiableAt ℝ y s)
    (hydd : ∀ s > 0, DifferentiableAt ℝ (deriv y) s)
    (hex : ∀ s > 0, T (deriv x s) + x s = 0) (hey : ∀ s > 0, U (deriv y s) + y s = 0)
    (hnx : ∀ s ≥ 0, ‖x s‖ ≤ ‖x 0‖)
    (hnyd : ∀ s > 0, ‖deriv y s‖ ≤ ‖y 0‖ / s)
    (hnydd : ∀ s > 0, ‖deriv (deriv y) s‖ ≤ 2 * ‖y 0‖ / s ^ 2) :
    |⟪x (t / 2), y (t / 2)⟫_ℝ - ⟪x 0, y t⟫_ℝ| ≤ 8 * ‖T - U‖ * ‖x 0‖ * ‖y 0‖ / t := by
  let D := T - U
  let a := t / 2
  let g := fun s ↦ ⟪x s, y (t - s)⟫_ℝ
  let w := fun s ↦ ⟪D (x s), deriv y (t - s)⟫_ℝ
  have ha : 0 < a := half_pos ht
  have ht_sub {s : ℝ} (hs : s ≤ a) : a ≤ t - s := by dsimp [a] at *; linarith
  have hb {s : ℝ} (hs : s ≤ a) : 0 < t - s := ha.trans_le (ht_sub hs)
  have hcorr (s : ℝ) (hs : s ∈ Ioo 0 a) :
      HasDerivAt (fun r ↦ g r - w r) ⟪D (x s), deriv (deriv y) (t - s)⟫_ℝ s :=
    hasDerivAt_inner_sub_inner_deriv hU (hxd s hs.1) (hyd _ (hb hs.2.le))
      (hydd _ (hb hs.2.le)) (hex s hs.1) (hey _ (hb hs.2.le))
  have hcRev {f : ℝ → H} (hf : ∀ s > 0, DifferentiableAt ℝ f s) :
      ContinuousOn (fun r ↦ f (t - r)) (Icc 0 a) := fun s hs ↦
    ((hf _ (hb hs.2)).continuousAt.comp (by fun_prop)).continuousWithinAt
  have hcX := hxc.mono (Icc_subset_Ici_self (a := a))
  have hc : ContinuousOn (fun r ↦ g r - w r) (Icc 0 a) := (hcX.inner (hcRev hyd)).sub
    ((D.continuous.comp_continuousOn hcX).inner (hcRev hydd))
  obtain ⟨s, hs, hm⟩ := exists_deriv_eq_slope (f := fun r ↦ g r - w r) ha hc
    fun r hr ↦ (hcorr r hr).differentiableAt.differentiableWithinAt
  have hgi : g a - w a - (g 0 - w 0) =
      ⟪D (x s), deriv (deriv y) (t - s)⟫_ℝ * a := by
    rw [(hcorr s hs).deriv, sub_zero] at hm
    exact (eq_div_iff ha.ne').mp hm |>.symm
  have hinter (s : ℝ) (hs : 0 ≤ s) (z : H) :
      |⟪D (x s), z⟫_ℝ| ≤ ‖D‖ * ‖x 0‖ * ‖z‖ := by
    grw [abs_real_inner_le_norm, D.le_opNorm (x s), hnx s hs]
  have hsignal (s : ℝ) (hs : s ∈ Icc 0 a) :
      |w s| ≤ ‖D‖ * ‖x 0‖ * (‖y 0‖ / a) := by
    exact (hinter s hs.1 _).trans (mul_le_mul_of_nonneg_left
      ((hnyd _ (hb hs.2)).trans (div_le_div_of_nonneg_left (norm_nonneg _) ha (ht_sub hs.2)))
      (by positivity))
  have hcurv : |⟪D (x s), deriv (deriv y) (t - s)⟫_ℝ| ≤
      ‖D‖ * ‖x 0‖ * (2 * ‖y 0‖ / a ^ 2) := by
    refine (hinter s hs.1.le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    grw [hnydd _ (hb hs.2.le)]
    gcongr; exact ht_sub hs.2.le
  have hta : t - a = a := by dsimp [a]; ring
  calc
    _ = |g a - g 0| := by simp only [g, hta, sub_zero, a]
    _ = |g a - w a - (g 0 - w 0) + (w a - w 0)| := by congr 1; ring
    _ ≤ |⟪D (x s), deriv (deriv y) (t - s)⟫_ℝ| * a + (|w a| + |w 0|) := by
      rw [hgi]
      exact (abs_add_le ..).trans (by grw [abs_mul, abs_of_pos ha, abs_sub])
    _ ≤ (‖D‖ * ‖x 0‖ * (2 * ‖y 0‖ / a ^ 2)) * a +
        (‖D‖ * ‖x 0‖ * (‖y 0‖ / a) + ‖D‖ * ‖x 0‖ * (‖y 0‖ / a)) := by
      gcongr
      · exact hsignal a ⟨ha.le, le_rfl⟩
      · exact hsignal 0 ⟨le_rfl, ha.le⟩
    _ = _ := by dsimp [a, D]; field_simp; ring

-- Smoothing of the second factor supplies the derivative bounds of the midpoint estimate.
private theorem abs_inner_sub_inner_midpoint_le_of_isCompactOperator [CompleteSpace H]
    (hT : T.IsPositive) (hUc : IsCompactOperator U) (hU : U.IsPositive) {t : ℝ} (ht : 0 < t)
    (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hex : ∀ s > 0, T (deriv x s) + x s = 0)
    (hyc : ContinuousOn y (Ici 0)) (hyd : ∀ s > 0, DifferentiableAt ℝ y s)
    (hey : ∀ s > 0, U (deriv y s) + y s = 0) :
    |⟪x (t / 2), y (t / 2)⟫_ℝ - ⟪x 0, y t⟫_ℝ| ≤ 8 * ‖T - U‖ * ‖x 0‖ * ‖y 0‖ / t := by
  have hsy := differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero
    hUc hU hyc hyd hey
  exact abs_inner_sub_inner_midpoint_le hU.isSymmetric ht hxc hxd hyd
    (fun s hs ↦ by simpa only [iteratedDeriv_one] using (hsy 1 hs).1) hex hey
    (fun _ hs ↦ TauCeti.norm_le_of_apply_deriv_add_eq_zero hT.inner_nonneg_left hxc hxd hex hs)
    (fun s hs ↦ by simpa [iteratedDeriv_one, div_eq_inv_mul] using (hsy 1 hs).2)
    (fun s hs ↦ by
      simpa [iteratedDeriv_succ, div_mul_eq_mul_div, mul_comm ‖y 0‖] using (hsy 2 hs).2)

/-- For continuous homogeneous evolutions with symmetric positive semidefinite compact inverse
operators, the crossed endpoint pairing at positive time is controlled by the norm of the
difference of the inverses and the product of the initial norms, divided by elapsed time. -/
theorem abs_inner_sub_inner_endpoints_le_of_apply_deriv_add_eq_zero [CompleteSpace H]
    (hTc : IsCompactOperator T) (hT : T.IsPositive)
    (hUc : IsCompactOperator U) (hU : U.IsPositive)
    (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hex : ∀ s > 0, T (deriv x s) + x s = 0)
    (hyc : ContinuousOn y (Ici 0)) (hyd : ∀ s > 0, DifferentiableAt ℝ y s)
    (hey : ∀ s > 0, U (deriv y s) + y s = 0) {t : ℝ} (ht : 0 < t) :
    |⟪x t, y 0⟫_ℝ - ⟪x 0, y t⟫_ℝ| ≤ 16 * ‖T - U‖ * ‖x 0‖ * ‖y 0‖ / t := by
  have hleft := abs_inner_sub_inner_midpoint_le_of_isCompactOperator hT hUc hU ht
    hxc hxd hex hyc hyd hey
  have hright := abs_inner_sub_inner_midpoint_le_of_isCompactOperator hU hTc hT ht
    hyc hyd hey hxc hxd hex
  rw [norm_sub_rev U T, real_inner_comm (x t) (y 0),
    real_inner_comm (x (t / 2)) (y (t / 2)), abs_sub_comm] at hright
  calc
    _ ≤ _ := abs_sub_le _ ⟪x (t / 2), y (t / 2)⟫_ℝ _
    _ ≤ _ := add_le_add hright hleft
    _ = _ := by ring

/-- Let `x` solve `T x' + x = 0` at positive times, with `T` symmetric positive semidefinite and
compact, and start at `T g`. Then for every continuous linear map `D` the curve `D x'` is
differentiable at positive times, and both `‖D x'(s)‖` and `s ‖(D x')'(s)‖` are at most `‖D‖ ‖g‖`.
For `D = T - U` this bounds the defect of `x` in the equation with `U` in place of `T`. -/
theorem differentiableAt_apply_deriv_and_norm_le_of_eq_apply [CompleteSpace H]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (D : H →L[ℝ] F)
    (hTc : IsCompactOperator T) (hT : T.IsPositive) (hxc : ContinuousOn x (Ici 0))
    (hxd : ∀ s > 0, DifferentiableAt ℝ x s) (hxe : ∀ s > 0, T (deriv x s) + x s = 0)
    {g : H} (hg : x 0 = T g) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (fun r ↦ D (deriv x r)) s ∧
      ‖D (deriv x s)‖ ≤ ‖D‖ * ‖g‖ ∧ s * ‖deriv (fun r ↦ D (deriv x r)) s‖ ≤ ‖D‖ * ‖g‖ := by
  have hdd : DifferentiableAt ℝ (deriv x) s := by
    simpa only [iteratedDeriv_one] using
      (differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero
        hTc hT hxc hxd hxe 1 hs).1
  have hρ := D.hasFDerivAt.comp_hasDerivAt s hdd.hasDerivAt
  have h (n : ℕ) := norm_iteratedDeriv_succ_le_of_apply_deriv_add_eq_zero
    hTc hT hxc hxd hxe hg n hs
  have h1 : ‖deriv (deriv x) s‖ ≤ s⁻¹ * ‖g‖ := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using h 1
  refine ⟨hρ.differentiableAt, D.le_opNorm_of_le (by simpa [iteratedDeriv_one] using h 0), ?_⟩
  calc
    _ ≤ s * (‖D‖ * (s⁻¹ * ‖g‖)) :=
      mul_le_mul_of_nonneg_left (hρ.deriv ▸ D.le_opNorm_of_le h1) hs.le
    _ = _ := by field_simp

end ContinuousLinearMap
