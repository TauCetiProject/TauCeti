/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.NumericalAnalysis.Enclosure.InterpolationProjection
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Wirtinger
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Error constants of the `H¹₀`-projection onto piecewise linear functions

Let `a = t₀ < t₁ < ⋯ < t_N = b` be a mesh of `[a, b]` whose cells have width at most `h`, and let
`I u` be the piecewise linear interpolant of `u` at the nodes. In the norm of `L²(a, b)`,

* `‖u - I u‖ ≤ (h / π) ‖(u - I u)'‖` for `u ∈ H¹(a, b)`;
* `‖(u - I u)'‖ ≤ (h / π) ‖u''‖` and `‖u - I u‖ ≤ (h / π)² ‖u''‖` for `u ∈ H²(a, b)`.

The mesh need not be uniform and `u` need not vanish at `a` and `b`. On `H¹₀(a, b)`, with the inner
product `⟪u', v'⟫_{L²}`, interpolation is the orthogonal projection `P` onto the continuous
piecewise linear functions vanishing at `a` and `b`
(`TauCeti.W1p0.coe_starProjection_toD1p0L_eq_gradient_pwLinearInterpolation`), so the second bound
says that `h / π` is an error constant of `P` on `H²(a, b) ∩ H¹₀(a, b)`. These are the constants of
the constructive Aubin–Nitsche bounds `ContinuousLinearMap.norm_map_sub_starProjection_le` for the
operator `-d²/dx²` with zero boundary values. For functions of class `C²` and a uniform mesh the
second bound is `TauCeti.sum_integral_sq_deriv_sub_slope_le`.

The space `H²(a, b)` is `TauCeti.Wkp volume _ 2 2`, with `H¹` part `TauCeti.Wkp.firstOrder 1 u` and
second derivative `TauCeti.Wkp.iteratedGradient 1 u`.

## Main results

* `TauCeti.W1p.norm_value_sub_pwLinearInterpolation_le`: `‖u - I u‖ ≤ (h / π) ‖(u - I u)'‖`.
* `TauCeti.Wkp.norm_gradient_firstOrder_sub_pwLinearInterpolation_le`:
  `‖(u - I u)'‖ ≤ (h / π) ‖u''‖`.
* `TauCeti.Wkp.norm_value_firstOrder_sub_pwLinearInterpolation_le`: `‖u - I u‖ ≤ (h / π)² ‖u''‖`.
* `TauCeti.Wkp.norm_toD1p0L_sub_starProjection_le`: `‖u - P u‖ ≤ (h / π) ‖u''‖` in `H¹₀(a, b)`.

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer Series in Computational Mathematics 53,
  Springer, 2019: (1.11), p. 5; (1.15), p. 6; Lemma 1.1, p. 7; Theorem 1.5, pp. 15–16.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real

namespace TauCeti

variable {a b h : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}

/-- A bound for the cell widths of a mesh of a nondegenerate interval is nonnegative: there is at
least one cell. -/
private theorem nonneg_of_forall_sub_le (hab : a < b) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b)
    (hh : ∀ i : Fin N, t i.succ - t i.castSucc ≤ h) : 0 ≤ h := by
  obtain ⟨i, hi₁, hi₂⟩ := exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last hab.ne ht0 ht1
    (left_mem_Icc.2 hab.le)
  exact (sub_nonneg.2 (hi₁.trans hi₂)).trans (hh i)

/-- **The `L²` error of piecewise linear interpolation in terms of its derivative.** On a mesh
`a = t₀ < ⋯ < t_N = b` with cells of width at most `h`, every `u ∈ H¹(a, b)` satisfies
`‖u - I u‖ ≤ (h / π) ‖(u - I u)'‖` in `L²(a, b)`. -/
theorem W1p.norm_value_sub_pwLinearInterpolation_le (hab : a < b) (ht : StrictMono t)
    (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) (hh : ∀ i : Fin N, t i.succ - t i.castSucc ≤ h)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖W1p.value (u - W1p.pwLinearInterpolation hab t u)‖ ≤
      h / π * ‖W1p.gradient (u - W1p.pwLinearInterpolation hab t u)‖ := by
  have hh0 : 0 ≤ h := nonneg_of_forall_sub_le hab ht0 ht1 hh
  have hmem := ht.monotone.mem_Icc_of_map_zero_of_map_last ht0 ht1
  have hle (i : Fin N) : t i.castSucc ≤ t i.succ := ht.monotone i.castSucc_le_succ
  have hsub (i : Fin N) : uIcc (t i.castSucc) (t i.succ) ⊆ uIcc a b :=
    uIcc_subset_uIcc (Icc_subset_uIcc (hmem _)) (Icc_subset_uIcc (hmem _))
  -- the error vanishes at every node
  have he (j : Fin (N + 1)) : intervalRepresentativeL hab (u - W1p.pwLinearInterpolation hab t u)
      (projIcc a b hab.le (t j)) = 0 := by
    have hj :=
      iccExtend_intervalRepresentativeL_pwLinearInterpolation_apply_node hab ht ht0 ht1 u j
    rw [IccExtend_of_mem _ _ (hmem j), IccExtend_of_mem _ _ (hmem j)] at hj
    rw [projIcc_of_mem hab.le (hmem j), map_sub, sub_apply, hj, sub_self]
  have hac := absolutelyContinuousOnInterval_intervalRepresentativeL hab
    (u - W1p.pwLinearInterpolation hab t u)
  have hd := intervalIntegrable_deriv_intervalRepresentativeL_sq hab
    (u - W1p.pwLinearInterpolation hab t u)
  have hsq : IntervalIntegrable (fun s ↦ intervalRepresentativeL hab
      (u - W1p.pwLinearInterpolation hab t u) (projIcc a b hab.le s) ^ 2) volume a b :=
    ((continuous_intervalRepresentativeL_projIcc hab _).pow 2).intervalIntegrable _ _
  -- Wirtinger's inequality on one cell
  have hcell (i : Fin N) := ((hac.mono (hsub i)).integral_sq_le_integral_deriv_sq_of_eq_zero
    (hle i) (he _) (he _) (hd.mono_set (hsub i))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (div_nonneg (sub_nonneg.2 (hle i)) Real.pi_pos.le)
          (div_le_div_of_nonneg_right (hh i) Real.pi_pos.le) 2)
        (intervalIntegral.integral_nonneg (hle i) fun _ _ ↦ sq_nonneg _))
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell i
  rw [← Finset.mul_sum,
    TauCeti.intervalIntegral.sum_integral_adjacent_intervals_fin t fun i ↦ hsq.mono_set (hsub i),
    TauCeti.intervalIntegral.sum_integral_adjacent_intervals_fin t fun i ↦ hd.mono_set (hsub i),
    ht0, ht1, ← norm_value_sq_eq_integral_intervalRepresentativeL,
    ← norm_gradient_sq_eq_integral_deriv_intervalRepresentativeL, ← mul_pow] at hsum
  exact le_of_sq_le_sq hsum (by positivity)

/-- **The constant `h / π` for piecewise linear interpolation on `H²(a, b)`.** On a mesh
`a = t₀ < ⋯ < t_N = b` with cells of width at most `h`, every `u ∈ H²(a, b)` satisfies
`‖(u - I u)'‖ ≤ (h / π) ‖u''‖` in `L²(a, b)`. No boundary condition is needed. -/
theorem Wkp.norm_gradient_firstOrder_sub_pwLinearInterpolation_le (hab : a < b)
    (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b)
    (hh : ∀ i : Fin N, t i.succ - t i.castSucc ≤ h)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ‖W1p.gradient (Wkp.firstOrder 1 u - W1p.pwLinearInterpolation hab t (Wkp.firstOrder 1 u))‖ ≤
      h / π * ‖Wkp.iteratedGradient 1 u‖ := by
  obtain ⟨w, hw, -, hwn⟩ := Wkp.exists_value_eq_gradient_firstOrder u
  have hval := W1p.norm_value_sub_pwLinearInterpolation_le hab ht ht0 ht1 hh (Wkp.firstOrder 1 u)
  have he0 := (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).toSubmodule.neg_mem
    (W1p.pwLinearInterpolation_sub_mem_w1p0Submodule ENNReal.ofNat_ne_top hab ht ht0 ht1
      (Wkp.firstOrder 1 u))
  rw [neg_sub] at he0
  set v := Wkp.firstOrder 1 u
  set e := v - W1p.pwLinearInterpolation hab t v
  -- `e'` is orthogonal to `(I u)'` by Galerkin orthogonality
  have horth : ⟪W1p.gradient (W1p.pwLinearInterpolation hab t v), W1p.gradient e⟫_ℝ = 0 := by
    rw [real_inner_comm, ← W1p.setIntegral_gradient_mul_gradient_eq_inner]
    exact W1p.setIntegral_gradient_sub_pwLinearInterpolation_mul_gradient_eq_zero hab ht ht0 ht1 v
      (W1p.pwLinearInterpolation_mem_pwLinearSubmodule hab ht ht0 ht1 v)
  have hsq : ‖W1p.gradient e‖ ^ 2 = -⟪W1p.gradient w, W1p.value e⟫_ℝ := by
    -- integrate by parts, since `e` vanishes at `a` and `b`
    rw [W1p.inner_gradient_value_eq_neg w he0, neg_neg, hw,
      ← sub_add_cancel v (W1p.pwLinearInterpolation hab t v), map_add, inner_add_left, horth,
      add_zero, real_inner_self_eq_norm_sq]
  have hbound : ‖W1p.gradient e‖ * ‖W1p.gradient e‖ ≤
      h / π * ‖W1p.gradient w‖ * ‖W1p.gradient e‖ := by
    calc ‖W1p.gradient e‖ * ‖W1p.gradient e‖ = -⟪W1p.gradient w, W1p.value e⟫_ℝ := by
          rw [← sq, hsq]
      _ ≤ ‖W1p.gradient w‖ * ‖W1p.value e‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖W1p.gradient w‖ * (h / π * ‖W1p.gradient e‖) := by gcongr
      _ = h / π * ‖W1p.gradient w‖ * ‖W1p.gradient e‖ := by ring
  have hh0 : 0 ≤ h := nonneg_of_forall_sub_le hab ht0 ht1 hh
  rw [← hwn]
  rcases (norm_nonneg (W1p.gradient e)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right hbound h0

/-- **The `L²` error of piecewise linear interpolation on `H²(a, b)`.** On a mesh
`a = t₀ < ⋯ < t_N = b` with cells of width at most `h`, every `u ∈ H²(a, b)` satisfies
`‖u - I u‖ ≤ (h / π)² ‖u''‖` in `L²(a, b)`. No boundary condition is needed. -/
theorem Wkp.norm_value_firstOrder_sub_pwLinearInterpolation_le (hab : a < b)
    (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b)
    (hh : ∀ i : Fin N, t i.succ - t i.castSucc ≤ h)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ‖W1p.value (Wkp.firstOrder 1 u - W1p.pwLinearInterpolation hab t (Wkp.firstOrder 1 u))‖ ≤
      (h / π) ^ 2 * ‖Wkp.iteratedGradient 1 u‖ := by
  have hh0 : 0 ≤ h := nonneg_of_forall_sub_le hab ht0 ht1 hh
  rw [sq, mul_assoc]
  exact (W1p.norm_value_sub_pwLinearInterpolation_le hab ht ht0 ht1 hh _).trans
    (mul_le_mul_of_nonneg_left
      (Wkp.norm_gradient_firstOrder_sub_pwLinearInterpolation_le hab ht ht0 ht1 hh u)
      (by positivity))

/-- **The constant `h / π` for the `H¹₀`-projection.** Let `a = t₀ < ⋯ < t_N = b` be a mesh with
cells of width at most `h`, and let `P` be the orthogonal projection of `H¹₀(a, b)`, with the inner
product `⟪u', v'⟫_{L²}`, onto the continuous piecewise linear functions vanishing at `a` and `b`.
Then `‖u - P u‖ ≤ (h / π) ‖u''‖_{L²}` for every `u ∈ H²(a, b) ∩ H¹₀(a, b)`, in the norm `‖v'‖_{L²}`
of that inner product. -/
theorem Wkp.norm_toD1p0L_sub_starProjection_le (hab : a < b) (ht : StrictMono t) (ht0 : t 0 = a)
    (ht1 : t (Fin.last N) = b) (hh : ∀ i : Fin N, t i.succ - t i.castSucc ≤ h)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖W1p0.toD1p0L ⟨Wkp.firstOrder 1 u, hu⟩ -
        (D1p0.pwLinearSubmodule hab t).starProjection (W1p0.toD1p0L ⟨Wkp.firstOrder 1 u, hu⟩)‖ ≤
      h / π * ‖Wkp.iteratedGradient 1 u‖ := by
  rw [← Submodule.norm_coe, Submodule.coe_sub, W1p0.coe_toD1p0L_apply,
    W1p0.coe_starProjection_toD1p0L_eq_gradient_pwLinearInterpolation hab ht ht0 ht1, ← map_sub]
  exact Wkp.norm_gradient_firstOrder_sub_pwLinearInterpolation_le hab ht ht0 ht1 hh u

end TauCeti
