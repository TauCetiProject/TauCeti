/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Propagator
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.ODE.Propagator.SymmetricPart
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# One-sided growth bounds for linear ODEs and propagators

For a linear evolution equation `x' = A(t) x` on a real inner product space `H`, an upper bound
`⟪A(r) v, v⟫ ≤ ω ‖v‖²` (the *one-sided Lipschitz* or *field-of-values* condition) bounds the
exponential growth rate of solutions by `ω` independently of the operator norms `‖A(r)‖` and
without assuming continuity of `A`. Differentiating `r ↦ exp (-2 ω (r - s)) ‖x r‖²` along a
solution gives derivative `2 exp (-2 ω (r - s)) (⟪A r (x r), x r⟫ - ω ‖x r‖²) ≤ 0`, so the weighted
squared norm is nonincreasing on `[s, t₁]`.

On a complete inner product space `H`, using the absolute continuity of
`r ↦ ‖TauCeti.propagator P r s v‖²`
(`TauCeti.absolutelyContinuousOnInterval_norm_sq_propagator_apply_left`), this yields
`‖TauCeti.propagator P t s‖ ≤ exp (ω (t - s))` (`s ≤ t`) for any integrable operator family `P`
on `[s, t]` satisfying `⟪P r v, v⟫ ≤ ω ‖v‖²` for almost every `r ∈ [s, t]`, and by specializing
`P = fun _ ↦ A`, `‖exp (t • A)‖ ≤ exp (ω t)` for `0 ≤ t` when `⟪A v, v⟫ ≤ ω ‖v‖²`.

## Main results

* `TauCeti.norm_le_exp_mul_norm_of_inner_le_of_continuousOn` and
  `TauCeti.norm_le_exp_mul_norm_of_inner_le`: solutions of `x' = A(r) x` on `[s, t₁]` satisfy
  `‖x t‖ ≤ exp (ω (t - s)) ‖x s‖` whenever `⟪A r v, v⟫ ≤ ω ‖v‖²`.
* `TauCeti.norm_propagator_le_of_inner_le`: `‖TauCeti.propagator P t s‖ ≤ exp (ω (t - s))` for
  `s ≤ t` and `P` integrable on `[s, t]` satisfying `⟪P r v, v⟫ ≤ ω ‖v‖²` a.e. on `[s, t]`.
* `TauCeti.norm_exp_smul_le_of_inner_le`: `‖exp (t • A)‖ ≤ exp (ω t)` for `0 ≤ t` and
  `⟪A v, v⟫ ≤ ω ‖v‖²`.

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica 19 (2010), 209–286,
  doi:10.1017/S0962492910000048, Example 2.3 (constant-matrix case, with opposite sign convention
  for `A`; the time-dependent version along solutions and for propagators is proved here).
-/

public section

open MeasureTheory NormedSpace Set
open scoped InnerProductSpace

noncomputable section

namespace TauCeti

section Solutions

/-- Derivative of the exponentially weighted squared norm `u ↦ exp (-2 ω (u - s)) ‖x u‖²`. -/
private theorem hasDerivWithinAt_exp_neg_two_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x : ℝ → H} {x' : H} {S : Set ℝ} {r s ω : ℝ}
    (hx : HasDerivWithinAt x x' S r) :
    HasDerivWithinAt (fun u ↦ Real.exp (-2 * ω * (u - s)) * ‖x u‖ ^ 2)
      (2 * Real.exp (-2 * ω * (r - s)) * (⟪x', x r⟫_ℝ - ω * ‖x r‖ ^ 2)) S r := by
  have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-2 * ω * (u - s)))
      (-2 * ω * Real.exp (-2 * ω * (r - s))) S r := by
    have hlin : HasDerivWithinAt (fun u ↦ -2 * ω * (u - s)) (-2 * ω) S r := by
      simpa using ((hasDerivWithinAt_id r S).sub_const s).const_mul (-2 * ω)
    simpa [mul_comm] using hlin.exp
  have hnorm : HasDerivWithinAt (fun u ↦ ‖x u‖ ^ 2) (2 * ⟪x', x r⟫_ℝ) S r := by
    have hinner := hx.inner ℝ hx
    simp_rw [real_inner_self_eq_norm_sq] at hinner
    simpa [real_inner_comm (x r) x', two_mul] using hinner
  refine (hexp.mul hnorm).congr_deriv ?_
  ring

/-- **The one-sided growth bound (classical regularity).** Variant of
`TauCeti.norm_le_exp_mul_norm_of_inner_le` assuming continuity of `x` on `[s, t₁]` and
differentiability on the open interval `(s, t₁)`. -/
theorem norm_le_exp_mul_norm_of_inner_le_of_continuousOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : ℝ → H →L[ℝ] H} {x : ℝ → H} {s t₁ ω : ℝ}
    (hA : ∀ r ∈ Ioo s t₁, ∀ v, ⟪A r v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2)
    (hxc : ContinuousOn x (Icc s t₁))
    (hx : ∀ r ∈ Ioo s t₁, HasDerivWithinAt x (A r (x r)) (Ioo s t₁) r) :
    ∀ t ∈ Icc s t₁, ‖x t‖ ≤ Real.exp (ω * (t - s)) * ‖x s‖ := by
  intro t ht
  -- Weighted squared norm `f r = exp (-2 ω (r - s)) ‖x r‖²`.
  let f : ℝ → ℝ := fun r ↦ Real.exp (-2 * ω * (r - s)) * ‖x r‖ ^ 2
  have hf_cont : ContinuousOn f (Icc s t₁) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).rexp.continuousOn).mul
      (hxc.norm.pow 2)
  -- Its derivative is `2 exp (-2 ω (r - s)) (⟪A r (x r), x r⟫ - ω ‖x r‖²) ≤ 0` on `(s, t₁)`.
  have hf_deriv : ∀ r ∈ interior (Icc s t₁),
      HasDerivWithinAt f (2 * Real.exp (-2 * ω * (r - s)) *
        (⟪A r (x r), x r⟫_ℝ - ω * ‖x r‖ ^ 2)) (interior (Icc s t₁)) r := by
    intro r hr
    rw [interior_Icc] at hr ⊢
    exact hasDerivWithinAt_exp_neg_two_mul_norm_sq (hx r hr)
  have hf_nonpos : ∀ r ∈ interior (Icc s t₁),
      2 * Real.exp (-2 * ω * (r - s)) * (⟪A r (x r), x r⟫_ℝ - ω * ‖x r‖ ^ 2) ≤ 0 := by
    intro r hr
    rw [interior_Icc] at hr
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg two_pos.le (Real.exp_pos _).le) (sub_nonpos.mpr (hA r hr (x r)))
  -- Hence `f` is antitone on `[s, t₁]`, so `f t ≤ f s = ‖x s‖²`; take the square root.
  have hle : f t ≤ f s :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t₁) hf_cont hf_deriv hf_nonpos
      ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp [f] at hle
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  exact le_exp_mul_of_exp_neg_two_mul_sq_le (norm_nonneg _) (by simpa only [mul_assoc] using hle)

/-- **The one-sided growth bound.** On a real inner product space `H`, if
`⟪A r v, v⟫ ≤ ω * ‖v‖ ^ 2` for all `r ∈ [s, t₁]` and `v : H`, then any solution of `x' = A(r) x`
on `[s, t₁]` satisfies `‖x t‖ ≤ exp (ω * (t - s)) * ‖x s‖` for all `t ∈ [s, t₁]`. No bound on
`‖A r‖` and no continuity of `A` is assumed. -/
theorem norm_le_exp_mul_norm_of_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : ℝ → H →L[ℝ] H} {x : ℝ → H} {s t₁ ω : ℝ}
    (hA : ∀ r ∈ Icc s t₁, ∀ v, ⟪A r v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2)
    (hx : ∀ r ∈ Icc s t₁, HasDerivWithinAt x (A r (x r)) (Icc s t₁) r) :
    ∀ t ∈ Icc s t₁, ‖x t‖ ≤ Real.exp (ω * (t - s)) * ‖x s‖ :=
  norm_le_exp_mul_norm_of_inner_le_of_continuousOn
    (fun r hr v ↦ hA r (Ioo_subset_Icc_self hr) v)
    (fun r hr ↦ (hx r hr).continuousWithinAt)
    (fun r hr ↦ (hx r (Ioo_subset_Icc_self hr)).mono Ioo_subset_Icc_self)

end Solutions

section Propagator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-sided norm bound for propagators.** If `P : ℝ → H →L[ℝ] H` is integrable on `[s, t]`
(`s ≤ t`) and satisfies `⟪P r v, v⟫ ≤ ω * ‖v‖ ^ 2` for almost every `r ∈ [s, t]` and every
`v : H`, then `‖TauCeti.propagator P t s‖ ≤ exp (ω * (t - s))`. -/
theorem norm_propagator_le_of_inner_le {P : ℝ → H →L[ℝ] H} {s t ω : ℝ} (hst : s ≤ t)
    (hP : IntegrableOn P (Icc s t))
    (hω : ∀ᵐ r ∂volume.restrict (Icc s t), ∀ v, ⟪P r v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2) :
    ‖propagator P t s‖ ≤ Real.exp (ω * (t - s)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
  let x : ℝ → H := fun r ↦ propagator P r s v
  let f : ℝ → ℝ := fun r ↦ Real.exp (-2 * ω * (r - s)) * ‖x r‖ ^ 2
  have hP_uIcc : IntegrableOn P (uIcc s t) := by rwa [uIcc_of_le hst]
  have hexp_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (-2 * ω * (r - s))) s t :=
    (by fun_prop : ContDiff ℝ 1 (fun r : ℝ ↦ Real.exp (-2 * ω * (r - s)))
      ).contDiffOn.absolutelyContinuousOnInterval
  have hf_ac : AbsolutelyContinuousOnInterval f s t :=
    hexp_ac.fun_mul (absolutelyContinuousOnInterval_norm_sq_propagator_apply_left hP_uIcc v)
  have hderiv_ae : ∀ᵐ r ∂volume.restrict (Icc s t), deriv f r ≤ 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_hasDerivAt_propagator_left hP (left_mem_Icc.mpr hst),
      (ae_restrict_iff' measurableSet_Icc).mp hω] with r hr hωr hrIoo
    have hxr : HasDerivAt x (P r (x r)) r :=
      (ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp_hasDerivAt r (hr hrIoo)
    have hfr : HasDerivAt f
        (2 * Real.exp (-2 * ω * (r - s)) * (⟪P r (x r), x r⟫_ℝ - ω * ‖x r‖ ^ 2)) r :=
      hasDerivWithinAt_univ.mp (hasDerivWithinAt_exp_neg_two_mul_norm_sq hxr.hasDerivWithinAt)
    rw [hfr.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg two_pos.le (Real.exp_pos _).le)
      (sub_nonpos.mpr (hωr (Ioo_subset_Icc_self hrIoo) (x r)))
  have hint_nonpos : ∫ r in s..t, deriv f r ≤ 0 := by
    have hmono := intervalIntegral.integral_mono_ae_restrict hst hf_ac.intervalIntegrable_deriv
      intervalIntegrable_const hderiv_ae
    simpa using hmono
  have hle : f t ≤ f s := by
    have hsub := hf_ac.integral_deriv_eq_sub
    linarith
  dsimp [f] at hle
  simp only [x, propagator_self, one_apply_eq_self, sub_self, mul_zero, Real.exp_zero, one_mul,
    mul_assoc] at hle
  exact le_exp_mul_of_exp_neg_two_mul_sq_le (norm_nonneg _) hle

/-- **One-sided norm bound for operator exponentials.** If `A : H →L[ℝ] H` satisfies
`⟪A v, v⟫ ≤ ω * ‖v‖ ^ 2` for all `v : H`, then `‖exp (t • A)‖ ≤ exp (ω * t)` for all `0 ≤ t`. -/
theorem norm_exp_smul_le_of_inner_le {A : H →L[ℝ] H} {ω t : ℝ}
    (hA : ∀ v, ⟪A v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2) (ht : 0 ≤ t) :
    ‖exp (t • A)‖ ≤ Real.exp (ω * t) := by
  simpa only [propagator_const, RCLike.ofReal_real_eq_id, id_eq, sub_zero] using
    norm_propagator_le_of_inner_le ht continuousOn_const.integrableOn_Icc
      (.of_forall fun _ w ↦ hA w)

end Propagator

end TauCeti
