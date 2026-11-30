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
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# One-sided growth bounds for linear ODEs and propagators

For a linear evolution equation `x' = A(t) x` on a real inner product space `H`, an upper bound
`⟪A(r) v, v⟫ ≤ ω ‖v‖²` (the *one-sided Lipschitz* or *field-of-values* condition) bounds the
exponential growth rate of solutions by `ω` independently of the operator norms `‖A(r)‖` and
without assuming continuity of `A`. Differentiating `r ↦ exp (-2 ω (r - s)) ‖x r‖²` along a
solution gives derivative `2 exp (-2 ω (r - s)) (⟪A r (x r), x r⟫ - ω ‖x r‖²) ≤ 0`, so the weighted
squared norm is nonincreasing on `[s, t₁]`.

On a complete inner product space `H`, this yields `‖TauCeti.propagator P t s‖ ≤ exp (ω (t - s))`
(`s ≤ t`) for any continuous operator family `P` satisfying `⟪P r v, v⟫ ≤ ω ‖v‖²` on `[s, t]`, and
by specializing `P = fun _ ↦ A`, `‖exp (t • A)‖ ≤ exp (ω t)` for `0 ≤ t` when
`⟪A v, v⟫ ≤ ω ‖v‖²`.

## Main results

* `TauCeti.norm_le_exp_mul_norm_of_inner_le_of_continuousOn` and
  `TauCeti.norm_le_exp_mul_norm_of_inner_le`: solutions of `x' = A(r) x` on `[s, t₁]` satisfy
  `‖x t‖ ≤ exp (ω (t - s)) ‖x s‖` whenever `⟪A r v, v⟫ ≤ ω ‖v‖²`.
* `TauCeti.norm_propagator_le_of_inner_le`: `‖TauCeti.propagator P t s‖ ≤ exp (ω (t - s))` for
  `s ≤ t` and continuous `P` satisfying `⟪P r v, v⟫ ≤ ω ‖v‖²` on `[s, t]`.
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

/-- Convert a weighted squared-norm bound `exp (-2 ω τ) a² ≤ b²` (`b ≥ 0`) into
`a ≤ exp (ω τ) b`. -/
private theorem le_exp_mul_of_exp_neg_two_mul_sq_le {a b ω τ : ℝ} (hb : 0 ≤ b)
    (h : Real.exp (-2 * ω * τ) * a ^ 2 ≤ b ^ 2) :
    a ≤ Real.exp (ω * τ) * b := by
  have hsq : a ^ 2 ≤ (Real.exp (ω * τ) * b) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (2 * ω * τ)).le
    have hcancel : Real.exp (2 * ω * τ) * Real.exp (-2 * ω * τ) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hexp_sq : Real.exp (2 * ω * τ) = Real.exp (ω * τ) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    calc a ^ 2
        = (Real.exp (2 * ω * τ) * Real.exp (-2 * ω * τ)) * a ^ 2 := by rw [hcancel, one_mul]
      _ = Real.exp (2 * ω * τ) * (Real.exp (-2 * ω * τ) * a ^ 2) := mul_assoc _ _ _
      _ ≤ Real.exp (2 * ω * τ) * b ^ 2 := hmul
      _ = (Real.exp (ω * τ) * b) ^ 2 := by rw [mul_pow, hexp_sq]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.exp_pos _).le hb) hsq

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
  exact le_exp_mul_of_exp_neg_two_mul_sq_le (norm_nonneg _) hle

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

open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-sided norm bound for propagators.** If `P : ℝ → H →L[ℝ] H` is continuous on `[s, t]`
(`s ≤ t`) and satisfies `⟪P r v, v⟫ ≤ ω * ‖v‖ ^ 2` on `[s, t]`, then
`‖TauCeti.propagator P t s‖ ≤ exp (ω * (t - s))`. -/
theorem norm_propagator_le_of_inner_le {P : ℝ → H →L[ℝ] H} {s t ω : ℝ} (hst : s ≤ t)
    (hP : ContinuousOn P (Icc s t)) (hω : ∀ r ∈ Icc s t, ∀ v, ⟪P r v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2) :
    ‖propagator P t s‖ ≤ Real.exp (ω * (t - s)) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp only [propagator_self, sub_self, mul_zero, Real.exp_zero]
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
    let x : ℝ → H := fun r ↦ propagator P r s v
    have hPI : IntegrableOn P (Icc s t) := hP.integrableOn_Icc
    have hxc : ContinuousOn x (Icc s t) :=
      (continuousOn_propagator_left hPI (left_mem_Icc.mpr hlt.le)).clm_apply continuousOn_const
    have hg : ContinuousOn (fun u ↦ P u (x u)) (Icc s t) := hP.clm_apply hxc
    have hx_deriv : ∀ r ∈ Ioo s t, HasDerivWithinAt x (P r (x r)) (Ioo s t) r := by
      intro r hr
      have hnhds : Icc s t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have heq : ∀ u ∈ Icc s t, x u = v + ∫ z in s..u, P z (x z) := fun u hu ↦
        propagator_apply_eq_add_integral hPI (left_mem_Icc.mpr hlt.le) hu v
      have hi_deriv : HasDerivAt (fun u ↦ v + ∫ z in s..u, P z (x z)) (P r (x r)) r := by
        have hint : IntervalIntegrable (fun z ↦ P z (x z)) volume s r :=
          (hg.mono (uIcc_subset_Icc (left_mem_Icc.mpr hlt.le)
            (Ioo_subset_Icc_self hr))).intervalIntegrable
        have hmeas : StronglyMeasurableAtFilter (fun z ↦ P z (x z)) (𝓝 r) :=
          ⟨Icc s t, hnhds, hg.aestronglyMeasurable measurableSet_Icc⟩
        have hcont_at : ContinuousAt (fun z ↦ P z (x z)) r := hg.continuousAt hnhds
        simpa using (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at).const_add v
      exact (hi_deriv.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds heq)).hasDerivWithinAt
    have hbound := norm_le_exp_mul_norm_of_inner_le_of_continuousOn
      (fun r hr w ↦ hω r (Ioo_subset_Icc_self hr) w) hxc hx_deriv t (right_mem_Icc.mpr hlt.le)
    simpa [x, propagator_self, ContinuousLinearMap.one_def] using hbound

/-- **One-sided norm bound for operator exponentials.** If `A : H →L[ℝ] H` satisfies
`⟪A v, v⟫ ≤ ω * ‖v‖ ^ 2` for all `v : H`, then `‖exp (t • A)‖ ≤ exp (ω * t)` for all `0 ≤ t`. -/
theorem norm_exp_smul_le_of_inner_le {A : H →L[ℝ] H} {ω t : ℝ}
    (hA : ∀ v, ⟪A v, v⟫_ℝ ≤ ω * ‖v‖ ^ 2) (ht : 0 ≤ t) :
    ‖exp (t • A)‖ ≤ Real.exp (ω * t) := by
  simpa only [propagator_const, RCLike.ofReal_real_eq_id, id_eq, sub_zero] using
    norm_propagator_le_of_inner_le ht continuousOn_const fun _ _ w ↦ hA w

end Propagator

end TauCeti
