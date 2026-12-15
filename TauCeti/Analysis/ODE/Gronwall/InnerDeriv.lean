/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A norm bound from the radial part of the derivative

Let `f` be a curve in a real inner product space, continuous on `[a, b]` with right derivative
`f'` on `(a, b)`. If the radial part of the derivative is controlled by a rate `g`,
`⟪f' x, f x⟫ ≤ g x ‖f x‖`, then

`‖f b‖ ≤ ‖f a‖ + ∫ₐᵇ g`

(`TauCeti.enorm_le_enorm_add_lintegral_of_inner_deriv_right_le`). Formally
`d/dx ‖f‖ = ⟪f', f⟫ / ‖f‖ ≤ g` where `f ≠ 0`; only the component of `f'` along `f` enters, so
nothing is assumed of the tangential part of `f'`. This is the step of the energy method that
turns `d/dt ‖θ‖² ≤ 2 ‖η‖ ‖θ‖` for the error `θ` of an evolution equation with defect `η` into
`‖θ t‖ ≤ ‖θ 0‖ + ∫₀ᵗ ‖η‖`, with no square root of an integral, and the integrated form of the
inequality is Ou-Iang's sharp bound `TauCeti.sq_add_le_add_integral_sq_of_sq_add_le`.

Applied through a norming functional, it bounds the increment of a curve in a real seminormed
space by the integral of the norm of its derivative, `‖φ b - φ a‖ ≤ ∫ₐᵇ ‖φ'‖`
(`TauCeti.enorm_sub_le_lintegral_of_hasDerivWithinAt`).

The statement is in `ℝ≥0∞` with a lower Lebesgue integral, so `g` need be neither measurable nor
integrable: the bound is trivial when the integral is infinite.

## Proof route

For `ε > 0`, `F = √(‖f‖² + ε²)` has right derivative `F' = ⟪f', f⟫ / F ≤ g`
(`TauCeti.hasDerivWithinAt_sqrt_norm_sq_add_sq`). The right derivative
`x ↦ derivWithin F (Ici x) x` is measurable (`measurable_derivWithin_Ici`), so its positive part
is an integrable majorant of `F'` whose integral is at most `∫⁻ g`, and
`sub_le_integral_of_hasDeriv_right_of_le` gives `F b - F a ≤ ∫⁻ g`. Then `‖f b‖ ≤ F b` and
`F a ≤ ‖f a‖ + ε`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  the proof of Theorem 1.2, pp. 8–9, for the argument with `ε = 0`.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For `ε ≠ 0`, the regularized norm `√(‖f‖² + ε²)` of a curve `f` with derivative `f'` within
`s` at `x` has derivative `⟪f', f x⟫ / √(‖f x‖² + ε²)` there. Unlike `‖f‖`, it is differentiable
also where `f` vanishes. -/
theorem hasDerivWithinAt_sqrt_norm_sq_add_sq {f : ℝ → H} {f' : H} {s : Set ℝ} {x ε : ℝ}
    (hε : ε ≠ 0) (hf : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun y ↦ √(‖f y‖ ^ 2 + ε ^ 2))
      (⟪f', f x⟫_ℝ / √(‖f x‖ ^ 2 + ε ^ 2)) s x := by
  have h := (hf.norm_sq.add_const (ε ^ 2)).sqrt (by positivity)
  convert h using 1
  rw [real_inner_comm]
  field_simp

/-- The case `ε > 0` of `enorm_le_enorm_add_lintegral_of_inner_deriv_right_le`, for the
regularized norm and a finite integral. -/
private theorem sqrt_norm_sq_add_sq_le {f f' : ℝ → H} {g : ℝ → ℝ≥0∞} {a b ε : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg : ∀ x ∈ Ioo a b, ENNReal.ofReal ⟪f' x, f x⟫_ℝ ≤ g x * ‖f x‖ₑ)
    (hfin : ∫⁻ x in Icc a b, g x ≠ ∞) :
    √(‖f b‖ ^ 2 + ε ^ 2) - √(‖f a‖ ^ 2 + ε ^ 2) ≤ (∫⁻ x in Icc a b, g x).toReal := by
  set F : ℝ → ℝ := fun y ↦ √(‖f y‖ ^ 2 + ε ^ 2)
  have hFpos (y : ℝ) : 0 < F y := Real.sqrt_pos.2 (by positivity)
  have hF' (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivWithinAt F (⟪f' x, f x⟫_ℝ / F x) (Ioi x) x :=
    hasDerivWithinAt_sqrt_norm_sq_add_sq hε.ne' (hf' x hx)
  -- The right derivative of `F`, a measurable function of `x`.
  set D : ℝ → ℝ := fun x ↦ derivWithin F (Ici x) x
  have hD (x : ℝ) (hx : x ∈ Ioo a b) : D x = ⟪f' x, f x⟫_ℝ / F x :=
    ((hasDerivWithinAt_Ioi_iff_Ici.1 (hF' x hx)).derivWithin (uniqueDiffWithinAt_Ici x))
  -- Its positive part is dominated by `g`.
  have hDg (x : ℝ) (hx : x ∈ Ioo a b) : ENNReal.ofReal (max (D x) 0) ≤ g x := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, hD x hx,
      ENNReal.ofReal_div_of_pos (hFpos x)]
    refine ENNReal.div_le_of_le_mul ((hg x hx).trans (mul_le_mul_right ?_ _))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)))
  have hle : ∫⁻ x in Icc a b, ENNReal.ofReal (max (D x) 0) ≤ ∫⁻ x in Icc a b, g x := by
    rw [setLIntegral_congr Ioo_ae_eq_Icc.symm, setLIntegral_congr Ioo_ae_eq_Icc.symm]
    exact setLIntegral_mono' measurableSet_Ioo hDg
  have hint : IntegrableOn (fun x ↦ max (D x) 0) (Icc a b) :=
    ⟨((measurable_derivWithin_Ici F).max measurable_const).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ le_max_right _ _)).2
        (hle.trans_lt hfin.lt_top)⟩
  have hFcont : ContinuousOn F (Icc a b) :=
    ((hf.norm.pow 2).add continuousOn_const).sqrt
  calc F b - F a ≤ ∫ x in a..b, max (D x) 0 :=
        intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hFcont
          (fun x hx ↦ (hD x hx).symm ▸ hF' x hx) hint fun x _ ↦ le_max_left _ _
    _ = (∫⁻ x in Icc a b, ENNReal.ofReal (max (D x) 0)).toReal := by
        rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_right _ _),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ le_max_right _ _)]
    _ ≤ (∫⁻ x in Icc a b, g x).toReal := ENNReal.toReal_mono hfin hle

/-- **Norm bound from the radial part of the derivative.** If `f` is continuous on `[a, b]`, has
right derivative `f'` on `(a, b)`, and `⟪f' x, f x⟫ ≤ g x ‖f x‖` there, then
`‖f b‖ ≤ ‖f a‖ + ∫ₐᵇ g`. The rate `g` need not be measurable. -/
theorem enorm_le_enorm_add_lintegral_of_inner_deriv_right_le {f f' : ℝ → H} {g : ℝ → ℝ≥0∞}
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg : ∀ x ∈ Ioo a b, ENNReal.ofReal ⟪f' x, f x⟫_ℝ ≤ g x * ‖f x‖ₑ) :
    ‖f b‖ₑ ≤ ‖f a‖ₑ + ∫⁻ x in Icc a b, g x := by
  by_cases hfin : ∫⁻ x in Icc a b, g x = ∞
  · simp [hfin]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have h := sqrt_norm_sq_add_sq_le hab hε hf hf' hg hfin
  have hb : ‖f b‖ ≤ √(‖f b‖ ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  have ha : √(‖f a‖ ^ 2 + ε ^ 2) ≤ ‖f a‖ + ε :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (f a)]⟩
  linarith

/-- The increment of a curve in a real seminormed space, continuous on `[a, b]` with right
derivative `φ'` on `(a, b)`, is bounded by `∫⁻_{[a, b]} ‖φ'‖`. -/
theorem enorm_sub_le_lintegral_of_hasDerivWithinAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {φ φ' : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt φ (φ' x) (Ioi x) x) :
    ‖φ b - φ a‖ₑ ≤ ∫⁻ x in Icc a b, ‖φ' x‖ₑ := by
  -- Test the increment with a functional `g` of norm at most `1` that attains its norm.
  obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' ℝ (φ b - φ a)
  have h := enorm_le_enorm_add_lintegral_of_inner_deriv_right_le
    (f := fun x ↦ g (φ x) - g (φ a)) (f' := fun x ↦ g (φ' x)) (g := fun x ↦ ‖φ' x‖ₑ) hab
    ((g.continuous.comp_continuousOn hc).sub continuousOn_const)
    (fun x hx ↦ by
      -- The chain rule for the continuous linear map `g`, valid in a seminormed space.
      have h' : HasDerivWithinAt (fun y ↦ g (φ y)) (g (φ' x)) (Ioi x) x := by
        have e : g.comp (ContinuousLinearMap.toSpanSingleton ℝ (φ' x)) =
            ContinuousLinearMap.toSpanSingleton ℝ (g (φ' x)) :=
          ContinuousLinearMap.ext_ring (by simp)
        have h := g.comp_hasFDerivWithinAt (hd x hx).hasFDerivWithinAt
        rw [e] at h
        exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 h
      exact h'.sub_const _)
    (fun x _ ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((real_inner_le_norm _ _).trans ?_)
      gcongr
      exact (g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg))
  have hgv' : g (φ b) - g (φ a) = ‖φ b - φ a‖ := by
    rw [← map_sub, hgv, RCLike.ofReal_real_eq_id, id]
  simpa [hgv'] using h

end TauCeti
