/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.MeasureTheory.Integral.Entropy.Duality
import TauCeti.MeasureTheory.Integral.Entropy.Exponential
import TauCeti.MeasureTheory.Integral.Entropy.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The modified logarithmic Sobolev inequality

On a finite product of probability spaces, the entropy of `exp (t f)` is bounded by a sum over
the coordinates of the mean of `exp (t f) φ (-t (f - gᵢ))`, where `φ u = exp u - u - 1` and each
`gᵢ` is any measurable function that does not depend on the `i`-th coordinate. This is the
entry point of the entropy method for functions of independent variables: bounds on the local
oscillations `f - gᵢ` turn into bounds on the entropy, and through Herbst's argument into
concentration inequalities.

## Main results

* `TauCeti.entropy_exp_le_sum_lintegral`: the modified logarithmic Sobolev inequality, with the
  right side a sum of lower integrals of nonnegative functions.
* `TauCeti.entropy_exp_le_sum_lintegral_update`: for the entropy of `exp f`, the bound in which
  `f - gᵢ` is replaced by the positive part of `f (x) - f (update x i y)` for an independent copy
  `y` of the `i`-th coordinate.
* `TauCeti.entropy_exp_le_sum_lintegral_tau`: the symmetrized modified logarithmic Sobolev
  inequality for the entropy of `exp (t f)`, with `τ (-u) = u (1 - e ^ (-u))` in place of `φ (-u)`.
  It follows from the previous bound for `t f`, since `φ (-u) ≤ τ (-u)` for `u ≥ 0`; for `t < 0`
  one first exchanges the coordinate with its copy.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.6 and Theorem 6.15.
-/

public section

open MeasureTheory MeasureTheory.Measure Real

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]

/-- **The modified logarithmic Sobolev inequality.** Let `f` be measurable on a finite product
of probability spaces with `f exp (t f)` integrable (so that `exp (t f)` is integrable too), and
let each `g i` be measurable and independent of the `i`-th coordinate. Then the entropy of
`exp (t f)` is at most `∑ i, E [exp (t f) φ (-t (f - g i))]` with `φ u = exp u - u - 1`. -/
theorem entropy_exp_le_sum_lintegral {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    {g : ι → (∀ i, α i) → ℝ} (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (Function.update x i y) = g i x) {t : ℝ}
    (hfexp : Integrable (fun x ↦ f x * exp (t * f x)) (Measure.pi P)) :
    ENNReal.ofReal (entropy (Measure.pi P) (fun x ↦ exp (t * f x))) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal (exp (t * f x) *
        (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1)) ∂(Measure.pi P) := by
  have hlog : Integrable (fun x ↦ exp (t * f x) * log (exp (t * f x))) (Measure.pi P) :=
    (hfexp.const_mul t).congr (.of_forall fun x ↦ by simp only [log_exp]; ring)
  have hm : AEStronglyMeasurable (fun x ↦ exp (t * f x)) (Measure.pi P) :=
    (by fun_prop : Measurable fun x ↦ exp (t * f x)).aestronglyMeasurable
  have hexp := hm.integrable_of_integrable_mul_log hlog
  refine (entropy_pi_le P (.of_forall fun x ↦ (exp_pos _).le) hm hlog).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  -- the integrand on the right, as a function of the point
  set h : (∀ i, α i) → ℝ := fun x ↦
    exp (t * f x) * (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1) with hh
  have hhm : Measurable h := by fun_prop
  have hh0 (x : ∀ i, α i) : 0 ≤ h x := by
    have := add_one_le_exp (-(t * (f x - g i x)))
    exact mul_nonneg (exp_pos _).le (by linarith)
  rw [← lintegral_pi_update P hhm.ennreal_ofReal i]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_memLp_pi_update P i (memLp_one_iff_integrable.2 hexp),
    ae_memLp_pi_update P i (memLp_one_iff_integrable.2 hlog)] with x h₁ h₂
  -- on the section through `x`, the variational formula with the constant `exp (t * g i x)`
  have hvar := entropy_le_integral_mul_log_sub (P i)
    (integral_nonneg_of_ae (.of_forall fun y ↦ (exp_pos _).le))
    (memLp_one_iff_integrable.1 h₁) (memLp_one_iff_integrable.1 h₂) (exp_pos (t * g i x))
  have hsec : (fun y ↦ exp (t * f (Function.update x i y)) *
      (log (exp (t * f (Function.update x i y))) - log (exp (t * g i x))) -
      (exp (t * f (Function.update x i y)) - exp (t * g i x))) =
      fun y ↦ h (Function.update x i y) := by
    funext y
    have he : exp (t * f (Function.update x i y)) *
        exp (-(t * (f (Function.update x i y) - g i x))) = exp (t * g i x) := by
      rw [← exp_add]
      ring_nf
    simp only [hh, hgi, log_exp]
    linear_combination -he
  rw [hsec] at hvar
  rw [entropyAlong_def]
  refine (ENNReal.ofReal_le_ofReal hvar).trans ?_
  by_cases hint : Integrable (fun y ↦ h (Function.update x i y)) (P i)
  · rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦ hh0 _)]
  · simp [integral_undef hint]

/-- The right side of `entropy_exp_le_sum_lintegral_update`. -/
private noncomputable def dropSum (P : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) : ℝ≥0∞ :=
  ∑ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (f x) *
    (exp (-max (f x - f (Function.update x i y)) 0) +
      max (f x - f (Function.update x i y)) 0 - 1)) ∂(P i) ∂(Measure.pi P)

private theorem entropy_exp_le_sum_lintegral_update_of_integrable {f : (∀ i, α i) → ℝ}
    (hf : Measurable f) (hfexp : Integrable (fun x ↦ f x * exp (f x)) (Measure.pi P)) :
    ENNReal.ofReal (entropy (Measure.pi P) (fun x ↦ exp (f x))) ≤ dropSum P f := by
  refine (entropy_pi_le P (.of_forall fun x ↦ (exp_pos _).le) hf.exp.aestronglyMeasurable
    (hfexp.congr (.of_forall fun x ↦ by simp only [log_exp, mul_comm]))).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  -- Average the bound for the section over the resampled coordinate.
  have : Measurable fun q : (∀ j, α j) × α i ↦ f (Function.update q.1 i q.2) :=
    hf.comp measurable_update'
  rw [← lintegral_pi_update P (Measurable.lintegral_prod_right (by
    simp only [Function.uncurry_def]
    fun_prop)) i]
  refine lintegral_mono fun x ↦ ?_
  simp only [entropyAlong_def, Function.update_idem]
  exact Measure.ofReal_entropy_exp_le_lintegral_lintegral
    (hf.comp (measurable_update x)).aemeasurable

/-- Truncating `a` and `b` from above decreases `exp a φ(-(a - b)₊)`, with
`φ(u) = exp u - u - 1`. -/
private theorem exp_min_mul_le (a b c : ℝ) :
    exp (min a c) * (exp (-max (min a c - min b c) 0) + max (min a c - min b c) 0 - 1) ≤
      exp a * (exp (-max (a - b) 0) + max (a - b) 0 - 1) := by
  have hr : 0 ≤ exp a * (exp (-max (a - b) 0) + max (a - b) 0 - 1) :=
    mul_nonneg (exp_pos _).le (by linarith [add_one_le_exp (-max (a - b) 0)])
  rcases le_total a c with hac | hca
  · rcases le_total b c with hbc | hcb
    · rw [min_eq_left hac, min_eq_left hbc]
    · rw [min_eq_left hac, min_eq_right hcb, max_eq_right (sub_nonpos.2 hac)]
      simpa using hr
  rcases le_total b c with hbc | hcb
  · rw [min_eq_right hca, min_eq_left hbc, max_eq_left (sub_nonneg.2 hbc),
      max_eq_left (sub_nonneg.2 (hbc.trans hca))]
    have h₁ : exp c * exp (-(c - b)) = exp b := by rw [← exp_add]; ring_nf
    have h₂ : exp a * exp (-(a - b)) = exp b := by rw [← exp_add]; ring_nf
    have h₃ : exp a * exp (c - a) = exp c := by rw [← exp_add]; ring_nf
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (c - a)) (exp_pos a).le,
      mul_nonneg (sub_nonneg.2 (exp_le_exp.2 hca)) (sub_nonneg.2 hbc)]
  · rw [min_eq_right hca, min_eq_right hcb]
    simpa using hr

-- The truncations of `f` have entropies at most the right side, so `f exp f` is integrable
-- unless the right side is infinite.
private theorem entropy_exp_le_sum_lintegral_update_of_measurable {f : (∀ i, α i) → ℝ}
    (hf : Measurable f) :
    ENNReal.ofReal (entropy (Measure.pi P) (fun x ↦ exp (f x))) ≤ dropSum P f := by
  by_cases hR : dropSum P f = ∞
  · exact hR ▸ le_top
  refine entropy_exp_le_sum_lintegral_update_of_integrable hf
    (integrable_mul_exp_of_entropy_exp_min_le (C := (dropSum P f).toReal) hf.aemeasurable
      (Filter.Eventually.of_forall fun n ↦ (ENNReal.ofReal_le_iff_le_toReal hR).1 ?_).frequently)
  have hmin : Measurable fun x ↦ min (f x) (n : ℝ) := hf.min measurable_const
  refine (entropy_exp_le_sum_lintegral_update_of_integrable hmin ?_).trans
    (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun x ↦ lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal (exp_min_mul_le _ _ _))
  exact integrable_mul_exp_of_ae_le hmin.aemeasurable (.of_forall fun x ↦ min_le_right _ _)

-- An average over a point and the point with one coordinate resampled depends only on the almost
-- everywhere class of the function.
private theorem lintegral_lintegral_update_congr_ae (Φ : ℝ → ℝ → ℝ≥0∞) {f g : (∀ i, α i) → ℝ}
    (hfg : f =ᵐ[Measure.pi P] g) (i : ι) :
    ∫⁻ x, ∫⁻ y, Φ (f x) (f (Function.update x i y)) ∂(P i) ∂(Measure.pi P) =
      ∫⁻ x, ∫⁻ y, Φ (g x) (g (Function.update x i y)) ∂(P i) ∂(Measure.pi P) := by
  refine lintegral_congr_ae ?_
  have hu := Measure.ae_ae_of_ae_prod
    ((measurePreserving_update_prod_pi P i).quasiMeasurePreserving.ae_eq_comp hfg)
  filter_upwards [hfg, hu] with x hx hxu
  refine lintegral_congr_ae (hxu.mono fun y hy ↦ ?_)
  simp only [Function.comp_apply] at hy
  simp only [hx, hy]

/-- **The modified logarithmic Sobolev inequality with an independent copy.** Let `f` be
almost everywhere measurable on a finite product of probability spaces. Then the entropy of
`exp f` is at most `∑ i, E [exp (f (x)) φ (-(f (x) - f (update x i y))₊)]`, where `y` is an
independent copy of the `i`-th coordinate and `φ (u) = exp u - u - 1`; each integrand is
nonnegative, and the right side may be infinite. -/
theorem entropy_exp_le_sum_lintegral_update {f : (∀ i, α i) → ℝ}
    (hf : AEMeasurable f (Measure.pi P)) :
    ENNReal.ofReal (entropy (Measure.pi P) (fun x ↦ exp (f x))) ≤
      ∑ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (f x) *
        (exp (-max (f x - f (Function.update x i y)) 0) +
          max (f x - f (Function.update x i y)) 0 - 1)) ∂(P i) ∂(Measure.pi P) := by
  rw [entropy_congr_ae _ (f := fun x ↦ exp (f x)) (g := fun x ↦ exp (hf.mk f x))
    (hf.ae_eq_mk.mono fun x hx ↦ by simp only [← hx])]
  refine (entropy_exp_le_sum_lintegral_update_of_measurable hf.measurable_mk).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ (lintegral_lintegral_update_congr_ae (fun a b ↦
      ENNReal.ofReal (exp a * (exp (-max (a - b) 0) + max (a - b) 0 - 1))) hf.ae_eq_mk i).symm)

-- With `φ (u) = exp u - u - 1` and `τ (u) = u (exp u - 1)`, one has `φ (-u) ≤ τ (-u)` for `u ≥ 0`.
private theorem exp_mul_drop_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    exp (t * a) * (exp (-max (t * a - t * b) 0) + max (t * a - t * b) 0 - 1) ≤
      exp (t * a) * (-(t * max (a - b) 0) * (exp (-(t * max (a - b) 0)) - 1)) := by
  have hmax : max (t * a - t * b) 0 = t * max (a - b) 0 := by
    rw [← mul_sub, mul_max_of_nonneg _ _ ht, mul_zero]
  rw [hmax]
  set u := t * max (a - b) 0
  have h : exp (-u) * (u + 1) ≤ exp (-u) * exp u :=
    mul_le_mul_of_nonneg_left (add_one_le_exp u) (exp_pos _).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

-- For `t ≤ 0` the same bound holds after exchanging `a` and `b` on the left.
private theorem exp_mul_drop_swap_le_of_nonpos {t : ℝ} (ht : t ≤ 0) (a b : ℝ) :
    exp (t * b) * (exp (-max (t * b - t * a) 0) + max (t * b - t * a) 0 - 1) ≤
      exp (t * a) * (-(t * max (a - b) 0) * (exp (-(t * max (a - b) 0)) - 1)) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right (sub_nonpos.2 (mul_le_mul_of_nonpos_left hab ht)),
      max_eq_right (sub_nonpos.2 hab)]
    simp
  rw [max_eq_left (sub_nonneg.2 (mul_le_mul_of_nonpos_left hba ht)),
    max_eq_left (sub_nonneg.2 hba), show -(t * b - t * a) = t * (a - b) by ring]
  have hb : exp (t * b) = exp (t * a) * exp (-(t * (a - b))) := by
    rw [← exp_add]
    ring_nf
  have hq : exp (-(t * (a - b))) * exp (t * (a - b)) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have h := mul_nonneg (exp_pos (t * a)).le
    (sub_nonneg.2 (add_one_le_exp (-(t * (a - b)))))
  rw [hb]
  linear_combination h + exp (t * a) * hq

/-- **The symmetrized modified logarithmic Sobolev inequality.** Let `f` be almost everywhere
measurable on a finite product of probability spaces. Then for every real `t` the entropy of
`exp (t f)` is at most `∑ i, E [exp (t f (x)) τ (-t (f (x) - f (update x i y))₊)]`, where `y` is an
independent copy of the `i`-th coordinate and `τ (u) = u (exp u - 1)`; each integrand is
nonnegative, and the right side may be infinite. -/
theorem entropy_exp_le_sum_lintegral_tau {f : (∀ i, α i) → ℝ}
    (hf : AEMeasurable f (Measure.pi P)) (t : ℝ) :
    ENNReal.ofReal (entropy (Measure.pi P) (fun x ↦ exp (t * f x))) ≤
      ∑ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (t * f x) *
        ((-(t * max (f x - f (Function.update x i y)) 0)) *
          (exp (-(t * max (f x - f (Function.update x i y)) 0)) - 1))) ∂(P i)
        ∂(Measure.pi P) := by
  refine (entropy_exp_le_sum_lintegral_update (hf.const_mul t)).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rcases le_total 0 t with ht | ht
  · exact lintegral_mono fun x ↦ lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal (exp_mul_drop_le_of_nonneg ht _ _)
  -- For `t ≤ 0`, exchange the `i`-th coordinate with its copy, for a measurable version of `f`.
  let Φ (a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal
    (exp (t * a) * (exp (-max (t * a - t * b) 0) + max (t * a - t * b) 0 - 1))
  let Ψ (a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal
    (exp (t * a) * (-(t * max (a - b) 0) * (exp (-(t * max (a - b) 0)) - 1)))
  change ∫⁻ x, ∫⁻ y, Φ (f x) (f (Function.update x i y)) ∂(P i) ∂(Measure.pi P) ≤
    ∫⁻ x, ∫⁻ y, Ψ (f x) (f (Function.update x i y)) ∂(P i) ∂(Measure.pi P)
  rw [lintegral_lintegral_update_congr_ae Φ hf.ae_eq_mk,
    lintegral_lintegral_update_congr_ae Ψ hf.ae_eq_mk,
    ← lintegral_lintegral_update_eval_swap P i (by
      have : Measurable fun q : (∀ j, α j) × α i ↦ hf.mk f (Function.update q.1 i q.2) :=
        hf.measurable_mk.comp measurable_update'
      have := hf.measurable_mk
      simp only [Function.uncurry_def, Φ]
      fun_prop)]
  simp only [Function.update_idem, Function.update_eq_self]
  exact lintegral_mono fun x ↦ lintegral_mono fun y ↦
    ENNReal.ofReal_le_ofReal (exp_mul_drop_swap_le_of_nonpos ht _ _)

end TauCeti
