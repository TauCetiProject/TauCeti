/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WeylFractionalIntegral.ComplexOrder
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The quadratic Weyl integral

The right quadratic fractional integral `I^α_{-,2}` acts on radial profiles. Squaring the
radius converts its measure `2r dr` into Lebesgue measure. Consequently the ordinary Weyl
integral of `f ∘ Real.sqrt` computes it, including at the origin. This is the form needed
for radial Radon transforms and, at order one half, the Euclidean Abel transform.

* `TauCeti.weylIntegralSq_eq_weylIntegral_comp_sqrt` and
  `TauCeti.integrableOn_weylIntegrandSq_iff` transport values and absolute convergence.
* `TauCeti.weylIntegralSq_weylIntegralSq` gives the semigroup law wherever the integral of
  the combined order converges absolutely.
* `TauCeti.ae_integrableOn_weylIntegrandSq` gives almost-everywhere convergence under a
  weighted tail condition.

## References

* B. Rubin, *Introduction to Radon Transforms*, 2nd ed., (2.6.9)–(2.6.12), Lemma 2.41.
* B. Braams, lean-SFIT, revision `33d8c89`, `SFIT/FractionalIntegral/Basic/ErdelyiKober.lean`
  and `SFIT/FractionalIntegral/ErdelyiKober.lean` (definition and substitution statement
  references). The proofs here use Mathlib's power substitution and `TauCeti.weylIntegral`.
-/

public section

noncomputable section

open MeasureTheory Set Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The right quadratic Weyl integral of order `α`, intended for `0 < α.re` and `0 ≤ t`.
Like the ordinary Weyl integral, it takes value zero at divergent integrals. -/
def weylIntegralSq (α : ℂ) (f : ℝ → E) (t : ℝ) : E :=
  (2 / Gamma α) • ∫ r in Ioi t, (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r

/-- The defining integral in the radial variable. -/
theorem weylIntegralSq_def (α : ℂ) (f : ℝ → E) (t : ℝ) :
    weylIntegralSq α f t =
      (2 / Gamma α) • ∫ r in Ioi t, (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r :=
  (rfl)

/-- Only values of the profile almost everywhere beyond the radius matter. -/
theorem weylIntegralSq_congr_ae {f g : ℝ → E} {t : ℝ}
    (h : f =ᵐ[volume.restrict (Ioi t)] g) (α : ℂ) :
    weylIntegralSq α f t = weylIntegralSq α g t := by
  rw [weylIntegralSq_def, weylIntegralSq_def]
  congr 1
  exact integral_congr_ae (h.mono fun _ he ↦ by simp only [he])

/-- Profiles that agree beyond the radius give the same quadratic Weyl integral. -/
theorem weylIntegralSq_congr {f g : ℝ → E} {t : ℝ} (h : EqOn f g (Ioi t)) (α : ℂ) :
    weylIntegralSq α f t = weylIntegralSq α g t :=
  weylIntegralSq_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi h) α

@[simp]
theorem weylIntegralSq_zero_left (f : ℝ → E) (t : ℝ) : weylIntegralSq 0 f t = 0 := by
  simp [weylIntegralSq_def]

@[simp]
theorem weylIntegralSq_zero (α : ℂ) (t : ℝ) : weylIntegralSq α (0 : ℝ → E) t = 0 := by
  simp [weylIntegralSq_def]

/-- `I^α_{-,2}` commutes with multiplication by a complex scalar. -/
@[simp]
theorem weylIntegralSq_const_smul (α c : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegralSq α (c • f) x = c • weylIntegralSq α f x := by
  simp only [weylIntegralSq_def, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- `I^α_{-,2}` commutes with negation. -/
@[simp]
theorem weylIntegralSq_neg (α : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegralSq α (-f) x = -weylIntegralSq α f x := by
  simp [weylIntegralSq_def, integral_neg]

/-- `I^α_{-,2}` is additive on functions for which both defining integrals converge. -/
theorem weylIntegralSq_add {f g : ℝ → E} {α : ℂ} {x : ℝ}
    (hf : IntegrableOn (fun r ↦ (((r ^ 2 - x ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r) (Ioi x))
    (hg : IntegrableOn (fun r ↦ (((r ^ 2 - x ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • g r) (Ioi x)) :
    weylIntegralSq α (f + g) x = weylIntegralSq α f x + weylIntegralSq α g x := by
  simp only [weylIntegralSq_def, Pi.add_apply, smul_add, integral_add hf hg]

/-- `I^α_{-,2}` is additive on functions for which both defining integrals converge, so it commutes
with subtraction on them. -/
theorem weylIntegralSq_sub {f g : ℝ → E} {α : ℂ} {x : ℝ}
    (hf : IntegrableOn (fun r ↦ (((r ^ 2 - x ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r) (Ioi x))
    (hg : IntegrableOn (fun r ↦ (((r ^ 2 - x ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • g r) (Ioi x)) :
    weylIntegralSq α (f - g) x = weylIntegralSq α f x - weylIntegralSq α g x := by
  simp only [weylIntegralSq_def, Pi.sub_apply, smul_sub, integral_sub hf hg]

/-- At order one the quadratic Weyl integral is twice the radial tail integral. -/
theorem weylIntegralSq_one (f : ℝ → E) (t : ℝ) :
    weylIntegralSq 1 f t = (2 : ℝ) • ∫ r in Ioi t, r • f r := by
  simp [weylIntegralSq_def, coe_smul, two_smul]

private theorem radial_smul (α : ℂ) (f : ℝ → E) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r • (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) • f (Real.sqrt (r ^ 2))) =
      (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r := by
  rw [Real.sqrt_sq hr, mul_smul, coe_smul, smul_comm]

/-- Squaring the radius turns the quadratic integral into an ordinary Weyl integral. -/
theorem weylIntegralSq_eq_weylIntegral_comp_sqrt (α : ℂ) (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    weylIntegralSq α f t = weylIntegral α (fun u ↦ f (Real.sqrt u)) (t ^ 2) := by
  rw [weylIntegralSq_def, weylIntegral_eq_integral_Ioi,
    ← integral_comp_rpow_Ioi_of_pos' (two_pos : (0 : ℝ) < 2) (sq_nonneg t)]
  have hs : (t ^ 2) ^ (2 : ℝ)⁻¹ = t := by
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht]
  rw [hs, div_eq_inv_mul, mul_smul, ← integral_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_smul (2 : ℝ),
    radial_smul α f t (ht.trans hr.le)]
  simp only [two_smul]

/-- Absolute convergence of the quadratic integral is equivalent to that of the ordinary
Weyl integral of the square-root pullback at the squared radius. -/
theorem integrableOn_weylIntegrandSq_iff {α : ℂ} {f : ℝ → E} {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun r ↦ (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r) (Ioi t) ↔
      IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (α - 1) • f (Real.sqrt (t ^ 2 + s))) (Ioi 0) := by
  rw [integrableOn_weylIntegrand_iff (f := fun u ↦ f (Real.sqrt u)),
    ← integrableOn_Ioi_comp_sq_iff _ ht]
  exact integrableOn_congr_fun (fun r hr ↦ (radial_smul α f t (ht.trans hr.le)).symm)
    measurableSet_Ioi

/-- The quadratic Weyl semigroup law at any radius where the combined kernel is
absolutely integrable. No separate measurability assumption on the profile is needed. -/
theorem weylIntegralSq_weylIntegralSq {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → E}
    (hf : IntegrableOn (fun r ↦
      (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α + β - 1) * (r : ℂ)) • f r) (Ioi t)) :
    weylIntegralSq α (weylIntegralSq β f) t = weylIntegralSq (α + β) f t := by
  have hi := (integrableOn_weylIntegrandSq_iff (α := α + β) (f := f) ht).1 hf
  let g := fun u ↦ f (Real.sqrt u)
  rw [weylIntegralSq_eq_weylIntegral_comp_sqrt α _ ht,
    weylIntegralSq_eq_weylIntegral_comp_sqrt (α + β) _ ht]
  refine Eq.trans (weylIntegral_congr (g := weylIntegral β g) ?_ α)
    (weylIntegral_weylIntegral hα hβ hi)
  intro u hu
  dsimp only [g]
  rw [weylIntegralSq_eq_weylIntegral_comp_sqrt β _ (Real.sqrt_nonneg _),
    Real.sq_sqrt ((sq_nonneg t).trans hu.le)]

/-- Absolute convergence almost everywhere on a nonnegative ray under the radial
Weyl tail condition. The weight is `r (r²)^(Re α - 1)`. -/
theorem ae_integrableOn_weylIntegrandSq {α : ℂ} (hα : 0 < α.re) {a : ℝ} (ha : 0 ≤ a)
    {f : ℝ → E} (hf : IntegrableOn (fun r ↦ (r * (r ^ 2) ^ (α.re - 1)) • f r) (Ioi a)) :
    ∀ᵐ t ∂volume.restrict (Ioi a),
      IntegrableOn (fun r ↦ (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r) (Ioi t) := by
  have hi : IntegrableOn (fun u ↦ u ^ (α.re - 1) • f (Real.sqrt u)) (Ioi (a ^ 2)) := by
    rw [← integrableOn_Ioi_comp_sq_iff _ ha]
    refine hf.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    simp only [Real.sqrt_sq (ha.trans hr.le), mul_smul]
  have hw := ae_integrableOn_weylIntegrand (f := fun u ↦ f (Real.sqrt u)) hα (sq_nonneg a) hi
  have hg : DifferentiableOn ℝ Real.sqrt (Ioi (a ^ 2)) :=
    fun _ hu ↦ (Real.hasDerivAt_sqrt ((sq_nonneg a).trans_lt hu).ne').differentiableAt
      |>.differentiableWithinAt
  have hmaps : MapsTo (fun r ↦ r ^ 2) (Ioi a) (Ioi (a ^ 2)) :=
    fun _ hr ↦ pow_lt_pow_left₀ hr ha two_ne_zero
  have hp := ae_restrict_comp_of_leftInvOn volume measurableSet_Ioi.nullMeasurableSet hg hmaps
    (fun _ hr ↦ Real.sqrt_sq (ha.trans hr.le)) hw
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioi] with t ht hat
  exact (integrableOn_weylIntegrandSq_iff (α := α) (f := f) (ha.trans hat.le)).2 ht

/-- A Gaussian profile is an eigenfunction of the quadratic integral. -/
theorem weylIntegralSq_cexp_neg_mul_sq {α b : ℂ} (hα : 0 < α.re) (hb : 0 < b.re)
    {t : ℝ} (ht : 0 ≤ t) :
    weylIntegralSq α (fun r ↦ exp (-(b * (r : ℂ) ^ 2))) t =
      b ^ (-α) * exp (-(b * (t : ℂ) ^ 2)) := by
  rw [weylIntegralSq_eq_weylIntegral_comp_sqrt α _ ht, ← ofReal_pow,
    ← weylIntegral_cexp_neg_mul hα hb]
  refine weylIntegral_congr (fun u hu ↦ ?_) α
  rw [← ofReal_pow, Real.sq_sqrt ((sq_nonneg t).trans hu.le)]

end TauCeti
