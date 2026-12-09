/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Reparametrizing integrals of 1-forms along absolutely continuous curves

An absolutely continuous change of parameter that is monotone or antitone preserves the integral
of a 1-form along an absolutely continuous curve. Integrability on the original interval implies
integrability on the new interval. The oriented image interval records reversal of orientation.
The statements use the raw-curve integral `∫ t in a..b, ω (γ t) (deriv γ t)`.
For a `Path`, Mathlib's `curveIntegral_eq_intervalIntegral_deriv` gives this representation.
The 1-form needs only the integrability of its pairing with the original velocity.
`TauCeti.integral_oneForm_congr` records that this integral only depends on the curve on the
closed parameter interval.
`intervalIntegral.integral_oneForm_comp_lineMap` rescales an oriented parameter interval
to the unit interval when the integrand is a `1`-form paired with the ordinary derivative.
-/

public section

open MeasureTheory Set

namespace intervalIntegral

/-- Affine rescaling from the unit interval to `a..b` preserves the oriented integral of a
`1`-form paired with the ordinary derivative, even for reversed or degenerate intervals. -/
theorem integral_oneForm_comp_lineMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ω : E → E →L[ℝ] F) (γ : ℝ → E) (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, ω ((γ ∘ AffineMap.lineMap a b) t)
      (deriv (γ ∘ AffineMap.lineMap a b) t)) = ∫ t in a..b, ω (γ t) (deriv γ t) := by
  have hl (x : ℝ) : AffineMap.lineMap a b x = (b - a) * x + a := by
    rw [AffineMap.lineMap_apply_ring', mul_comm x]
  have haffine :
      γ ∘ AffineMap.lineMap a b = fun x ↦ (fun y ↦ γ (y + a)) ((b - a) * x) :=
    funext fun x ↦ congrArg γ (hl x)
  have hderiv (x : ℝ) :
      deriv (γ ∘ AffineMap.lineMap a b) x = (b - a) • deriv γ ((b - a) * x + a) := by
    rw [haffine, deriv_comp_mul_left (b - a) (fun y ↦ γ (y + a)), deriv_comp_add_const]
  simp only [hderiv, Function.comp_apply, hl, map_smul, intervalIntegral.integral_smul]
  simpa only [mul_zero, zero_add, mul_one, sub_add_cancel] using
    (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun t ↦ ω (γ t) (deriv γ t)) (b - a) a)

end intervalIntegral

namespace AbsolutelyContinuousOnInterval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E} {θ : ℝ → ℝ} {a b : ℝ}
  {ω : E → E →L[ℝ] F}

/-- The a.e. reparametrization formula for a 1-form paired with the canonical derivative. -/
private theorem ae_oneForm_comp (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b)) :
    ∀ᵐ t, t ∈ uIoc a b → ω ((γ ∘ θ) t) (deriv (γ ∘ θ) t) =
      deriv θ t • ω (γ (θ t)) (deriv γ (θ t)) := by
  have hmap : MapsTo θ (Icc a b) (uIcc (θ a) (θ b)) := by
    have horderu : MonotoneOn θ (uIcc a b) ∨ AntitoneOn θ (uIcc a b) := by
      simpa only [uIcc_of_le hab] using horder
    rw [← uIcc_of_le hab]
    exact horderu.elim MonotoneOn.mapsTo_uIcc AntitoneOn.mapsTo_uIcc
  have hd : ∀ᵐ t, t ∈ uIcc a b → deriv (γ ∘ θ) t = deriv θ t • deriv γ (θ t) := by
    rcases horder with hmono | hanti
    · exact hγ.ae_deriv_comp_of_monotoneOn hθ hab hmono hmap
    · exact hγ.ae_deriv_comp_of_antitoneOn hθ hab hanti hmap
  filter_upwards [hd] with t ht hmem
  simp only [ht (uIoc_subset_uIcc hmem), Function.comp_apply, map_smul]

/-- The integrability of a 1-form paired with an absolutely continuous curve's velocity is
preserved by monotone or antitone absolutely continuous changes of parameter. -/
theorem intervalIntegrable_oneForm_comp (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b))
    (hω : IntervalIntegrable (fun t ↦ ω (γ t) (deriv γ t)) volume (θ a) (θ b)) :
    IntervalIntegrable (fun t ↦ ω ((γ ∘ θ) t) (deriv (γ ∘ θ) t)) volume a b := by
  have hint : IntervalIntegrable (fun t ↦ deriv θ t • ω (γ (θ t)) (deriv γ (θ t))) volume a b := by
    rcases horder with hmono | hanti
    · exact hθ.intervalIntegrable_deriv_smul_comp_of_monotoneOn hab hmono hω
    · exact hθ.intervalIntegrable_deriv_smul_comp_of_antitoneOn hab hanti hω
  apply hint.congr_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hγ.ae_oneForm_comp (ω := ω) hθ hab horder] with t ht hmem
  exact (ht hmem).symm

/-- A monotone or antitone absolutely continuous change of parameter preserves the integral of
the raw integral `∫ t in a..b, ω (γ t) (deriv γ t)`, with its oriented image interval. -/
theorem integral_oneForm_comp (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b))
    (hω : IntervalIntegrable (fun t ↦ ω (γ t) (deriv γ t)) volume (θ a) (θ b)) :
    ∫ t in a..b, ω ((γ ∘ θ) t) (deriv (γ ∘ θ) t) =
      ∫ u in θ a..θ b, ω (γ u) (deriv γ u) := by
  refine Eq.trans
    (intervalIntegral.integral_congr_ae (hγ.ae_oneForm_comp (ω := ω) hθ hab horder)) ?_
  rcases horder with hmono | hanti
  · exact hθ.integral_deriv_smul_comp_of_monotoneOn hab hmono hω
  · exact hθ.integral_deriv_smul_comp_of_antitoneOn hab hanti hω

/-- The **contour integral** `∫ t in a..b, deriv γ t • f (γ t)` along an absolutely continuous
curve `γ` in `ℂ` is preserved by a monotone or antitone absolutely continuous change of parameter,
with its oriented image interval, when its integrand along `γ` is integrable. -/
theorem integral_deriv_smul_comp_reparam {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {γ : ℝ → ℂ} {f : ℂ → G} (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b))
    (hf : IntervalIntegrable (fun u ↦ deriv γ u • f (γ u)) volume (θ a) (θ b)) :
    ∫ t in a..b, deriv (γ ∘ θ) t • f ((γ ∘ θ) t) = ∫ u in θ a..θ b, deriv γ u • f (γ u) := by
  simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using
    hγ.integral_oneForm_comp (ω := fun z ↦ (ContinuousLinearMap.id ℝ ℂ).smulRight (f z)) hθ hab
      horder (by simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply])

end AbsolutelyContinuousOnInterval

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : E → E →L[ℝ] F} {c d : ℝ}

/-- The integral `∫ u in c..d, ω (f u) (deriv f u)` of a 1-form along a curve only depends on
the curve on `[[c, d]]`. -/
theorem integral_oneForm_congr {f g : ℝ → E} (h : EqOn f g (uIcc c d)) :
    ∫ u in c..d, ω (f u) (deriv f u) = ∫ u in c..d, ω (g u) (deriv g u) :=
  intervalIntegral.integral_congr_uIoo fun u hu ↦ by
    rw [h (uIoo_subset_uIcc_self hu), (h.mono uIoo_subset_uIcc_self).deriv isOpen_Ioo hu]

end TauCeti
