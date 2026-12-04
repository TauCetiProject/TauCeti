/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import TauCeti.Analysis.Contour.Winding.Number.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Integral.CurveIntegral.Reparam
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed

/-!
# Winding numbers under absolutely continuous reparametrizations

Monotone or antitone absolutely continuous changes of parameter preserve the winding number of an
absolutely continuous curve with its oriented image interval, about every point, on the trace or off
it: the winding number is a principal value, which such changes of parameter preserve
(`AbsolutelyContinuousOnInterval.cauchyPVAt_comp`). Increasing parameters onto a given interval
preserve the winding number; decreasing parameters onto that interval negate it, where the principal
value exists. Constant pieces and unbounded speeds are allowed. In particular, passing from an
absolutely continuous curve to its arclength parametrization `naturalParameterization γ (Icc a b) a`
preserves its winding number.
-/

public section

open MeasureTheory Set

namespace TauCeti.Contour

/-- An absolutely continuous monotone or antitone change of parameter preserves the winding number
about every point, on the trace or off it, when the image interval carries its induced
orientation. -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_comp
    {γ : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ} {z : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b)) :
    windingNumber (γ ∘ θ) a b z = windingNumber γ (θ a) (θ b) z := by
  -- Off the `ε`-ball about `z` the winding integrand is at most `‖γ'‖ / ε`, so it is integrable.
  rw [windingNumber_eq_cauchyPVAt, windingNumber_eq_cauchyPVAt,
    hγ.cauchyPVAt_comp hθ hab horder (eventually_mem_nhdsWithin.mono fun _ hε ↦
      intervalIntegrable_inv_sub_truncated hγ.intervalIntegrable_deriv_of_finiteDimensional hε)]

/-- An increasing absolutely continuous parameter onto the original interval preserves the
winding number of an absolutely continuous curve about every point. -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_comp_of_monotoneOn
    {γ : ℝ → ℂ} {θ : ℝ → ℝ} {a b c d : ℝ} {z : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ c d)
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (hmono : MonotoneOn θ (Icc a b)) (ha : θ a = c) (hb : θ b = d) :
    windingNumber (γ ∘ θ) a b z = windingNumber γ c d z := by
  subst ha hb
  exact hγ.windingNumber_comp hθ hab (Or.inl hmono)

/-- A decreasing absolutely continuous parameter onto the original interval negates the winding
number of an absolutely continuous curve about every point where its principal value exists, in
particular about every point off its trace
(`AbsolutelyContinuousOnInterval.cauchyPVExistsAt_inv_sub_of_mem_uIcc`). -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_comp_of_antitoneOn
    {γ : ℝ → ℂ} {θ : ℝ → ℝ} {a b c d : ℝ} {z : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ c d)
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (hanti : AntitoneOn θ (Icc a b)) (ha : θ a = d) (hb : θ b = c)
    (hpv : CauchyPVExistsAt γ c d (fun w ↦ (w - z)⁻¹) z) :
    windingNumber (γ ∘ θ) a b z = -windingNumber γ c d z := by
  subst ha hb
  exact (hγ.symm.windingNumber_comp hθ hab (Or.inr hanti)).trans (windingNumber_symm hpv)

/-- Affine normalization to the unit interval preserves the winding number about every point,
with the original interval orientation, including constant intervals. -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_comp_lineMap
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    Contour.windingNumber (γ ∘ AffineMap.lineMap a b) 0 1 z =
      Contour.windingNumber γ a b z := by
  have ho : MonotoneOn (AffineMap.lineMap a b) (Icc (0 : ℝ) 1) ∨
      AntitoneOn (AffineMap.lineMap a b) (Icc (0 : ℝ) 1) :=
    (le_total a b).imp
      (fun h ↦ (AffineMap.lineMap_mono h).monotoneOn _)
      (fun h ↦ (AffineMap.lineMap_anti h).antitoneOn _)
  have hγ' : AbsolutelyContinuousOnInterval γ
      (AffineMap.lineMap a b (0 : ℝ)) (AffineMap.lineMap a b (1 : ℝ)) := by
    simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using hγ
  simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    AbsolutelyContinuousOnInterval.windingNumber_comp hγ'
      ((lipschitzWith_lineMap a b).lipschitzOnWith.absolutelyContinuousOnInterval)
      zero_le_one ho

/-- For an absolutely continuous curve on `[a, b]` (`a ≤ b`), the winding number about every point
of its arclength parametrization `naturalParameterization γ (Icc a b) a` on
`[0, (eVariationOn γ (Icc a b)).toReal]` agrees with `windingNumber γ a b`. -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_naturalParameterization
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hab : a ≤ b) :
    windingNumber (naturalParameterization γ (Icc a b) a) 0
        (eVariationOn γ (Icc a b)).toReal z = windingNumber γ a b z := by
  have hBV : BoundedVariationOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.boundedVariationOn
  have hcont : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn
  set θ := variationOnFromTo γ (Icc a b) a
  set η := naturalParameterization γ (Icc a b) a
  set L := (eVariationOn γ (Icc a b)).toReal
  have hθa : θ a = 0 := variationOnFromTo.self _ _ _
  have hθb : θ b = L := by simp only [θ, L, variationOnFromTo.eq_of_le _ _ hab, inter_self]
  have hθ : AbsolutelyContinuousOnInterval θ a b := by
    simpa only [θ, uIcc_of_le hab] using hγ.absolutelyContinuousOnInterval_variationOnFromTo
  have hθm : MonotoneOn θ (Icc a b) :=
    variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn (left_mem_Icc.mpr hab)
  have hfactor : EqOn (η ∘ θ) γ (Icc a b) := fun t ht ↦
    hBV.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr hab) ht
  have hη : AbsolutelyContinuousOnInterval η 0 L :=
    hBV.absolutelyContinuousOnInterval_naturalParameterization hcont hab
  rw [← windingNumber_congr_curve (fun t ht ↦ hfactor (Ioo_subset_Icc_self (uIoo_of_le hab ▸ ht))),
    hη.windingNumber_comp_of_monotoneOn hθ hab hθm hθa hθb]

end TauCeti.Contour
