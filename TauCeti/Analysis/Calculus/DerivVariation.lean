/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# The derivative and the variation of a function on an interval

For every function `f : ℝ → E` into a real normed space and all `a, b`, the integral of the norm
of its derivative over `[a, b]` is at most its variation there,
`∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ eVariationOn f (Icc a b)`. Here `deriv f x` is Mathlib's, with
the value `0` where `f` is not differentiable, which only lowers the integrand. The proof
compares `f` with its variation function `V`, which is monotone: at almost every point the
metric speed of `f` is at most `V'`, and the integral of the derivative of a monotone function
over `[a, b]` is at most its increment.

Tonelli's characterization of absolute continuity is the case of equality: a function of bounded
variation on `[a, b]`, with values in a finite-dimensional real normed space, is absolutely
continuous on `[a, b]` exactly when `eVariationOn f (Icc a b) = ∫⁻ x in Icc a b, ‖deriv f x‖ₑ`.
The forward direction is `AbsolutelyContinuousOnInterval.eVariationOn_eq_lintegral_enorm_deriv`.
Conversely, the inequality on the three pieces `[a, s]`, `[s, u]`, `[u, b]` and additivity force
equality on each piece, so `‖f u - f s‖` is at most the integral of `‖f'‖` over `[s, u]`.

## Main results

* `MonotoneOn.lintegral_enorm_deriv_le`: for `f` monotone on `[a, b]`,
  `∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ f b - f a`.
* `TauCeti.lintegral_enorm_deriv_le_eVariationOn`: the integral of `‖f'‖` over `[a, b]` is at
  most the variation of `f` on `[a, b]`.
* `TauCeti.eVariationOn_Icc_eq_lintegral_of_eq`: equality of the finite variation and the
  integral of `‖f'‖` on `[a, b]` passes to every subinterval.
* `TauCeti.absolutelyContinuousOnInterval_iff_eVariationOn_eq_lintegral`: Tonelli's
  characterization of absolute continuity.

## References

* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., AMS Graduate Studies in Mathematics 181
  (2017), Corollary 2.31, p. 42, and Theorem 3.25, p. 80.
* J. J. Benedetto and W. Czaja, *Integration and Modern Analysis*, Birkhäuser (2009),
  Theorem 4.5.6(a), p. 192.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- The integral of the derivative of a function monotone on `[a, b]` is at most its increment:
`∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ f b - f a`. For `b < a` both sides are `0`. -/
theorem MonotoneOn.lintegral_enorm_deriv_le {f : ℝ → ℝ} {a b : ℝ} (hf : MonotoneOn f (Icc a b)) :
    ∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ ENNReal.ofReal (f b - f a) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  have hf' : MonotoneOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  -- The derivative is nonnegative inside `(a, b)`, hence almost everywhere on `[a, b]`.
  have hnonneg : ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ deriv f x := by
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hf.derivWithin_nonneg
  have hint : IntegrableOn (deriv f) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hf'.intervalIntegrable_deriv
  have hle : ∫ x in a..b, deriv f x ≤ f b - f a := by
    have h := hf'.intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.2 (hf (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab))] at h
    exact h.2
  calc ∫⁻ x in Icc a b, ‖deriv f x‖ₑ = ∫⁻ x in Icc a b, ENNReal.ofReal (deriv f x) :=
        lintegral_congr_ae (hnonneg.mono fun x hx ↦ Real.eNorm_eq_ofReal hx)
    _ = ENNReal.ofReal (∫ x in a..b, deriv f x) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, intervalIntegral.integral_of_le hab,
          integral_Icc_eq_integral_Ioc]
    _ ≤ ENNReal.ofReal (f b - f a) := ENNReal.ofReal_le_ofReal hle

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The integral of the derivative is at most the variation.** For every function `f` into a
real normed space and all `a, b`, `∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ eVariationOn f (Icc a b)`. -/
theorem lintegral_enorm_deriv_le_eVariationOn (f : ℝ → E) (a b : ℝ) :
    ∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ eVariationOn f (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  rcases eq_top_or_lt_top (eVariationOn f (Icc a b)) with htop | hlt
  · exact htop ▸ le_top
  have hf : BoundedVariationOn f (uIcc a b) := by rw [uIcc_of_le hab]; exact hlt.ne
  set V := variationOnFromTo f (uIcc a b) a
  have hV : MonotoneOn V (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact variationOnFromTo.monotoneOn hf.locallyBoundedVariationOn left_mem_uIcc
  -- Almost everywhere on `[a, b]` the speed of `f` is at most the derivative of `V`.
  have hae : ∀ᵐ x ∂volume.restrict (Icc a b), ‖deriv f x‖ₑ ≤ ‖deriv V x‖ₑ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hf.ae_metricDerivative_le_enorm_deriv_variationOnFromTo] with x hx hmem
    by_cases hd : DifferentiableAt ℝ f x
    · rw [← hd.hasDerivAt.metricDerivative_eq]
      exact hx (by rwa [uIcc_of_le hab])
    · rw [deriv_zero_of_not_differentiableAt hd, eNorm_zero]
      exact zero_le
  have hVab : V b - V a = (eVariationOn f (Icc a b)).toReal := by
    dsimp only [V]
    rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ hab, uIcc_of_le hab,
      inter_self]
  calc ∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ ∫⁻ x in Icc a b, ‖deriv V x‖ₑ := lintegral_mono_ae hae
    _ ≤ ENNReal.ofReal (V b - V a) := hV.lintegral_enorm_deriv_le
    _ = eVariationOn f (Icc a b) := by rw [hVab, ENNReal.ofReal_toReal hlt.ne]

/-- **Equality passes to subintervals.** If the variation of `f` on `[a, b]` is finite and equals
the integral of `‖f'‖` there, then the same equality holds on every `[s, u]` with `a ≤ s` and
`u ≤ b`. -/
theorem eVariationOn_Icc_eq_lintegral_of_eq {f : ℝ → E} {a b s u : ℝ}
    (hfin : eVariationOn f (Icc a b) ≠ ∞)
    (h : eVariationOn f (Icc a b) = ∫⁻ x in Icc a b, ‖deriv f x‖ₑ) (has : a ≤ s) (hub : u ≤ b) :
    eVariationOn f (Icc s u) = ∫⁻ x in Icc s u, ‖deriv f x‖ₑ := by
  rcases lt_or_ge u s with hus | hsu
  · simp [Icc_eq_empty_of_lt hus]
  -- Both sides are additive over `[a, s]`, `[s, u]`, `[u, b]`, and each piece of the integral is
  -- at most the corresponding piece of the variation.
  have hvar {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
      eVariationOn f (Icc x y) + eVariationOn f (Icc y z) = eVariationOn f (Icc x z) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc f hxy hyz (mem_univ y)
  have hint {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
      (∫⁻ t in Icc x y, ‖deriv f t‖ₑ) + ∫⁻ t in Icc y z, ‖deriv f t‖ₑ =
        ∫⁻ t in Icc x z, ‖deriv f t‖ₑ := by
    simp only [← restrict_Ioc_eq_restrict_Icc]
    rw [← Ioc_union_Ioc_eq_Ioc hxy hyz,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have hle (x y : ℝ) := lintegral_enorm_deriv_le_eVariationOn f x y
  have hne {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) : eVariationOn f (Icc x y) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (eVariationOn.mono f (Icc_subset_Icc hx hy))
  refine le_antisymm ?_ (hle s u)
  have hsum := h
  rw [← hvar has (hsu.trans hub), ← hvar hsu hub, ← hint has (hsu.trans hub), ← hint hsu hub]
    at hsum
  refine (ENNReal.add_le_add_iff_left (hne le_rfl (hsu.trans hub))).1 <|
    (ENNReal.add_le_add_iff_right (hne (has.trans hsu) le_rfl)).1 ?_
  calc eVariationOn f (Icc a s) + eVariationOn f (Icc s u) + eVariationOn f (Icc u b)
      = (∫⁻ t in Icc a s, ‖deriv f t‖ₑ) + (∫⁻ t in Icc s u, ‖deriv f t‖ₑ) +
          ∫⁻ t in Icc u b, ‖deriv f t‖ₑ := by rw [add_assoc, add_assoc]; exact hsum
    _ ≤ eVariationOn f (Icc a s) + (∫⁻ t in Icc s u, ‖deriv f t‖ₑ) + eVariationOn f (Icc u b) :=
        add_le_add (add_le_add_left (hle a s) _) (hle u b)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Tonelli's characterization of absolute continuity.** A function of bounded variation on
`[a, b]`, `a ≤ b`, with values in a finite-dimensional real normed space, is absolutely continuous
on `[a, b]` exactly when its variation there equals the integral of the norm of its
derivative. -/
theorem absolutelyContinuousOnInterval_iff_eVariationOn_eq_lintegral {f : ℝ → F} {a b : ℝ}
    (hab : a ≤ b) (hf : BoundedVariationOn f (Icc a b)) :
    AbsolutelyContinuousOnInterval f a b ↔
      eVariationOn f (Icc a b) = ∫⁻ x in Icc a b, ‖deriv f x‖ₑ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← uIcc_of_le hab, h.eVariationOn_eq_lintegral_enorm_deriv, uIoc_of_le hab,
      restrict_Ioc_eq_restrict_Icc, uIcc_of_le hab]
  refine absolutelyContinuousOnInterval_of_edist_le_lintegral
    (m := fun x ↦ ‖deriv f x‖ₑ) ?_ fun s hs u hu ↦ ?_
  · rw [uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc, ← h]
    exact hf
  -- On `[s, u]` the distance is at most the variation, which equals the integral.
  wlog hsu : s ≤ u generalizing s u
  · rw [edist_comm, uIoc_comm]
    exact this u hu s hs (le_of_not_ge hsu)
  rw [uIcc_of_le hab] at hs hu
  rw [uIoc_of_le hsu, restrict_Ioc_eq_restrict_Icc,
    ← eVariationOn_Icc_eq_lintegral_of_eq hf h hs.1 hu.2]
  exact eVariationOn.edist_le f (left_mem_Icc.2 hsu) (right_mem_Icc.2 hsu)

end TauCeti
