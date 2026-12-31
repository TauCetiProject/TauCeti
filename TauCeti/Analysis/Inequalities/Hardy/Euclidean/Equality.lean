/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.SegmentIncrement.Monotone
import TauCeti.Analysis.Inequalities.Hardy.Reverse
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.Trim
import TauCeti.Topology.Algebra.Module.FiniteDimension.Cocompact

/-!
# Equality in Hardy's inequality at the exponent one

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure.
At `p = 1` Hardy's inequality with power weights (`TauCeti.hardy_fderiv_rpow_weight_le`) reads

`∫ ‖u‖ ‖x‖^(s - 1) ≤ |n + s - 1|⁻¹ ∫ ‖Du‖ ‖x‖^s`.

This file shows that it is an equality for real-valued functions that are differentiable away from
the origin and monotone in the norm: when `n + s > 1`, for `u` nonincreasing in `‖x‖` away from the
origin and tending to zero at infinity, such as `exp (-‖x‖)` on the line and `exp (-‖x‖) / ‖x‖` on
`ℝ³`; and when `n + s < 1`, for continuous `u` nondecreasing in `‖x‖` with `u 0 = 0`. These
are equalities of extended integrals, both sides of which may be infinite. For the compactly
supported function `(1 - ‖x‖²)₊³` on `ℝ³` with `s = 0` both sides are finite and nonzero
(`TauCeti.Examples.HardyEuclidean.lintegral_cap_div_norm`, in the module
`TauCeti.Examples.Analysis.Inequalities.HardyEuclidean`), so there the constant is attained at
`p = 1`, and the strict inequality `TauCeti.hardy_fderiv_rpow_weight_lt` fails without its
hypothesis `p > 1`.

## Main results

* `TauCeti.hardy_fderiv_rpow_weight_one_eq_of_antitone_norm`: equality, when `n + s > 1`, for real
  functions that are differentiable and nonincreasing in the norm away from the origin and tend to
  zero at infinity. They may be singular at the origin.
* `TauCeti.hardy_fderiv_rpow_weight_one_eq_of_monotone_norm`: equality, when `n + s < 1`, for real
  functions that are continuous, differentiable away from the origin, nondecreasing in the norm and
  vanish at the origin.

## Method

Since `u` is monotone in the norm, `‖Du‖` is up to sign the radial derivative of `u`
(`TauCeti.norm_fderiv_eq_neg_fderiv_of_antitone_norm`). So on the ray through a unit vector `ω`
the bound of `‖u(r ω)‖` by an integral of `‖Du(t ω)‖` over `[r, ∞)`, respectively `(0, r]`, is an
equality (`TauCeti.enorm_apply_smul_eq_lintegral_Ici_of_antitone_norm`,
`TauCeti.enorm_apply_smul_eq_lintegral_Ioc_of_monotone_norm`). The one-dimensional weighted Hardy
inequalities are equalities at `p = 1` (`TauCeti.hardy_tail_rpow_weight_one_eq`,
`TauCeti.hardy_rpow_weight_one_eq`), and integration in polar coordinates gives the result.

The measure may be defined on a finer `σ`-algebra than the Borel one. Both integrands are Borel
measurable, so the integrals do not change when the measure is restricted to the Borel sets
(`MeasureTheory.Measure.isAddHaarMeasure_trim_borel`).
-/

public section

noncomputable section

open MeasureTheory Set Metric Module Filter
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}

/-- An equality between the weighted integrals of `‖u‖` and `‖Du‖` on every ray from the origin
integrates to an equality on the space. The function `u` is Borel measurable, but `μ` may be defined
on a finer `σ`-algebra. -/
private theorem lintegral_enorm_mul_eq_of_ray [FiniteDimensional ℝ E] [Nontrivial E]
    (hu : Measurable[borel E] u) {s : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ ω : E, ‖ω‖ = 1 →
      ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ * ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + (s - 1))) =
        C * ∫⁻ r in Ioi 0, ‖fderiv ℝ u (r • ω)‖ₑ *
          ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s))) :
    ∫⁻ x, ‖u x‖ₑ * ENNReal.ofReal (‖x‖ ^ (s - 1)) ∂μ =
      C * ∫⁻ x, ‖fderiv ℝ u x‖ₑ * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  -- Neither integral changes when `μ` is restricted to the Borel sets.
  have hμ := μ.isAddHaarMeasure_trim_borel
  have hm := OpensMeasurableSpace.borel_le (X := E)
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hu' := measurable_fderiv ℝ u
  rw [← lintegral_trim hm (by fun_prop), ← lintegral_trim hm (by fun_prop),
    lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi hu.eNorm.aemeasurable,
    lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi hu'.eNorm.aemeasurable,
    ← lintegral_const_mul' _ _ hC]
  exact lintegral_congr fun ω ↦ h ω (norm_eq_of_mem_sphere ω)

/-- **Equality in Hardy's inequality at `p = 1`, for functions nonincreasing in the norm.** Let `E`
be a real normed space of dimension `n` with an additive Haar measure, and `n + s > 1`. For a real
function `u` that is differentiable away from the origin, tends to zero at infinity and satisfies
`u y ≤ u x` whenever `0 < ‖x‖ ≤ ‖y‖`,
`∫ ‖u‖ ‖x‖^(s - 1) = (n + s - 1)⁻¹ ∫ ‖Du‖ ‖x‖^s`, as extended integrals.

For compactly supported `u` the limit is `HasCompactSupport.is_zero_at_infty`. Nothing is assumed
about `u` at the origin, so it may be singular there. Finite dimension is not assumed either: on an
infinite-dimensional space such a function `u` is zero away from the origin. -/
theorem hardy_fderiv_rpow_weight_one_eq_of_antitone_norm {s : ℝ} (hs : 1 < finrank ℝ E + s)
    (hd : ∀ x ≠ 0, DifferentiableAt ℝ u x) (hlim : Tendsto u (cocompact E) (𝓝 0))
    (hanti : ∀ x y, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → u y ≤ u x) :
    ∫⁻ x, ‖u x‖ₑ * ENNReal.ofReal (‖x‖ ^ (s - 1)) ∂μ =
      ENNReal.ofReal (finrank ℝ E + s - 1)⁻¹ *
        ∫⁻ x, ‖fderiv ℝ u x‖ₑ * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hE | hE
  · -- `E` is trivial or infinite-dimensional: `u` vanishes off the origin and the weights at it
    have hu (x : E) (hx : x ≠ 0) : u x = 0 :=
      (hlim.apply_eq_or_finiteDimensional ℝ (hd x hx).continuousAt).resolve_right fun _ ↦
        have := finrank_zero_iff.1 hE
        hx (Subsingleton.elim x 0)
    have hu' (x : E) (hx : x ≠ 0) : fderiv ℝ u x = 0 := by
      have h : u =ᶠ[𝓝 x] fun _ ↦ 0 := (eventually_ne_nhds hx).mono hu
      rw [h.fderiv_eq, fderiv_const_apply]
    rw [hE, Nat.cast_zero, zero_add] at hs
    have h1 (x : E) : ‖u x‖ₑ * ENNReal.ofReal (‖x‖ ^ (s - 1)) = 0 := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp [Real.zero_rpow (sub_pos.2 hs).ne']
      · simp [hu x hx]
    have h2 (x : E) : ‖fderiv ℝ u x‖ₑ * ENNReal.ofReal (‖x‖ ^ s) = 0 := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp [Real.zero_rpow (one_pos.trans hs).ne']
      · simp [hu' x hx, ← ofReal_norm]
    simp [h1, h2]
  have := FiniteDimensional.of_finrank_pos hE
  have := nontrivial_of_finrank_pos hE
  have hu : Measurable[borel E] u := by
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    exact measurable_of_continuousOn_compl_singleton 0 fun x hx ↦
      (hd x hx).continuousAt.continuousWithinAt
  refine lintegral_enorm_mul_eq_of_ray hu ENNReal.ofReal_ne_top fun ω hω ↦ ?_
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (hω ▸ one_ne_zero)
  have hray := hlim.comp
    ((isClosedEmbedding_smul_left (𝕜 := ℝ) hω0).tendsto_cocompact.mono_left atTop_le_cocompact)
  have hd' {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ u (t • ω) := hd _ (smul_ne_zero ht.ne' hω0)
  rw [setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      rw [enorm_apply_smul_eq_lintegral_Ici_of_antitone_norm hanti hω hr.le
          ((hd' hr).continuousAt.comp (f := fun t : ℝ ↦ t • ω) (by fun_prop)).continuousWithinAt
          (fun t ht ↦ hd' (hr.trans ht)) hray,
        ← add_sub_assoc],
    hardy_tail_rpow_weight_one_eq (by linarith), sub_add_eq_add_sub]

/-- **Equality in Hardy's inequality at `p = 1`, for functions nondecreasing in the norm.** Let `E`
be a finite-dimensional real normed space of dimension `n` with an additive Haar measure, and
`n + s < 1`. For a real continuous function `u` that is differentiable away from the origin, with
`u 0 = 0` and `u x ≤ u y` whenever `‖x‖ ≤ ‖y‖`,
`∫ ‖u‖ ‖x‖^(s - 1) = (1 - n - s)⁻¹ ∫ ‖Du‖ ‖x‖^s`, as extended integrals. -/
theorem hardy_fderiv_rpow_weight_one_eq_of_monotone_norm [FiniteDimensional ℝ E] {s : ℝ}
    (hs : finrank ℝ E + s < 1) (hu : Continuous u)
    (hd : ∀ x ≠ 0, DifferentiableAt ℝ u x) (h0 : u 0 = 0) (hmono : ∀ x y, ‖x‖ ≤ ‖y‖ → u x ≤ u y) :
    ∫⁻ x, ‖u x‖ₑ * ENNReal.ofReal (‖x‖ ^ (s - 1)) ∂μ =
      ENNReal.ofReal (1 - finrank ℝ E - s)⁻¹ *
        ∫⁻ x, ‖fderiv ℝ u x‖ₑ * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension `0` the function vanishes
    obtain rfl : u = 0 := funext fun x ↦ by rw [Subsingleton.elim x 0, h0, Pi.zero_apply]
    simp
  have hu' : Measurable[borel E] u :=
    hu.borel_measurable.mono le_rfl BorelSpace.measurable_eq.le
  refine lintegral_enorm_mul_eq_of_ray hu' ENNReal.ofReal_ne_top fun ω hω ↦ ?_
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (hω ▸ one_ne_zero)
  rw [setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      rw [enorm_apply_smul_eq_lintegral_Ioc_of_monotone_norm hmono h0 hω hr.le
          (hu.comp (by fun_prop)).continuousOn
          (fun t ht ↦ hd _ (smul_ne_zero ht.1.ne' hω0)),
        ← add_sub_assoc],
    hardy_rpow_weight_one_eq (by linarith)]
  congr 3
  ring

end TauCeti
