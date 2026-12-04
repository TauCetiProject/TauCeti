/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
public import TauCeti.MeasureTheory.Integral.CurveIntegral.Reparam

/-!
# Principal values under absolutely continuous reparametrizations

The `ε`-truncated integrals of a Cauchy principal value at `z₀` remove the ball of radius `ε` about
`z₀` in the plane, not a window in the parameter, so each of them is the integral along the curve
of a `1`-form, a discontinuous one. A monotone or antitone absolutely continuous change of
parameter `θ` therefore preserves every truncated integral, with the image interval `[θ a, θ b]`
in its induced orientation (`AbsolutelyContinuousOnInterval.integral_truncated_comp`), and with
them the principal value: its value, whether or not it exists
(`AbsolutelyContinuousOnInterval.cauchyPVAt_comp`), its limit (`TauCeti.Contour.HasCauchyPVAt.comp`)
and its existence (`TauCeti.Contour.CauchyPVExistsAt.comp`).

## Main results

* `AbsolutelyContinuousOnInterval.cauchyPVAt_comp` — a monotone or antitone absolutely continuous
  change of parameter preserves the principal value at a point, when the truncated integrands are
  integrable.
* `TauCeti.Contour.HasCauchyPVAt.comp`, `TauCeti.Contour.CauchyPVExistsAt.comp` — it carries a
  principal value, and its existence, to the reparametrized curve.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti.Contour

variable {γ : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}

/-- The `1`-form `v ↦ 1_{‖z - z₀‖ > ε} f z v`, whose pairing with the velocity of a curve is the
`ε`-truncated integrand of a principal value at `z₀`. -/
private noncomputable def truncationForm (f : ℂ → ℂ) (z₀ : ℂ) (ε : ℝ) : ℂ → ℂ →L[ℝ] ℂ :=
  fun z ↦ (if ‖z - z₀‖ > ε then f z else 0) • ContinuousLinearMap.id ℝ ℂ

private theorem truncationForm_apply (ε : ℝ) (z v : ℂ) :
    truncationForm f z₀ ε z v = if ‖z - z₀‖ > ε then f z * v else 0 := by
  simp only [truncationForm, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ite_mul,
    zero_mul]

/-- A monotone or antitone absolutely continuous change of parameter preserves the integrability of
the `ε`-truncated integrand of a principal value at `z₀`. -/
theorem _root_.AbsolutelyContinuousOnInterval.intervalIntegrable_truncated_comp {ε : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b))
    (hint : IntervalIntegrable (fun t ↦ if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0)
      volume (θ a) (θ b)) :
    IntervalIntegrable
      (fun t ↦ if ‖(γ ∘ θ) t - z₀‖ > ε then f ((γ ∘ θ) t) * deriv (γ ∘ θ) t else 0) volume a b := by
  simpa only [truncationForm_apply] using hγ.intervalIntegrable_oneForm_comp
    (ω := truncationForm f z₀ ε) hθ hab horder (by simpa only [truncationForm_apply])

/-- A monotone or antitone absolutely continuous change of parameter preserves the `ε`-truncated
integral of a principal value at `z₀`, with the image interval in its induced orientation, when
the truncated integrand along the original curve is integrable. -/
theorem _root_.AbsolutelyContinuousOnInterval.integral_truncated_comp {ε : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b))
    (hint : IntervalIntegrable (fun t ↦ if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0)
      volume (θ a) (θ b)) :
    (∫ t in a..b, if ‖(γ ∘ θ) t - z₀‖ > ε then f ((γ ∘ θ) t) * deriv (γ ∘ θ) t else 0) =
      ∫ u in θ a..θ b, if ‖γ u - z₀‖ > ε then f (γ u) * deriv γ u else 0 := by
  simpa only [truncationForm_apply] using hγ.integral_oneForm_comp
    (ω := truncationForm f z₀ ε) hθ hab horder (by simpa only [truncationForm_apply])

/-- **Principal values under reparametrization.** A monotone or antitone absolutely continuous
change of parameter preserves the principal value at `z₀` along an absolutely continuous curve,
with the image interval in its induced orientation, when the truncated integrands along the
original curve are integrable for all small `ε`; the principal value need not exist. -/
theorem _root_.AbsolutelyContinuousOnInterval.cauchyPVAt_comp
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b))
    (hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun t ↦ if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) volume (θ a) (θ b)) :
    cauchyPVAt (γ ∘ θ) a b f z₀ = cauchyPVAt γ (θ a) (θ b) f z₀ :=
  cauchyPVAt_congr_truncated (hint.mono fun _ hε ↦ hγ.integral_truncated_comp hθ hab horder hε)

/-- A monotone or antitone absolutely continuous change of parameter carries a principal value at
`z₀` along an absolutely continuous curve to the same principal value along the reparametrized
curve, with the image interval in its induced orientation. -/
theorem HasCauchyPVAt.comp {L : ℂ} (h : HasCauchyPVAt γ (θ a) (θ b) f z₀ L)
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b)) :
    HasCauchyPVAt (γ ∘ θ) a b f z₀ L := by
  rw [hasCauchyPVAt_iff] at h ⊢
  refine ⟨h.1.mono fun _ hε ↦ hγ.intervalIntegrable_truncated_comp hθ hab horder hε,
    h.2.congr' ?_⟩
  filter_upwards [h.1] with ε hε
  exact (hγ.integral_truncated_comp hθ hab horder hε).symm

/-- A monotone or antitone absolutely continuous change of parameter carries the existence of a
principal value at `z₀` along an absolutely continuous curve to the reparametrized curve. -/
theorem CauchyPVExistsAt.comp (h : CauchyPVExistsAt γ (θ a) (θ b) f z₀)
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b)) :
    CauchyPVExistsAt (γ ∘ θ) a b f z₀ :=
  CauchyPVExistsAt.intro (h.hasCauchyPVAt_cauchyPVAt.comp hγ hθ hab horder)

end TauCeti.Contour
