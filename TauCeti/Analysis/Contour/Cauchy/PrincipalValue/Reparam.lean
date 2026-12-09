/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
public import TauCeti.MeasureTheory.Integral.CurveIntegral.Reparam
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Principal values under absolutely continuous reparametrizations

The `ε`-truncated integrals of a Cauchy principal value at `z₀` remove the ball of radius `ε` about
`z₀` in the plane, not a window in the parameter, so each of them is the integral along the curve
of a `1`-form, a discontinuous one. A monotone or antitone absolutely continuous change of
parameter `θ` therefore preserves every truncated integral, with the image interval `[θ a, θ b]`
in its induced orientation (`AbsolutelyContinuousOnInterval.integral_truncated_comp`), and with
them the principal value: its value, whether or not it exists
(`AbsolutelyContinuousOnInterval.cauchyPVAt_comp`), its limit (`TauCeti.Contour.HasCauchyPVAt.comp`)
and its existence (`TauCeti.Contour.CauchyPVExistsAt.comp`). The same holds for the principal value
excising balls about the points of a finite set (`TauCeti.Contour.HasCauchyPVWith.comp`,
`TauCeti.Contour.HasCauchyPV.comp`, `TauCeti.Contour.CauchyPVExists.comp`).

## Main results

* `AbsolutelyContinuousOnInterval.cauchyPVAt_comp` — a monotone or antitone absolutely continuous
  change of parameter preserves the principal value at a point, when the truncated integrands are
  integrable.
* `TauCeti.Contour.HasCauchyPVAt.comp`, `TauCeti.Contour.CauchyPVExistsAt.comp` — it carries a
  principal value, and its existence, to the reparametrized curve.
* `TauCeti.Contour.HasCauchyPV.comp`, `TauCeti.Contour.CauchyPVExists.comp` — the same for the
  principal value excising a finite set.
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

/-- **Principal values under an affine change of parameter.** Precomposing a curve with
`t ↦ r * t + s` moves the parameter interval to `[r * a + s, r * b + s]` and preserves the principal
value at `z₀`, for every curve, whether or not the principal value exists. -/
theorem cauchyPVAt_comp_mul_add (r s : ℝ) :
    cauchyPVAt (γ ∘ fun t ↦ r * t + s) a b f z₀ = cauchyPVAt γ (r * a + s) (r * b + s) f z₀ := by
  refine cauchyPVAt_congr_truncated (.of_forall fun ε ↦ ?_)
  -- The velocity of the reparametrized curve is `r` times that of `γ`, with no hypothesis on `γ`.
  have hderiv (t : ℝ) : deriv (γ ∘ fun t ↦ r * t + s) t = r • deriv γ (r * t + s) := by
    simpa only [deriv_comp_add_const, Function.comp_def] using
      deriv_comp_mul_left (f := fun u ↦ γ (u + s)) (c := r) (x := t)
  rw [← intervalIntegral.smul_integral_comp_mul_add, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Function.comp_apply, hderiv, smul_ite, smul_zero, mul_smul_comm]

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

/-! ### Excising a finite set -/

/-- The `1`-form `v ↦ 1_{‖z - s‖ > ε for all s ∈ S} f z v`, whose pairing with the velocity of a
curve is the integrand of a principal value with the `ε`-balls about the points of `S` excised. -/
private noncomputable def excisionForm (f : ℂ → ℂ) (S : Finset ℂ) (ε : ℝ) : ℂ → ℂ →L[ℝ] ℂ :=
  fun z ↦ (if ∃ s ∈ S, ‖z - s‖ ≤ ε then 0 else f z) • ContinuousLinearMap.id ℝ ℂ

private theorem excisionForm_apply (S : Finset ℂ) (ε : ℝ) (z v : ℂ) :
    excisionForm f S ε z v = if ∃ s ∈ S, ‖z - s‖ ≤ ε then 0 else f z * v := by
  simp only [excisionForm, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ite_mul,
    zero_mul]

/-- A monotone or antitone absolutely continuous change of parameter preserves the integrability of
the integrand of a principal value with the `ε`-balls about the points of `S` excised. -/
theorem _root_.AbsolutelyContinuousOnInterval.intervalIntegrable_excised_comp {S : Finset ℂ}
    {ε : ℝ} (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b))
    (hint : IntervalIntegrable
      (fun t ↦ if ∃ s ∈ S, ‖γ t - s‖ ≤ ε then 0 else f (γ t) * deriv γ t) volume (θ a) (θ b)) :
    IntervalIntegrable (fun t ↦ if ∃ s ∈ S, ‖(γ ∘ θ) t - s‖ ≤ ε then 0
      else f ((γ ∘ θ) t) * deriv (γ ∘ θ) t) volume a b := by
  simpa only [excisionForm_apply] using hγ.intervalIntegrable_oneForm_comp
    (ω := excisionForm f S ε) hθ hab horder (by simpa only [excisionForm_apply])

/-- A monotone or antitone absolutely continuous change of parameter preserves the integral of a
principal value with the `ε`-balls about the points of `S` excised, with the image interval in its
induced orientation, when the excised integrand along the original curve is integrable. -/
theorem _root_.AbsolutelyContinuousOnInterval.integral_excised_comp {S : Finset ℂ} {ε : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b))
    (hint : IntervalIntegrable
      (fun t ↦ if ∃ s ∈ S, ‖γ t - s‖ ≤ ε then 0 else f (γ t) * deriv γ t) volume (θ a) (θ b)) :
    (∫ t in a..b, if ∃ s ∈ S, ‖(γ ∘ θ) t - s‖ ≤ ε then 0 else f ((γ ∘ θ) t) * deriv (γ ∘ θ) t) =
      ∫ u in θ a..θ b, if ∃ s ∈ S, ‖γ u - s‖ ≤ ε then 0 else f (γ u) * deriv γ u := by
  simpa only [excisionForm_apply] using hγ.integral_oneForm_comp
    (ω := excisionForm f S ε) hθ hab horder (by simpa only [excisionForm_apply])

/-- A monotone or antitone absolutely continuous change of parameter carries a principal value
excising the finite set `S`, along an absolutely continuous curve, to the same principal value
along the reparametrized curve, with the image interval in its induced orientation. -/
theorem HasCauchyPVWith.comp {S : Finset ℂ} {v : ℂ} (h : HasCauchyPVWith γ (θ a) (θ b) f S v)
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b)) :
    HasCauchyPVWith (γ ∘ θ) a b f S v := by
  rw [hasCauchyPVWith_iff] at h ⊢
  refine ⟨h.1.mono fun _ hε ↦ hγ.intervalIntegrable_excised_comp hθ hab horder hε,
    h.2.congr' ?_⟩
  filter_upwards [h.1] with ε hε
  exact (hγ.integral_excised_comp hθ hab horder hε).symm

/-- A monotone or antitone absolutely continuous change of parameter carries a set-level principal
value along an absolutely continuous curve to the same principal value along the reparametrized
curve, with the image interval in its induced orientation. -/
theorem HasCauchyPV.comp {v : ℂ} (h : HasCauchyPV γ (θ a) (θ b) f v)
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b)) :
    HasCauchyPV (γ ∘ θ) a b f v := by
  obtain ⟨S, hS⟩ := hasCauchyPV_iff.1 h
  exact hasCauchyPV_iff.2
    ⟨S, hasCauchyPVWith_iff.1 ((hasCauchyPVWith_iff.2 hS).comp hγ hθ hab horder)⟩

/-- A monotone or antitone absolutely continuous change of parameter carries the existence of a
set-level principal value along an absolutely continuous curve to the reparametrized curve. -/
theorem CauchyPVExists.comp (h : CauchyPVExists γ (θ a) (θ b) f)
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b)) :
    CauchyPVExists (γ ∘ θ) a b f :=
  CauchyPVExists.intro (h.hasCauchyPV_cauchyPV.comp hγ hθ hab horder)

/-- A monotone or antitone absolutely continuous change of parameter preserves an existing
set-level principal value along an absolutely continuous curve, with the image interval in its
induced orientation. -/
theorem CauchyPVExists.cauchyPV_comp (h : CauchyPVExists γ (θ a) (θ b) f)
    (hγ : AbsolutelyContinuousOnInterval γ (θ a) (θ b))
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b)) :
    cauchyPV (γ ∘ θ) a b f = cauchyPV γ (θ a) (θ b) f :=
  (h.hasCauchyPV_cauchyPV.comp hγ hθ hab horder).cauchyPV_eq

end TauCeti.Contour
