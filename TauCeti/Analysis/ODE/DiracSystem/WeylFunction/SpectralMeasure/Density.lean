/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Limit
import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Measure

/-!
# The densities of the spectral measures of a Dirac system

Write `μ_q = w dx + μ_s` and `μ~_q = w~ dx + μ~_s` for the Lebesgue decompositions of the Neumann
and Dirichlet spectral measures, so that `w` and `w~` are the Radon–Nikodym derivatives of `μ_q`
and `μ~_q` with respect to Lebesgue measure. Since `Im m = β Im + P[μ_q]` on the upper half-plane
and `β Im z → 0` along nontangential approach, Fatou's theorem for Poisson integrals
(`TauCeti.ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral`) gives
`Im m(z) → w(x)` nontangentially at almost every `x`, and likewise `Im(-1 / m(z)) → w~(x)`.

Consequently `w(x) = Im m(x + i0)` and `w~(x) = Im(-1 / m)(x + i0) = w(x) / |m(x + i0)|²` at
almost every `x` where the nontangential limit `m(x + i0)` exists and is finite (and nonzero, for
the second formula). Since `Im m · Im(-1 / m) = (Im m)² / |m|² ≤ 1` on the upper half-plane, the
limit gives `w w~ ≤ 1` almost everywhere.

## Main results

* `TauCeti.ae_tendsto_im_diracWeylFunction`: `Im m → w` nontangentially, almost everywhere.
* `TauCeti.ae_tendsto_im_neg_inv_diracWeylFunction`: `Im(-1 / m) → w~` nontangentially, almost
  everywhere.
* `TauCeti.ae_rnDeriv_diracSpectralMeasure_eq_im`: `w(x) = Im m(x + i0)`.
* `TauCeti.ae_rnDeriv_diracDirichletSpectralMeasure_eq_div`: `w~(x) = w(x) / |m(x + i0)|²`.
* `TauCeti.ae_rnDeriv_diracSpectralMeasure_mul_le_one`: `w w~ ≤ 1` almost everywhere.
* `TauCeti.ae_rnDeriv_diracSpectralMeasure_zero_potential_mul_eq_one`: equality `w w~ = 1` for
  the zero potential.
-/

public section

open Complex Filter MeasureTheory Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {q : ℝ → ℂ}

/-- Along a nontangential approach, eventually `Im z > 0`. -/
private theorem eventually_im_pos_nontangentialFilter (α x : ℝ) :
    ∀ᶠ z in nontangentialFilter α x, 0 < z.im :=
  (eventually_nontangentialFilter_abs_re_sub_le α x one_pos).mono fun _ h ↦ h.1

/-- If `u = β Im + P[ν]` on the upper half-plane for a Poisson-finite `ν`, then `u` tends
nontangentially to the Radon–Nikodym derivative of `ν` at almost every point. -/
private theorem ae_tendsto_of_eq_mul_im_add {u : ℂ → ℝ} {ν : Measure ℝ} (hν : IsPoissonFinite ν)
    {β : ℝ} (h : ∀ z ∈ upperHalfPlaneSet, u z = β * z.im + upperHalfPlanePoissonIntegral ν z) :
    ∀ᵐ x, ∀ α : ℝ, Tendsto u (nontangentialFilter α x) (𝓝 (ν.rnDeriv volume x).toReal) := by
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegral hν] with x hx α
  have hlim := ((tendsto_im_nontangentialFilter α x).const_mul β).add (hx α)
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_im_pos_nontangentialFilter α x] with z hz
  exact (h z hz).symm

/-- **`Im m` tends to the density of `μ_q`.** At almost every `x`, `Im m(z) → w(x)` as `z → x`
nontangentially, for every aperture, where `w` is the Radon–Nikodym derivative of the Neumann
spectral measure with respect to Lebesgue measure. -/
theorem ae_tendsto_im_diracWeylFunction (hq : LocallyIntegrableOn q (Ici 0)) :
    ∀ᵐ x, ∀ α : ℝ, Tendsto (fun z ↦ (diracWeylFunction q z).im) (nontangentialFilter α x)
      (𝓝 ((diracSpectralMeasure q).rnDeriv volume x).toReal) := by
  obtain ⟨β, -, h⟩ := exists_im_diracWeylFunction_eq hq
  exact ae_tendsto_of_eq_mul_im_add (isPoissonFinite_diracSpectralMeasure hq) h

/-- **`Im(-1 / m)` tends to the density of `μ~_q`.** At almost every `x`, `Im(-1 / m(z)) → w~(x)`
as `z → x` nontangentially, for every aperture, where `w~` is the Radon–Nikodym derivative of the
Dirichlet spectral measure with respect to Lebesgue measure. -/
theorem ae_tendsto_im_neg_inv_diracWeylFunction (hq : LocallyIntegrableOn q (Ici 0)) :
    ∀ᵐ x, ∀ α : ℝ, Tendsto (fun z ↦ (-(diracWeylFunction q z)⁻¹).im) (nontangentialFilter α x)
      (𝓝 ((diracDirichletSpectralMeasure q).rnDeriv volume x).toReal) := by
  obtain ⟨β, -, h⟩ := exists_im_neg_inv_diracWeylFunction_eq hq
  exact ae_tendsto_of_eq_mul_im_add (isPoissonFinite_diracDirichletSpectralMeasure hq) h

/-- **`w(x) = Im m(x + i0)`.** At almost every `x`, wherever the Weyl function has a finite
nontangential limit `L`, the density of the Neumann spectral measure is `Im L`. -/
theorem ae_rnDeriv_diracSpectralMeasure_eq_im (hq : LocallyIntegrableOn q (Ici 0)) :
    ∀ᵐ x, ∀ L : ℂ, Tendsto (diracWeylFunction q) (nontangentialFilter 1 x) (𝓝 L) →
      ((diracSpectralMeasure q).rnDeriv volume x).toReal = L.im := by
  filter_upwards [ae_tendsto_im_diracWeylFunction hq] with x hx L hL
  have := nontangentialFilter_neBot one_pos x
  exact tendsto_nhds_unique (hx 1) ((continuous_im.tendsto L).comp hL)

/-- **`w~(x) = w(x) / |m(x + i0)|²`.** At almost every `x`, wherever the Weyl function has a
finite nonzero nontangential limit `L`, the density of the Dirichlet spectral measure is
`Im(-1 / L) = Im L / |L|²`, which is the density of the Neumann spectral measure divided by
`|L|²`. -/
theorem ae_rnDeriv_diracDirichletSpectralMeasure_eq_div (hq : LocallyIntegrableOn q (Ici 0)) :
    ∀ᵐ x, ∀ L : ℂ, L ≠ 0 → Tendsto (diracWeylFunction q) (nontangentialFilter 1 x) (𝓝 L) →
      ((diracDirichletSpectralMeasure q).rnDeriv volume x).toReal =
        ((diracSpectralMeasure q).rnDeriv volume x).toReal / ‖L‖ ^ 2 := by
  filter_upwards [ae_tendsto_im_neg_inv_diracWeylFunction hq,
    ae_rnDeriv_diracSpectralMeasure_eq_im hq] with x hx hw L hL0 hL
  have := nontangentialFilter_neBot one_pos x
  have hlim : Tendsto (fun z ↦ (-(diracWeylFunction q z)⁻¹).im) (nontangentialFilter 1 x)
      (𝓝 (-L⁻¹).im) :=
    (continuous_im.tendsto _).comp (((tendsto_inv₀ hL0).comp hL).neg)
  rw [tendsto_nhds_unique (hx 1) hlim, hw L hL, neg_im, inv_im, neg_div, neg_neg, normSq_eq_norm_sq]

/-- `Im w · Im(-1 / w) = (Im w)² / |w|² ≤ 1` for every complex `w`. -/
private theorem im_mul_im_neg_inv_le_one (w : ℂ) : w.im * (-w⁻¹).im ≤ 1 := by
  rw [neg_im, inv_im, neg_div, neg_neg]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : 0 < normSq w := normSq_pos.2 hw
  rw [← mul_div_assoc, div_le_one hn, normSq_apply]
  nlinarith [mul_self_nonneg w.re]

/-- **`w w~ ≤ 1` almost everywhere**: the product of the densities of the Neumann and Dirichlet
spectral measures is at most `1` at almost every point. -/
theorem ae_rnDeriv_diracSpectralMeasure_mul_le_one (hq : LocallyIntegrableOn q (Ici 0)) :
    ∀ᵐ x, ((diracSpectralMeasure q).rnDeriv volume x).toReal *
      ((diracDirichletSpectralMeasure q).rnDeriv volume x).toReal ≤ 1 := by
  filter_upwards [ae_tendsto_im_diracWeylFunction hq, ae_tendsto_im_neg_inv_diracWeylFunction hq]
    with x hw hw'
  have := nontangentialFilter_neBot one_pos x
  exact le_of_tendsto ((hw 1).mul (hw' 1))
    (Eventually.of_forall fun z ↦ im_mul_im_neg_inv_le_one (diracWeylFunction q z))

/-- **The bound `w w~ ≤ 1` is attained in the free case**: for the zero potential both spectral
measures are Lebesgue measure, so `w = w~ = 1` and `w w~ = 1` almost everywhere. -/
theorem ae_rnDeriv_diracSpectralMeasure_zero_potential_mul_eq_one :
    ∀ᵐ x, ((diracSpectralMeasure 0).rnDeriv volume x).toReal *
      ((diracDirichletSpectralMeasure 0).rnDeriv volume x).toReal = 1 := by
  rw [diracSpectralMeasure_zero_potential, diracDirichletSpectralMeasure_zero_potential]
  filter_upwards [Measure.rnDeriv_self (volume : Measure ℝ)] with x hx
  simp [hx]

end TauCeti
