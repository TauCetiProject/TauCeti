/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FractionalCalculus.InverseLaws
public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.FractionalIntegral
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# The Laplace transform of the Riemann–Liouville derivative

For `0 ≤ α < 1` the Riemann–Liouville derivative with base point `0` is `D^α f = (I^(1 - α) f)'`.
Let `f` be integrable on every `(0, T]`, and let `I^(1 - α) f` agree on `(0, ∞)` with a function
`g` that is absolutely continuous on every `[0, T]`, so that `g(0)` is the limit of `I^(1 - α) f` at
`0` from the right. This file proves `𝓛[D^α f](s) = s^α 𝓛[f](s) - g(0)`, with the principal branch
of the power. If `‖g'(t)‖ ≤ C e^(σ t)` for almost every `t > 0`, then both transforms converge
absolutely for `Re s > max 0 σ`.

The values may lie in any complex Banach space with the Radon–Nikodým property, such as `ℂ`
(`TauCeti.hasRNP_rclike`).

## Main results

* `TauCeti.HasLaplace.of_riemannLiouvilleDeriv`: if `D^α f` has the absolutely convergent Laplace
  transform `z` at `s`, `0 < Re s`, then `f` has the transform `s^(-α) (z + g(0))` at `s`.
* `TauCeti.hasLaplace_riemannLiouvilleDeriv`: under the exponential bound on `g'`, both transforms
  converge absolutely and `𝓛[D^α f](s) = s^α 𝓛[f](s) - g(0)`.

## Implementation notes

For `α > 0`, `f = I^α D^α f + t^(α - 1) / Γ(α) • g(0)` almost everywhere by
`TauCeti.fractionalIntegral_riemannLiouvilleDeriv`, and the transforms of the two terms are known.
This gives the convergence of `𝓛[f](s)` and the formula at once, without the transform of `g`. For
`α = 0`, `g(0) = 0` and `D^α f = f` almost everywhere.

## References

* R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related Topics
  and Applications*, Springer, 2014, (E.4.11), p. 338, in the case `m = 1`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℝ} {f g : ℝ → E} {s : ℂ}

/-- The Laplace transform of `t ↦ t^(α - 1) / Γ(α) • c` is `s^(-α) • c`. -/
private theorem hasLaplace_rpow_div_Gamma_smul [CompleteSpace E] (hα : 0 < α) (hs : 0 < s.re)
    (c : E) :
    HasLaplace (fun t : ℝ ↦ (t ^ (α - 1) / Real.Gamma α) • c) s (s ^ (-(α : ℂ)) • c) := by
  have hα' : 0 < (α : ℂ).re := by rwa [Complex.ofReal_re]
  have hΓ : (Real.Gamma α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hα).ne'
  have h := hasLaplace_cpow_sub_one hα' hs
  rw [Complex.Gamma_ofReal] at h
  have hfun : EqOn (fun t : ℝ ↦ (Complex.exp (-s * t) • (t : ℂ) ^ ((α : ℂ) - 1)) •
      ((Real.Gamma α : ℂ)⁻¹ • c))
      (fun t : ℝ ↦ Complex.exp (-s * t) • (t ^ (α - 1) / Real.Gamma α) • c) (Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only
    rw [smul_assoc, smul_smul ((t : ℂ) ^ _), ← Complex.coe_smul (_ / _), Complex.ofReal_div,
      Complex.ofReal_cpow ht.le, div_eq_mul_inv]
    push_cast
    rfl
  refine HasLaplace.intro ((h.integrable.smul_const _).congr
    ((ae_restrict_mem measurableSet_Ioi).mono hfun)) ?_
  rw [← setIntegral_congr_fun measurableSet_Ioi hfun, integral_smul_const, h.integral_eq,
    smul_smul, mul_right_comm, mul_inv_cancel₀ hΓ, one_mul]

/-- `f = I^α D^α f + t^(α - 1) / Γ(α) • g(0)` almost everywhere on the half-line. -/
private theorem ae_eq_fractionalIntegral_riemannLiouvilleDeriv_add (hE : HasRNP E)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hf : ∀ T, IntegrableOn f (Ioc 0 T))
    (hg : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval g 0 T)
    (hfg : EqOn (fractionalIntegral (1 - α) f) g (Ioi 0)) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), fractionalIntegral α (riemannLiouvilleDeriv α f) t +
      (t ^ (α - 1) / Real.Gamma α) • g 0 = f t := by
  rw [← iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ ↦ exists_nat_ge x, ae_restrict_iUnion_iff]
  intro n
  filter_upwards [fractionalIntegral_riemannLiouvilleDeriv hE hα₀ hα₁ (hf n) (hg n n.cast_nonneg)
    (hfg.mono Ioo_subset_Ioi_self)] with t ht
  rw [ht, sub_add_cancel]

/-- At order `0` the constant `g(0)` is `0`, and `D^0 f = f` almost everywhere on the half-line. -/
private theorem riemannLiouvilleDeriv_zero_ae_Ioi [CompleteSpace E]
    (hf : ∀ T, IntegrableOn f (Ioc 0 T)) (hg : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval g 0 T)
    (hfg : EqOn (fractionalIntegral 1 f) g (Ioi 0)) :
    g 0 = 0 ∧ riemannLiouvilleDeriv 0 f =ᵐ[volume.restrict (Ioi 0)] f := by
  refine ⟨?_, ?_⟩
  · -- `g` and the primitive of `f` are continuous on `[0, 1]` and agree on `(0, 1]`
    have hc : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, f u) (Icc 0 1) := by
      rw [← uIcc_of_le zero_le_one]
      exact intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hf 1)) left_mem_uIcc
    have hgc : ContinuousOn g (Icc 0 1) := by
      rw [← uIcc_of_le zero_le_one]
      exact (hg 1 zero_le_one).continuousOn
    rw [funext (fractionalIntegral_one f)] at hfg
    simpa using ((hfg.mono Ioc_subset_Ioi_self).of_subset_closure hc hgc Ioc_subset_Icc_self
      (closure_Ioc zero_ne_one).ge (left_mem_Icc.2 zero_le_one)).symm
  · rw [Filter.EventuallyEq, ← iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ ↦ exists_nat_ge x,
      ae_restrict_iUnion_iff]
    exact fun n ↦ (hf n).riemannLiouvilleDeriv_zero_ae

/-- **Transform of `f` from that of `D^α f`**: let `0 ≤ α < 1`, let `f` be integrable on every
`(0, T]`, and let `I^(1 - α) f` agree on `(0, ∞)` with `g`, absolutely continuous on every `[0, T]`.
If `D^α f` has the absolutely convergent Laplace transform `z` at `s` and `0 < Re s`, then `f` has
the absolutely convergent Laplace transform `s^(-α) (z + g(0))` at `s`. -/
theorem HasLaplace.of_riemannLiouvilleDeriv (hE : HasRNP E)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hf : ∀ T, IntegrableOn f (Ioc 0 T))
    (hg : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval g 0 T)
    (hfg : EqOn (fractionalIntegral (1 - α) f) g (Ioi 0)) (hs : 0 < s.re) {z : E}
    (hD : HasLaplace (riemannLiouvilleDeriv α f) s z) :
    HasLaplace f s (s ^ (-(α : ℂ)) • (z + g 0)) := by
  have := hE.completeSpace
  rcases hα₀.eq_or_lt with rfl | hα₀
  · rw [sub_zero] at hfg
    obtain ⟨h₀, hae⟩ := riemannLiouvilleDeriv_zero_ae_Ioi hf hg hfg
    simpa [h₀] using hD.congr_ae hae
  rw [smul_add]
  exact ((hasLaplace_fractionalIntegral hα₀ hs hD).add
    (hasLaplace_rpow_div_Gamma_smul hα₀ hs (g 0))).congr_ae
    (ae_eq_fractionalIntegral_riemannLiouvilleDeriv_add hE hα₀ hα₁ hf hg hfg)

/-- **Laplace transform of the Riemann–Liouville derivative**: let `0 ≤ α < 1`, let `f` be
integrable on every `(0, T]`, and let `I^(1 - α) f` agree on `(0, ∞)` with `g`, absolutely
continuous on every `[0, T]`, with `‖g'(t)‖ ≤ C e^(σ t)` for almost every `t > 0`. Then for
`Re s > max 0 σ` the Laplace transform `z` of `f` converges absolutely at `s`, and `D^α f` has the
absolutely convergent transform `s^α z - g(0)`. -/
theorem hasLaplace_riemannLiouvilleDeriv (hE : HasRNP E)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hf : ∀ T, IntegrableOn f (Ioc 0 T))
    (hg : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval g 0 T)
    (hfg : EqOn (fractionalIntegral (1 - α) f) g (Ioi 0)) {σ C : ℝ}
    (hg' : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖deriv g t‖ ≤ C * Real.exp (σ * t))
    (hs : max 0 σ < s.re) :
    ∃ z, HasLaplace f s z ∧
      HasLaplace (riemannLiouvilleDeriv α f) s (s ^ (α : ℂ) • z - g 0) := by
  have := hE.completeSpace
  obtain ⟨hs₀, hσ⟩ := max_lt_iff.1 hs
  have hD : EqOn (riemannLiouvilleDeriv α f) (deriv g) (Ioi 0) := fun t ht ↦ by
    rw [riemannLiouvilleDeriv_of_lt_one hα₁,
      (hfg.eventuallyEq_of_mem (Ioi_mem_nhds ht)).deriv_eq]
  have hmeas : AEStronglyMeasurable (deriv g) (volume.restrict (Ioi 0)) := by
    rw [← iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ ↦ exists_nat_ge x, aestronglyMeasurable_iUnion_iff]
    exact fun n : ℕ ↦ (hg n n.cast_nonneg).boundedVariationOn
      |>.intervalIntegrable_deriv_of_completeSpace.left.aestronglyMeasurable
  have hG := (hasLaplace_congr_Ioi hD).2
    (integrable_cexp_neg_mul_smul_of_norm_le_mul_exp hmeas hg' hσ).hasLaplace
  refine ⟨_, .of_riemannLiouvilleDeriv hE hα₀ hα₁ hf hg hfg hs₀ hG, ?_⟩
  have hs1 : s ^ (α : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨rfl, -⟩
    simp at hs₀
  rwa [Complex.cpow_neg, smul_inv_smul₀ hs1, add_sub_cancel_right]

end TauCeti
