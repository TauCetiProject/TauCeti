/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder continuity from the decay of the Fourier transform

Let `V` be a real inner product space of finite dimension `n` and let `0 < α < 1`. If an integrable
function `f` on `V` has a Fourier transform of size `O(‖ξ‖ ^ (-(n + α)))`, then `f` agrees almost
everywhere with an `α`-Hölder function. The exponent is the critical one: the weight
`‖ξ‖ ^ α ‖𝓕 f ξ‖` need not be integrable, so the increments of the Fourier integral cannot be
bounded by a fractional moment. Instead the phases are compared at the scale of the increment,
`‖𝐞 ⟪ξ, x⟫ - 𝐞 ⟪ξ, y⟫‖ ≤ 2 min 1 (π ‖ξ‖ ‖x - y‖)`, and the integral
`∫ ‖ξ‖ ^ (-(n + α)) min 1 (r ‖ξ‖) dξ`, which is finite because `0 < α < 1`, is homogeneous of
degree `α` in `r`. At `α = 1` the integral diverges; there an integrable first moment of the
Fourier transform gives a Lipschitz bound (`Real.norm_fourierInv_sub_fourierInv_le`).

This is how the regularity of a function given by its Fourier transform, such as the scaling
function of a wavelet basis, is read off from a pointwise bound of the transform.

## Main results

* `Real.holderWith_fourier_of_norm_rpow_mul_norm_le` and
  `Real.holderWith_fourierInv_of_norm_rpow_mul_norm_le`: if `‖ξ‖ ^ (n + α) * ‖g ξ‖ ≤ C` almost
  everywhere, then `𝓕 g` and `𝓕⁻ g` are `α`-Hölder, with an explicit constant proportional to `C`.
* `Real.integrable_fourier_of_norm_rpow_mul_norm_le`: `𝓕 f` is integrable if
  `‖ξ‖ ^ s * ‖𝓕 f ξ‖ ≤ C` for some `s > n`.
* `MeasureTheory.Integrable.exists_ae_eq_holderWith_of_norm_rpow_mul_norm_fourier_le`: an
  integrable function with `‖ξ‖ ^ (n + α) * ‖𝓕 f ξ‖ ≤ C` agrees almost everywhere with an
  `α`-Hölder function.
* `MeasureTheory.Integrable.exists_ae_eq_holderWith_of_norm_rpow_mul_norm_fourier_ofReal_le`: the
  same for a real function, whose Fourier transform is that of its complexification.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §2.7, for the use of Fourier decay to bound the Hölder exponent of a
  scaling function.
-/

public section

open MeasureTheory Module Filter
open scoped FourierTransform NNReal RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Real

/-- If `‖ξ‖ ^ (n + α) * ‖g ξ‖ ≤ C` for almost every `ξ`, with `n = dim V` and `0 < α < 1`, then the
Fourier integral of `g` is `α`-Hölder. No integrability of `g` near the origin is assumed: the
Fourier integral of a function that is not integrable is `0`. -/
theorem holderWith_fourier_of_norm_rpow_mul_norm_le {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {g : V → E} {C : ℝ≥0} (hg : ∀ᵐ ξ, ‖ξ‖ ^ (finrank ℝ V + α : ℝ) * ‖g ξ‖ ≤ C) :
    HolderWith (C * (2 * π ^ (α : ℝ) *
      ∫ ξ : V, ‖ξ‖ ^ (-(finrank ℝ V + α : ℝ)) * min 1 ‖ξ‖).toNNReal) α (𝓕 g) := by
  set s : ℝ := -(finrank ℝ V + α : ℝ) with hs
  have hα0' : (0 : ℝ) < α := hα0
  have hα1' : (α : ℝ) < 1 := hα1
  have hs0 : -(finrank ℝ V + 1 : ℝ) < s := by linarith
  have hs1 : s < -(finrank ℝ V : ℝ) := by linarith
  set J : ℝ := ∫ ξ : V, ‖ξ‖ ^ s * min 1 ‖ξ‖ with hJ
  by_cases hgi : Integrable g
  swap
  · rw [fourier_eq_zero_of_not_integrable hgi]
    exact .zero
  refine holderOnWith_univ.1 (.of_dist_le fun x _ y _ ↦ ?_)
  rcases eq_or_ne x y with rfl | hxy
  · rw [dist_self]
    positivity
  have : Nontrivial V := ⟨x, y, hxy⟩
  have hr : 0 < π * ‖x - y‖ := mul_pos pi_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy))
  -- The increment is an integral of phase differences, bounded at the scale `‖x - y‖`.
  have hbound : ∀ᵐ ξ : V, ‖𝐞 (-⟪ξ, x⟫) • g ξ - 𝐞 (-⟪ξ, y⟫) • g ξ‖ ≤
      2 * C * (‖ξ‖ ^ s * min 1 (π * ‖x - y‖ * ‖ξ‖)) := by
    filter_upwards [hg, Measure.ae_ne volume (0 : V)] with ξ hgξ hξ
    have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have h1 : ‖g ξ‖ ≤ C * ‖ξ‖ ^ s := by
      rw [hs, rpow_neg hξ0.le, ← div_eq_mul_inv, le_div_iff₀' (rpow_pos_of_pos hξ0 _)]
      exact hgξ
    calc ‖𝐞 (-⟪ξ, x⟫) • g ξ - 𝐞 (-⟪ξ, y⟫) • g ξ‖
        ≤ 2 * min 1 (π * ‖x - y‖ * ‖ξ‖) * ‖g ξ‖ := by
          simpa using norm_fourierChar_smul_sub_fourierChar_smul_le_min (-ξ) x y (g ξ)
      _ ≤ 2 * min 1 (π * ‖x - y‖ * ‖ξ‖) * (C * ‖ξ‖ ^ s) := by gcongr
      _ = _ := by ring
  have hint : Integrable fun ξ : V ↦ ‖ξ‖ ^ s * min 1 (π * ‖x - y‖ * ‖ξ‖) :=
    TauCeti.integrable_norm_rpow_mul_min_one_mul_norm hs0 hs1 hr.le
  rw [dist_eq_norm, fourier_eq, fourier_eq, ← integral_sub
    ((fourierIntegral_convergent_iff x).2 hgi) ((fourierIntegral_convergent_iff y).2 hgi)]
  refine (norm_integral_le_of_norm_le (hint.const_mul _) hbound).trans_eq ?_
  have hexp : -(finrank ℝ V + s) = α := by rw [hs]; ring
  rw [integral_const_mul, TauCeti.integral_norm_rpow_mul_min_one_mul_norm hr.le, hexp, ← hJ,
    NNReal.coe_mul, coe_toNNReal _ (by positivity), dist_eq_norm,
    mul_rpow pi_pos.le (norm_nonneg _)]
  ring

/-- If `‖ξ‖ ^ (n + α) * ‖g ξ‖ ≤ C` for almost every `ξ`, with `n = dim V` and `0 < α < 1`, then the
inverse Fourier integral of `g` is `α`-Hölder, with the constant of
`Real.holderWith_fourier_of_norm_rpow_mul_norm_le`. -/
theorem holderWith_fourierInv_of_norm_rpow_mul_norm_le {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {g : V → E} {C : ℝ≥0} (hg : ∀ᵐ ξ, ‖ξ‖ ^ (finrank ℝ V + α : ℝ) * ‖g ξ‖ ≤ C) :
    HolderWith (C * (2 * π ^ (α : ℝ) *
      ∫ ξ : V, ‖ξ‖ ^ (-(finrank ℝ V + α : ℝ)) * min 1 ‖ξ‖).toNNReal) α (𝓕⁻ g) := by
  rw [fourierInv_eq_fourier_comp_neg]
  refine holderWith_fourier_of_norm_rpow_mul_norm_le hα0 hα1 ?_
  filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hg] with ξ hξ
  simpa using hξ

/-- If `‖ξ‖ ^ s * ‖𝓕 f ξ‖ ≤ C` for some `s > dim V`, then the Fourier transform `𝓕 f` is
integrable. (If `f` itself is not integrable, then `𝓕 f = 0`.) -/
theorem integrable_fourier_of_norm_rpow_mul_norm_le {f : V → E} {s C : ℝ}
    (hs : finrank ℝ V < s) (h : ∀ ξ, ‖ξ‖ ^ s * ‖𝓕 f ξ‖ ≤ C) : Integrable (𝓕 f) := by
  by_cases hf : Integrable f
  swap
  · rw [fourier_eq_zero_of_not_integrable hf]
    exact integrable_zero _ _ _
  refine LocallyIntegrable.integrable_of_isBigO_cocompact
    hf.continuous_fourier.locallyIntegrable (g := fun ξ : V ↦ ‖ξ‖ ^ (-s)) (.of_bound C ?_) ?_
  · filter_upwards [(Set.finite_singleton (0 : V)).isCompact.compl_mem_cocompact] with ξ hξ
    have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    rw [Real.norm_of_nonneg (by positivity), rpow_neg hξ0.le, ← div_eq_mul_inv,
      le_div_iff₀' (rpow_pos_of_pos hξ0 _)]
    exact h ξ
  · rw [← Metric.cobounded_eq_cocompact]
    exact TauCeti.integrableAtFilter_norm_rpow_cobounded (neg_lt_neg hs)

end Real

namespace MeasureTheory.Integrable

/-- **Fourier decay implies Hölder continuity.** Let `n = dim V` and `0 < α < 1`. An integrable
function with `‖ξ‖ ^ (n + α) * ‖𝓕 f ξ‖ ≤ C` agrees almost everywhere with an `α`-Hölder
function. -/
theorem exists_ae_eq_holderWith_of_norm_rpow_mul_norm_fourier_le [CompleteSpace E] {f : V → E}
    (hf : Integrable f) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {C : ℝ}
    (h : ∀ ξ, ‖ξ‖ ^ (finrank ℝ V + α : ℝ) * ‖𝓕 f ξ‖ ≤ C) :
    ∃ g : V → E, f =ᵐ[volume] g ∧ ∃ K : ℝ≥0, HolderWith K α g :=
  ⟨𝓕⁻ (𝓕 f), (hf.fourierInv_fourier_ae_eq (Real.integrable_fourier_of_norm_rpow_mul_norm_le
      (lt_add_of_pos_right _ (NNReal.coe_pos.2 hα0)) h)).symm, _,
    Real.holderWith_fourierInv_of_norm_rpow_mul_norm_le hα0 hα1
      (.of_forall fun ξ ↦ (h ξ).trans C.le_coe_toNNReal)⟩

/-- **Fourier decay implies Hölder continuity**, for real functions. Let `n = dim V` and
`0 < α < 1`. An integrable real function `f` with `‖ξ‖ ^ (n + α) * ‖𝓕 f ξ‖ ≤ C`, where `𝓕 f` is
the Fourier transform of `f` as a complex function, agrees almost everywhere with a real
`α`-Hölder function. -/
theorem exists_ae_eq_holderWith_of_norm_rpow_mul_norm_fourier_ofReal_le {f : V → ℝ}
    (hf : Integrable f) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {C : ℝ}
    (h : ∀ ξ, ‖ξ‖ ^ (finrank ℝ V + α : ℝ) * ‖𝓕 (fun x ↦ (f x : ℂ)) ξ‖ ≤ C) :
    ∃ g : V → ℝ, f =ᵐ[volume] g ∧ ∃ K : ℝ≥0, HolderWith K α g := by
  obtain ⟨g, hfg, K, hg⟩ :=
    hf.ofReal.exists_ae_eq_holderWith_of_norm_rpow_mul_norm_fourier_le hα0 hα1 h
  refine ⟨fun x ↦ (g x).re, hfg.mono fun x hx ↦ by simp [← hx], _,
    Complex.reCLM.lipschitzWith.comp_holderWith hg⟩

end MeasureTheory.Integrable
