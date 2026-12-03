/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Functional entropy as a relative entropy

Under a probability measure `μ`, the entropy `Ent_μ(g) = ∫ g log g dμ - m log m`, `m = ∫ g dμ`,
of an a.e. nonnegative function `g` with `g` and `g log g` integrable is `m` times the relative
entropy of the probability measure `ν = (g / m) μ` with respect to `μ`. This is how statements
about the entropy functional, such as its subadditivity on product spaces, become statements
about relative entropies of marginals.

## Main results

* `MeasureTheory.Measure.entropy_eq_mul_toReal_klDiv`: `Ent_μ(g) = m · D(ν ‖ μ)` with
  `ν = (g / m) μ`. For `m = 0` both sides are `0`.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, §4.6, p. 106.
-/

public section

open MeasureTheory InformationTheory Real

namespace MeasureTheory.Measure

/-- **Entropy is a relative entropy.** Under a probability measure `μ`, the entropy of an a.e.
nonnegative function `g` with `g` and `g log g` integrable is `m · D(ν ‖ μ)`, where `m = ∫ g dμ`
and `ν` is the measure with density `g / m` with respect to `μ`. For `m = 0` both sides are
`0`. -/
theorem entropy_eq_mul_toReal_klDiv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ)
    (hlog : Integrable (fun x ↦ g x * log (g x)) μ) :
    entropy μ g = (∫ x, g x ∂μ) *
      (klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (g x / ∫ y, g y ∂μ)) μ).toReal := by
  rcases (integral_nonneg_of_ae hg).eq_or_lt with hm | hm
  · have hg0 : g =ᵐ[μ] fun _ ↦ 0 := (integral_eq_zero_iff_of_nonneg_ae hg hgi).mp hm.symm
    rw [← hm, zero_mul, entropy_congr_ae μ hg0, entropy_zero]
  set m := ∫ x, g x ∂μ
  have hpt (x : α) : m * klFun (g x / m) = g x * log (g x) - g x * log m + m - g x := by
    have h₁ := mul_normalized_mul_log m (g x) hm.ne'
    have h₂ : m * (m⁻¹ * g x) = g x := mul_inv_cancel_left₀ hm.ne' _
    rw [klFun_apply, div_eq_inv_mul]
    linear_combination h₁ - h₂
  have hlin : Integrable (fun x ↦ g x * log (g x) - g x * log m) μ :=
    hlog.sub (hgi.mul_const (log m))
  have hlin' : Integrable (fun x ↦ g x * log (g x) - g x * log m + m) μ :=
    hlin.add (integrable_const m)
  rw [toReal_klDiv_withDensity_ofReal (hg.mono fun x hx ↦ div_nonneg hx hm.le) (hgi.div_const m),
    ← integral_const_mul, integral_congr_ae (ae_of_all μ hpt),
    integral_sub hlin' hgi, integral_add hlin (integrable_const m),
    integral_sub hlog (hgi.mul_const _), integral_mul_const, integral_const, probReal_univ,
    one_smul, entropy_def]
  ring

end MeasureTheory.Measure
