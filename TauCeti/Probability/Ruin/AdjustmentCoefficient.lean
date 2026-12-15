/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Convex
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# The adjustment coefficient

The adjustment coefficient of a real increment `X` is a positive solution of
`mgf X P R = 1`. It is unique unless `X` vanishes almost surely. For an integrable,
nonzero increment, a positive solution forces strictly negative mean. Conversely, negative
mean and an exponential moment at a positive rate `r` with `1 ≤ mgf X P r` give a solution
in `(0, r]`. Strictly between zero and an adjustment coefficient, the moment-generating function
is strictly below one.

These statements concern the increment law alone; they need no independent sequence of
increments. They identify the exponential rate used in bounds for ruin probabilities.
In particular, existence uses only a positive exponential moment, even if zero is a boundary
point of the domain of the moment-generating function.

## References

* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, Lemma 15, p. 79, and the remark after (50), p. 80.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {R R₁ R₂ r : ℝ}

/-- Unless the increment vanishes almost surely, its adjustment coefficient is unique. -/
theorem adjustmentCoefficient_unique (hX : ¬ X =ᵐ[P] 0) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (h₁ : mgf X P R₁ = 1) (h₂ : mgf X P R₂ = 1) : R₁ = R₂ := by
  wlog hle : R₁ ≤ R₂ generalizing R₁ R₂
  · exact (this hR₂ hR₁ h₂ h₁ (le_of_not_ge hle)).symm
  by_contra hne
  have hconv := TauCeti.strictConvexOn_mgf hX
  have hzero : (0 : ℝ) ∈ integrableExpSet X P := by simp [integrableExpSet]
  have htwo : R₂ ∈ integrableExpSet X P := integrable_of_integral_eq_one h₂
  have hlt := hconv.slope_strict_mono_adjacent hzero htwo hR₁ (lt_of_le_of_ne hle hne)
  simp [h₁, h₂] at hlt

/-- Unless the increment vanishes almost surely, its moment-generating function is strictly
below one at every rate strictly between zero and an adjustment coefficient. -/
theorem mgf_lt_one_of_mgf_eq_one (hX : ¬ X =ᵐ[P] 0) (hr : 0 < r) (hrR : r < R)
    (hmgf : mgf X P R = 1) : mgf X P r < 1 := by
  have hR : 0 < R := hr.trans hrR
  have hzero : (0 : ℝ) ∈ integrableExpSet X P := by simp [integrableExpSet]
  have hlt := (TauCeti.strictConvexOn_mgf hX).2 hzero (integrable_of_integral_eq_one hmgf)
    hR.ne (sub_pos.2 ((div_lt_one hR).2 hrR)) (div_pos hr hR) (sub_add_cancel 1 (r / R))
  simpa [hmgf, div_mul_cancel₀ r hR.ne'] using hlt

/-- An integrable nonzero increment with a positive adjustment coefficient has negative mean. -/
theorem integral_neg_of_mgf_eq_one (hX : Integrable X P) (hne : ¬ X =ᵐ[P] 0)
    (hR : 0 < R) (hmgf : mgf X P R = 1) : ∫ ω, X ω ∂P < 0 := by
  have hexp : Integrable (fun ω ↦ exp (R * X ω)) P := integrable_of_integral_eq_one hmgf
  have hlin := (hX.const_mul R).add (integrable_const (1 : ℝ))
  have hle : (fun ω ↦ R * X ω + 1) ≤ᵐ[P] (fun ω ↦ exp (R * X ω)) :=
    ae_of_all _ fun ω ↦ add_one_le_exp _
  have hi : ∫ ω, R * X ω + 1 ∂P = R * (∫ ω, X ω ∂P) + 1 := by
    rw [integral_add (hX.const_mul R) (integrable_const 1), integral_const_mul]
    simp
  have hbound := integral_mono_ae hlin hexp hle
  simp only [Pi.add_apply] at hbound
  rw [hi, ← mgf, hmgf] at hbound
  have hmean : ∫ ω, X ω ∂P ≤ 0 := by
    nlinarith
  refine lt_of_le_of_ne hmean ?_
  intro heq
  apply hne
  have heqae := (integral_eq_iff_of_ae_le hlin hexp hle).mp (by
    simp only [Pi.add_apply]
    rw [hi, heq]
    simpa [mgf] using hmgf.symm)
  filter_upwards [heqae] with ω hω
  by_contra hx
  exact (add_one_lt_exp (mul_ne_zero hR.ne' hx)).ne hω

/-- Negative mean and an exponential moment at a positive rate where the moment-generating
function is at least one give an adjustment coefficient no larger than that rate. -/
theorem exists_adjustmentCoefficient (hmean : ∫ ω, X ω ∂P < 0) (hr : 0 < r)
    (hmgf : 1 ≤ mgf X P r) : ∃ R, 0 < R ∧ R ≤ r ∧ mgf X P R = 1 := by
  have hX : Integrable X P := Integrable.of_integral_ne_zero hmean.ne
  have hexp : Integrable (fun ω ↦ exp (r * X ω)) P :=
    mgf_pos_iff.mp (lt_of_lt_of_le zero_lt_one hmgf)
  have hd := TauCeti.hasDerivWithinAt_mgf_zero hX hr hexp
  have hlim : Tendsto (slope (mgf X P) 0) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂P)) := by
    simpa only [Ici_sdiff_left] using hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hsmall := hlim.eventually (Iio_mem_nhds hmean)
  have hsome : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < r ∧ slope (mgf X P) 0 t < 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr), hsmall]
      with t ht htr hs
    exact ⟨ht, htr, hs⟩
  obtain ⟨t, ht, htr, hslope⟩ := hsome.exists
  have htmgf : mgf X P t < 1 := by
    simp only [slope_def_field, mgf_zero, sub_zero] at hslope
    have := (div_lt_iff₀ ht).mp hslope
    linarith
  have hcont := (TauCeti.continuousOn_mgf_Icc (a := 0) (by simp) hexp).mono
    (Icc_subset_Icc ht.le le_rfl)
  obtain ⟨R, hR, heq⟩ := intermediate_value_Icc htr.le hcont ⟨htmgf.le, hmgf⟩
  exact ⟨R, ht.trans_le hR.1, hR.2, heq⟩

end TauCeti.Probability
