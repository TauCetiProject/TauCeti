/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Linearity of Lebesgue integrals of finite sums and of weighted sums

For almost everywhere measurable, almost everywhere nonnegative real functions `f i`, the map
`ENNReal.ofReal` commutes almost everywhere with finite sums and nonnegative scalar multiples, so
the Lebesgue integral `∫⁻ x, ENNReal.ofReal (∑ i ∈ s, c i * f i x) ∂μ` expands linearly. When the
summands have the form `(g i x).toReal` for almost everywhere finite `ℝ≥0∞`-valued functions
`g i`, this recovers `∑ i ∈ s, ENNReal.ofReal (c i) * ∫⁻ x, g i x ∂μ`.

The weighted integral `∫⁻ x, w x * f x ∂μ` of `ℝ≥0∞`-valued functions is also additive in the
almost everywhere measurable function `f`, for an arbitrary weight `w`. So it is linear for finite
combinations with finite coefficients.

## Main statements

* `TauCeti.lintegral_ofReal_finsetSum`: `∫⁻ x, ENNReal.ofReal (∑ i ∈ s, f i x) ∂μ` equals
  `∑ i ∈ s, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ` for almost everywhere measurable, almost everywhere
  nonnegative `f i`.
* `TauCeti.lintegral_ofReal_finsetSum_mul`: linear expansion of
  `∫⁻ x, ENNReal.ofReal (∑ i ∈ s, c i * f i x) ∂μ` for nonnegative weights `c i`.
* `TauCeti.lintegral_ofReal_finsetSum_mul_toReal`: linear expansion of
  `∫⁻ x, ENNReal.ofReal (∑ i ∈ s, c i * (f i x).toReal) ∂μ` for almost everywhere finite
  `f i : α → ℝ≥0∞`.
* `TauCeti.lintegral_mul_add_mul_finsetSum`: linear expansion of
  `∫⁻ x, c₁ * (f x + c₂ * ∑ i ∈ s, g i x) ∂μ` for arbitrary `c₁, c₂ : ℝ≥0∞`.
* `TauCeti.lintegral_mul_add`: `∫⁻ x, w x * (f x + g x) ∂μ` is the sum of `∫⁻ x, w x * f x ∂μ` and
  `∫⁻ x, w x * g x ∂μ` for almost everywhere measurable `f` and `g` and an arbitrary weight `w`,
  which need not be measurable.
* `TauCeti.lintegral_finsetSum_mul_mul`: `∫⁻ x, (∑ i ∈ s, c i * f i x) * w x ∂μ` is
  `∑ i ∈ s, c i * ∫⁻ x, f i x * w x ∂μ` for almost everywhere measurable `f i`, finite `c i : ℝ≥0∞`
  and an arbitrary weight `w`.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Finset ι}

/-- The Lebesgue integral of `ENNReal.ofReal` of a finite sum of almost everywhere measurable,
almost everywhere nonnegative real functions is the sum of their `ENNReal.ofReal` Lebesgue
integrals. -/
theorem lintegral_ofReal_finsetSum {f : ι → α → ℝ} (hf_meas : ∀ i ∈ s, AEMeasurable (f i) μ)
    (hf_nonneg : ∀ i ∈ s, 0 ≤ᵐ[μ] f i) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ := by
  have hcongr : (fun x ↦ ENNReal.ofReal (∑ i ∈ s, f i x)) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, ENNReal.ofReal (f i x) := by
    filter_upwards [(ae_ball_iff s.countable_toSet).2 hf_nonneg] with x hx
    exact ENNReal.ofReal_sum_of_nonneg hx
  rw [lintegral_congr_ae hcongr,
    lintegral_finsetSum' s fun i hi ↦ (hf_meas i hi).ennreal_ofReal]

/-- The Lebesgue integral of `ENNReal.ofReal` of a finite nonnegative linear combination of almost
everywhere measurable, almost everywhere nonnegative real functions expands linearly. -/
theorem lintegral_ofReal_finsetSum_mul {c : ι → ℝ} {f : ι → α → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hf_meas : ∀ i ∈ s, AEMeasurable (f i) μ) (hf_nonneg : ∀ i ∈ s, 0 ≤ᵐ[μ] f i) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, c i * f i x) ∂μ =
      ∑ i ∈ s, ENNReal.ofReal (c i) * ∫⁻ x, ENNReal.ofReal (f i x) ∂μ := by
  rw [lintegral_ofReal_finsetSum (fun i hi ↦ (hf_meas i hi).const_mul (c i))
    (fun i hi ↦ (hf_nonneg i hi).mono fun _ hx ↦ mul_nonneg (hc i hi) hx)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp_rw [ENNReal.ofReal_mul (hc i hi)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The Lebesgue integral of `ENNReal.ofReal (∑ i ∈ s, c i * (f i x).toReal)` for nonnegative
weights `c i` and almost everywhere measurable, almost everywhere finite `ℝ≥0∞`-valued functions
`f i` equals `∑ i ∈ s, ENNReal.ofReal (c i) * ∫⁻ x, f i x ∂μ`. -/
theorem lintegral_ofReal_finsetSum_mul_toReal {c : ι → ℝ} {f : ι → α → ℝ≥0∞}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hf_meas : ∀ i ∈ s, AEMeasurable (f i) μ)
    (hf_fin : ∀ i ∈ s, ∀ᵐ x ∂μ, f i x ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, c i * (f i x).toReal) ∂μ =
      ∑ i ∈ s, ENNReal.ofReal (c i) * ∫⁻ x, f i x ∂μ := by
  rw [lintegral_ofReal_finsetSum_mul hc (fun i hi ↦ (hf_meas i hi).ennreal_toReal)
    (fun _ _ ↦ .of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun i hi ↦ congrArg (ENNReal.ofReal (c i) * ·) ?_
  exact lintegral_congr_ae ((hf_fin i hi).mono fun _ hx ↦ ENNReal.ofReal_toReal hx)

/-- Linear expansion of `∫⁻ x, c₁ * (f x + c₂ * ∑ i ∈ s, g i x) ∂μ` for arbitrary
`c₁, c₂ : ℝ≥0∞`, almost everywhere measurable `f`, and almost everywhere measurable `g i`. -/
theorem lintegral_mul_add_mul_finsetSum {c₁ c₂ : ℝ≥0∞}
    {f : α → ℝ≥0∞} {g : ι → α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : ∀ i ∈ s, AEMeasurable (g i) μ) :
    ∫⁻ x, c₁ * (f x + c₂ * ∑ i ∈ s, g i x) ∂μ =
      c₁ * ((∫⁻ x, f x ∂μ) + c₂ * ∑ i ∈ s, ∫⁻ x, g i x ∂μ) := by
  have hsum : AEMeasurable (fun x ↦ ∑ i ∈ s, g i x) μ := Finset.aemeasurable_fun_sum s hg
  have hadd : AEMeasurable (fun x ↦ f x + c₂ * ∑ i ∈ s, g i x) μ := hf.add (hsum.const_mul c₂)
  rw [lintegral_const_mul'' c₁ hadd, lintegral_add_left' hf,
    lintegral_const_mul'' c₂ hsum, lintegral_finsetSum' s hg]

/-- **Additivity of a weighted Lebesgue integral, without measurability of the weight.** For almost
everywhere measurable `f` and `g`, the integral of `w * (f + g)` is the sum of the integrals of
`w * f` and `w * g`, for an arbitrary function `w`. Mathlib's `MeasureTheory.lintegral_add_left'`
gives this only if one of the products `w * f` and `w * g` is almost everywhere measurable. -/
theorem lintegral_mul_add {f g : α → ℝ≥0∞} (w : α → ℝ≥0∞) (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) :
    ∫⁻ x, w x * (f x + g x) ∂μ = ∫⁻ x, w x * f x ∂μ + ∫⁻ x, w x * g x ∂μ := by
  refine le_antisymm ?_ ((le_lintegral_add _ _).trans_eq (by simp only [mul_add]))
  -- split a measurable minorant `φ` of `w * (f + g)` in the proportions `θ` and `1 - θ` in which
  -- `f` and `g` contribute to `f + g`
  obtain ⟨φ, hφ, hφ_le, hφ_eq⟩ := exists_measurable_le_lintegral_eq μ fun x ↦ w x * (f x + g x)
  let θ : α → ℝ≥0∞ := fun x ↦ if f x = ∞ then 1 else f x / (f x + g x)
  have hθ : AEMeasurable θ μ := by
    have h : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ if p.1 = ∞ then 1 else p.1 / (p.1 + p.2) :=
      Measurable.ite (measurable_fst (measurableSet_singleton ∞)) measurable_const
        (measurable_fst.div (measurable_fst.add measurable_snd))
    exact h.comp_aemeasurable (hf.prodMk hg)
  have hθ_le (x : α) : θ x ≤ 1 := by
    simp only [θ]
    split_ifs
    · exact le_rfl
    · exact ENNReal.div_le_of_le_mul (by simp)
  have hθ_f (x : α) : (f x + g x) * θ x ≤ f x := by
    simp only [θ]
    split_ifs with h
    · simp [h]
    · exact ENNReal.mul_div_le
  have hθ_g (x : α) : (f x + g x) * (1 - θ x) ≤ g x := by
    by_cases hfx : f x = ∞
    · simp [θ, hfx]
    by_cases hgx : g x = ∞
    · simp [hgx]
    by_cases h0 : f x + g x = 0
    · simp [h0]
    have h_eq : (f x + g x) * θ x = f x := by
      simp only [θ, hfx, ite_false]
      exact ENNReal.mul_div_cancel h0 (by finiteness)
    rw [ENNReal.mul_sub fun _ _ ↦ by finiteness, h_eq, mul_one,
      ENNReal.add_sub_cancel_left hfx]
  calc ∫⁻ x, w x * (f x + g x) ∂μ
      = ∫⁻ x, φ x * θ x + φ x * (1 - θ x) ∂μ := by
        rw [hφ_eq]
        exact lintegral_congr fun x ↦ by rw [← mul_add, add_tsub_cancel_of_le (hθ_le x), mul_one]
    _ = ∫⁻ x, φ x * θ x ∂μ + ∫⁻ x, φ x * (1 - θ x) ∂μ :=
        lintegral_add_left' (hφ.aemeasurable.mul hθ) _
    _ ≤ ∫⁻ x, w x * f x ∂μ + ∫⁻ x, w x * g x ∂μ := by
        refine add_le_add (lintegral_mono fun x ↦ ?_) (lintegral_mono fun x ↦ ?_)
        · calc φ x * θ x ≤ w x * (f x + g x) * θ x := by gcongr; exact hφ_le x
            _ ≤ w x * f x := by rw [mul_assoc]; gcongr; exact hθ_f x
        · calc φ x * (1 - θ x) ≤ w x * (f x + g x) * (1 - θ x) := by gcongr; exact hφ_le x
            _ ≤ w x * g x := by rw [mul_assoc]; gcongr; exact hθ_g x

/-- **Linearity of a weighted Lebesgue integral, without measurability of the weight.** A finite
linear combination with finite coefficients of almost everywhere measurable functions may be taken
out of the integral against an arbitrary function `w`. -/
theorem lintegral_finsetSum_mul_mul {c : ι → ℝ≥0∞} {f : ι → α → ℝ≥0∞} (w : α → ℝ≥0∞)
    (hc : ∀ i ∈ s, c i ≠ ∞) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, (∑ i ∈ s, c i * f i x) * w x ∂μ = ∑ i ∈ s, c i * ∫⁻ x, f i x * w x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hc hf
    simp only [Finset.sum_insert hi, mul_comm _ (w _)] at ih ⊢
    rw [lintegral_mul_add w (hf.1.const_mul _)
      (Finset.aemeasurable_fun_sum s fun j hj ↦ (hf.2 j hj).const_mul _), ih hc.2 hf.2,
      ← lintegral_const_mul' _ _ hc.1]
    simp only [mul_left_comm (w _)]

end TauCeti
