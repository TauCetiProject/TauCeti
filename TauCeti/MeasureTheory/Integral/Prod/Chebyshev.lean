/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monovary
public import Mathlib.MeasureTheory.Integral.Prod

import TauCeti.Algebra.Order.Rearrangement

/-!
# Chebyshev's association inequality

Two real functions `f` and `g` that vary together are positively correlated: if `f` and `g`
monovary, `μ` is a finite measure on `α`, and `f`, `g` and `f g` are integrable, then
`(∫ f) (∫ g) ≤ μ(α) ∫ f g`. This is the integral form of Mathlib's
`Monovary.sum_mul_sum_le_card_mul_sum`, and is proved by integrating the rearrangement inequality
`f x g y + f y g x ≤ f x g x + f y g y` over `μ.prod μ`.

## Main statements

* `Monovary.integral_mul_integral_le`: Chebyshev's association inequality for a finite measure.
* `Monovary.lintegral_mul_lintegral_le`: the same for lower integrals of functions with values in
  `[0, ∞]`, for every measure and without measurability assumptions.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952, Theorem 236.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- **Chebyshev's association inequality.** If two real functions `f` and `g` monovary, and `f`,
`g` and `f * g` are integrable for a finite measure `μ`, then `(∫ f) * ∫ g ≤ μ(α) * ∫ f * g`. Under
a probability measure this says that `f` and `g` are positively correlated. -/
theorem Monovary.integral_mul_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : α → ℝ} (h : Monovary f g) (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ μ.real univ * ∫ x, f x * g x ∂μ := by
  have hle : ∫ z : α × α, (f z.1 * g z.2 + g z.1 * f z.2) ∂μ.prod μ ≤
      ∫ z : α × α, (f z.1 * g z.1 + f z.2 * g z.2) ∂μ.prod μ :=
    integral_mono ((hf.mul_prod hg).add (hg.mul_prod hf)) ((hfg.comp_fst μ).add (hfg.comp_snd μ))
      fun z ↦ by simpa only [mul_comm (g z.1) (f z.2)] using h.mul_add_mul_le_mul_add_mul z.1 z.2
  rw [integral_add (hf.mul_prod hg) (hg.mul_prod hf),
    integral_add (hfg.comp_fst μ) (hfg.comp_snd μ), integral_prod_mul, integral_prod_mul,
    integral_fun_fst (fun x ↦ f x * g x), integral_fun_snd (fun x ↦ f x * g x), smul_eq_mul] at hle
  linarith

/-- The rearrangement inequality `f x g y + g x f y ≤ f x g x + f y g y` for functions with values
in `[0, ∞]` that monovary. -/
private theorem Monovary.mul_add_mul_le {α : Type*} {f g : α → ℝ≥0∞} (h : Monovary f g) (x y : α) :
    f x * g y + g x * f y ≤ f x * g x + f y * g y := by
  rw [mul_comm (g x)]
  rcases lt_trichotomy (g x) (g y) with hxy | hxy | hxy
  · exact TauCeti.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd (h hxy) hxy.le
  · rw [hxy]
  · rw [add_comm, add_comm (f x * g x)]
    exact TauCeti.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd (h hxy) hxy.le

/-- A function whose lower integral is nonzero is bounded below by a positive constant on a
measurable set of positive measure. -/
private theorem exists_measurableSet_le_of_lintegral_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} (hf : ∫⁻ x, f x ∂μ ≠ 0) :
    ∃ c ≠ 0, ∃ A, MeasurableSet A ∧ μ A ≠ 0 ∧ ∀ x ∈ A, c ≤ f x := by
  obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq μ f
  rw [hfg, Ne, lintegral_eq_zero_iff hg] at hf
  by_contra! h
  refine hf (ae_iff.2 ?_)
  have hU : {x | ¬g x = 0} ⊆ ⋃ n : ℕ, {x | (n : ℝ≥0∞)⁻¹ ≤ g x} := fun x hx ↦ by
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
    exact mem_iUnion.2 ⟨n, hn.le⟩
  refine measure_mono_null hU (measure_iUnion_null fun n ↦ ?_)
  by_contra hn
  obtain ⟨x, hx, hlt⟩ := h _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)) _
    (measurableSet_le measurable_const hg) hn
  exact hlt.not_ge ((mem_ofPred_eq ▸ hx).trans (hgf x))

/-- **Chebyshev's association inequality for lower integrals.** If two functions `f` and `g` with
values in `[0, ∞]` monovary, then `(∫⁻ f) * ∫⁻ g ≤ μ(α) * ∫⁻ f * g` for every measure `μ`; neither
function need be measurable. -/
theorem Monovary.lintegral_mul_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ≥0∞} (h : Monovary f g) :
    (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ ≤ μ univ * ∫⁻ x, f x * g x ∂μ := by
  set F := ∫⁻ x, f x ∂μ
  set G := ∫⁻ x, g x ∂μ
  set I := ∫⁻ x, f x * g x ∂μ
  rcases eq_or_ne (μ univ) ∞ with hμ | hμ
  · -- For infinite `μ` it suffices that `I ≠ 0` when `F ≠ 0` and `G ≠ 0`.
    rcases eq_or_ne F 0 with hF | hF
    · simp [hF]
    rcases eq_or_ne G 0 with hG | hG
    · simp [hG]
    suffices hI : I ≠ 0 by rw [hμ, ENNReal.top_mul hI]; exact le_top
    obtain ⟨a, ha, A, hA, hμA, hfA⟩ := exists_measurableSet_le_of_lintegral_ne_zero hF
    obtain ⟨b, hb, B, hB, hμB, hgB⟩ := exists_measurableSet_le_of_lintegral_ne_zero hG
    have key {C : Set α} (hC : MeasurableSet C) (hμC : μ C ≠ 0)
        (hle : ∀ x ∈ C, a ≤ f x ∧ b ≤ g x) : I ≠ 0 := by
      refine ((pos_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero ha hb) hμC)).trans_le ?_).ne'
      rw [← setLIntegral_const]
      exact (setLIntegral_mono' hC fun x hx ↦ mul_le_mul' (hle x hx).1 (hle x hx).2).trans
        (setLIntegral_le_lintegral _ _)
    -- One of the two superlevel sets contains the other.
    by_cases hAB : ∀ x ∈ A, b ≤ g x
    · exact key hA hμA fun x hx ↦ ⟨hfA x hx, hAB x hx⟩
    · push Not at hAB
      obtain ⟨x, hx, hxb⟩ := hAB
      exact key hB hμB fun y hy ↦ ⟨(hfA x hx).trans (h (hxb.trans_le (hgB y hy))), hgB y hy⟩
  · -- Integrate the rearrangement inequality first over `y`, then over `x`.
    have hx (x : α) : f x * G + g x * F ≤ f x * g x * μ univ + I :=
      calc f x * G + g x * F ≤ ∫⁻ y, f x * g y ∂μ + ∫⁻ y, g x * f y ∂μ :=
            add_le_add (lintegral_const_mul_le _ _) (lintegral_const_mul_le _ _)
        _ ≤ ∫⁻ y, f x * g y + g x * f y ∂μ := le_lintegral_add _ _
        _ ≤ ∫⁻ y, f x * g x + f y * g y ∂μ := lintegral_mono (h.mul_add_mul_le x)
        _ = f x * g x * μ univ + I := by
            rw [lintegral_add_left measurable_const, lintegral_const]
    have h2 : 2 * (F * G) ≤ 2 * (μ univ * I) :=
      calc 2 * (F * G) = F * G + G * F := by rw [two_mul, mul_comm G F]
        _ ≤ ∫⁻ x, f x * G ∂μ + ∫⁻ x, g x * F ∂μ :=
            add_le_add (lintegral_mul_const_le _ _) (lintegral_mul_const_le _ _)
        _ ≤ ∫⁻ x, f x * G + g x * F ∂μ := le_lintegral_add _ _
        _ ≤ ∫⁻ x, f x * g x * μ univ + I ∂μ := lintegral_mono hx
        _ = 2 * (μ univ * I) := by
            rw [lintegral_add_right _ measurable_const, lintegral_mul_const' _ _ hμ,
              lintegral_const, two_mul, mul_comm I]
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2
