/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Order.AtCusp
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# Fourier parity and orders at irregular cusps

If the negative translation `-[1,h;0,1]` belongs to the group of a weight-`k`
modular form, then `f(z+h) = (-1)^k f(z)`. Its expansion in `q₂ₕ` therefore
has coefficients only in degrees of the same parity as `k`.

At an irregular cusp the negative translation by the projective width belongs
to the group. For a nonzero odd-weight form, its leading `q₂ₕ` degree is odd,
so the width-normalized order is `m + 1/2` for a nonnegative integer `m`.
In particular the form vanishes at that cusp. In even weight the same convention
gives integral order, including for the zero form. The period in these statements
is twice the projective width, independently of the weight.

For a positive projective width, a nonzero form has nonzero doubled-width expansion
(`TauCeti.ModularForm.qExpansion_two_mul_widthInfty_ne_zero`). A negative translation by
the width suffices for the leading degree to have the parity of the weight
(`TauCeti.ModularForm.even_qExpansion_order_toNat_iff_even_weight_of_neg_upperRightHom_mem`).
When the width is zero, this translation is `-1` and forces the weight of a nonzero form
to be even.

For any subgroup, `TauCeti.ModularForm.fract_orderAtCusp` computes the fractional part
of a nonzero form's order. Two such half-integral orders give an extra unit in the
integral part of the order of the product (`TauCeti.ModularForm.floor_orderAtCusp_mul`).
For example, doubled-width exponents `1` and `3` give orders `1/2` and `3/2`, so the
integral part of the product order is `2`.

The statements are at infinity; applying them to an integral slash of a form
gives the corresponding statements at the represented cusp.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §§2.4 and 3.6,
  with the corrected irregular-cusp order convention in the errata to pp. 74–75.

The order is the existing `TauCeti.orderAtCusp`; coefficient uniqueness uses
Mathlib's `ModularFormClass.qExpansion_coeff_unique`.
-/

public noncomputable section

open Matrix.GeneralLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace TauCeti.ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
variable {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k]

/-- A negative translation forces the `q₂ₕ` coefficients to transform by the
same sign as the weight. -/
theorem neg_one_pow_mul_qExpansion_coeff_eq_neg_one_zpow_mul (f : F) (hh : 0 < h)
    (hΓ : -upperRightHom h ∈ Γ) (n : ℕ) :
    (-1 : ℂ) ^ n * (qExpansion (2 * h) f).coeff n =
      (-1 : ℂ) ^ k * (qExpansion (2 * h) f).coeff n := by
  have hperiod : 2 * h ∈ Γ.strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff]
    -- Squaring the negative translation gives the positive translation by twice the width.
    have hs := Γ.pow_mem hΓ 2
    rw [neg_sq, ← AddChar.map_nsmul_eq_pow, two_nsmul, ← two_mul] at hs
    exact hs
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods (by positivity) hperiod⟩
  have hq (z : ℍ) : Function.Periodic.qParam (2 * h) (h +ᵥ z : ℍ) =
      -Function.Periodic.qParam (2 * h) z := by
    have hhalf : ((2 * h : ℝ) : ℂ) / 2 = (h : ℂ) := by push_cast; ring
    have H := TauCeti.Periodic.qParam_add_half (h := 2 * h) (by positivity) (z : ℂ)
    rw [hhalf, add_comm] at H
    simpa only [coe_vadd] using H
  have hsign : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  have hsum (z : ℍ) : HasSum (fun m : ℕ ↦
      (((-1 : ℂ) ^ k)⁻¹ * ((-1 : ℂ) ^ m * (qExpansion (2 * h) f).coeff m)) •
        Function.Periodic.qParam (2 * h) z ^ m) (f z) := by
    have H := (_root_.ModularForm.hasSum_qExpansion f (by positivity : 0 < 2 * h)
      hperiod (h +ᵥ z)).mul_left (((-1 : ℂ) ^ k)⁻¹)
    rw [SlashInvariantForm.vadd_apply_of_neg_upperRightHom_mem f hΓ, hq,
      inv_mul_cancel_left₀ hsign] at H
    refine H.congr_fun fun m ↦ ?_
    simp only [smul_eq_mul]
    rw [neg_pow (Function.Periodic.qParam (2 * h) z)]
    ring
  exact (inv_mul_eq_iff_eq_mul₀ hsign).mp
    (ModularFormClass.qExpansion_coeff_unique (f := f)
      (by positivity : 0 < 2 * h) hperiod hsum n)

/-- Nonzero `q₂ₕ` coefficients have the same parity as the weight when a negative
translation by `h` belongs to the group. -/
theorem even_qExpansion_index_iff_even_weight (f : F) (hh : 0 < h)
    (hΓ : -upperRightHom h ∈ Γ) {n : ℕ} (hn : (qExpansion (2 * h) f).coeff n ≠ 0) :
    Even n ↔ Even k := by
  have hs := mul_right_cancel₀ hn
    (neg_one_pow_mul_qExpansion_coeff_eq_neg_one_zpow_mul f hh hΓ n)
  rw [← neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1), hs,
    neg_one_zpow_eq_ite]
  by_cases hk : Even k <;> norm_num [hk]

/-- Coefficients whose parity differs from the weight vanish in the doubled-period
expansion at a negative translation. -/
theorem qExpansion_coeff_eq_zero_of_parity_ne (f : F) (hh : 0 < h)
    (hΓ : -upperRightHom h ∈ Γ) {n : ℕ} (hn : ¬(Even n ↔ Even k)) :
    (qExpansion (2 * h) f).coeff n = 0 := by
  by_contra hc
  exact hn (even_qExpansion_index_iff_even_weight f hh hΓ hc)

/-- Every odd-weight modular form vanishes at an irregular cusp, including the
zero form. -/
theorem isZeroAtImInfty_of_odd_of_not_isRegularAtInfty [Γ.IsArithmetic]
    (f : F) (hk : Odd k) (hΓ : ¬Γ.IsRegularAtInfty) :
    IsZeroAtImInfty f := by
  have hzero : (qExpansion (2 * Γ.widthInfty) f).coeff 0 = 0 :=
    qExpansion_coeff_eq_zero_of_parity_ne f Γ.widthInfty_pos
      (Γ.neg_upperRightHom_widthInfty_mem_of_not_isRegularAtInfty hΓ)
      (by simpa using Int.not_even_iff_odd.mpr hk)
  simpa only [IsZeroAtImInfty, Filter.ZeroAtFilter, hzero] using
    ModularFormClass.tendsto_atImInfty f
    (mul_pos (by norm_num) Γ.widthInfty_pos) Γ.two_mul_widthInfty_mem_strictPeriods

include k in
/-- For positive projective width the expansion of a nonzero form at twice that width
is nonzero. -/
theorem qExpansion_two_mul_widthInfty_ne_zero (f : F) (hf : (f : ℍ → ℂ) ≠ 0)
    (hw : 0 < Γ.widthInfty) :
    qExpansion (2 * Γ.widthInfty) f ≠ 0 := by
  have hw₂ := mul_pos (by norm_num : (0 : ℝ) < 2) hw
  have hp := Γ.two_mul_widthInfty_mem_strictPeriods
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hw₂ hp⟩
  exact (UpperHalfPlane.qExpansion_eq_zero_iff hw₂
    (SlashInvariantFormClass.periodic_comp_ofComplex f hp)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)).not.mpr hf

/-- Under a negative translation by the projective width, the doubled-width leading degree
of a nonzero form has the parity of its weight. At width zero the negative translation is
`-1`, so the weight is even and the order convention gives zero. -/
theorem even_qExpansion_order_toNat_iff_even_weight_of_neg_upperRightHom_mem
    (f : F) (hf : (f : ℍ → ℂ) ≠ 0) (hneg : -upperRightHom Γ.widthInfty ∈ Γ) :
    Even (qExpansion (2 * Γ.widthInfty) f).order.toNat ↔ Even k := by
  rcases Γ.widthInfty_nonneg.eq_or_lt with hw | hw
  · have hzero := qExpansionOrderAtCusp_zero_width (g := ⇑f)
    rw [qExpansionOrderAtCusp_def, Int.natCast_eq_zero] at hzero
    rw [← hw, mul_zero, hzero]
    refine iff_of_true (by simp) ?_
    by_contra hk
    apply hf
    funext z
    have h := SlashInvariantForm.vadd_apply_of_neg_upperRightHom_mem f hneg z
    rw [← hw, zero_vadd, (Int.not_even_iff_odd.mp hk).neg_one_zpow, neg_one_mul] at h
    rw [Pi.zero_apply]
    linear_combination h / 2
  exact even_qExpansion_index_iff_even_weight f hw hneg
    (PowerSeries.coeff_order (qExpansion_two_mul_widthInfty_ne_zero f hf hw))

/-- A negative translation by the projective width forces the doubled-width leading
degree of a nonzero form of odd weight to be odd. -/
theorem odd_qExpansion_order_of_neg_upperRightHom_mem (f : F) (hf : (f : ℍ → ℂ) ≠ 0)
    (hk : Odd k) (hneg : -upperRightHom Γ.widthInfty ∈ Γ) :
    Odd (qExpansion (2 * Γ.widthInfty) f).order.toNat :=
  Nat.not_even_iff_odd.mp
    ((even_qExpansion_order_toNat_iff_even_weight_of_neg_upperRightHom_mem f hf hneg).not.mpr
      (Int.not_even_iff_odd.mpr hk))

/-- The nonzero leading coefficient at an irregular cusp has the parity of the weight. -/
theorem even_qExpansion_order_toNat_iff_even_weight [Γ.IsArithmetic]
    (f : F) (hf : (f : ℍ → ℂ) ≠ 0) (hΓ : ¬Γ.IsRegularAtInfty) :
    Even (qExpansion (2 * Γ.widthInfty) f).order.toNat ↔ Even k :=
  even_qExpansion_order_toNat_iff_even_weight_of_neg_upperRightHom_mem f hf
    (Γ.neg_upperRightHom_widthInfty_mem_of_not_isRegularAtInfty hΓ)

/-- A nonzero odd-weight form at an irregular cusp has odd leading degree in
the expansion of period twice the projective width. -/
theorem odd_qExpansion_order_of_not_isRegularAtInfty [Γ.IsArithmetic]
    (f : F) (hf : (f : ℍ → ℂ) ≠ 0) (hk : Odd k) (hΓ : ¬Γ.IsRegularAtInfty) :
    Odd (qExpansion (2 * Γ.widthInfty) f).order.toNat :=
  odd_qExpansion_order_of_neg_upperRightHom_mem f hf hk
    (Γ.neg_upperRightHom_widthInfty_mem_of_not_isRegularAtInfty hΓ)

/-- The order of a nonzero odd-weight form at an irregular cusp is a strictly
half-integral nonnegative number, with the doubled-width convention. -/
theorem exists_orderAtCusp_eq_natCast_add_half_of_odd_of_not_isRegularAtInfty [Γ.IsArithmetic]
    (f : F) (hf : (f : ℍ → ℂ) ≠ 0) (hk : Odd k) (hΓ : ¬Γ.IsRegularAtInfty) :
    ∃ m : ℕ, TauCeti.orderAtCusp Γ.widthInfty f = (m : ℚ) + 1 / 2 := by
  obtain ⟨m, hm⟩ := odd_qExpansion_order_of_not_isRegularAtInfty f hf hk hΓ
  refine ⟨m, ?_⟩
  rw [TauCeti.orderAtCusp_def, TauCeti.qExpansionOrderAtCusp_def, hm]
  push_cast
  ring

/-- In even weight the cusp order is integral at every cusp, using its projective width. -/
theorem exists_orderAtCusp_eq_natCast_of_even [Γ.IsArithmetic]
    (f : F) (hk : Even k) :
    ∃ m : ℕ, TauCeti.orderAtCusp Γ.widthInfty f = m := by
  have hper : Function.Periodic (f ∘ ofComplex) Γ.widthInfty := by
    by_cases hΓ : Γ.IsRegularAtInfty
    · exact SlashInvariantFormClass.periodic_comp_ofComplex f (Γ.isRegularAtInfty_iff.mp hΓ)
    · apply UpperHalfPlane.periodic_comp_ofComplex
      intro z
      rw [SlashInvariantForm.vadd_apply_of_neg_upperRightHom_mem f
        (Γ.neg_upperRightHom_widthInfty_mem_of_not_isRegularAtInfty hΓ),
        hk.neg_one_zpow, one_mul]
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods
    (mul_pos (by norm_num) Γ.widthInfty_pos) Γ.two_mul_widthInfty_mem_strictPeriods⟩
  refine ⟨(qExpansion Γ.widthInfty f).order.toNat, ?_⟩
  simpa only [TauCeti.qExpansionOrderAtCusp_def, Int.cast_natCast] using
    TauCeti.orderAtCusp_eq_qExpansionOrderAtCusp Γ.widthInfty_pos hper
      (ModularFormClass.bdd_at_infty f) (ModularFormClass.holo f)

open Classical in
/-- The fractional part of the geometric cusp order of a nonzero form is a half exactly
when the projective width is not a strict period and the weight is odd. For discrete
periods the first condition means that the cusp is irregular. -/
theorem fract_orderAtCusp (f : F) (hf : (f : ℍ → ℂ) ≠ 0) :
    Int.fract (orderAtCusp Γ.widthInfty f) =
      if Γ.widthInfty ∉ Γ.strictPeriods ∧ Odd k then 1 / 2 else 0 := by
  rcases Γ.widthInfty_nonneg.eq_or_lt with hw | hw
  · simp [← hw, orderAtCusp_def, qExpansionOrderAtCusp_zero_width]
  by_cases hp : Γ.widthInfty ∈ Γ.strictPeriods
  · have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hw hp⟩
    rw [orderAtCusp_eq_qExpansionOrderAtCusp hw
      (SlashInvariantFormClass.periodic_comp_ofComplex f hp)
      (ModularFormClass.bdd_at_infty f) (ModularFormClass.holo f), Int.fract_intCast,
      ite_eq_right (fun h ↦ h.1 hp)]
  -- Only the negative translation can account for this projective period.
  have hmem : upperRightHom Γ.widthInfty ∈ Γ.adjoinNegOne :=
    Subgroup.mem_strictPeriods_iff.mp Γ.widthInfty_mem_periods
  have hneg := (Subgroup.mem_adjoinNegOne_iff.mp hmem).resolve_left
    (mt Subgroup.mem_strictPeriods_iff.mpr hp)
  rw [orderAtCusp_def, qExpansionOrderAtCusp_def, Int.cast_natCast, ← Nat.cast_ofNat (R := ℚ),
    Int.fract_div_natCast_eq_div_natCast_mod]
  by_cases hk : Odd k
  · have hn := odd_qExpansion_order_of_neg_upperRightHom_mem f hf hk hneg
    simp [hp, hk, Nat.odd_iff.mp hn]
  · have hn := (even_qExpansion_order_toNat_iff_even_weight_of_neg_upperRightHom_mem f hf hneg).mpr
      (Int.not_odd_iff_even.mp hk)
    simp [hk, Nat.even_iff.mp hn]

open Classical in
/-- The integral part of the geometric order of a product of two nonzero forms is the
sum of the integral parts, plus one when both weights are odd and the projective width
is not a strict period. -/
theorem floor_orderAtCusp_mul {l : ℤ} {G : Type*} [FunLike G ℍ ℂ] [ModularFormClass G Γ l]
    (f : F) (g : G) (hf : (f : ℍ → ℂ) ≠ 0) (hg : (g : ℍ → ℂ) ≠ 0) :
    ⌊orderAtCusp Γ.widthInfty (⇑f * ⇑g)⌋ =
      ⌊orderAtCusp Γ.widthInfty f⌋ + ⌊orderAtCusp Γ.widthInfty g⌋ +
        if Γ.widthInfty ∉ Γ.strictPeriods ∧ Odd k ∧ Odd l then 1 else 0 := by
  rcases Γ.widthInfty_nonneg.eq_or_lt with hw | hw
  · simp [← hw, orderAtCusp_def, qExpansionOrderAtCusp_zero_width]
  have hw₂ := mul_pos (by norm_num : (0 : ℝ) < 2) hw
  have hp := Γ.two_mul_widthInfty_mem_strictPeriods
  rw [orderAtCusp_mul (ModularFormClass.analyticAt_cuspFunction_zero f hw₂ hp)
    (ModularFormClass.analyticAt_cuspFunction_zero g hw₂ hp)
    (analyticOrderAt_cuspFunction_ne_top hw₂ hp hf)
    (analyticOrderAt_cuspFunction_ne_top hw₂ hp hg), Int.floor_add_eq,
    fract_orderAtCusp f hf, fract_orderAtCusp g hg]
  by_cases hΓ : Γ.widthInfty ∈ Γ.strictPeriods
  · simp [hΓ]
  by_cases hk : Odd k <;> by_cases hl : Odd l <;> norm_num [hΓ, hk, hl]

end TauCeti.ModularForm
