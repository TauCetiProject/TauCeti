/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Quantitative

/-!
# The optimal Marcinkiewicz constant between weak type `(1, 1)` and `L^∞`

Marcinkiewicz interpolation between weak type `(1, 1)` with constant `A` and the `L^∞` bound with
constant `B` gives, for `1 < p < ∞` and `p' = p / (p - 1)`, the bounds

`‖T f‖_p ≤ p' A ^ (1 / p) B ^ (1 / p') ‖f‖_p`,
`‖T f‖_{p, ∞} ≤ p' A ^ (1 / p) B ^ (1 / p') ‖f‖_{p, ∞}`

(`TauCeti.eLpNorm_le_mul_of_le_eLpNormEssSup_of_memLp`,
`TauCeti.eLorentzNorm_top_le_mul_of_le_eLpNormEssSup_of_memLorentz`). This file shows that neither
constant can be lowered, for any `p`, `A` and `B`, already for operators acting on functions on the
half-line `(0, ∞)` with Lebesgue measure. This measure is σ-finite, so the condition in
those theorems that the norm has σ-finite support holds for every function in `L^∞` and does not
appear here.

One operator is extremal for every `p` simultaneously, the rescaled Hardy average

`T g x = A x⁻¹ ∫_{(0, (B / A) x]} ‖g‖`.

It is dominated by `A x⁻¹ ‖g‖₁`, which exceeds `c` only for `x < A ‖g‖₁ / c`, so it is of weak type
`(1, 1)` with constant `A`; and it is `B` times an average of `‖g‖`, so it is bounded on `L^∞` with
constant `B`. On the other hand:

* by the optimality of the constant in Hardy's inequality (`TauCeti.hardy_sharp`), the norm of `T`
  on `Lᵖ` is `p' A ^ (1 / p) B ^ (1 / p')`;
* `T` multiplies the power `t ↦ t ^ (-1 / p)`, which has weak `Lᵖ` gauge `1`, by
  `p' A ^ (1 / p) B ^ (1 / p')`, so the weak bound is an equality for it.

## Main statements

* `TauCeti.exists_marcinkiewicz_extremal`: for `A, B > 0` there is an operator of weak type
  `(1, 1)` with constant `A` and with `L^∞` constant `B` whose strong and weak `Lᵖ` bounds have no
  smaller constant than `p' A ^ (1 / p) B ^ (1 / p')`, for all `1 < p < ∞` at once.
* `TauCeti.isLeast_marcinkiewicz_strong_constant`,
  `TauCeti.isLeast_marcinkiewicz_weak_constant`: `p' A ^ (1 / p) B ^ (1 / p')` is the least constant
  in the strong and in the weak interpolation theorem.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Theorems 2.2.3–2.2.5 and §3.2.a.
* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 327.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal NNReal

variable {E : Type*} [SeminormedAddCommGroup E] {A B : ℝ≥0} {p : ℝ}

/-! ### The rescaled Hardy average -/

/-- The rescaled Hardy average `g ↦ (x ↦ A x⁻¹ ∫_{(0, (B / A) x]} ‖g‖)`. It vanishes for `x ≤ 0`,
where the interval of integration is empty. -/
private noncomputable def hardyScaled (A B : ℝ≥0) (g : ℝ → E) (x : ℝ) : ℝ≥0∞ :=
  A / ENNReal.ofReal x * ∫⁻ t in Ioc 0 (B / A * x), ‖g t‖ₑ

private theorem measurable_hardyScaled (A B : ℝ≥0) (g : ℝ → E) : Measurable (hardyScaled A B g) :=
  (measurable_const.div ENNReal.measurable_ofReal).mul
    ((monotone_setLIntegral_Ioc _ 0).measurable.comp (measurable_const_mul _))

private theorem hardyScaled_add_le {g : ℝ → E} (h : ℝ → E)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) (x : ℝ) :
    hardyScaled A B (g + h) x ≤ hardyScaled A B g x + hardyScaled A B h x := by
  rw [hardyScaled, hardyScaled, hardyScaled, ← mul_add,
    ← lintegral_add_left' (hg.mono_measure (Measure.restrict_mono_set _ Ioc_subset_Ioi_self)).eNorm]
  gcongr
  exact eNorm_add_le _ _

private theorem hardyScaled_smul [NormedSpace ℝ E] (a : ℝ) (g : ℝ → E) (x : ℝ) :
    hardyScaled A B (a • g) x = ‖a‖ₑ * hardyScaled A B g x := by
  simp only [hardyScaled, Pi.smul_apply, eNorm_smul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top, mul_left_comm]

/-- The rescaled Hardy average is of weak type `(1, 1)` with constant `A`: it is at most
`A ‖g‖₁ x⁻¹`, and `x ↦ x⁻¹` has weak `L¹` gauge `1` on `(0, ∞)`. -/
private theorem mul_measure_lt_hardyScaled_le (A B : ℝ≥0) (g : ℝ → E) (c : ℝ≥0∞) :
    c * volume.restrict (Ioi 0) {x | c < hardyScaled A B g x} ≤ A * ∫⁻ t in Ioi 0, ‖g t‖ₑ := by
  set M : ℝ≥0∞ := A * ∫⁻ t in Ioi 0, ‖g t‖ₑ
  have hT : AEStronglyMeasurable (hardyScaled A B g) (volume.restrict (Ioi 0)) :=
    (measurable_hardyScaled A B g).aestronglyMeasurable
  have hinv : AEStronglyMeasurable (fun x : ℝ => x⁻¹) (volume.restrict (Ioi 0)) :=
    measurable_inv.aestronglyMeasurable
  have hle : ∀ᵐ x ∂volume.restrict (Ioi 0), ‖hardyScaled A B g x‖ₑ ≤ ‖M * ‖x⁻¹‖ₑ‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [eNorm_eq_self, eNorm_eq_self, Real.eNorm_of_nonneg (inv_nonneg.2 hx.le),
      ENNReal.ofReal_inv_of_pos hx, ← div_eq_mul_inv, hardyScaled, ← ENNReal.mul_div_right_comm]
    exact ENNReal.div_le_div_right
      (mul_le_mul_right (lintegral_mono_set Ioc_subset_Ioi_self) _) _
  have hone : eLorentzNorm (fun x : ℝ => x⁻¹) 1 ∞ (volume.restrict (Ioi 0)) = 1 := by
    simpa [Real.rpow_neg_one] using eLorentzNorm_rpow_neg_inv_Ioi one_ne_zero ENNReal.one_ne_top
  calc c * volume.restrict (Ioi 0) {x | c < hardyScaled A B g x}
      ≤ eLorentzNorm (hardyScaled A B g) 1 ∞ (volume.restrict (Ioi 0)) := by
        rw [eLorentzNorm_top_eq_iSup_mul_measure_rpow hT one_ne_zero ENNReal.one_ne_top]
        exact le_iSup_of_le c (by simp)
    _ ≤ eLorentzNorm (fun x : ℝ => M * ‖x⁻¹‖ₑ) 1 ∞ (volume.restrict (Ioi 0)) :=
        eLorentzNorm_mono_eNorm_ae hT hle
    _ = M := by
        rw [eLorentzNorm_const_mul_ennreal _ hinv.eNorm.aestronglyMeasurable,
          eLorentzNorm_eNorm hinv, hone, mul_one]

/-- For `x > 0`, the prefactor `A / x` is `B` divided by the length of `(0, (B / A) x]`. -/
private theorem div_ofReal_eq (hA : A ≠ 0) (hB : B ≠ 0) {x : ℝ} (hx : 0 < x) :
    (A : ℝ≥0∞) / ENNReal.ofReal x = B / ENNReal.ofReal (B / A * x) := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos hx,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- The rescaled Hardy average is bounded on `L^∞` with constant `B`. -/
private theorem hardyScaled_le_mul_eLpNormEssSup (hA : A ≠ 0) (hB : B ≠ 0) (g : ℝ → E) (x : ℝ) :
    hardyScaled A B g x ≤ B * eLpNormEssSup g (volume.restrict (Ioi 0)) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [hardyScaled, Ioc_eq_empty (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx))]
    simp
  rw [hardyScaled, div_ofReal_eq hA hB hx, ← ENNReal.mul_div_right_comm, mul_div_assoc,
    eLpNormEssSup_eq_essSup_eNorm]
  gcongr
  calc (∫⁻ t in Ioc 0 (B / A * x), ‖g t‖ₑ) / ENNReal.ofReal (B / A * x)
      = ⨍⁻ t in Ioc 0 (B / A * x), ‖g t‖ₑ := by rw [setLAverage_eq, Real.volume_Ioc, sub_zero]
    _ ≤ essSup (‖g ·‖ₑ) (volume.restrict (Ioc 0 (B / A * x))) := laverage_le_essSup _
    _ ≤ _ := essSup_mono_measure
        (Measure.restrict_mono_set _ Ioc_subset_Ioi_self).absolutelyContinuous

/-- The scaling factor `A ^ (1 / p) B ^ (1 - 1 / p)` raised to the power `p` is
`B ^ p (B / A) ^ (-1)`. -/
private theorem rpow_mul_rpow_rpow_eq (A : ℝ≥0) (hB : B ≠ 0) (hp : 0 < p) :
    ((A : ℝ≥0∞) ^ p⁻¹ * (B : ℝ≥0∞) ^ (1 - p⁻¹)) ^ p =
      (B : ℝ≥0∞) ^ p * ENNReal.ofReal ((B : ℝ) / A)⁻¹ := by
  have hexp : (1 - p⁻¹) * p = p - 1 := by field_simp
  have hBp : ((B : ℝ≥0∞) ^ (1 - p⁻¹)) ^ p = (B : ℝ≥0∞) ^ p / B := by
    rw [← ENNReal.rpow_mul, hexp,
      ENNReal.rpow_sub _ _ (ENNReal.coe_ne_zero.2 hB) ENNReal.coe_ne_top, ENNReal.rpow_one]
  have hAB : ENNReal.ofReal ((B : ℝ) / A)⁻¹ = A / B := by
    rw [inv_div, ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hB))]
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne', hBp, hAB]
  simp only [div_eq_mul_inv]
  ring

/-- The `p`-th moment of the rescaled Hardy average is `(A ^ (1 / p) B ^ (1 - 1 / p)) ^ p` times
that of the Hardy average `x⁻¹ ∫_{(0, x]} ‖g‖`. -/
private theorem setLIntegral_hardyScaled_rpow (hA : A ≠ 0) (hB : B ≠ 0) (hp : 0 < p)
    (g : ℝ → E) :
    ∫⁻ x in Ioi 0, hardyScaled A B g x ^ p =
      ((A : ℝ≥0∞) ^ p⁻¹ * (B : ℝ≥0∞) ^ (1 - p⁻¹)) ^ p *
        ∫⁻ x in Ioi 0, ((∫⁻ t in Ioc 0 x, ‖g t‖ₑ) / ENNReal.ofReal x) ^ p := by
  have hr : 0 < (B : ℝ) / A := by positivity
  set G : ℝ → ℝ≥0∞ := fun x => ((∫⁻ t in Ioc 0 x, ‖g t‖ₑ) / ENNReal.ofReal x) ^ p
  -- Substitute `y = (B / A) x`.
  have hsub := setLIntegral_comp_mul_left_mul_rpow G hr (S := Ioi 0) (T := Ioi 0)
    (fun s => (mul_pos_iff_of_pos_left hr).symm) 0
  simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_add, Real.rpow_neg_one] at hsub
  calc ∫⁻ x in Ioi 0, hardyScaled A B g x ^ p
      = ∫⁻ x in Ioi 0, (B : ℝ≥0∞) ^ p * G (B / A * x) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
        simp only [G]
        rw [hardyScaled, div_ofReal_eq hA hB hx, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ← ENNReal.mul_div_right_comm, mul_div_assoc]
    _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top),
          hsub, rpow_mul_rpow_rpow_eq A hB hp, mul_assoc]

section NormedSpace

variable [NormedSpace ℝ E]

/-- Below the constant `p' A ^ (1 / p) B ^ (1 - 1 / p)` the strong `Lᵖ` bound for the rescaled Hardy
average fails, by the optimality of the constant in Hardy's inequality. -/
private theorem exists_mul_eLpNorm_lt_eLpNorm_hardyScaled [NontrivialTopology E] (hA : A ≠ 0)
    (hB : B ≠ 0) (hp : 1 < p) {C : ℝ≥0∞}
    (hC : C < ENNReal.ofReal (p / (p - 1)) * (A : ℝ≥0∞) ^ p⁻¹ * (B : ℝ≥0∞) ^ (1 - p⁻¹)) :
    ∃ f : ℝ → E, MemLp f (ENNReal.ofReal p) (volume.restrict (Ioi 0)) ∧
      C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioi 0)) <
        eLpNorm (hardyScaled A B f) (ENNReal.ofReal p) (volume.restrict (Ioi 0)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hp' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp₀).ne'
  set κ : ℝ≥0∞ := (A : ℝ≥0∞) ^ p⁻¹ * (B : ℝ≥0∞) ^ (1 - p⁻¹)
  have hκp0 : κ ^ p ≠ 0 := by
    simp [κ, ENNReal.rpow_eq_zero_iff, hA, hB, hp₀.le]
  have hκptop : κ ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp₀.le (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp₀.le) ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (sub_pos.2 (inv_lt_one_of_one_lt₀ hp)).le ENNReal.coe_ne_top))
  -- Apply the optimality of Hardy's inequality below the constant `(C / κ) ^ p`.
  have hc : C ^ p / κ ^ p < ENNReal.ofReal ((p / (p - 1)) ^ p) := by
    rw [ENNReal.div_lt_iff (.inl hκp0) (.inl hκptop),
      ← ENNReal.ofReal_rpow_of_nonneg (div_pos hp₀ (sub_pos.2 hp)).le hp₀.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ENNReal.rpow_lt_rpow_iff hp₀]
    simpa only [κ, mul_assoc] using hC
  obtain ⟨g, hg, hgfin, hlt⟩ := hardy_sharp hp hc
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  -- The function `g` is finite a.e., so `f = g • x` has the same norm.
  have hfg : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖(g t).toReal • x‖ₑ = g t := by
    filter_upwards [ae_lt_top (hg.pow_const p) hgfin] with t ht
    rw [eNorm_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ← ofReal_norm x, hx,
      ENNReal.ofReal_one, mul_one,
      ENNReal.ofReal_toReal ((ENNReal.rpow_lt_top_iff_of_pos hp₀).1 ht).ne]
  have hfm : AEStronglyMeasurable (fun t => (g t).toReal • x) (volume.restrict (Ioi 0)) :=
    (hg.ennreal_toReal.aestronglyMeasurable).smul_const x
  have hf := lintegral_rpow_enorm_eq_eLpNorm_rpow hp' ENNReal.ofReal_ne_top hfm
  have hT := lintegral_rpow_enorm_eq_eLpNorm_rpow hp' ENNReal.ofReal_ne_top
    (measurable_hardyScaled A B fun t => (g t).toReal • x).aestronglyMeasurable
      (μ := volume.restrict (Ioi 0))
  simp only [ENNReal.toReal_ofReal hp₀.le, eNorm_eq_self] at hf hT
  rw [lintegral_congr_ae (hfg.mono fun t ht => by rw [ht])] at hf
  rw [setLIntegral_hardyScaled_rpow hA hB hp₀] at hT
  refine ⟨fun t => (g t).toReal • x, ?_, ?_⟩
  · rw [memLp_iff_eLpNorm_of_ne_zero hp', ← ENNReal.rpow_lt_top_iff_of_pos hp₀, ← hf]
    exact hgfin.lt_top
  rw [← ENNReal.rpow_lt_rpow_iff hp₀, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← hf, ← hT,
    ← ENNReal.mul_div_cancel hκp0 hκptop (b := C ^ p), mul_assoc]
  refine (ENNReal.mul_lt_mul_iff_right hκp0 hκptop).2 (hlt.trans_eq ?_)
  refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  have : ∫⁻ t in Ioc 0 y, ‖(g t).toReal • x‖ₑ = ∫⁻ t in Ioc 0 y, g t :=
    lintegral_congr_ae (ae_mono (Measure.restrict_mono_set _ Ioc_subset_Ioi_self) hfg)
  simp only [this]

/-- The rescaled Hardy average multiplies `t ↦ t ^ (-1 / p) • x` in norm by
`p' A ^ (1 / p) B ^ (1 - 1 / p)`. -/
private theorem hardyScaled_rpow_neg_inv_smul (hA : A ≠ 0) (hB : B ≠ 0) (hp : 1 < p) (x : E)
    {y : ℝ} (hy : 0 < y) :
    hardyScaled A B (fun t => t ^ (-p⁻¹) • x) y =
      ENNReal.ofReal (p / (p - 1)) * (A : ℝ≥0∞) ^ p⁻¹ * (B : ℝ≥0∞) ^ (1 - p⁻¹) *
        ‖y ^ (-p⁻¹) • x‖ₑ := by
  have hA' : (0 : ℝ) < A := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hA)
  have hB' : (0 : ℝ) < B := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hB)
  have hr : 0 < (B : ℝ) / A := div_pos hB' hA'
  have hq : 0 < 1 - p⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hp)
  have hp' : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)
  have hpow (t : ℝ) (ht : 0 < t) :
      ‖t ^ (-p⁻¹) • x‖ₑ = ENNReal.ofReal (t ^ (-p⁻¹)) * ‖x‖ₑ := by
    rw [eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hint : ∫⁻ t in Ioc 0 (B / A * y), ‖t ^ (-p⁻¹) • x‖ₑ =
      ENNReal.ofReal ((B / A * y) ^ (1 - p⁻¹) / (1 - p⁻¹)) * ‖x‖ₑ := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm,
      setLIntegral_congr_fun measurableSet_Ioo fun t ht => hpow t ht.1,
      lintegral_mul_const' _ _ eNorm_ne_top,
      lintegral_ofReal_rpow_Ioo (by linarith) (by positivity), neg_add_eq_sub]
  -- The scaling identity between real numbers.
  have hreal : A / y * ((B / A * y) ^ (1 - p⁻¹) / (1 - p⁻¹)) =
      p / (p - 1) * (A : ℝ) ^ p⁻¹ * (B : ℝ) ^ (1 - p⁻¹) * y ^ (-p⁻¹) := by
    have h1 : p / (p - 1) = (1 - p⁻¹)⁻¹ := by
      rw [← one_div, div_eq_div_iff (sub_pos.2 hp).ne' hq.ne']
      field_simp
    simp only [h1, Real.mul_rpow hr.le hy.le, Real.div_rpow hB'.le hA'.le, Real.rpow_sub hA',
      Real.rpow_sub hy, Real.rpow_neg hy.le, Real.rpow_one]
    field_simp
  -- Its two sides in `ℝ≥0∞`.
  have hdiv : (A : ℝ≥0∞) / ENNReal.ofReal y = ENNReal.ofReal (A / y) := by
    rw [ENNReal.ofReal_div_of_pos hy, ENNReal.ofReal_coe_nnreal]
  have hconst : ENNReal.ofReal (p / (p - 1) * (A : ℝ) ^ p⁻¹ * (B : ℝ) ^ (1 - p⁻¹) * y ^ (-p⁻¹)) =
      ENNReal.ofReal (p / (p - 1)) * (A : ℝ≥0∞) ^ p⁻¹ * (B : ℝ≥0∞) ^ (1 - p⁻¹) *
        ENNReal.ofReal (y ^ (-p⁻¹)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hp'.le]
    simp only [← ENNReal.ofReal_rpow_of_pos hA', ← ENNReal.ofReal_rpow_of_pos hB',
      ENNReal.ofReal_coe_nnreal]
  rw [hardyScaled, hint, hdiv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hreal, hconst,
    hpow y hy, mul_assoc]

/-! ### Optimality of the interpolation constant -/

variable (E) [NontrivialTopology E]

/-- **An extremal operator for Marcinkiewicz interpolation between weak type `(1, 1)` and `L^∞`.**
Let `E` be a real seminormed space whose seminorm is not zero (`NontrivialTopology E`; for a normed
space this says `E ≠ 0`), and let `A, B > 0`. There is one operator `T` on `E`-valued functions on
`(0, ∞)`, with Lebesgue measure, which is

* subadditive whenever the first summand is a.e. strongly measurable, absolutely homogeneous, and
  takes measurable functions as values,
* of weak type `(1, 1)` with constant `A` and bounded on `L^∞` with constant `B`,

and for which, for every `1 < p < ∞` and with `K = p' A ^ (1 / p) B ^ (1 / p')`, `p' = p / (p - 1)`,

* the strong bound `‖T f‖_p ≤ C ‖f‖_p` fails for some `f ∈ Lᵖ` as soon as `C < K`,
* some `f` with `‖f‖_{p, ∞} = 1` has `‖T f‖_{p, ∞} = K`.

The operator is `T g x = A x⁻¹ ∫_{(0, (B / A) x]} ‖g‖`, and the function with extremal weak norm is
`t ↦ t ^ (-1 / p) • x` for a unit vector `x`. -/
theorem exists_marcinkiewicz_extremal (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ T : (ℝ → E) → ℝ → ℝ≥0∞,
      (∀ g h, AEStronglyMeasurable g (volume.restrict (Ioi 0)) → ∀ x,
        T (g + h) x ≤ T g x + T h x) ∧
      (∀ (a : ℝ) g x, T (a • g) x = ‖a‖ₑ * T g x) ∧
      (∀ g, Measurable (T g)) ∧
      (∀ g c, c * volume.restrict (Ioi 0) {x | c < T g x} ≤ A * ∫⁻ t in Ioi 0, ‖g t‖ₑ) ∧
      (∀ g x, T g x ≤ B * eLpNormEssSup g (volume.restrict (Ioi 0))) ∧
      ∀ p : ℝ, 1 < p →
        (∀ C < ENNReal.ofReal (p / (p - 1)) * (A : ℝ≥0∞) ^ p⁻¹ * (B : ℝ≥0∞) ^ (1 - p⁻¹),
          ∃ f, MemLp f (ENNReal.ofReal p) (volume.restrict (Ioi 0)) ∧
            C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioi 0)) <
              eLpNorm (T f) (ENNReal.ofReal p) (volume.restrict (Ioi 0))) ∧
        ∃ f, eLorentzNorm f (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) = 1 ∧
          eLorentzNorm (T f) (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) =
            ENNReal.ofReal (p / (p - 1)) * (A : ℝ≥0∞) ^ p⁻¹ * (B : ℝ≥0∞) ^ (1 - p⁻¹) := by
  refine ⟨hardyScaled A B, fun g h hg x => hardyScaled_add_le h hg x, hardyScaled_smul,
    measurable_hardyScaled A B, mul_measure_lt_hardyScaled_le A B,
    hardyScaled_le_mul_eLpNormEssSup hA hB, fun p hp =>
      ⟨fun C hC => exists_mul_eLpNorm_lt_eLpNorm_hardyScaled hA hB hp hC, ?_⟩⟩
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  have hx' : ‖x‖ₑ = 1 := by rw [← ofReal_norm, hx, ENNReal.ofReal_one]
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hf := eLorentzNorm_rpow_neg_inv_smul_Ioi (ENNReal.ofReal_pos.2 hp₀).ne'
    ENNReal.ofReal_ne_top x
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp₀.le, hx'] at hf
  have hfm := (memLorentz_iff.2 (hf ▸ ENNReal.one_lt_top)).aestronglyMeasurable
  refine ⟨_, hf, ?_⟩
  rw [eLorentzNorm_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) =>
      hardyScaled_rpow_neg_inv_smul hA hB hp x hy),
    eLorentzNorm_const_mul_ennreal _ hfm.eNorm.aestronglyMeasurable, eLorentzNorm_eNorm hfm, hf,
    mul_one]

/-- **The constant of the strong Marcinkiewicz theorem between weak type `(1, 1)` and `L^∞` is
optimal.** For `1 < p < ∞`, constants `A, B ≥ 0` and a real seminormed space `E` with nonzero
seminorm, `p' A ^ (1 / p) B ^ (1 / p')`, with `p' = p / (p - 1)`, is the least `C` such that
`‖T f‖_p ≤ C ‖f‖_p` for every operator `T` on `E`-valued functions on `(0, ∞)` satisfying the
hypotheses of `TauCeti.eLpNorm_le_mul_of_le_eLpNormEssSup_of_memLp` with constants `A` and `B`, and
every `f ∈ Lᵖ` with a.e. measurable image `T f`. -/
theorem isLeast_marcinkiewicz_strong_constant (hp : 1 < p) (A B : ℝ≥0) :
    IsLeast {C : ℝ≥0∞ | ∀ T : (ℝ → E) → ℝ → ℝ≥0∞,
        (∀ g h, MemLp g 1 (volume.restrict (Ioi 0)) → MemLp h ∞ (volume.restrict (Ioi 0)) →
          T (g + h) ≤ᵐ[volume.restrict (Ioi 0)] T g + T h) →
        (∀ g, MemLp g 1 (volume.restrict (Ioi 0)) → ∀ c : ℝ≥0∞,
          c * volume.restrict (Ioi 0) {x | c < T g x} ≤ A * ∫⁻ t in Ioi 0, ‖g t‖ₑ) →
        (∀ g, MemLp g ∞ (volume.restrict (Ioi 0)) →
          T g ≤ᵐ[volume.restrict (Ioi 0)]
            fun _ => B * eLpNormEssSup g (volume.restrict (Ioi 0))) →
        ∀ f, MemLp f (ENNReal.ofReal p) (volume.restrict (Ioi 0)) →
          AEMeasurable (T f) (volume.restrict (Ioi 0)) →
          eLpNorm (T f) (ENNReal.ofReal p) (volume.restrict (Ioi 0)) ≤
            C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioi 0))}
      (ENNReal.ofReal (p / (p - 1)) * (A : ℝ≥0∞) ^ p⁻¹ * (B : ℝ≥0∞) ^ (1 - p⁻¹)) := by
  refine ⟨fun T hadd hweak hinfty f hf hTf => eLpNorm_le_mul_of_le_eLpNormEssSup_of_memLp
    (fun g h hg hh _ => hadd g h hg hh) hweak (fun g hg _ => hinfty g hg) hf hTf hp
    (.inl ENNReal.coe_ne_top), fun C hC => ?_⟩
  rcases eq_or_ne A 0 with rfl | hA
  · simp [ENNReal.zero_rpow_of_pos (inv_pos.2 (zero_lt_one.trans hp))]
  rcases eq_or_ne B 0 with rfl | hB
  · simp [ENNReal.zero_rpow_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hp))]
  obtain ⟨T, hadd, -, hT, hweak, hinfty, hsharp⟩ := exists_marcinkiewicz_extremal E hA hB
  by_contra! hlt
  obtain ⟨f, hf, hfT⟩ := (hsharp p hp).1 C hlt
  exact hfT.not_ge (hC T (fun g h hg _ => .of_forall (hadd g h hg.aestronglyMeasurable))
    (fun g _ => hweak g) (fun g _ => .of_forall (hinfty g)) f hf (hT f).aemeasurable)

/-- **The constant of the weak Marcinkiewicz theorem between weak type `(1, 1)` and `L^∞` is
optimal.** For `1 < p < ∞`, constants `A, B ≥ 0` and a real seminormed space `E` with nonzero
seminorm, `p' A ^ (1 / p) B ^ (1 / p')`, with `p' = p / (p - 1)`, is the least `C` such that
`‖T f‖_{p, ∞} ≤ C ‖f‖_{p, ∞}` for every operator `T` on `E`-valued functions on `(0, ∞)` satisfying
the hypotheses of `TauCeti.eLorentzNorm_top_le_mul_of_le_eLpNormEssSup_of_memLorentz` with constants
`A` and `B`, and every `f ∈ L^{p, ∞}` with a.e. measurable image `T f`. -/
theorem isLeast_marcinkiewicz_weak_constant (hp : 1 < p) (A B : ℝ≥0) :
    IsLeast {C : ℝ≥0∞ | ∀ T : (ℝ → E) → ℝ → ℝ≥0∞,
        (∀ g h, MemLp g 1 (volume.restrict (Ioi 0)) → MemLp h ∞ (volume.restrict (Ioi 0)) →
          T (g + h) ≤ᵐ[volume.restrict (Ioi 0)] T g + T h) →
        (∀ g, MemLp g 1 (volume.restrict (Ioi 0)) → ∀ c : ℝ≥0∞,
          c * volume.restrict (Ioi 0) {x | c < T g x} ≤ A * ∫⁻ t in Ioi 0, ‖g t‖ₑ) →
        (∀ g, MemLp g ∞ (volume.restrict (Ioi 0)) →
          T g ≤ᵐ[volume.restrict (Ioi 0)]
            fun _ => B * eLpNormEssSup g (volume.restrict (Ioi 0))) →
        ∀ f, MemLorentz f (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) →
          AEMeasurable (T f) (volume.restrict (Ioi 0)) →
          eLorentzNorm (T f) (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) ≤
            C * eLorentzNorm f (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0))}
      (ENNReal.ofReal (p / (p - 1)) * (A : ℝ≥0∞) ^ p⁻¹ * (B : ℝ≥0∞) ^ (1 - p⁻¹)) := by
  refine ⟨fun T hadd hweak hinfty f hf hTf =>
    eLorentzNorm_top_le_mul_of_le_eLpNormEssSup_of_memLorentz
      (fun g h hg hh _ => hadd g h hg hh) hweak (fun g hg _ => hinfty g hg) hf hTf hp
      (.inl ENNReal.coe_ne_top), fun C hC => ?_⟩
  rcases eq_or_ne A 0 with rfl | hA
  · simp [ENNReal.zero_rpow_of_pos (inv_pos.2 (zero_lt_one.trans hp))]
  rcases eq_or_ne B 0 with rfl | hB
  · simp [ENNReal.zero_rpow_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hp))]
  obtain ⟨T, hadd, -, hT, hweak, hinfty, hsharp⟩ := exists_marcinkiewicz_extremal E hA hB
  obtain ⟨f, hf, hfT⟩ := (hsharp p hp).2
  have h := hC T (fun g h hg _ => .of_forall (hadd g h hg.aestronglyMeasurable))
    (fun g _ => hweak g) (fun g _ => .of_forall (hinfty g)) f
    (memLorentz_iff.2 (hf ▸ ENNReal.one_lt_top)) (hT f).aemeasurable
  rwa [hf, hfT, mul_one] at h

end NormedSpace

end TauCeti
