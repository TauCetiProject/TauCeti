/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Normed.Group.AddCircle.Basic
import TauCeti.Analysis.Fourier.Torus.Bernstein
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Nikol'skii's inequality on the torus for positive exponents

A function on the torus with values in a complex Banach space whose Fourier coefficients vanish
outside the ball `‖n‖ ≤ R`, `R ≥ 1`, satisfies
`‖f‖_r ≤ C R ^ (d (1/p - 1/r)) ‖f‖_p` for all `0 < p ≤ r ≤ ∞`, with `C` depending only
on `d` and `p`. This extends the case `1 ≤ p` of
`TauCeti.UnitAddTorus.exists_eLpNorm_le_of_mFourierCoeff_eq_zero_of_lt_norm` and is used to embed
approximation spaces and to obtain continuous representatives.

For `p < 1`, Bernstein's inequality in `L^∞` makes the continuous representative Lipschitz. Near a
point where its norm is maximal it therefore remains at least half as large, which bounds the
maximum by every `L^p` norm; interpolation then gives the bound for intermediate exponents.

## References

* S. M. Nikol'skii, *Approximation of Functions of Several Variables and Imbedding Theorems*,
  Grundlehren der mathematischen Wissenschaften 205, Springer, 1975, Chapter 3.
* H. Triebel, *Theory of Function Spaces*, Monographs in Mathematics 78, Birkhäuser, 1983, §1.3.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

universe u

variable {d : Type*} [Fintype d]

-- The integral over the torus is at least the integral of a constant over a small cube.
private lemma mul_pow_le_lintegral_of_cube {a : d → ℝ} {δ : ℝ} (hδ : δ ≤ 1)
    {H : UnitAddTorus d → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ y : d → ℝ, (∀ i, y i ∈ Ioc (a i) (a i + δ)) →
      c ≤ H fun i ↦ (y i : UnitAddCircle)) :
    c * ENNReal.ofReal δ ^ Fintype.card d ≤ ∫⁻ x, H x ∂volume := by
  let W : Set (d → ℝ) := univ.pi fun i ↦ Ioc (a i) (a i + δ)
  let F : Set (d → ℝ) := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}
  have hW : MeasurableSet W := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hF : MeasurableSet F := by
    have : F = univ.pi fun i ↦ Ioc (a i) (a i + 1) := by ext; simp [F]
    rw [this]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hpre : ∫⁻ x, H x ∂volume = ∫⁻ y : d → ℝ in F, H fun i ↦ (y i : UnitAddCircle) := by
    rw [volume_eq_pi_haarAddCircle]
    exact _root_.UnitAddTorus.lintegral_preimage H a
  rw [hpre]
  calc
    c * ENNReal.ofReal δ ^ Fintype.card d
        = ∫⁻ y : d → ℝ, W.indicator (fun _ ↦ c) y := by
      rw [lintegral_indicator_const hW, Real.volume_pi_Ioc]
      simp
    _ ≤ ∫⁻ y : d → ℝ, F.indicator (fun y ↦ H fun i ↦ (y i : UnitAddCircle)) y := by
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ W
      · have hy' : ∀ i, y i ∈ Ioc (a i) (a i + δ) := fun i ↦ hy i (mem_univ i)
        have hyF : y ∈ F := fun i ↦ ⟨(hy' i).1, by linarith [(hy' i).2]⟩
        rw [indicator_of_mem hy, indicator_of_mem hyF]
        exact h y hy'
      · rw [indicator_of_notMem hy]
        exact bot_le
    _ = ∫⁻ y : d → ℝ in F, H fun i ↦ (y i : UnitAddCircle) :=
      lintegral_indicator hF _

-- Differentiation of a trigonometric polynomial along a line.
private lemma hasDerivAt_sum_mFourier_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset (d → ℤ)) (c : (d → ℤ) → E) (a w : d → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∑ n ∈ S,
        mFourier n (fun i ↦ ((a i + s * w i : ℝ) : UnitAddCircle)) • c n)
      (∑ n ∈ S, mFourier n (fun i ↦ ((a i + t * w i : ℝ) : UnitAddCircle)) •
        ((2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * w i) • c n)) t := by
  simp_rw [mFourier_coe_apply]
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have hlin : HasDerivAt
      (fun s : ℝ ↦ 2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * ((a i + s * w i : ℝ) : ℂ))
      (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * w i) t := by
    apply HasDerivAt.const_mul
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    apply HasDerivAt.const_mul
    simpa using (((hasDerivAt_id t).mul_const (w i)).const_add (a i)).ofReal_comp
  refine (hlin.cexp.smul_const (c n)).congr_deriv ?_
  rw [mul_smul]

-- Bernstein's inequality between the exponents `∞` and `∞` gives a Lipschitz bound.
private lemma exists_norm_sum_mFourier_sub_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [CompleteSpace E]
      (S : Finset (d → ℤ)) (c : (d → ℤ) → E) {R M : ℝ}, 1 ≤ R → 0 ≤ M →
      (∀ n ∈ S, R < ‖n‖ → c n = 0) →
      (∀ x : UnitAddTorus d, ‖∑ n ∈ S, mFourier n x • c n‖ ≤ M) →
      ∀ a w : d → ℝ,
        ‖(∑ n ∈ S, mFourier n (fun i ↦ ((a i + w i : ℝ) : UnitAddCircle)) • c n) -
          ∑ n ∈ S, mFourier n (fun i ↦ (a i : UnitAddCircle)) • c n‖ ≤
            B ^ 2 * R * ‖w‖ * M := by
  classical
  obtain ⟨B, hB, hbern⟩ := exists_eLpNorm_le_of_mFourierCoeff_eq_prod_smul.{u} (d := d)
  refine ⟨B, hB, ?_⟩
  intro E _ _ _ S c R M hR hM hS hPM a w
  have := isProbabilityMeasure_volume (d := d)
  have _hR0 : 0 < R := one_pos.trans_le hR
  let lam (n : d → ℤ) : ℂ := 2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * w i
  let P : UnitAddTorus d → E := fun x ↦ ∑ n ∈ S, mFourier n x • c n
  let Q : UnitAddTorus d → E := fun x ↦ ∑ n ∈ S, mFourier n x • (lam n • c n)
  have hPc : Continuous P := by fun_prop
  have hQc : Continuous Q := by fun_prop
  have hPi : Integrable P volume := hPc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hQi : Integrable Q volume := hQc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPs (n : d → ℤ) (hn : R < ‖n‖) : mFourierCoeff P n = 0 := by
    simp only [P, mFourierCoeff_sum_mFourier_smul]
    split_ifs with h
    · exact hS n h hn
    · rfl
  have hPQ (n : d → ℤ) : mFourierCoeff Q n =
      (∏ _l : Fin 1, 2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * w i) •
        mFourierCoeff P n := by
    simp only [P, Q, mFourierCoeff_sum_mFourier_smul, Fin.prod_univ_one]
    split_ifs
    · rfl
    · rw [smul_zero]
  have hder := hbern (E := E) (p := ∞) (q := ∞) le_top le_rfl 1 (fun _ ↦ w) hR hPi hQi hPs hPQ
  simp only [Fin.prod_univ_one, Nat.cast_one, ENNReal.toReal_top, _root_.inv_zero, sub_self,
    mul_zero, add_zero, Real.rpow_one] at hder
  have hPtop : eLpNorm P ∞ volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hPc.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall hPM)
  have hC : 0 ≤ B ^ 2 * R * ‖w‖ := by positivity
  have hQtop : eLpNorm Q ∞ volume ≤ ENNReal.ofReal (B ^ 2 * R * ‖w‖ * M) := by
    refine hder.trans ?_
    rw [ENNReal.ofReal_mul hC]
    gcongr
  have hbound (x : UnitAddTorus d) : ‖Q x‖ ≤ B ^ 2 * R * ‖w‖ * M := by
    have hx := (hQc.continuousAt (x := x)).eNorm_le_eLpNorm_top.trans hQtop
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hM)).mp hx
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ ↦ P fun i ↦ ((a i + s * w i : ℝ) : UnitAddCircle)) (a := 0) (b := 1)
    (fun t _ ↦ (hasDerivAt_sum_mFourier_line S c a w t).hasDerivWithinAt)
    (fun t _ ↦ hbound _) (1 : ℝ) ⟨zero_le_one, le_rfl⟩
  simpa [P] using hmv

-- Near a point of maximal norm, the norm remains at least half the maximum.
private lemma half_le_norm_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    {P : UnitAddTorus d → E} {B R M : ℝ} {a : d → ℝ} (hR : 1 ≤ R)
    (ha : ‖P fun i ↦ (a i : UnitAddCircle)‖ = M)
    (hlip : ∀ w : d → ℝ,
      ‖P (fun i ↦ ((a i + w i : ℝ) : UnitAddCircle)) -
        P (fun i ↦ (a i : UnitAddCircle))‖ ≤
        B ^ 2 * R * ‖w‖ * M)
    (y : d → ℝ) (hy : ∀ i, y i ∈ Ioc (a i) (a i + 1 / (2 * (B ^ 2 + 1) * R))) :
    M / 2 ≤ ‖P fun i ↦ (y i : UnitAddCircle)‖ := by
  have _hR0 : 0 < R := one_pos.trans_le hR
  have hM : 0 ≤ M := ha ▸ norm_nonneg _
  set δ := 1 / (2 * (B ^ 2 + 1) * R) with hδdef
  have hδ : 0 < δ := by positivity
  have hn : ‖y - a‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ.le).2 fun i ↦ by
    have hi := hy i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hi.1)]
    linarith [hi.2]
  have h := hlip (y - a)
  simp only [Pi.sub_apply, add_sub_cancel] at h
  have hδeq : B ^ 2 * R * δ ≤ 1 / 2 := by
    rw [hδdef, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg B]
  have hdiff : ‖P (fun i ↦ (y i : UnitAddCircle)) - P (fun i ↦ (a i : UnitAddCircle))‖ ≤
      M / 2 := by
    calc
      _ ≤ B ^ 2 * R * ‖y - a‖ * M := h
      _ ≤ B ^ 2 * R * δ * M := by gcongr
      _ ≤ 1 / 2 * M := by gcongr
      _ = M / 2 := by ring
  have := norm_sub_norm_le (P fun i ↦ (a i : UnitAddCircle)) (P fun i ↦ (y i : UnitAddCircle))
  rw [norm_sub_rev] at this
  linarith

-- Integrating the local lower bound controls the maximum by the `L^p` norm.
private lemma max_le_eLpNorm_of_local {E : Type*} [NormedAddCommGroup E]
    {P : UnitAddTorus d → E} (hP : Continuous P) {p : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ∞)
    {B R M : ℝ} {a : d → ℝ} (hR : 1 ≤ R)
    (hloc : ∀ y : d → ℝ, (∀ i, y i ∈ Ioc (a i) (a i + 1 / (2 * (B ^ 2 + 1) * R))) →
      M / 2 ≤ ‖P fun i ↦ (y i : UnitAddCircle)‖) :
    ENNReal.ofReal M ≤
      ENNReal.ofReal ((2 * (2 * (B ^ 2 + 1)) ^ ((Fintype.card d : ℝ) / p.toReal)) *
        R ^ ((Fintype.card d : ℝ) / p.toReal)) * eLpNorm P p volume := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  by_cases hneg : M < 0
  · rw [ENNReal.ofReal_eq_zero.mpr hneg.le]
    exact bot_le
  have hM : 0 ≤ M := le_of_not_gt hneg
  set α : ℝ := (Fintype.card d : ℝ) / p.toReal with hα
  set δ := 1 / (2 * (B ^ 2 + 1) * R) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]
    nlinarith [sq_nonneg B]
  have hint : ENNReal.ofReal (M / 2) ^ p.toReal * ENNReal.ofReal δ ^ Fintype.card d ≤
      ∫⁻ x, ‖P x‖ₑ ^ p.toReal ∂volume := by
    refine mul_pow_le_lintegral_of_cube (a := a) hδ1 fun y hy ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hloc y hy)) hp0.le
  have hroot := ENNReal.rpow_le_rpow hint (one_div_nonneg.mpr hp0.le)
  have hlhs : (ENNReal.ofReal (M / 2) ^ p.toReal *
      ENNReal.ofReal δ ^ Fintype.card d) ^ (1 / p.toReal) =
      ENNReal.ofReal ((M / 2) * δ ^ α) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ← ENNReal.ofReal_pow hδ.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    simp only [hα, div_eq_mul_inv, one_mul]
  rw [hlhs, ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hpt hP.aestronglyMeasurable] at hroot
  have hprod : (2 * (B ^ 2 + 1)) * R * δ = 1 := by
    rw [hδdef, mul_one_div, div_self (by positivity)]
  have hreal : M = ((2 * (2 * (B ^ 2 + 1)) ^ α) * R ^ α) * ((M / 2) * δ ^ α) := by
    have h1 : ((2 * (B ^ 2 + 1)) * R * δ) ^ α = 1 := by rw [hprod, Real.one_rpow]
    rw [Real.mul_rpow (by positivity) hδ.le, Real.mul_rpow (by positivity) hR0.le] at h1
    linear_combination -M * h1
  calc
    ENNReal.ofReal M =
        ENNReal.ofReal ((2 * (2 * (B ^ 2 + 1)) ^ α) * R ^ α) *
          ENNReal.ofReal ((M / 2) * δ ^ α) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← hreal]
    _ ≤ _ := by gcongr

-- Interpolation between a uniform bound and the norm in `Lᵖ`.
private lemma eLpNorm_le_rpow_mul_of_bounded {E : Type*} [NormedAddCommGroup E]
    {P : UnitAddTorus d → E} (hP : Continuous P) {p r : ℝ≥0∞} (hp : 0 < p) (hpr : p ≤ r)
    (hrt : r ≠ ∞) {K : ℝ≥0∞} {M : ℝ} (hPM : ∀ x, ‖P x‖ ≤ M)
    (hmax : ENNReal.ofReal M ≤ K * eLpNorm P p volume) :
    eLpNorm P r volume ≤ K ^ (1 - p.toReal / r.toReal) * eLpNorm P p volume := by
  set θ : ℝ := 1 - p.toReal / r.toReal with hθ
  have hr0 : 0 < r := hp.trans_le hpr
  have hrR : 0 < r.toReal := ENNReal.toReal_pos hr0.ne' hrt
  have hprR : p.toReal ≤ r.toReal := ENNReal.toReal_mono hrt hpr
  have hratio : p.toReal / r.toReal ≤ 1 := (div_le_one hrR).2 hprR
  have hθ0 : 0 ≤ θ := sub_nonneg.2 hratio
  have hθeq : (r.toReal - p.toReal) * (1 / r.toReal) = θ := by
    rw [hθ]
    field_simp
  have hinterp := eLpNorm_rpow_le_rpow_sub_mul_eLpNorm_rpow_of_ae_le
    (μ := volume) (C := ENNReal.ofReal M) hP.aestronglyMeasurable hp.ne' hpr hrt
    (.of_forall fun x ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hPM x))
  have hroot := ENNReal.rpow_le_rpow hinterp (one_div_nonneg.mpr hrR.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hrR.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hrR.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, hθeq] at hroot
  have hratio' : p.toReal * (1 / r.toReal) = p.toReal / r.toReal := by ring
  rw [hratio'] at hroot
  have hcombined : eLpNorm P r volume ≤
      K ^ θ * eLpNorm P p volume := by
    calc
      eLpNorm P r volume
          ≤ ENNReal.ofReal M ^ θ * eLpNorm P p volume ^ (p.toReal / r.toReal) := hroot
      _ ≤ (K * eLpNorm P p volume) ^ θ *
            eLpNorm P p volume ^ (p.toReal / r.toReal) := by gcongr
      _ = K ^ θ *
            (eLpNorm P p volume ^ θ * eLpNorm P p volume ^ (p.toReal / r.toReal)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0, mul_assoc]
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hθ0 (by positivity), hθ, sub_add_cancel,
          ENNReal.rpow_one]
  exact hcombined

-- Interpolation between a bound on the maximum and the `L^p` norm.
private lemma eLpNorm_le_of_max_le {E : Type*} [NormedAddCommGroup E]
    {P : UnitAddTorus d → E} (hP : Continuous P) {p r : ℝ≥0∞} (hp : 0 < p) (hpr : p ≤ r)
    (hpt : p ≠ ∞) {C₁ R M : ℝ} (hC₁ : 0 ≤ C₁) (hR : 1 ≤ R)
    (hPM : ∀ x, ‖P x‖ ≤ M)
    (hmax : ENNReal.ofReal M ≤
      ENNReal.ofReal (C₁ * R ^ ((Fintype.card d : ℝ) / p.toReal)) * eLpNorm P p volume) :
    eLpNorm P r volume ≤
      ENNReal.ofReal (max 1 C₁ * R ^ ((Fintype.card d : ℝ) * (p.toReal⁻¹ - r.toReal⁻¹))) *
        eLpNorm P p volume := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  set α : ℝ := (Fintype.card d : ℝ) / p.toReal with hα
  set C : ℝ := max 1 C₁
  have hC1 : 1 ≤ C := le_max_left _ _
  by_cases hrt : r = ∞
  · subst hrt
    have hexp : (Fintype.card d : ℝ) * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = α := by
      simp [hα, div_eq_mul_inv]
    rw [hexp, eLpNorm_exponent_top hP.aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_bound (.of_forall hPM)).trans (hmax.trans ?_)
    gcongr
    exact le_max_right _ _
  · set θ : ℝ := 1 - p.toReal / r.toReal with hθ
    have hrR : 0 < r.toReal := ENNReal.toReal_pos (hp.trans_le hpr).ne' hrt
    have hθ0 : 0 ≤ θ := sub_nonneg.2 ((div_le_one hrR).2 (ENNReal.toReal_mono hrt hpr))
    have hθ1 : θ ≤ 1 := by
      have : 0 ≤ p.toReal / r.toReal := by positivity
      linarith
    have hcombined := eLpNorm_le_rpow_mul_of_bounded hP hp hpr hrt hPM hmax
    have hCθ : C₁ ^ θ ≤ C := by
      calc
        C₁ ^ θ ≤ C ^ θ := Real.rpow_le_rpow hC₁ (le_max_right _ _) hθ0
        _ ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 hθ1
        _ = C := Real.rpow_one C
    have hexp : α * θ = (Fintype.card d : ℝ) * (p.toReal⁻¹ - r.toReal⁻¹) := by
      rw [hα, hθ]
      field_simp
    refine hcombined.trans ?_
    gcongr
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
      Real.mul_rpow hC₁ (by positivity), ← Real.rpow_mul hR0.le, hexp]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCθ (by positivity))

-- The inequality for trigonometric polynomials and finite positive exponents.
private lemma exists_eLpNorm_sum_mFourier_le {p : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [CompleteSpace E] {r : ℝ≥0∞}, p ≤ r → ∀ {R : ℝ}, 1 ≤ R →
      ∀ (S : Finset (d → ℤ)) (c : (d → ℤ) → E),
      (∀ n ∈ S, R < ‖n‖ → c n = 0) →
      eLpNorm (fun x : UnitAddTorus d ↦ ∑ n ∈ S, mFourier n x • c n) r volume ≤
        ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) * (p.toReal⁻¹ - r.toReal⁻¹))) *
          eLpNorm (fun x : UnitAddTorus d ↦ ∑ n ∈ S, mFourier n x • c n) p volume := by
  obtain ⟨B, _, hlip⟩ := exists_norm_sum_mFourier_sub_le.{u} (d := d)
  refine ⟨max 1 (2 * (2 * (B ^ 2 + 1)) ^ ((Fintype.card d : ℝ) / p.toReal)),
    zero_le_one.trans (le_max_left _ _), ?_⟩
  intro E _ _ _ r hpr R hR S c hS
  let P : UnitAddTorus d → E := fun x ↦ ∑ n ∈ S, mFourier n x • c n
  have hPc : Continuous P := by fun_prop
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty (α := UnitAddTorus d)) hPc.norm.continuousOn
  have hPM (x : UnitAddTorus d) : ‖P x‖ ≤ ‖P x₀‖ := hx₀ (mem_univ x)
  obtain ⟨a, ha, -, -⟩ := _root_.UnitAddTorus.exists_coe_pi_eq x₀
  have hmax := max_le_eLpNorm_of_local hPc hp hpt (B := B) (a := a) hR
    (half_le_norm_of_lipschitz hR (by rw [ha])
      (hlip S c hR (norm_nonneg _) hS hPM a))
  exact eLpNorm_le_of_max_le hPc hp hpr hpt (by positivity) hR hPM hmax

-- The frequencies of a function with spectrum in `‖n‖ ≤ R` lie in a finite box.
private lemma mFourierCoeff_eq_zero_of_notMem_box {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [DecidableEq d] {f : UnitAddTorus d → E} {R : ℝ}
    (hspec : ∀ n, R < ‖n‖ → mFourierCoeff f n = 0) :
    ∀ n ∉ Fintype.piFinset (fun _ : d ↦ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉),
      mFourierCoeff f n = 0 := by
  intro n hn
  apply hspec
  rw [Fintype.mem_piFinset] at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  have hi' : (⌈R⌉ : ℤ) < |n i| := by
    rw [Finset.mem_Icc, not_and_or] at hi
    rcases hi with h | h
    · rw [lt_abs]
      right
      linarith
    · rw [lt_abs]
      left
      linarith
  have h1 : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
  have h2 : (⌈R⌉ : ℝ) < |(n i : ℝ)| := by exact_mod_cast hi'
  have h3 : ‖n i‖ ≤ ‖n‖ := norm_le_pi_norm n i
  have h4 : ‖n i‖ = |(n i : ℝ)| := by simp [Int.norm_eq_abs]
  linarith

/-- **Nikol'skii's inequality for positive exponents.** There is a constant `C`, depending only on
the dimension and on `p > 0`, such that every integrable function on the torus with values in a
complex Banach space and with Fourier coefficients vanishing for `‖n‖ > R`, where `R ≥ 1`,
satisfies `‖f‖_r ≤ C R ^ (d (1/p - 1/r)) ‖f‖_p` for every `p ≤ r ≤ ∞`. -/
theorem exists_eLpNorm_le_of_mFourierCoeff_eq_zero_of_pos {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [CompleteSpace E] {r : ℝ≥0∞}, p ≤ r → ∀ {R : ℝ}, 1 ≤ R →
      ∀ {f : UnitAddTorus d → E}, Integrable f →
      (∀ n, R < ‖n‖ → mFourierCoeff f n = 0) →
      eLpNorm f r volume ≤ ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) *
        (p.toReal⁻¹ - r.toReal⁻¹))) * eLpNorm f p volume := by
  classical
  rcases le_or_gt 1 p with hp1 | hp1
  · obtain ⟨C, hC, h⟩ := exists_eLpNorm_le_of_mFourierCoeff_eq_zero_of_lt_norm.{u} (d := d)
    exact ⟨C, hC, fun {_ _ _ _} _ hpr {_ hR _} hf hspec ↦ h hp1 hpr hR hf hspec⟩
  · have hpt : p ≠ ∞ := ne_top_of_lt hp1
    obtain ⟨C, hC, h⟩ := exists_eLpNorm_sum_mFourier_le.{u} (d := d) hp hpt
    refine ⟨C, hC, ?_⟩
    intro E _ _ _ r hpr R hR f hf hspec
    let S : Finset (d → ℤ) := Fintype.piFinset fun _ : d ↦ Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉
    have hae : f =ᵐ[volume] fun x ↦ ∑ n ∈ S, mFourier n x • mFourierCoeff f n :=
      hf.ae_eq_sum_mFourier_smul_mFourierCoeff (mFourierCoeff_eq_zero_of_notMem_box hspec)
    rw [eLpNorm_congr_ae hae, eLpNorm_congr_ae (p := p) hae]
    exact h hpr hR S (mFourierCoeff f) fun n _ hn ↦ hspec n hn

end TauCeti.UnitAddTorus
