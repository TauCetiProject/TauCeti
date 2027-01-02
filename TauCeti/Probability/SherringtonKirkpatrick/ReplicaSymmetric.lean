/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.MeasureTheory.Integral.Bochner.StrictMono
import TauCeti.MeasureTheory.Integral.Prod.Nonneg
import TauCeti.MeasureTheory.Integral.Tanh
import TauCeti.Probability.Distributions.Gaussian.LatalaGuerra
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The replica-symmetric equation of the Sherrington–Kirkpatrick model

Let `β` be the inverse temperature of the Sherrington–Kirkpatrick model and `κ` the law of its
external field. At high temperature the overlap of two replicas concentrates at a solution `q` of
the replica-symmetric equation

`q = E tanh² (β z √q + h)`,

where `z` is a standard Gaussian variable and `h` is independent of `z` with law `κ`. This file
counts the solutions. No moment of `κ` is assumed, and `β` may have either sign.

* If `κ` is not the point mass at `0`, there is exactly one solution, and it is positive.
* If `κ` is the point mass at `0`, then `0` is a solution. It is the only one for `|β| ≤ 1`, and for
  `|β| > 1` there is exactly one other, which lies in `(0, 1)`.

## Main definitions

* `TauCeti.SherringtonKirkpatrick.rsMap β κ q`: the right side `E tanh² (β z √q + h)`.
* `TauCeti.SherringtonKirkpatrick.rsOverlap β κ`: the supremum of the solutions in `[0, 1]`. For a
  probability measure `κ` it is itself a solution, and the largest one.

## Main results

* `TauCeti.SherringtonKirkpatrick.strictAntiOn_rsMap_div`: `rsMap β κ q / q` is strictly decreasing
  on `(0, ∞)`, unless `β = 0` and `κ` is the point mass at `0`. This is the Latała–Guerra lemma,
  averaged over the field.
* `TauCeti.SherringtonKirkpatrick.rsMap_eq_self_iff`: the solutions are `rsOverlap β κ` and, if `κ`
  is the point mass at `0`, also `0`.
* `TauCeti.SherringtonKirkpatrick.rsOverlap_pos_iff`: `rsOverlap β κ` is positive exactly when
  `|β| > 1` or `κ` is not the point mass at `0`.
* `TauCeti.SherringtonKirkpatrick.self_lt_rsMap_iff`,
  `TauCeti.SherringtonKirkpatrick.rsMap_lt_self_iff`: `rsMap β κ q` is larger than `q` below
  `rsOverlap β κ`, except at `0` without field, and smaller above it.
* `TauCeti.SherringtonKirkpatrick.existsUnique_rsOverlap`: there is exactly one solution if
  `|β| ≤ 1` or `κ` is not the point mass at `0`.
* `TauCeti.SherringtonKirkpatrick.setOf_rsMap_dirac_zero_eq_self`: without field, the solutions are
  `0` and `rsOverlap β (dirac 0)`, which differ exactly when `|β| > 1`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses. Volume I: Basic Examples*, Springer, 2011,
  (1.74), Proposition 1.3.8 and Proposition A.14.1.

The averaging over the field follows LML (<https://github.com/anhhuyalex/LML> at commit
fcfd23b5eee87aeff718481513e4153601193088, Apache 2.0), file
`LeanMachineLearning/SpinGlasses/Talagrand/GuerraReplicaSymmetric/SKRandomField.lean`
(`strictAntiOn_fixedPointMap_random_field_div`, `existsUnique_fixedPoint_random_field`).
-/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace TauCeti.SherringtonKirkpatrick

/-- The right side `E tanh² (β z √q + h)` of the replica-symmetric equation, where `z` is a standard
Gaussian variable and the field `h` has law `κ`, independently of `z`. -/
def rsMap (β : ℝ) (κ : Measure ℝ) (q : ℝ) : ℝ :=
  ∫ h, ∫ z, tanh (β * z * √q + h) ^ 2 ∂gaussianReal 0 1 ∂κ

/-- The replica-symmetric overlap: the supremum of the solutions in `[0, 1]` of the
replica-symmetric equation `q = E tanh² (β z √q + h)`. If the law `κ` of the field is a probability
measure, it is itself a solution (`rsMap_rsOverlap`), and the largest one (`le_rsOverlap`). -/
def rsOverlap (β : ℝ) (κ : Measure ℝ) : ℝ :=
  sSup {q ∈ Icc (0 : ℝ) 1 | q = rsMap β κ q}

variable {β q : ℝ} {κ : Measure ℝ}

theorem rsMap_def (β : ℝ) (κ : Measure ℝ) (q : ℝ) :
    rsMap β κ q = ∫ h, ∫ z, tanh (β * z * √q + h) ^ 2 ∂gaussianReal 0 1 ∂κ :=
  (rfl)

theorem rsOverlap_def (β : ℝ) (κ : Measure ℝ) :
    rsOverlap β κ = sSup {q ∈ Icc (0 : ℝ) 1 | q = rsMap β κ q} :=
  (rfl)

/-- At `q = 0`, or for any value of `q ≤ 0`, the Gaussian variable drops out. -/
theorem rsMap_of_nonpos (hq : q ≤ 0) : rsMap β κ q = ∫ h, tanh h ^ 2 ∂κ := by
  simp [rsMap_def, sqrt_eq_zero_of_nonpos hq]

/-- At infinite temperature the equation reads `q = E tanh² h`. -/
@[simp]
theorem rsMap_zero_left : rsMap 0 κ q = ∫ h, tanh h ^ 2 ∂κ := by
  simp [rsMap_def]

/-- Without external field, `rsMap` is a single Gaussian average. -/
theorem rsMap_dirac_zero (β q : ℝ) :
    rsMap β (.dirac 0) q = ∫ z, tanh (β * z * √q) ^ 2 ∂gaussianReal 0 1 := by
  simp [rsMap_def]

theorem rsMap_nonneg (β : ℝ) (κ : Measure ℝ) (q : ℝ) : 0 ≤ rsMap β κ q :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- `rsMap` as one integral over the pair of the field and the Gaussian variable. -/
theorem rsMap_eq_integral_prod (β : ℝ) (κ : Measure ℝ) (q : ℝ) :
    rsMap β κ q = ∫ p, tanh (β * p.2 * √q + p.1) ^ 2 ∂κ.prod (gaussianReal 0 1) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ tanh (β * p.2 * √q + p.1) ^ 2 :=
    (continuous_tanh.measurable.comp (by fun_prop)).pow_const 2
  rw [rsMap_def, integral_prod_of_nonneg hm.aestronglyMeasurable (.of_forall fun _ ↦ sq_nonneg _)
    (.of_forall fun _ ↦ AEMeasurable.integrable_tanh_pow (by fun_prop) 2)]

theorem rsMap_lt_one (β : ℝ) (κ : Measure ℝ) [IsProbabilityMeasure κ] (q : ℝ) :
    rsMap β κ q < 1 := by
  rw [rsMap_eq_integral_prod]
  exact (integral_strict_mono_ae (AEMeasurable.integrable_tanh_pow (by fun_prop) 2)
    (integrable_const 1) (.of_forall fun _ ↦ tanh_sq_lt_one _)).trans_eq (by simp)

theorem continuous_rsMap (β : ℝ) (κ : Measure ℝ) [IsFiniteMeasure κ] :
    Continuous (rsMap β κ) := by
  rw [funext (rsMap_eq_integral_prod β κ)]
  refine continuous_of_dominated (bound := fun _ ↦ 1)
    (fun q ↦ (AEMeasurable.integrable_tanh_pow (by fun_prop) 2).aestronglyMeasurable)
    (fun q ↦ .of_forall fun p ↦ by simpa using (tanh_sq_lt_one _).le) (integrable_const 1)
    (.of_forall fun p ↦ ?_)
  have := continuous_tanh
  fun_prop

section IsProbabilityMeasure

variable [IsProbabilityMeasure κ]

/-- Zero solves the replica-symmetric equation exactly when there is no external field. -/
@[simp]
theorem rsMap_zero_eq_zero_iff : rsMap β κ 0 = 0 ↔ κ = .dirac 0 := by
  rw [rsMap_of_nonpos le_rfl, integral_tanh_sq_eq_zero_iff_eq_dirac]

/-- Multiplying `q > 0` by `c > 1` multiplies `rsMap β κ q` by less than `c`, unless `β = 0` and
there is no field. -/
theorem rsMap_mul_lt {c : ℝ} (hc : 1 < c) (hq : 0 < q) (h : β ≠ 0 ∨ κ ≠ .dirac 0) :
    rsMap β κ (c * q) < c * rsMap β κ q := by
  rcases eq_or_ne β 0 with rfl | hβ
  · have hpos : 0 < ∫ h, tanh h ^ 2 ∂κ := (integral_nonneg fun _ ↦ sq_nonneg _).lt_of_ne'
      (integral_tanh_sq_eq_zero_iff_eq_dirac.not.2 (h.resolve_left (· rfl)))
    simpa only [rsMap_zero_left] using lt_mul_of_one_lt_left hpos hc
  have hint (q : ℝ) : Integrable (fun h ↦ ∫ z, tanh (β * z * √q + h) ^ 2 ∂gaussianReal 0 1) κ :=
    (AEMeasurable.integrable_tanh_pow (μ := κ.prod (gaussianReal 0 1))
      (f := fun p ↦ β * p.2 * √q + p.1) (by fun_prop) 2).integral_prod_left
  have hc' : 1 < √c := by rwa [lt_sqrt zero_le_one, one_pow]
  rw [rsMap_def, rsMap_def, ← integral_const_mul]
  refine integral_strict_mono_ae (hint _) ((hint q).const_mul c) (.of_forall fun x ↦ ?_)
  -- The inequality for a fixed value `x` of the field.
  have hlt := Probability.integral_gaussianReal_comp_mul_mul_add_lt (f := fun y ↦ tanh y ^ 2)
    (h := x) (fun y ↦ by simp) (fun a ha b _ hab ↦ pow_le_pow_left₀ (tanh_nonneg_iff.2 ha)
      (tanh_strictMono.monotone hab) 2) (hc'.le.trans (le_abs_self _))
    (fun y hy ↦ tanh_mul_sq_lt (hc'.trans_le (le_abs_self _)) hy)
    (.inl (mul_ne_zero hβ (sqrt_pos.2 hq).ne'))
    (AEMeasurable.integrable_tanh_pow (by fun_prop) 2)
  have hsqrt (z : ℝ) : β * z * √(c * q) = √c * (β * √q) * z := by
    rw [sqrt_mul (by positivity)]
    ring
  simpa only [hsqrt, mul_right_comm β _ √q, sq_sqrt (one_pos.trans hc).le] using hlt

/-- **The Latała–Guerra lemma, averaged over the field.** The ratio `rsMap β κ q / q` is strictly
decreasing in `q > 0`, unless `β = 0` and there is no field, when it vanishes. -/
theorem strictAntiOn_rsMap_div (h : β ≠ 0 ∨ κ ≠ .dirac 0) :
    StrictAntiOn (fun q ↦ rsMap β κ q / q) (Ioi 0) := by
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  have := rsMap_mul_lt ((one_lt_div hx).2 hxy) hx h
  rw [div_mul_cancel₀ _ hx.ne'] at this
  rw [div_lt_iff₀ hy]
  exact this.trans_eq (by ring)

/-- Every real solution of the replica-symmetric equation lies in `[0, 1)`. -/
theorem mem_Ico_of_rsMap_eq_self (hq : rsMap β κ q = q) : q ∈ Ico 0 1 :=
  hq ▸ ⟨rsMap_nonneg β κ q, rsMap_lt_one β κ q⟩

/-- The replica-symmetric equation has at most one positive solution. -/
theorem eq_of_rsMap_eq_self {q' : ℝ} (hq₀ : 0 < q) (hq : rsMap β κ q = q) (hq₀' : 0 < q')
    (hq' : rsMap β κ q' = q') : q = q' := by
  have h : β ≠ 0 ∨ κ ≠ .dirac 0 := by
    by_contra! h
    obtain ⟨rfl, rfl⟩ := h
    exact hq₀.ne (by simpa using hq)
  refine (strictAntiOn_rsMap_div h).injOn hq₀ hq₀' ?_
  simp only [hq, hq', div_self hq₀.ne', div_self hq₀'.ne']

/-- The replica-symmetric overlap solves the equation. -/
@[simp]
theorem rsMap_rsOverlap (β : ℝ) (κ : Measure ℝ) [IsProbabilityMeasure κ] :
    rsMap β κ (rsOverlap β κ) = rsOverlap β κ := by
  have hcont := continuous_rsMap β κ
  have hcompact : IsCompact {q ∈ Icc (0 : ℝ) 1 | q = rsMap β κ q} :=
    isCompact_Icc.inter_right (isClosed_eq continuous_id hcont)
  obtain ⟨q, hq, hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hcont.continuousOn zero_le_one
    fun q _ ↦ ⟨rsMap_nonneg β κ q, (rsMap_lt_one β κ q).le⟩
  exact (hcompact.sSup_mem ⟨q, hq, hfix.eq.symm⟩).2.symm

theorem rsOverlap_mem_Ico (β : ℝ) (κ : Measure ℝ) [IsProbabilityMeasure κ] :
    rsOverlap β κ ∈ Ico 0 1 :=
  mem_Ico_of_rsMap_eq_self (rsMap_rsOverlap β κ)

/-- The replica-symmetric overlap is the largest real solution of the equation. -/
theorem le_rsOverlap (hq : rsMap β κ q = q) : q ≤ rsOverlap β κ :=
  le_csSup ⟨1, fun _ h ↦ h.1.2⟩ ⟨Ico_subset_Icc_self (mem_Ico_of_rsMap_eq_self hq), hq.symm⟩

/-- The solutions of the replica-symmetric equation: the replica-symmetric overlap and, if there is
no external field, also `0`. -/
theorem rsMap_eq_self_iff : rsMap β κ q = q ↔ q = rsOverlap β κ ∨ κ = .dirac 0 ∧ q = 0 := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · rcases (mem_Ico_of_rsMap_eq_self hq).1.eq_or_lt with rfl | hq₀
    · exact .inr ⟨rsMap_zero_eq_zero_iff.1 hq, rfl⟩
    · exact .inl (eq_of_rsMap_eq_self hq₀ hq (hq₀.trans_le (le_rsOverlap hq))
        (rsMap_rsOverlap β κ))
  · rintro (rfl | ⟨hκ, rfl⟩)
    · exact rsMap_rsOverlap β κ
    · exact rsMap_zero_eq_zero_iff.2 hκ

/-- `rsMap` lies strictly above the identity exactly below the replica-symmetric overlap, except at
`0` when there is no external field. -/
theorem self_lt_rsMap_iff :
    q < rsMap β κ q ↔ q < rsOverlap β κ ∧ (q = 0 → κ ≠ .dirac 0) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hlt, h₀⟩ ↦ ?_⟩
  · by_contra! hle
    obtain ⟨q', hq', hfix⟩ := exists_mem_Icc_isFixedPt (continuous_rsMap β κ).continuousOn
      (h.trans (rsMap_lt_one β κ q)).le h.le (rsMap_lt_one β κ 1).le
    obtain rfl : q = q' := hq'.1.antisymm ((le_rsOverlap hfix.eq).trans hle)
    exact h.ne' hfix.eq
  · rintro rfl hκ
    exact h.ne' (rsMap_zero_eq_zero_iff.2 hκ)
  · rcases lt_trichotomy q 0 with hq | rfl | hq
    · exact hq.trans_le (rsMap_nonneg β κ q)
    · exact (rsMap_nonneg β κ 0).lt_of_ne' (rsMap_zero_eq_zero_iff.not.2 (h₀ rfl))
    · have h : β ≠ 0 ∨ κ ≠ .dirac 0 := by
        by_contra! h
        obtain ⟨rfl, rfl⟩ := h
        exact (hq.trans hlt).ne' (by rw [← rsMap_rsOverlap, rsMap_zero_left]; simp)
      have := strictAntiOn_rsMap_div h hq (hq.trans hlt) hlt
      simpa only [rsMap_rsOverlap, div_self (hq.trans hlt).ne', one_lt_div hq] using this

/-- `rsMap` lies strictly below the identity exactly above the replica-symmetric overlap. -/
theorem rsMap_lt_self_iff : rsMap β κ q < q ↔ rsOverlap β κ < q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact h.ne (rsMap_rsOverlap β κ)
    · exact h.not_gt (self_lt_rsMap_iff.2 ⟨hlt, fun hq ↦
        absurd (rsMap_nonneg β κ q) (h.trans_eq hq).not_ge⟩)
  · exact (le_of_not_gt fun h' ↦ h.not_gt (self_lt_rsMap_iff.1 h').1).lt_of_ne
      fun hfix ↦ h.not_ge (le_rsOverlap hfix)

end IsProbabilityMeasure

/-- Without field and for `|β| ≤ 1`, `rsMap` lies strictly below the identity on `(0, ∞)`. -/
theorem rsMap_dirac_zero_lt_self (hβ : |β| ≤ 1) (hq : 0 < q) : rsMap β (.dirac 0) q < q := by
  have hz : Integrable (fun z : ℝ ↦ q * z ^ 2) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 0 1 2).const_mul q
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hlt : ∀ᵐ z ∂gaussianReal 0 1, tanh (β * z * √q) ^ 2 < q * z ^ 2 := by
    filter_upwards [(gaussianReal 0 1).ae_ne 0] with z hz
    rcases eq_or_ne β 0 with rfl | hβ₀
    · simpa using (by positivity : 0 < q * z ^ 2)
    · refine (tanh_sq_lt_sq (by positivity)).trans_le ?_
      rw [mul_pow, mul_pow, sq_sqrt hq.le, mul_comm q]
      have : β ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one β).2 hβ
      gcongr
      exact mul_le_of_le_one_left (sq_nonneg z) this
  calc rsMap β (.dirac 0) q = ∫ z, tanh (β * z * √q) ^ 2 ∂gaussianReal 0 1 := rsMap_dirac_zero β q
    _ < ∫ z, q * z ^ 2 ∂gaussianReal 0 1 := by
      exact integral_strict_mono_ae (AEMeasurable.integrable_tanh_pow (by fun_prop) 2) hz hlt
    _ = q := by rw [integral_const_mul, Probability.integral_sq_gaussianReal]; simp

/-- Without field and for `|β| > 1`, `rsMap` lies above the identity somewhere in `(0, 1)`: its
slope at `0` is `β²`. -/
private theorem exists_lt_rsMap_dirac_zero (hβ : 1 < |β|) :
    ∃ q ∈ Ioo (0 : ℝ) 1, q < rsMap β (.dirac 0) q := by
  have hβ' : 1 < β ^ 2 := (one_lt_sq_iff_one_lt_abs β).2 hβ
  set M := ∫ z, z ^ 4 ∂gaussianReal 0 1
  have hev : ∀ᶠ q in 𝓝[>] (0 : ℝ), β ^ 4 * M * q < β ^ 2 - 1 :=
    nhdsWithin_le_nhds <| (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const
      (sub_pos.2 hβ')
  obtain ⟨q, hq, hq₀, hq₁⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨q, ⟨hq₀, hq₁⟩, ?_⟩
  have hint₂ := (integrable_pow_gaussianReal 0 1 2).const_mul (β ^ 2 * q)
  have hint₄ := (integrable_pow_gaussianReal 0 1 4).const_mul (β ^ 4 * q ^ 2)
  calc q < β ^ 2 * q - β ^ 4 * q ^ 2 * M := by nlinarith
    _ = ∫ z, (β ^ 2 * q * z ^ 2 - β ^ 4 * q ^ 2 * z ^ 4) ∂gaussianReal 0 1 := by
      rw [integral_sub hint₂ hint₄, integral_const_mul, integral_const_mul,
        Probability.integral_sq_gaussianReal]
      simp [M]
    _ ≤ ∫ z, tanh (β * z * √q) ^ 2 ∂gaussianReal 0 1 := by
      refine integral_mono (hint₂.sub hint₄)
        (AEMeasurable.integrable_tanh_pow (by fun_prop) 2) fun z ↦ ?_
      refine le_trans ?_ (sq_div_one_add_sq_le_tanh_sq _)
      have hsq : (β * z * √q) ^ 2 = β ^ 2 * q * z ^ 2 := by
        rw [mul_pow, mul_pow, sq_sqrt hq₀.le]; ring
      rw [hsq, le_div_iff₀ (by positivity)]
      have : 0 ≤ (β ^ 2 * q * z ^ 2) ^ 3 := by positivity
      linarith
    _ = rsMap β (.dirac 0) q := (rsMap_dirac_zero β q).symm

/-- The replica-symmetric overlap is positive exactly when there is an external field or
`|β| > 1`. -/
theorem rsOverlap_pos_iff [IsProbabilityMeasure κ] :
    0 < rsOverlap β κ ↔ κ ≠ .dirac 0 ∨ 1 < |β| := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! h'
    obtain ⟨rfl, hβ⟩ := h'
    exact (rsMap_dirac_zero_lt_self hβ h).ne (rsMap_rsOverlap β _)
  · by_cases hκ : κ = .dirac 0
    · subst hκ
      obtain ⟨q, hq, hlt⟩ := exists_lt_rsMap_dirac_zero (h.resolve_left (· rfl))
      exact hq.1.trans (self_lt_rsMap_iff.1 hlt).1
    · refine (rsOverlap_mem_Ico β κ).1.lt_of_ne fun h₀ ↦ hκ ?_
      rw [← rsMap_zero_eq_zero_iff (β := β), h₀, rsMap_rsOverlap]

/-- **Uniqueness for the replica-symmetric equation.** If `|β| ≤ 1` or there is an external field,
`q = E tanh² (β z √q + h)` has exactly one solution in `[0, 1]`. It is `rsOverlap β κ`. -/
theorem existsUnique_rsOverlap (β : ℝ) (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (h : |β| ≤ 1 ∨ κ ≠ .dirac 0) :
    ∃! q, q ∈ Icc (0 : ℝ) 1 ∧
      q = ∫ h, ∫ z, tanh (β * z * √q + h) ^ 2 ∂gaussianReal 0 1 ∂κ := by
  refine ⟨rsOverlap β κ, ⟨Ico_subset_Icc_self (rsOverlap_mem_Ico β κ),
    (rsMap_rsOverlap β κ).symm⟩, fun q ⟨_, hq⟩ ↦ ?_⟩
  rcases rsMap_eq_self_iff.1 hq.symm with h' | ⟨hκ, rfl⟩
  · exact h'
  · refine (rsOverlap_mem_Ico β κ).1.eq_of_not_lt fun hpos ↦ ?_
    exact (rsOverlap_pos_iff.1 hpos).elim (· hκ) (h.resolve_right (· hκ)).not_gt

/-- Without field the replica-symmetric overlap vanishes for `|β| ≤ 1`. -/
theorem rsOverlap_dirac_zero_of_abs_le_one (hβ : |β| ≤ 1) : rsOverlap β (.dirac 0) = 0 :=
  (rsOverlap_mem_Ico β _).1.eq_of_not_lt' fun h ↦
    (rsOverlap_pos_iff.1 h).elim (· rfl) hβ.not_gt

/-- At infinite temperature the replica-symmetric overlap is `E tanh² h`. -/
@[simp]
theorem rsOverlap_zero_left (κ : Measure ℝ) [IsProbabilityMeasure κ] :
    rsOverlap 0 κ = ∫ h, tanh h ^ 2 ∂κ := by
  rw [← rsMap_rsOverlap, rsMap_zero_left]

/-- **The solutions without field.** If there is no external field, the solutions of the
replica-symmetric equation are `0` and `rsOverlap β (dirac 0)`. By `rsOverlap_pos_iff` these are two
different numbers for `|β| > 1`, and they coincide for `|β| ≤ 1`. -/
theorem setOf_rsMap_dirac_zero_eq_self (β : ℝ) :
    {q | rsMap β (.dirac 0) q = q} = {0, rsOverlap β (.dirac 0)} := by
  ext q
  simp [rsMap_eq_self_iff, or_comm]

end TauCeti.SherringtonKirkpatrick
