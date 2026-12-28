/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Silverstein.Density
import TauCeti.Analysis.Complex.OneAddOfRealMul.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Density
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.Probability.Distributions.MarchenkoPastur.BoundaryValue

/-!
# The Ledoit–Péché shrinkage weight

Let `μ` be the generalized Marchenko–Pastur law of a population law `ν` on `[0, ∞)` and a ratio
`y > 0`, and let `s` be its companion transform, the solution of Silverstein's equation, extended to
the real axis without `0`, and to `0` if `y (1 - ν {0}) > 1`. This file studies finite measures on
the real line with resolvent transform `-z⁻¹ ∫ t / (1 + t s(z)) dν` in the upper half-plane, and
proves two separate statements.

* **Identification.** Such a measure has an explicit density with respect to `μ`, the
  *Ledoit–Péché weight* `δ` below.
* **Convergence.** If the resolvent transforms of finite measures `ρₙ` tend to this function on a
  dense subset of the upper half-plane, and their masses tend to the mean of `ν`, then the `ρₙ` tend
  weakly to the measure with density `δ`.

The function is the candidate limit in the theorem of Ledoit and Péché on sample covariance
matrices. For a sample covariance matrix `S` with eigenvalues `λᵢ` and orthonormal eigenvectors `uᵢ`
and a positive semidefinite population covariance `T`, the measure `p⁻¹ ∑ᵢ (uᵢ* T uᵢ) δ_{λᵢ}` has
the resolvent transform `p⁻¹ tr (T (S - z)⁻¹)`. That these transforms converge to it is not proved
here. It needs assumptions on the samples and on the growth of the dimensions, which are stated in
`TauCeti.Probability.RandomMatrix.SampleCovariance.PopulationCovariance.Shrinkage`.

The Ledoit–Péché weight is

`δ(x) = x / |1 - y - y x m(x + i0)|² = (x |s(x)|²)⁻¹` for `x > 0`,

where `m` is the resolvent transform of `μ`, and `δ(0) = ((y - 1) s(0))⁻¹` if `y (1 - ν {0}) > 1`.
If `ν {0} = 0` this condition is `y > 1`. If `y (1 - ν {0}) ≤ 1` then `δ(0) = 0`.

By Silverstein's equation the transform is `-y⁻¹ (1 + (z s(z))⁻¹)`. Off `0`, Stieltjes inversion
gives the density `(π y x |s(x)|²)⁻¹ Im s(x)` with respect to Lebesgue measure, which is `δ(x)`
times the density of `μ`. The mass at `0` is the vertical limit of `y⁻¹ Re s(iη)⁻¹`, to be compared
with `μ {0} = max (ν {0}) (1 - y⁻¹)`.

## Main definitions

* `TauCeti.Probability.ledoitPecheWeight y ν`: the weight `δ`.

## Main results

* `TauCeti.Probability.ledoitPecheWeight_eq_div`: the formula `δ(x) = x / |1 - y - y x m(x + i0)|²`.
* `TauCeti.Probability.eq_withDensity_ledoitPecheWeight`: a finite measure with resolvent transform
  `-z⁻¹ ∫ t / (1 + t s(z)) dν` has density `δ` with respect to `μ`.
* `TauCeti.Probability.exists_tendsto_withDensity_ledoitPecheWeight`: finite measures whose
  resolvent transforms tend to this function, and whose masses tend to the mean of `ν`, converge
  weakly to the measure with density `δ`. The corresponding limits of integrals and of distribution
  functions are `TauCeti.Probability.tendsto_integral_ledoitPecheWeight_mul` and
  `TauCeti.Probability.tendsto_measureReal_Iic_ledoitPecheWeight`.
* `TauCeti.Probability.ledoitPecheWeight_dirac_one_of_mem_Icc` and
  `TauCeti.Probability.ledoitPecheWeight_dirac_one_zero_of_one_lt`: for `ν = δ₁` the weight is `1`
  at every `x > 0` of the closed bulk, and at the atom `0` if `y > 1`.

## References

* O. Ledoit, S. Péché, *Eigenvectors of some large sample covariance matrix ensembles*, Probab.
  Theory Related Fields 151 (2011), 233–264, [arXiv:0911.3010](https://arxiv.org/abs/0911.3010),
  Theorem 1.4 and equations (12) and (13).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped BoundedContinuousFunction NNReal ENNReal Topology Real

namespace TauCeti.Probability

variable {ν : Measure ℝ} {y : ℝ≥0} {z : ℂ} {x : ℝ}

/-! ### The weight -/

/-- The *Ledoit–Péché weight* `δ` of a population law `ν` and a ratio `y`. With `s` the companion
transform of the generalized Marchenko–Pastur law, it is `(x |s(x)|²)⁻¹` for `x > 0` and
`((y - 1) s(0))⁻¹` at `x = 0` if `y (1 - ν {0}) > 1`, and `0` otherwise. -/
def ledoitPecheWeight (y : ℝ≥0) (ν : Measure ℝ) (x : ℝ) : ℝ :=
  open scoped Classical in
  if 0 < x then (x * ‖generalizedMarchenkoPasturCompanion y ν x‖ ^ 2)⁻¹
  else if x = 0 ∧ 1 < y * (1 - ν.real {0}) then
    ((y - 1) * (generalizedMarchenkoPasturCompanion y ν 0).re)⁻¹
  else 0

/-- The Ledoit–Péché weight at `x > 0`. -/
theorem ledoitPecheWeight_of_pos (hx : 0 < x) :
    ledoitPecheWeight y ν x = (x * ‖generalizedMarchenkoPasturCompanion y ν x‖ ^ 2)⁻¹ :=
  ite_eq_left hx

/-- The Ledoit–Péché weight at `0` if `y (1 - ν {0}) > 1`. -/
theorem ledoitPecheWeight_zero_of_one_lt (h : 1 < y * (1 - ν.real {0})) :
    ledoitPecheWeight y ν 0 = ((y - 1) * (generalizedMarchenkoPasturCompanion y ν 0).re)⁻¹ := by
  rw [ledoitPecheWeight, ite_eq_right (lt_irrefl _), ite_eq_left ⟨rfl, h⟩]

/-- The Ledoit–Péché weight vanishes at `0` if `y (1 - ν {0}) ≤ 1`. -/
theorem ledoitPecheWeight_zero_of_le_one (h : y * (1 - ν.real {0}) ≤ 1) :
    ledoitPecheWeight y ν 0 = 0 := by
  rw [ledoitPecheWeight, ite_eq_right (lt_irrefl _), ite_eq_right fun h' ↦ h.not_gt h'.2]

/-- The Ledoit–Péché weight vanishes on the negative half-line. -/
theorem ledoitPecheWeight_of_neg (hx : x < 0) : ledoitPecheWeight y ν x = 0 := by
  rw [ledoitPecheWeight, ite_eq_right hx.not_gt, ite_eq_right fun h ↦ hx.ne h.1]

section

/-- The condition `y (1 - ν {0}) > 1` for a finite value of the companion transform at `0` implies
`y > 1`. -/
private lemma one_lt_of_one_lt_mul (h : 1 < y * (1 - ν.real {0})) : 1 < (y : ℝ) :=
  h.trans_le (mul_le_of_le_one_right y.coe_nonneg (sub_le_self _ measureReal_nonneg))

variable [IsProbabilityMeasure ν]

/-- The Ledoit–Péché weight is nonnegative. -/
theorem ledoitPecheWeight_nonneg (hν : ∀ᵐ t ∂ν, 0 ≤ t) (x : ℝ) :
    0 ≤ ledoitPecheWeight y ν x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (ledoitPecheWeight_of_neg hx).ge
  · rcases lt_or_ge 1 (y * (1 - ν.real {0})) with h | h
    · obtain ⟨r, hr, hrs⟩ := exists_pos_eq_generalizedMarchenkoPasturCompanion_zero hν h
      rw [ledoitPecheWeight_zero_of_one_lt h, hrs, ofReal_re]
      exact inv_nonneg.2 (mul_nonneg (sub_nonneg.2 (one_lt_of_one_lt_mul h).le) hr.le)
    · exact (ledoitPecheWeight_zero_of_le_one h).ge
  · rw [ledoitPecheWeight_of_pos hx]
    positivity

/-- **The Ledoit–Péché formula.** If `m` is the vertical limit at `x > 0` of the resolvent transform
of the generalized Marchenko–Pastur law, then the weight at `x` is `x / |1 - y - y x m|²`. -/
theorem ledoitPecheWeight_eq_div (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0) (hx : 0 < x) {m : ℂ}
    (hm : Tendsto (fun η : ℝ ↦ resolventTransform (generalizedMarchenkoPastur y ν : Measure ℝ)
      (x + η * I)) (𝓝[>] 0) (𝓝 m)) :
    ledoitPecheWeight y ν x = x / ‖1 - (y : ℂ) - y * x * m‖ ^ 2 := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hy' : ((y : ℝ) : ℂ) ≠ 0 := by simpa using hy
  have h : 1 - (y : ℂ) - y * x * m = -(x * generalizedMarchenkoPasturCompanion y ν x) := by
    rw [tendsto_nhds_unique hm (tendsto_resolventTransform_generalizedMarchenkoPastur hν hy hx.ne')]
    field_simp
    ring
  rw [h, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hx.le, ledoitPecheWeight_of_pos hx]
  field_simp

/-- The Ledoit–Péché weight is continuous away from `0`. -/
theorem continuousOn_ledoitPecheWeight (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0) :
    ContinuousOn (ledoitPecheWeight y ν) {0}ᶜ := by
  refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.1 hx) with hx | hx
  · exact continuousAt_const.congr ((eventually_lt_nhds hx).mono fun t ht ↦
      (ledoitPecheWeight_of_neg ht).symm)
  · have hs := (continuousOn_generalizedMarchenkoPasturCompanion_ofReal hν hy).continuousAt
      ((eventually_ne_nhds hx.ne').mono fun _ ↦ .inl)
    have hs0 := (isSilversteinBoundaryValue_generalizedMarchenkoPasturCompanion hν hy
      (ofReal_im x).ge (.inl (ofReal_ne_zero.2 hx.ne'))).ne_zero
    refine ((continuousAt_id.mul (hs.norm.pow 2)).inv₀ (mul_ne_zero hx.ne'
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hs0)))).congr ((eventually_gt_nhds hx).mono fun t ht ↦
        (ledoitPecheWeight_of_pos ht).symm)

/-- The Ledoit–Péché weight is measurable. -/
theorem measurable_ledoitPecheWeight (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0) :
    Measurable (ledoitPecheWeight y ν) :=
  measurable_of_continuousOn_compl_singleton 0 (continuousOn_ledoitPecheWeight hν hy)

/-! ### Measures with Ledoit–Péché density -/

/-- The function `-z⁻¹ ∫ t / (1 + t s(z)) dν` in terms of the companion transform `s`. -/
private lemma neg_inv_mul_integral_eq (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0) (hz : 0 < z.im) :
    -z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν =
      -(y : ℂ)⁻¹ * (1 + (z * generalizedMarchenkoPasturCompanion y ν z)⁻¹) := by
  have hs := isSilversteinSolution_generalizedMarchenkoPasturCompanion hν hy hz
  have hy' : ((y : ℝ) : ℂ) ≠ 0 := by simpa using hy
  have hz0 := ne_zero_of_im_pos hz
  have h := hs.eq_neg_inv_add_mul_integral
  have hI : ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν =
      (y : ℂ)⁻¹ * (z + (generalizedMarchenkoPasturCompanion y ν z)⁻¹) := by
    rw [eq_inv_mul_iff_mul_eq₀ hy']
    linear_combination -h
  rw [hI, mul_inv]
  field_simp

/-- The imaginary part of `-y⁻¹ (1 + (z s)⁻¹)`, the right side of `neg_inv_mul_integral_eq`, is
`-y⁻¹ Im (z⁻¹ s⁻¹)`. -/
private lemma im_neg_inv_mul_one_add_inv (y : ℝ≥0) (z s : ℂ) :
    (-(y : ℂ)⁻¹ * (1 + (z * s)⁻¹)).im = -(y : ℝ)⁻¹ * (z⁻¹ * s⁻¹).im := by
  rw [← ofReal_inv, ← ofReal_neg, im_ofReal_mul, add_im, one_im, zero_add, mul_inv]

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

/-- Away from `0`, a measure with resolvent transform `-z⁻¹ ∫ t / (1 + t s(z)) dν` has the density
`(π y x |s(x)|²)⁻¹ Im s(x)`. -/
private lemma restrict_compl_zero_eq_withDensity (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform ρ z =
      -z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν) :
    ρ.restrict {0}ᶜ = (volume.restrict {0}ᶜ).withDensity fun x : ℝ ↦ ENNReal.ofReal
      ((π * y)⁻¹ * (generalizedMarchenkoPasturCompanion y ν x).im *
        (x * ‖generalizedMarchenkoPasturCompanion y ν x‖ ^ 2)⁻¹) := by
  have hc := (continuousOn_generalizedMarchenkoPasturCompanion_ofReal hν hy).mono
    (t := {0}ᶜ) fun x hx ↦ .inl (mem_compl_singleton_iff.1 hx)
  have hs0 {x : ℝ} (hx : x ≠ 0) := (isSilversteinBoundaryValue_generalizedMarchenkoPasturCompanion
    hν hy (ofReal_im x).ge (.inl (ofReal_ne_zero.2 hx))).ne_zero
  refine Measure.restrict_eq_withDensity_of_tendsto_im_resolventTransform _
    isOpen_compl_singleton ((continuousOn_const.mul (continuous_im.comp_continuousOn hc)).mul
      ((continuousOn_id.mul (hc.norm.pow 2)).inv₀ fun x hx ↦
        mul_ne_zero (mem_compl_singleton_iff.1 hx)
          (pow_ne_zero 2 (norm_ne_zero_iff.2 (hs0 (mem_compl_singleton_iff.1 hx)))))) fun x hx ↦ ?_
  replace hx : x ≠ 0 := mem_compl_singleton_iff.1 hx
  have hline : Tendsto (fun η : ℝ ↦ (x : ℂ) + η * I) (𝓝[>] 0) (𝓝 x) :=
    (Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos x).mono_right nhdsWithin_le_nhds
  have hlim := ((continuous_im.tendsto _).comp ((((hline.mul
    (tendsto_generalizedMarchenkoPasturCompanion_add_mul_I hν hy (.inl hx))).inv₀
      (mul_ne_zero (ofReal_ne_zero.2 hx) (hs0 hx))).const_add 1).const_mul
        (-(y : ℂ)⁻¹))).const_mul π⁻¹
  have him : π⁻¹ * (-(y : ℂ)⁻¹ * (1 + (x * generalizedMarchenkoPasturCompanion y ν x)⁻¹)).im =
      (π * y)⁻¹ * (generalizedMarchenkoPasturCompanion y ν x).im *
        (x * ‖generalizedMarchenkoPasturCompanion y ν x‖ ^ 2)⁻¹ := by
    rw [im_neg_inv_mul_one_add_inv, ← ofReal_inv, im_ofReal_mul, inv_im, normSq_eq_norm_sq]
    ring
  rw [him] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hz : 0 < ((x : ℂ) + η * I).im := by simpa using hη
  simp only [Function.comp_apply]
  rw [h _ hz, neg_inv_mul_integral_eq hν hy hz]

/-- The mass at `0` of a measure with resolvent transform `-z⁻¹ ∫ t / (1 + t s(z)) dν`. -/
private lemma measureReal_singleton_zero_eq (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform ρ z =
      -z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν) {b : ℂ}
    (hb : Tendsto (fun η : ℝ ↦ (generalizedMarchenkoPasturCompanion y ν (η * I))⁻¹) (𝓝[>] 0)
      (𝓝 b)) : ρ.real {0} = (y : ℝ)⁻¹ * b.re := by
  refine tendsto_nhds_unique (tendsto_mul_im_resolventTransform 0)
    ((((continuous_re.tendsto _).comp hb).const_mul (y : ℝ)⁻¹).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hz : 0 < ((η : ℂ) * I).im := by simpa using hη
  have him (w : ℂ) : (((η : ℂ) * I)⁻¹ * w).im = -(η⁻¹ * w.re) := by
    rw [mul_inv, inv_I, mul_assoc, ← ofReal_inv, im_ofReal_mul, neg_mul, neg_im, I_mul_im, mul_neg]
  rw [ofReal_zero, zero_add, h _ hz, neg_inv_mul_integral_eq hν hy hz, im_neg_inv_mul_one_add_inv,
    him, Function.comp_apply]
  field_simp

/-- The mass at `0` of a measure with resolvent transform `-z⁻¹ ∫ t / (1 + t s(z)) dν` is that of
the generalized Marchenko–Pastur law, multiplied by the Ledoit–Péché weight. -/
private lemma measureReal_singleton_zero_eq_mul (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform ρ z =
      -z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν) :
    ρ.real {0} =
      ledoitPecheWeight y ν 0 * (generalizedMarchenkoPastur y ν : Measure ℝ).real {0} := by
  rcases lt_or_ge 1 (y * (1 - ν.real {0})) with h₁ | h₁
  · obtain ⟨r, hr, hrs⟩ := exists_pos_eq_generalizedMarchenkoPasturCompanion_zero hν h₁
    have hy₁ := one_lt_of_one_lt_mul h₁
    have hlim := tendsto_generalizedMarchenkoPasturCompanion_add_mul_I (x := 0) hν hy (.inr h₁)
    simp only [ofReal_zero, zero_add, hrs] at hlim
    have hle : ν.real {0} ≤ 1 - (y : ℝ)⁻¹ := by
      have h₂ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hy₁)).2 h₁
      linarith
    rw [measureReal_singleton_zero_eq hν hy h (hlim.inv₀ (ofReal_ne_zero.2 hr.ne')),
      measureReal_singleton_zero_generalizedMarchenkoPastur hν hy, max_eq_right hle,
      ledoitPecheWeight_zero_of_one_lt h₁, hrs, ofReal_re, ← ofReal_inv, ofReal_re]
    have h₃ : (y : ℝ) - 1 ≠ 0 := (sub_pos.2 hy₁).ne'
    have h₄ : (y : ℝ) ≠ 0 := (zero_lt_one.trans hy₁).ne'
    field_simp
  · have hline : Tendsto (fun η : ℝ ↦ (η : ℂ) * I) (𝓝[>] 0) (𝓝[{z | 0 < z.im}] 0) := by
      simpa only [ofReal_zero, zero_add] using Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos 0
    have hlim := tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1
      ((tendsto_norm_atTop_of_isSilversteinSolution hy (fun z hz ↦
        isSilversteinSolution_generalizedMarchenkoPasturCompanion hν hy hz) hν h₁).comp hline))
    rw [measureReal_singleton_zero_eq hν hy h hlim, ledoitPecheWeight_zero_of_le_one h₁, zero_re,
      mul_zero, zero_mul]

/-- **Identification of the Ledoit–Péché limit.** A finite measure on the real line with resolvent
transform `-z⁻¹ ∫ t / (1 + t s(z)) dν`, where `s` is the companion transform of the generalized
Marchenko–Pastur law `μ`, has density `ledoitPecheWeight y ν` with respect to `μ`. -/
theorem eq_withDensity_ledoitPecheWeight (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform ρ z =
      -z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν) :
    ρ = (generalizedMarchenkoPastur y ν : Measure ℝ).withDensity
      fun x ↦ ENNReal.ofReal (ledoitPecheWeight y ν x) := by
  have hw : Measurable fun x ↦ ENNReal.ofReal (ledoitPecheWeight y ν x) :=
    (measurable_ledoitPecheWeight hν hy).ennreal_ofReal
  have hms : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  rw [← Measure.restrict_add_restrict_compl (μ := ρ) hms,
    ← Measure.restrict_add_restrict_compl (μ := Measure.withDensity _ _) hms]
  congr 1
  · rw [Measure.restrict_singleton, Measure.restrict_singleton]
    congr 1
    rw [withDensity_apply_singleton hw, ← ofReal_measureReal, ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (ledoitPecheWeight_nonneg hν 0)]
    congr 1
    exact measureReal_singleton_zero_eq_mul hν hy h
  · rw [restrict_withDensity hms.compl, restrict_compl_zero_eq_withDensity hν hy h,
      restrict_compl_zero_generalizedMarchenkoPastur hν hy, ← withDensity_mul₀]
    · refine withDensity_congr_ae (ae_restrict_of_forall_mem hms.compl fun x hx ↦ ?_)
      replace hx : x ≠ 0 := mem_compl_singleton_iff.1 hx
      have him : 0 ≤ (π * y)⁻¹ * (generalizedMarchenkoPasturCompanion y ν x).im :=
        mul_nonneg (by positivity) (isSilversteinBoundaryValue_generalizedMarchenkoPasturCompanion
          hν hy (ofReal_im x).ge (.inl (ofReal_ne_zero.2 hx))).im_nonneg
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul him]
      dsimp only
      rcases lt_or_gt_of_ne hx with hx | hx
      · rw [im_generalizedMarchenkoPasturCompanion_of_neg hν hy hx, mul_zero, zero_mul, zero_mul]
      · rw [ledoitPecheWeight_of_pos hx]
    · refine (measurable_of_continuousOn_compl_singleton 0 (continuousOn_const.mul
        (continuous_im.comp_continuousOn
          ((continuousOn_generalizedMarchenkoPasturCompanion_ofReal hν hy).mono fun x hx ↦
            .inl (mem_compl_singleton_iff.1 hx))))).ennreal_ofReal.aemeasurable
    · exact hw.aemeasurable

/-! ### Weak convergence -/

/-- Along the imaginary axis, `∫ t / (1 + t s(iη)) dν` tends to the mean of `ν` as `η → ∞`. -/
private lemma tendsto_integral_div_one_add_mul_companion (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hint : Integrable (fun t ↦ t) ν) :
    Tendsto (fun η : ℝ ↦ ∫ t : ℝ, (t : ℂ) /
      (1 + t * generalizedMarchenkoPasturCompanion y ν (η * I)) ∂ν) atTop
        (𝓝 ((∫ t, t ∂ν : ℝ) : ℂ)) := by
  have hz {η : ℝ} (hη : 0 < η) : 0 < ((η : ℂ) * I).im := by simpa using hη
  have hs0 : Tendsto (fun η : ℝ ↦ generalizedMarchenkoPasturCompanion y ν (η * I)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with η hη
    simpa using (isSilversteinSolution_generalizedMarchenkoPasturCompanion hν hy
      (hz hη)).norm_le_inv_im (hz hη)
  rw [← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ |t|)
    (.of_forall fun η ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_ hint.abs
      (.of_forall fun t ↦ ?_)
  · filter_upwards [eventually_gt_atTop 0] with η hη
    have him := (isSilversteinSolution_generalizedMarchenkoPasturCompanion hν hy
      (hz hη)).im_mul_nonneg hν
    filter_upwards [hν] with t ht
    have h1 := norm_inv_one_add_ofReal_mul_le (hz hη) him ht
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hη.le, im_ofReal_mul, I_im,
      mul_one, div_self hη.ne'] at h1
    rw [div_eq_mul_inv, norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg t) h1
  · have h1 : Tendsto (fun η : ℝ ↦ 1 + (t : ℂ) * generalizedMarchenkoPasturCompanion y ν (η * I))
        atTop (𝓝 1) := by
      simpa using (hs0.const_mul (t : ℂ)).const_add 1
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (t : ℂ))).div h1 one_ne_zero

/-- The function `-z⁻¹ ∫ t / (1 + t s(z)) dν` is continuous in the upper half-plane. -/
private lemma continuousAt_neg_inv_mul_integral (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hz : 0 < z.im) :
    ContinuousAt (fun z : ℂ ↦ -z⁻¹ * ∫ t : ℝ, (t : ℂ) /
      (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν) z := by
  have hU : {z : ℂ | 0 < z.im} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_im).mem_nhds hz
  have hs : ContinuousAt (generalizedMarchenkoPasturCompanion y ν) z :=
    (continuousOn_generalizedMarchenkoPasturCompanion hν hy).continuousAt
      (mem_of_superset hU fun w hw ↦ ⟨le_of_lt hw, .inl (ne_zero_of_im_pos hw)⟩)
  have hs0 := (isSilversteinSolution_generalizedMarchenkoPasturCompanion hν hy hz).ne_zero
  exact (continuousAt_const.mul (((continuousAt_id.mul hs).inv₀
    (mul_ne_zero (ne_zero_of_im_pos hz) hs0)).const_add 1)).congr
      (mem_of_superset hU fun w hw ↦ (neg_inv_mul_integral_eq hν hy hw).symm)

/-- If the resolvent transforms of finite measures `ρₙ` tend to `-z⁻¹ ∫ t / (1 + t s(z)) dν` on a
dense subset of the upper half-plane and their masses tend to the mean `M > 0` of `ν`, then the
normalized measures tend weakly to a probability measure with resolvent transform
`-(M z)⁻¹ ∫ t / (1 + t s(z)) dν`. -/
private lemma exists_tendsto_normalize (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hint : Integrable (fun t ↦ t) ν) {D : Set ℂ} (hD : {z : ℂ | 0 < z.im} ⊆ closure D)
    {ρs : ℕ → FiniteMeasure ℝ} {M : ℝ≥0} (hM₀ : M ≠ 0) (hMν : M = ∫ t, t ∂ν)
    (hmass : Tendsto (fun n ↦ (ρs n).mass) atTop (𝓝 M))
    (h : ∀ z ∈ D, 0 < z.im → Tendsto (fun n ↦ resolventTransform (ρs n : Measure ℝ) z) atTop
      (𝓝 (-z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν))) :
    ∃ τ : ProbabilityMeasure ℝ, Tendsto (fun n ↦ (ρs n).normalize) atTop (𝓝 τ) ∧
      ∀ z : ℂ, 0 < z.im → resolventTransform (τ : Measure ℝ) z = (M : ℂ)⁻¹ *
        (-z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν) := by
  have hM₀' : ((M : ℝ) : ℂ) ≠ 0 := by simpa using hM₀
  have hnormD (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.im} ∩ D) : Tendsto (fun n ↦
      resolventTransform ((ρs n).normalize : Measure ℝ) z) atTop (𝓝 ((M : ℂ)⁻¹ *
        (-z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν))) := by
    have hinv : Tendsto (fun n ↦ (((ρs n).mass : ℝ) : ℂ)⁻¹) atTop (𝓝 ((M : ℝ) : ℂ)⁻¹) :=
      ((continuous_ofReal.tendsto _).comp (NNReal.tendsto_coe.2 hmass)).inv₀ hM₀'
    refine (hinv.mul (h z hz.2 hz.1)).congr' ?_
    filter_upwards [hmass.eventually_ne hM₀] with n hn
    rw [resolventTransform_apply, resolventTransform_apply,
      (ρs n).toMeasure_normalize_eq_of_ne_zero ((ρs n).mass_ne_zero_iff.1 hn),
      integral_smul_nnreal_measure, NNReal.smul_def, real_smul, NNReal.coe_inv, ofReal_inv]
  have hnorm (z : ℂ) (hz : 0 < z.im) := tendsto_resolventTransform_of_mem_closure hnormD hz.ne'
    ((continuousAt_neg_inv_mul_integral hν hy hz).const_mul (M : ℂ)⁻¹).continuousWithinAt
      ((isOpen_lt continuous_const continuous_im).inter_closure ⟨hz, hD hz⟩)
  have hmean := (tendsto_integral_div_one_add_mul_companion hν hy hint).const_mul (-(M : ℂ)⁻¹)
  rw [← hMν, neg_mul, inv_mul_cancel₀ hM₀'] at hmean
  have htight := isTightMeasureSet_range_of_tendsto_resolventTransform
    (μ := fun n ↦ ((ρs n).normalize : Measure ℝ)) (g := fun z ↦ (M : ℂ)⁻¹ *
      (-z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν))
    (hmean.congr' <| by
      filter_upwards [eventually_gt_atTop 0] with η hη
      have hη' : (η : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hη.ne') I_ne_zero
      linear_combination (M : ℂ)⁻¹ * (∫ t : ℝ, (t : ℂ) /
        (1 + t * generalizedMarchenkoPasturCompanion y ν (η * I)) ∂ν) * mul_inv_cancel₀ hη')
    fun η hη ↦ hnorm _ (by simpa using hη)
  have hI : (I : ℂ) ∈ closure ({z : ℂ | 0 < z.im} \ {I}) :=
    mem_closure_ne_iff_frequently_within.2 (eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt continuous_const continuous_im).mem_nhds (by simp))).frequently
  obtain ⟨τ, hτ, -⟩ :=
    ProbabilityMeasure.existsUnique_tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform
      (D := {z : ℂ | 0 < z.im}) (z₀ := I) htight (by simp) hI hnorm
  exact ⟨τ, hτ, fun z hz ↦ tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hτ hz.ne') (hnorm z hz)⟩

/-- **The Ledoit–Péché limit for deterministic measures.** Let `s` be the companion transform of the
generalized Marchenko–Pastur law `μ` of a population law `ν` on `[0, ∞)` with finite mean. If the
resolvent transforms of the finite measures `ρₙ` tend to `-z⁻¹ ∫ t / (1 + t s(z)) dν` on a dense
subset of the upper half-plane, and their masses tend to the mean of `ν`, then the `ρₙ` tend weakly
to the measure with density `ledoitPecheWeight y ν` with respect to `μ`. -/
theorem exists_tendsto_withDensity_ledoitPecheWeight (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hint : Integrable (fun t ↦ t) ν) {D : Set ℂ} (hD : {z : ℂ | 0 < z.im} ⊆ closure D)
    {ρs : ℕ → FiniteMeasure ℝ}
    (hmass : Tendsto (fun n ↦ ((ρs n).mass : ℝ)) atTop (𝓝 (∫ t, t ∂ν)))
    (h : ∀ z ∈ D, 0 < z.im → Tendsto (fun n ↦ resolventTransform (ρs n : Measure ℝ) z) atTop
      (𝓝 (-z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν))) :
    ∃ ρ : FiniteMeasure ℝ,
      (ρ : Measure ℝ) = (generalizedMarchenkoPastur y ν : Measure ℝ).withDensity
        (fun x ↦ ENNReal.ofReal (ledoitPecheWeight y ν x)) ∧ Tendsto ρs atTop (𝓝 ρ) := by
  obtain ⟨M, hMν⟩ : ∃ M : ℝ≥0, (M : ℝ) = ∫ t, t ∂ν := ⟨⟨_, integral_nonneg_of_ae hν⟩, rfl⟩
  rw [← hMν] at hmass
  have hmass' : Tendsto (fun n ↦ (ρs n).mass) atTop (𝓝 M) := NNReal.tendsto_coe.1 hmass
  rcases eq_or_ne M 0 with rfl | hM₀
  · refine ⟨0, eq_withDensity_ledoitPecheWeight (ρ := ((0 : FiniteMeasure ℝ) : Measure ℝ)) hν hy
      fun z _ ↦ ?_, FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass'⟩
    have h0 : ∀ᵐ t ∂ν, t = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hν hint).1 (by simpa using hMν.symm)
    rw [integral_eq_zero_of_ae (h0.mono fun t ht ↦ by simp [ht]), mul_zero,
      resolventTransform_apply, FiniteMeasure.toMeasure_zero, integral_zero_measure]
  · obtain ⟨τ, hτ, hτt⟩ := exists_tendsto_normalize hν hy hint hD hM₀ hMν hmass' h
    refine ⟨M • τ.toFiniteMeasure, eq_withDensity_ledoitPecheWeight hν hy fun z hz ↦ ?_, ?_⟩
    · have hM₀' : ((M : ℝ) : ℂ) ≠ 0 := by simpa using hM₀
      rw [resolventTransform_apply, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
        NNReal.smul_def, real_smul, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        ← resolventTransform_apply, hτt z hz, mul_inv_cancel_left₀ hM₀']
    · simpa only [Function.comp_apply, ← FiniteMeasure.self_eq_mass_smul_normalize] using
        hmass'.smul ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1 hτ)

/-- Under the hypotheses of `exists_tendsto_withDensity_ledoitPecheWeight`, the integrals of a
bounded continuous function against the measures `ρₙ` tend to its integral weighted by the
Ledoit–Péché weight. -/
theorem tendsto_integral_ledoitPecheWeight_mul (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hint : Integrable (fun t ↦ t) ν) {D : Set ℂ} (hD : {z : ℂ | 0 < z.im} ⊆ closure D)
    {ρs : ℕ → FiniteMeasure ℝ}
    (hmass : Tendsto (fun n ↦ ((ρs n).mass : ℝ)) atTop (𝓝 (∫ t, t ∂ν)))
    (h : ∀ z ∈ D, 0 < z.im → Tendsto (fun n ↦ resolventTransform (ρs n : Measure ℝ) z) atTop
      (𝓝 (-z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν)))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ t, f t ∂(ρs n : Measure ℝ)) atTop
      (𝓝 (∫ t, ledoitPecheWeight y ν t * f t ∂(generalizedMarchenkoPastur y ν : Measure ℝ))) := by
  obtain ⟨ρ, hρ, hlim⟩ := exists_tendsto_withDensity_ledoitPecheWeight hν hy hint hD hmass h
  have hval : ∫ t, f t ∂(ρ : Measure ℝ) =
      ∫ t, ledoitPecheWeight y ν t * f t ∂(generalizedMarchenkoPastur y ν : Measure ℝ) := by
    simpa only [hρ, smul_eq_mul] using TauCeti.MeasureTheory.integral_withDensity_ofReal
      (measurable_ledoitPecheWeight hν hy).aemeasurable (.of_forall (ledoitPecheWeight_nonneg hν)) f
  rw [← hval]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f

/-- Under the hypotheses of `exists_tendsto_withDensity_ledoitPecheWeight`, the distribution
functions of the measures `ρₙ` converge at every `x ≠ 0` to the integral of the Ledoit–Péché weight
over `(-∞, x]`. -/
theorem tendsto_measureReal_Iic_ledoitPecheWeight (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hint : Integrable (fun t ↦ t) ν) {D : Set ℂ} (hD : {z : ℂ | 0 < z.im} ⊆ closure D)
    {ρs : ℕ → FiniteMeasure ℝ}
    (hmass : Tendsto (fun n ↦ ((ρs n).mass : ℝ)) atTop (𝓝 (∫ t, t ∂ν)))
    (h : ∀ z ∈ D, 0 < z.im → Tendsto (fun n ↦ resolventTransform (ρs n : Measure ℝ) z) atTop
      (𝓝 (-z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂ν)))
    (hx : x ≠ 0) :
    Tendsto (fun n ↦ (ρs n : Measure ℝ).real (Iic x)) atTop
      (𝓝 (∫ t in Iic x, ledoitPecheWeight y ν t
        ∂(generalizedMarchenkoPastur y ν : Measure ℝ))) := by
  obtain ⟨ρ, hρ, hlim⟩ := exists_tendsto_withDensity_ledoitPecheWeight hν hy hint hD hmass h
  have hfr : (ρ : Measure ℝ) (frontier (Iic x)) = 0 := by
    rw [frontier_Iic, hρ]
    exact withDensity_absolutelyContinuous _ _
      (generalizedMarchenkoPastur_singleton_of_ne_zero hν hy hx)
  have hval : (ρ : Measure ℝ).real (Iic x) =
      ∫ t in Iic x, ledoitPecheWeight y ν t ∂(generalizedMarchenkoPastur y ν : Measure ℝ) := by
    rw [hρ, TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (.of_forall (ledoitPecheWeight_nonneg hν)) measurableSet_Iic.nullMeasurableSet
      (measurable_ledoitPecheWeight hν hy).aemeasurable]
  rw [← hval]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto hlim hfr)

end

/-! ### The identity population -/

/-- For the identity population `ν = δ₁`, the Ledoit–Péché weight is `1` at every `x > 0` in the
closed bulk of the Marchenko–Pastur law. -/
theorem ledoitPecheWeight_dirac_one_of_mem_Icc (hy : y ≠ 0) (hx₀ : 0 < x)
    (hx : x ∈ Icc ((1 - √(y : ℝ)) ^ 2) ((1 + √(y : ℝ)) ^ 2)) :
    ledoitPecheWeight y (Measure.dirac 1) x = 1 := by
  have hm := tendsto_resolventTransform_marchenkoPastur_add_mul_I_of_mem_Icc
    (pos_iff_ne_zero.2 hy) hx₀ hx
  rw [ledoitPecheWeight_eq_div (by simp [ae_dirac_eq]) hy hx₀
    (by rwa [generalizedMarchenkoPastur_dirac_one hy]), ← normSq_eq_norm_sq,
    normSq_one_sub_sub_mul_add_mul_I_eq_of_mem_Icc hx, div_self hx₀.ne']

/-- For the identity population `ν = δ₁` and `y > 1`, the Ledoit–Péché weight is `1` at the atom `0`
of the Marchenko–Pastur law. -/
theorem ledoitPecheWeight_dirac_one_zero_of_one_lt (hy : 1 < y) :
    ledoitPecheWeight y (Measure.dirac 1) 0 = 1 := by
  have hy' : (1 : ℝ) < y := by exact_mod_cast hy
  have hν : ∀ᵐ t ∂(Measure.dirac (1 : ℝ)), 0 ≤ t := by simp [ae_dirac_eq]
  have h : 1 < y * (1 - (Measure.dirac (1 : ℝ)).real {0}) := by simpa [measureReal_def] using hy'
  obtain ⟨r, hr, hrs⟩ := exists_pos_eq_generalizedMarchenkoPasturCompanion_zero hν h
  have hb := (isSilversteinBoundaryValue_generalizedMarchenkoPasturCompanion hν
    (zero_lt_one.trans hy).ne' zero_im.ge (.inr h)).mul_integral_eq
  rw [hrs, integral_dirac, zero_mul, add_zero, ofReal_one, one_mul] at hb
  have hb' : y * (r / (1 + r)) = 1 := by exact_mod_cast hb
  have hr₁ : (1 : ℝ) + r ≠ 0 := by positivity
  rw [ledoitPecheWeight_zero_of_one_lt h, hrs, ofReal_re, inv_eq_one]
  field_simp at hb'
  linarith

end TauCeti.Probability
