/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval
public import TauCeti.Analysis.Fourier.Multiplier.Integral
public import Mathlib.MeasureTheory.Group.Circle
import TauCeti.Analysis.Fourier.Multiplier.LowerSemicontinuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Order.IsLUB

/-!
# Interval localization of operator-valued Fourier symbols

An operator-valued symbol localized to an interval is its right endpoint value times
the interval projection, minus the integral of its derivative times shorter projections.
The projections may act on either the input or the output space. Thus interval projection
bounds on either space give a multiplier bound, and having both bounds gives their minimum.
The cost of the symbol is its endpoint norm plus the integral of its derivative norm.

These are full inverse-Fourier-core estimates for arbitrary complex Banach fibres and
`1 ≤ p ≤ ∞`. The symbol need only be continuous on the closed interval, differentiable
in its interior outside a countable set, and have integrable operator-norm derivative.
No regularity or bound outside the interval is needed. This is the operator-valued localization
used when expressing piecewise smooth frequency cutoffs through sharp interval projections.
A shared affine localization estimate combines endpoint and derivative-projection bounds for
randomized sums with any phase law, including at the infinite exponent.

For symbols continuous only on the open interval, the same bound holds with a uniform
symbol bound in place of the endpoint norm. The derivative need only be integrable there.
Thus values and jumps at the band endpoints do not affect the estimate.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Chapter 5, localization argument in the proof of Theorem 5.3.18.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {a b : ℝ} {s : Set ℝ} {m : ℝ → X →L[ℂ] Y} {p : ℝ≥0∞} {C : ℝ≥0}

/-- An interval-projection bound on the input space controls a constant operator symbol
restricted to the same open interval. -/
theorem FourierMultiplierBound.indicator_Ioo_const
    (hI : FourierMultiplierBound p (intervalProjectionSymbol X a b) C) (A : X →L[ℂ] Y) :
    FourierMultiplierBound p ((Ioo a b).indicator (fun _ ↦ A)) (‖A‖₊ * C) := by
  convert (A.fourierMultiplierBound_const (V := ℝ)).comp hI using 1
  ext ξ
  by_cases hξ : a < ξ ∧ ξ < b <;> simp [intervalProjectionSymbol_apply, hξ]

/-- An interval-projection bound on the output space controls a constant operator symbol
restricted to the same open interval. -/
theorem FourierMultiplierBound.indicator_Ioo_const_of_codomain
    (hI : FourierMultiplierBound p (intervalProjectionSymbol Y a b) C) (A : X →L[ℂ] Y) :
    FourierMultiplierBound p ((Ioo a b).indicator (fun _ ↦ A)) (‖A‖₊ * C) := by
  have h := hI.comp (A.fourierMultiplierBound_const (V := ℝ))
  rw [mul_comm] at h
  convert h using 1
  ext ξ
  by_cases hξ : a < ξ ∧ ξ < b <;> simp [intervalProjectionSymbol_apply, hξ]

private theorem localized_operator_aux
    (hI : ∀ t ∈ Icc a b, ∀ A : X →L[ℂ] Y,
      FourierMultiplierBound p ((Ioo a t).indicator (fun _ ↦ A)) (‖A‖₊ * C))
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Icc a b)) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((‖m b‖₊ + ⟨∫ t in Icc a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  by_cases hab : a ≤ b
  swap
  · simpa only [Ioo_eq_empty_of_le (le_of_not_ge hab), indicator_empty, ← Pi.zero_def] using
      (fourierMultiplierBound_zero (p := p) (V := ℝ) (X := X) (Y := Y))
  let D : ℝ≥0 := ⟨∫ t in Icc a b, ‖deriv m t‖,
    integral_nonneg fun _ ↦ norm_nonneg _⟩
  have hmeas : StronglyMeasurable (fun z : ℝ × ℝ ↦
      (Ioo a z.1).indicator (fun _ ↦ deriv m z.1) z.2) := by
    have hs : MeasurableSet {z : ℝ × ℝ | a < z.2 ∧ z.2 < z.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    convert ((stronglyMeasurable_deriv m).comp_measurable measurable_fst).indicator
      hs using 1
    ext z
    simp only [indicator, mem_Ioo, mem_ofPred_eq, Function.comp_apply]
  have hb (t ξ : ℝ) : ‖(Ioo a t).indicator (fun _ ↦ deriv m t) ξ‖ ≤ ‖deriv m t‖ :=
    norm_indicator_le_norm_self _ _
  have hD : ∫⁻ t in Icc a b, (‖deriv m t‖₊ * C : ℝ≥0) ≤ (D * C : ℝ≥0) := by
    simp only [ENNReal.coe_mul]
    rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    simp only [← eNorm_eq_nnNorm]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
    have hcoe : (D : ℝ) = ∫ t in Icc a b, ‖deriv m t‖ := rfl
    rw [← hcoe, ENNReal.ofReal_coe_nnreal]
  have hbound := FourierMultiplierBound.integral (μ := volume.restrict (Icc a b)) hp
    hmeas hi.norm hb ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      hI t ht (deriv m t)) hD
  have hsum := (hI b ⟨hab, le_rfl⟩ (m b)).sub hbound hp
  rw [← add_mul] at hsum
  exact hsum.congr (.of_forall fun ξ ↦
    (indicator_eq_sub_setIntegral_indicator_of_hasDerivAt_off_countable hs hm
      (fun t ht ↦ (hd t ht).hasDerivAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi) ξ).symm)

/-- Interval projections on the input space control an operator-valued symbol by its
endpoint norm plus the integral of its derivative norm. Differentiability may fail on a
countable set, and the exponent may be infinite. -/
theorem FourierMultiplierBound.localized_operator
    (hI : ∀ t ∈ Icc a b, FourierMultiplierBound p (intervalProjectionSymbol X a t) C)
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Icc a b)) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((‖m b‖₊ + ⟨∫ t in Icc a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  exact localized_operator_aux (fun t ht A ↦ (hI t ht).indicator_Ioo_const A) hp hs hm hd hi

/-- Interval projections on the output space give the same operator-valued localization
estimate. This needs no interval-projection bound on the input space. -/
theorem FourierMultiplierBound.localized_operator_of_codomain
    (hI : ∀ t ∈ Icc a b, FourierMultiplierBound p (intervalProjectionSymbol Y a t) C)
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Icc a b)) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((‖m b‖₊ + ⟨∫ t in Icc a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  exact localized_operator_aux
    (fun t ht A ↦ (hI t ht).indicator_Ioo_const_of_codomain A) hp hs hm hd hi

/-- Bounds on both spaces give the smaller interval-projection constant in the localized
operator-valued multiplier estimate. -/
theorem FourierMultiplierBound.localized_operator_min {CX CY : ℝ≥0}
    (hX : ∀ t ∈ Icc a b, FourierMultiplierBound p (intervalProjectionSymbol X a t) CX)
    (hY : ∀ t ∈ Icc a b, FourierMultiplierBound p (intervalProjectionSymbol Y a t) CY)
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Icc a b)) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((‖m b‖₊ + ⟨∫ t in Icc a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * min CX CY) := by
  rcases le_total CX CY with h | h
  · rw [min_eq_left h]
    exact FourierMultiplierBound.localized_operator hX hp hs hm hd hi
  · rw [min_eq_right h]
    exact FourierMultiplierBound.localized_operator_of_codomain hY hp hs hm hd hi

private theorem localized_operator_deriv_le_aux {M K : ℝ≥0}
    (h : IntegrableOn (deriv m) (Ioo a b) →
      FourierMultiplierBound p ((Ioo a b).indicator m)
        ((M + ⟨∫ t in Ioo a b, ‖deriv m t‖,
          integral_nonneg fun _ ↦ norm_nonneg _⟩) * C))
    (hab : a ≤ b) (hK : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv m t‖ ≤ K) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * C) := by
  have hi : IntegrableOn (deriv m) (Ioo a b) :=
    Integrable.of_bound (aestronglyMeasurable_deriv m _) K hK
  apply (h hi).mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add le_rfl
  have hbound : (∫ t in Ioo a b, ‖deriv m t‖) ≤ (b - a) * K := by
    simpa [Real.volume_real_Ioo, hab] using
      integral_mono_ae hi.norm (integrableOn_const (C := (K : ℝ))) hK
  exact_mod_cast hbound

/-- A bounded operator-valued derivative on an interval gives its length times that bound.
Hilbert multiplier bounds on the two spaces enter through their minimum. The symbol may
have countably many nondifferentiability points, and the derivative bound is only
almost everywhere. -/
theorem FourierMultiplierBound.localized_operator_min_of_hilbert {CX CY M K : ℝ≥0}
    (hX : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) CX)
    (hY : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) CY)
    (hp : 1 ≤ p) (hab : a ≤ b) (hs : s.Countable) (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hM : ‖m b‖ ≤ M) (hK : ∀ᵐ t ∂volume.restrict (Icc a b), ‖deriv m t‖ ≤ K) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * min CX CY) := by
  apply localized_operator_deriv_le_aux (C := min CX CY) ?_ hab
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hK)
  intro hi
  have h := FourierMultiplierBound.localized_operator_min
    (fun t _ ↦ hX.intervalProjection_of_hilbert hp a t)
    (fun t _ ↦ hY.intervalProjection_of_hilbert hp a t) hp hs hm hd
    ((integrableOn_Icc_iff_integrableOn_Ioo (f := deriv m)).mpr hi)
  simp only [integral_Icc_eq_integral_Ioo] at h
  apply h.mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add (by exact_mod_cast hM) le_rfl

private theorem localized_operator_inner {M : ℝ≥0}
    (hI : ∀ u t : ℝ, ∀ A : X →L[ℂ] Y,
      FourierMultiplierBound p ((Ioo u t).indicator (fun _ ↦ A)) (‖A‖₊ * C))
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Ioo a b)) (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M)
    {u v : ℝ} (hu : a < u) (hv : v < b) (huv : u ≤ v) :
    FourierMultiplierBound p ((Ioo u v).indicator m)
      ((M + ⟨∫ t in Ioo a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  have hsub : Icc u v ⊆ Ioo a b := fun t ht ↦ ⟨hu.trans_le ht.1, ht.2.trans_lt hv⟩
  apply (localized_operator_aux
    (fun t _ ↦ hI u t) hp hs (hm.mono hsub)
    (fun t ht ↦ hd t ⟨hsub (mem_Icc_of_Ioo ht.1), ht.2⟩)
    (hi.mono_set hsub)).mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add (by exact_mod_cast hM v (hsub ⟨huv, le_rfl⟩))
  exact_mod_cast setIntegral_mono_set hi.norm
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ ht ↦ hsub ht)

private theorem localized_operator_open_aux {M : ℝ≥0}
    (hI : ∀ u t : ℝ, ∀ A : X →L[ℂ] Y,
      FourierMultiplierBound p ((Ioo u t).indicator (fun _ ↦ A)) (‖A‖₊ * C))
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Ioo a b)) (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨∫ t in Ioo a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  by_cases hab : a < b
  swap
  · simpa only [Ioo_eq_empty_of_le (le_of_not_gt hab), indicator_empty, ← Pi.zero_def] using
      (fourierMultiplierBound_zero (p := p) (V := ℝ) (X := X) (Y := Y))
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨u, -, hu, hlimu⟩ := exists_seq_strictAnti_tendsto' hac
  obtain ⟨v, -, hv, hlimv⟩ := exists_seq_strictMono_tendsto' hcb
  have hsub (n : ℕ) : Icc (u n) (v n) ⊆ Ioo a b := fun t ht ↦
    ⟨(hu n).1.trans_le ht.1, ht.2.trans_lt (hv n).2⟩
  apply FourierMultiplierBound.of_ae_tendsto (zero_lt_one.trans_le hp).ne'
    (M := fun n ↦ (Ioo (u n) (v n)).indicator m)
  · intro n
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2
      ((hm.mono fun t ht ↦ hsub n (mem_Icc_of_Ioo ht)).aestronglyMeasurable
        measurableSet_Ioo)
  · intro n
    exact localized_operator_inner hI hp hs hm hd hi hM (hu n).1 (hv n).2
      ((hu n).2.trans (hv n).1).le
  · apply ae_of_all
    intro ξ x
    by_cases hξ : ξ ∈ Ioo a b
    · apply tendsto_const_nhds.congr'
      filter_upwards [hlimu.eventually (gt_mem_nhds hξ.1),
        hlimv.eventually (lt_mem_nhds hξ.2)] with n hn hn'
      simp [indicator_of_mem hξ, indicator_of_mem (show ξ ∈ Ioo (u n) (v n) from ⟨hn, hn'⟩)]
    · have hnot (n : ℕ) : ξ ∉ Ioo (u n) (v n) := fun h ↦ hξ (hsub n (mem_Icc_of_Ioo h))
      simpa only [indicator_of_notMem hξ, indicator_of_notMem (hnot _)] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : X →L[ℂ] Y) x) atTop
          (𝓝 ((0 : X →L[ℂ] Y) x)))

/-- Interval projections on the input fibre bound a symbol continuous and bounded by `M`
on the open band by `(M + ∫_(a,b) ‖m′‖) * C`. No endpoint values or regularity are assumed.
The derivative may fail to exist on a countable set and need only be integrable on the band. -/
theorem FourierMultiplierBound.localized_operator_open {M : ℝ≥0}
    (hI : ∀ u t, FourierMultiplierBound p (intervalProjectionSymbol X u t) C)
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Ioo a b)) (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨∫ t in Ioo a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  exact localized_operator_open_aux
    (fun u t A ↦ (hI u t).indicator_Ioo_const A) hp hs hm hd hi hM

/-- Interval projections on the output fibre give the open-band estimate
`(M + ∫_(a,b) ‖m′‖) * C` for a symbol bounded by `M`. No projection bound on the input fibre
is needed, and no values or regularity at the endpoints are assumed. -/
theorem FourierMultiplierBound.localized_operator_open_of_codomain {M : ℝ≥0}
    (hI : ∀ u t, FourierMultiplierBound p (intervalProjectionSymbol Y u t) C)
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Ioo a b)) (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨∫ t in Ioo a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * C) := by
  exact localized_operator_open_aux
    (fun u t A ↦ (hI u t).indicator_Ioo_const_of_codomain A) hp hs hm hd hi hM

/-- Bounds on both fibres give the open-band localization bound
`(M + ∫_(a,b) ‖m′‖) * min CX CY` for a symbol bounded by `M`.
No endpoint values or regularity are assumed. -/
theorem FourierMultiplierBound.localized_operator_open_min {CX CY M : ℝ≥0}
    (hX : ∀ u t, FourierMultiplierBound p (intervalProjectionSymbol X u t) CX)
    (hY : ∀ u t, FourierMultiplierBound p (intervalProjectionSymbol Y u t) CY)
    (hp : 1 ≤ p) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Ioo a b)) (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨∫ t in Ioo a b, ‖deriv m t‖,
        integral_nonneg fun _ ↦ norm_nonneg _⟩) * min CX CY) := by
  rcases le_total CX CY with h | h
  · rw [min_eq_left h]
    exact FourierMultiplierBound.localized_operator_open hX hp hs hm hd hi hM
  · rw [min_eq_right h]
    exact FourierMultiplierBound.localized_operator_open_of_codomain hY hp hs hm hd hi hM

/-- Interval projections on the input fibre give the open-band bound
`(M + (b - a) K) * C` for a symbol bounded by `M` with derivative essentially bounded by `K`.
No endpoint regularity is assumed; countably many derivative exceptions and `p = ∞` are allowed. -/
theorem FourierMultiplierBound.localized_operator_open_of_deriv_le {M K : ℝ≥0}
    (hI : ∀ u t, FourierMultiplierBound p (intervalProjectionSymbol X u t) C)
    (hp : 1 ≤ p) (hab : a ≤ b) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M)
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv m t‖ ≤ K) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * C) := by
  exact localized_operator_deriv_le_aux
    (fun hi ↦ FourierMultiplierBound.localized_operator_open hI hp hs hm hd hi hM) hab hK

/-- Interval projections on the output fibre give the open-band bound
`(M + (b - a) K) * C` for a symbol bounded by `M` with derivative essentially bounded by `K`.
No endpoint regularity is assumed; countably many derivative exceptions and `p = ∞` are allowed. -/
theorem FourierMultiplierBound.localized_operator_open_of_deriv_le_of_codomain {M K : ℝ≥0}
    (hI : ∀ u t, FourierMultiplierBound p (intervalProjectionSymbol Y u t) C)
    (hp : 1 ≤ p) (hab : a ≤ b) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M)
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv m t‖ ≤ K) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * C) := by
  exact localized_operator_deriv_le_aux
    (fun hi ↦ FourierMultiplierBound.localized_operator_open_of_codomain hI hp hs hm hd hi hM)
    hab hK

/-- Projection bounds on both fibres give the open-band bound
`(M + (b - a) K) * min CX CY` for a symbol bounded by `M` with derivative essentially bounded
by `K`. No endpoint regularity is assumed. -/
theorem FourierMultiplierBound.localized_operator_open_min_of_deriv_le {CX CY M K : ℝ≥0}
    (hX : ∀ u t, FourierMultiplierBound p (intervalProjectionSymbol X u t) CX)
    (hY : ∀ u t, FourierMultiplierBound p (intervalProjectionSymbol Y u t) CY)
    (hp : 1 ≤ p) (hab : a ≤ b) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M)
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv m t‖ ≤ K) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * min CX CY) := by
  exact localized_operator_deriv_le_aux
    (fun hi ↦ FourierMultiplierBound.localized_operator_open_min hX hY hp hs hm hd hi hM) hab hK

/-- A Hilbert multiplier bound on the input fibre gives the open-band bound
`(M + (b - a) K) * C` for a symbol bounded by `M` with derivative essentially bounded by `K`.
Only interior continuity and differentiability outside a countable set are required. -/
theorem FourierMultiplierBound.localized_operator_open_of_hilbert {M K : ℝ≥0}
    (hI : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hab : a ≤ b) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M)
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv m t‖ ≤ K) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * C) := by
  exact FourierMultiplierBound.localized_operator_open_of_deriv_le
    (fun u t ↦ hI.intervalProjection_of_hilbert hp u t) hp hab hs hm hd hM hK

/-- A Hilbert multiplier bound on the output fibre gives the open-band bound
`(M + (b - a) K) * C` for a symbol bounded by `M` with derivative essentially bounded by `K`.
Only interior continuity and differentiability outside a countable set are required. -/
theorem FourierMultiplierBound.localized_operator_open_of_hilbert_of_codomain {M K : ℝ≥0}
    (hI : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hab : a ≤ b) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M)
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv m t‖ ≤ K) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * C) := by
  exact FourierMultiplierBound.localized_operator_open_of_deriv_le_of_codomain
    (fun u t ↦ hI.intervalProjection_of_hilbert hp u t) hp hab hs hm hd hM hK

/-- Hilbert multiplier bounds on the two fibres give the open-band localization bound
`(M + (b - a) K) * min CX CY` for a symbol bounded by `M` with derivative essentially bounded
by `K`. Continuity and derivative bounds are needed only inside the band, with countably many
interior derivative exceptions allowed. -/
theorem FourierMultiplierBound.localized_operator_open_min_of_hilbert {CX CY M K : ℝ≥0}
    (hX : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) CX)
    (hY : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) CY)
    (hp : 1 ≤ p) (hab : a ≤ b) (hs : s.Countable) (hm : ContinuousOn m (Ioo a b))
    (hd : ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ m t)
    (hM : ∀ t ∈ Ioo a b, ‖m t‖ ≤ M)
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv m t‖ ≤ K) :
    FourierMultiplierBound p ((Ioo a b).indicator m)
      ((M + ⟨b - a, sub_nonneg.mpr hab⟩ * K) * min CX CY) := by
  exact FourierMultiplierBound.localized_operator_open_min_of_deriv_le
    (fun u t ↦ hX.intervalProjection_of_hilbert hp u t)
    (fun u t ↦ hY.intervalProjection_of_hilbert hp u t) hp hab hs hm hd hM hK

omit [CompleteSpace X] in
private theorem fourierInv_affine_operator_cutoff_eq
    {a b c d : ℝ} {m m' : ℝ → X →L[ℂ] Y} (hc : c ≠ 0) (hs : s.Countable)
    (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ s, HasDerivAt m (m' t) t)
    (hi : IntegrableOn m' (Icc a b))
    {g : ℝ → X} (hg : Integrable g) :
    𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator m (c * ξ + d)) (g ξ)) =
      𝓕⁻ (fun ξ ↦ m b (intervalProjectionSymbol X a b (c * ξ + d) (g ξ))) -
      𝓕⁻ (fun ξ ↦ (∫ t in Icc a b,
        (m' t).comp (intervalProjectionSymbol X a t (c * ξ + d))) (g ξ)) := by
  have hid (ξ : ℝ) : (Ioo a b).indicator m ξ =
      (m b).comp (intervalProjectionSymbol X a b ξ) -
        ∫ t in Icc a b, (m' t).comp (intervalProjectionSymbol X a t ξ) := by
    have hstep (A : X →L[ℂ] Y) (t : ℝ) :
        (Ioo a t).indicator (fun _ ↦ A) ξ = A.comp (intervalProjectionSymbol X a t ξ) := by
      by_cases hξ : a < ξ ∧ ξ < t <;> simp [intervalProjectionSymbol_apply, hξ]
    by_cases hab : a ≤ b
    · simpa only [hstep] using
        indicator_eq_sub_setIntegral_indicator_of_hasDerivAt_off_countable hs hm hd
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi) ξ
    · rw [intervalProjectionSymbol_eq_zero (le_of_not_ge hab)]
      simp [Ioo_eq_empty_of_le (le_of_not_ge hab), Icc_eq_empty_of_lt (lt_of_not_ge hab)]
  have hsym : IsFourierSymbol volume ((Ioo a b).indicator m) := by
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
    refine isFourierSymbol_iff.mpr ⟨⟨max D 0, .of_forall fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
    · by_cases hξ : ξ ∈ Ioo a b
      · simpa only [indicator_of_mem hξ] using
          (hD ξ (Ioo_subset_Icc_self hξ)).trans (le_max_left D 0)
      · simp only [indicator_of_notMem hξ, norm_zero, le_max_iff, le_refl, or_true]
    · exact
        ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          ((hm.mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo)).apply_continuousLinearMap x
  have hq : QuasiMeasurePreserving (fun ξ : ℝ ↦ c * ξ + d) volume volume := by
    simpa only [Function.comp_def, smul_eq_mul] using
      (measurePreserving_add_right (volume : Measure ℝ) d).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume hc)
  have hlocal := (hsym.comp_quasiMeasurePreserving hq).integrable_apply hg
  simp only [Function.comp_def] at hlocal
  have hproj : Integrable (fun ξ ↦ m b (intervalProjectionSymbol X a b (c * ξ + d) (g ξ))) := by
    simp_rw [intervalProjectionSymbol_comp_affine a b c d _ hc]
    exact (m b).integrable_comp
      ((isFourierSymbol_intervalProjectionSymbol (X := X) _ _).integrable_apply hg)
  have hint : Integrable (fun ξ ↦ (∫ t in Icc a b,
      (m' t).comp (intervalProjectionSymbol X a t (c * ξ + d))) (g ξ)) := by
    apply (hproj.sub hlocal).congr
    exact .of_forall fun ξ ↦ by
      simp only [hid, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]
      abel
  have heq : (fun ξ ↦ ((Ioo a b).indicator m (c * ξ + d)) (g ξ)) =
      (fun ξ ↦ m b (intervalProjectionSymbol X a b (c * ξ + d) (g ξ))) -
      (fun ξ ↦ (∫ t in Icc a b,
        (m' t).comp (intervalProjectionSymbol X a t (c * ξ + d))) (g ξ)) := by
    ext ξ
    simp only [hid, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]
  rw [heq, hproj.fourierInv_sub hint]

omit [CompleteSpace X] in
/-- Endpoint and derivative-projection estimates combine to bound affine localized symbols.
The derivative may be specified explicitly for either scalar or operator-valued cutoffs,
and may fail to exist on a countable set.
Continuity on the closed interval provides Fourier integrability after the affine change.
The exponent may be infinite and the phase law may be arbitrary. -/
theorem eLpNorm_sum_fourierInv_affine_operator_cutoff_le_of_bounds
    {ι : Type*} [Fintype ι] {ρ : Measure (ι → Circle)}
    (hp : 1 ≤ p) (hs : s.Countable) (m m' : ι → ℝ → X →L[ℂ] Y)
    (hm : ∀ i, ContinuousOn (m i) (Icc a b))
    (hd : ∀ i t, t ∈ Ioo a b \ s → HasDerivAt (m i) (m' i t) t)
    (hi : ∀ i, IntegrableOn (m' i) (Icc a b))
    (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i)) {P Q : ℝ≥0∞}
    (hproj : eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ m i b (intervalProjectionSymbol X a b (c i * ξ + d i) (g i ξ))) z.1)
      p (volume.prod ρ) ≤ P)
    (havg : eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ (∫ t in Icc a b,
        (m' i t).comp (intervalProjectionSymbol X a t (c i * ξ + d i))) (g i ξ)) z.1)
      p (volume.prod ρ) ≤ Q) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (m i) (c i * ξ + d i)) (g i ξ)) z.1)
      p (volume.prod ρ) ≤ P + Q := by
  simp_rw [fourierInv_affine_operator_cutoff_eq (hc _) hs (hm _) (hd _) (hi _) (hg _),
    Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  exact (eLpNorm_sub_le hp).trans (add_le_add hproj havg)

end TauCeti
