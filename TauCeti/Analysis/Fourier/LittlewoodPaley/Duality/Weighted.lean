/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.CoreDuality
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Probability.RandomSums.Duality

/-!
# Weighted Littlewood–Paley synthesis by duality

An upper randomized estimate for reflected scalar frequency weights on the dual space
bounds synthesis of weighted inverse Fourier pieces on the primal space. The constant is
unchanged, and the randomization on the right acts on the pieces before weighting.

This allows a smooth Haar factor to be moved from localized multiplier outputs to dual
tests. Taking the pieces with one reciprocal Haar factor gives the duality step for
reconstructing a multiplier from its estimates on individual Whitney shapes. Indicator
weights recover the lower Littlewood–Paley inequality for frequency bands.

The pairing is complex bilinear, so the dual weight is reflected without conjugation.
No reflexivity or representation of the full Bochner dual is needed. The argument uses
`MeasureTheory.Integrable.integral_fourierInv_apply_smul_eq` for the weighted pairing and
`MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_fourierInv_apply_le` for norming.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proofs of Theorems 5.3.18 and 5.5.10.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private theorem enorm_pairing_sum_weighted_fourierInv_le
    {p q : ℝ} (hpq : p.HolderConjugate q) {n : ℕ} {w : Fin n → V → ℂ}
    (hw : ∀ j, MemLp (w j) ∞ volume) {a : Fin n → V → X}
    (ha : ∀ j, Integrable (a j)) (hap : ∀ j, MemLp (𝓕⁻ (a j)) (.ofReal p) volume)
    (hwap : ∀ j, MemLp (𝓕⁻ (fun ξ ↦ w j ξ • a j ξ)) (.ofReal p) volume)
    {v : V → StrongDual ℂ X} (hv : Integrable v) (hvi : Integrable (𝓕⁻ v))
    (hvq : MemLp (𝓕⁻ v) (.ofReal q) volume) {C : ℝ≥0}
    (hdual : eLpNorm (fun x ↦ steinhausMoment q
      (fun j ↦ 𝓕⁻ (fun ξ ↦ w j (-ξ) • v ξ) x)) (.ofReal q) volume ≤
        C * eLpNorm (𝓕⁻ v) (.ofReal q) volume) :
    ‖∫ x, 𝓕⁻ v x (∑ j, 𝓕⁻ (fun ξ ↦ w j ξ • a j ξ) x)‖ₑ ≤
      C * eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) (.ofReal p) volume *
        eLpNorm (𝓕⁻ v) (.ofReal q) volume := by
  have : (ENNReal.ofReal p).HolderConjugate (.ofReal q) := hpq.ennrealOfReal
  have hp1 : 1 ≤ p := (Real.holderConjugate_iff.1 hpq).1.le
  have hq1 : 1 ≤ q := (Real.holderConjugate_iff.1 hpq.symm).1.le
  have hSa : AEStronglyMeasurable (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) volume :=
    ((continuous_steinhausMoment hp1 n).comp
      (continuous_pi fun j ↦ (ha j).continuous_fourierInv)).aestronglyMeasurable
  -- Each weighted dual test belongs to the conjugate Lebesgue space.
  have hvK : ∀ᵐ ξ, ‖v ξ‖ ≤ ∫ x, ‖𝓕⁻ v x‖ := by
    filter_upwards [hv.fourier_fourierInv_ae_eq hvi] with ξ hξ
    rw [← hξ]
    exact Real.norm_fourier_le_integral_norm _ _
  have hvw (j : Fin n) : Integrable (fun ξ ↦ w j (-ξ) • v ξ) :=
    hv.smul_of_top_right ((hw j).comp_measurePreserving (Measure.measurePreserving_neg volume))
  have hSv : AEStronglyMeasurable
      (fun x ↦ steinhausMoment q (fun j ↦ 𝓕⁻ (fun ξ ↦ w j (-ξ) • v ξ) x)) volume :=
    ((continuous_steinhausMoment hq1 n).comp (continuous_pi fun j ↦
      (hvw j).continuous_fourierInv)).aestronglyMeasurable
  have hBq (j : Fin n) : MemLp (𝓕⁻ (fun ξ ↦ w j (-ξ) • v ξ)) (.ofReal q) volume :=
    memLp_of_eLpNorm_steinhausMoment_lt_top hq1 (by simpa using zero_lt_one.trans_le hq1)
      (hvw j).continuous_fourierInv.aestronglyMeasurable
      (hdual.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hvq.eLpNorm_lt_top))
  -- Move each frequency weight onto the reflected dual test.
  have hsplit : ∫ x, 𝓕⁻ v x (∑ j, 𝓕⁻ (fun ξ ↦ w j ξ • a j ξ) x) =
      ∫ x, ∑ j, 𝓕⁻ (fun ξ ↦ w j (-ξ) • v ξ) x (𝓕⁻ (a j) x) := by
    simp only [map_sum]
    rw [integral_finsetSum _ fun j _ ↦ hvq.integrable_apply (hwap j),
      integral_finsetSum _ fun j _ ↦ (hBq j).integrable_apply (hap j)]
    exact Finset.sum_congr rfl fun j _ ↦ hv.integral_fourierInv_apply_smul_eq
      hvK hvq (hw j) (hBq j) (ha j) (hap j) (hwap j)
  rw [hsplit]
  calc ‖∫ x, ∑ j, 𝓕⁻ (fun ξ ↦ w j (-ξ) • v ξ) x (𝓕⁻ (a j) x)‖ₑ
      ≤ ∫⁻ x, ‖steinhausMoment q (fun j ↦ 𝓕⁻ (fun ξ ↦ w j (-ξ) • v ξ) x)‖ₑ *
          ‖steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)‖ₑ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
        rw [← eNorm_mul, eNorm_le_iff_norm_le, Real.norm_of_nonneg
          (mul_nonneg (steinhausMoment_nonneg _) (steinhausMoment_nonneg _))]
        exact norm_sum_apply_le_steinhausMoment_mul hpq _ _
    _ ≤ eLpNorm (fun x ↦ steinhausMoment q (fun j ↦ 𝓕⁻ (fun ξ ↦ w j (-ξ) • v ξ) x)) (.ofReal q)
          volume * eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) (.ofReal p)
          volume :=
        lintegral_enorm_mul_enorm_le hSv hSa
    _ ≤ C * eLpNorm (𝓕⁻ v) (.ofReal q) volume *
          eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) (.ofReal p) volume :=
        mul_le_mul_left hdual _
    _ = C * eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) (.ofReal p) volume *
          eLpNorm (𝓕⁻ v) (.ofReal q) volume := by
        ring

/-- **Weighted lower Littlewood–Paley estimate.** An upper randomized estimate with
constant `C` for the reflected weights `wⱼ(-ξ)` on dual-valued inverse Fourier tests gives
`‖∑ⱼ 𝓕⁻(wⱼ aⱼ)‖ₚ ≤ C ‖steinhausMoment p (𝓕⁻ aⱼ)‖ₚ`. Each weight is essentially bounded;
the pieces before and after weighting must have inverse transforms in `Lᵖ`. Neither disjoint
supports nor a partition of unity is required. -/
theorem eLpNorm_sum_fourierInv_smul_le_of_dual_randomized_bound
    {p q : ℝ} (hpq : p.HolderConjugate q) {n : ℕ} {w : Fin n → V → ℂ}
    (hw : ∀ j, MemLp (w j) ∞ volume) {C : ℝ≥0}
    (hdual : ∀ v : V → StrongDual ℂ X, Integrable v → Integrable (𝓕⁻ v) →
      MemLp (𝓕⁻ v) (.ofReal q) volume →
      eLpNorm (fun x ↦ steinhausMoment q
        (fun j ↦ 𝓕⁻ (fun ξ ↦ w j (-ξ) • v ξ) x)) (.ofReal q) volume ≤
          C * eLpNorm (𝓕⁻ v) (.ofReal q) volume)
    {a : Fin n → V → X} (ha : ∀ j, Integrable (a j))
    (hap : ∀ j, MemLp (𝓕⁻ (a j)) (.ofReal p) volume)
    (hwap : ∀ j, MemLp (𝓕⁻ (fun ξ ↦ w j ξ • a j ξ)) (.ofReal p) volume) :
    eLpNorm (fun x ↦ ∑ j, 𝓕⁻ (fun ξ ↦ w j ξ • a j ξ) x) (.ofReal p) volume ≤
      C * eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) (.ofReal p) volume := by
  have : (ENNReal.ofReal p).HolderConjugate (.ofReal q) := hpq.ennrealOfReal
  have hF : MemLp (fun x ↦ ∑ j, 𝓕⁻ (fun ξ ↦ w j ξ • a j ξ) x) (.ofReal p) volume :=
    memLp_finsetSum _ fun j _ ↦ hwap j
  refine hF.eLpNorm_le_of_forall_enorm_integral_fourierInv_apply_le (q := .ofReal q)
    ENNReal.ofReal_ne_top
    fun v hv hvi hvq ↦ ?_
  exact enorm_pairing_sum_weighted_fourierInv_le hpq hw ha hap hwap hv hvi hvq
    (hdual v hv hvi hvq)

end TauCeti
