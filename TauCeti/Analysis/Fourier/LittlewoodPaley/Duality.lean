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
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Probability.RandomSums.Duality

/-!
# Lower Littlewood–Paley estimates by duality

A randomized Littlewood–Paley estimate has two halves. The upper half bounds the Steinhaus
average `‖∑ⱼ εⱼ Δⱼ f‖` of the frequency projections by `‖f‖`; the lower half bounds `‖f‖` by
that average. This file derives the lower half on `Lᵖ(V; X)` from the upper half on the dual
side, `L^q(V; X⋆)` with `q` the conjugate exponent, for the reflected bands `-Bⱼ`
(`TauCeti.eLpNorm_sum_fourierInv_le_of_dual_randomized_bound`).

Pairing `f = ∑ⱼ 𝓕⁻ aⱼ`, with `aⱼ` supported in the band `Bⱼ`, against an inverse Fourier test
`g = 𝓕⁻ v` gives `∫ g (f) = ∑ⱼ ∫ (𝓕⁻ vⱼ) (𝓕⁻ aⱼ)`, where `vⱼ` is the restriction of `v` to
`-Bⱼ`: the bilinear pairing matches the frequency `ξ` of `g` with the frequency `-ξ` of `f`.
Pointwise in space, independent uniform phases give
`|∑ⱼ φⱼ (xⱼ)| ≤ ‖(φⱼ)‖_{Rad^q} ‖(xⱼ)‖_{Rad^p}` (`TauCeti.norm_sum_apply_le_steinhausMoment_mul`),
and Hölder's inequality in space together with the dual upper estimate bound the pairing by
`C ‖g‖_q` times the randomized `Lᵖ` norm of the projections of `f`. Integral pairings with such
tests norm `Lᵖ(V; X)`
(`MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_fourierInv_apply_le`).

Neither disjointness nor a covering property of the bands is needed. The projected pieces are
only assumed to have inverse transforms in `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.3 (lower Littlewood–Paley estimates by duality).
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal FourierTransform Pointwise

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Restricting integrable frequency data of an inverse Fourier test to the reflected band `-B`
does not change its pairing with the inverse transform of data supported in `B`. -/
private theorem integral_fourierInv_apply_eq_indicator {p q : ℝ≥0∞}
    [q.HolderConjugate p] {B : Set V} (hB : MeasurableSet B)
    {v : V → StrongDual ℂ X} (hv : Integrable v) {K : ℝ} (hvK : ∀ᵐ ξ, ‖v ξ‖ ≤ K)
    (hvq : MemLp (𝓕⁻ v) q volume) (hBq : MemLp (𝓕⁻ ((-B).indicator v)) q volume)
    {a : V → X} (ha : Integrable a) (hs : ∀ᵐ ξ, ξ ∉ B → a ξ = 0)
    (hap : MemLp (𝓕⁻ a) p volume) :
    ∫ x, 𝓕⁻ v x (𝓕⁻ a x) = ∫ x, 𝓕⁻ ((-B).indicator v) x (𝓕⁻ a x) := by
  let M := ContinuousLinearMap.id ℂ (StrongDual ℂ X)
  have hBK : ∀ᵐ ξ, ‖(-B).indicator v ξ‖ ≤ K := hvK.mono fun ξ hξ ↦
    (norm_indicator_le_norm_self v ξ).trans hξ
  have h₁ := hv.integral_bilin_fourierInv_fourierInv_eq hvK hvq ha hap M
  have h₂ := (hv.indicator hB.neg).integral_bilin_fourierInv_fourierInv_eq hBK hBq ha hap M
  simp only [M, ContinuousLinearMap.id_apply] at h₁ h₂
  rw [h₁, h₂]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.ae
    hs] with ξ hξ
  by_cases hmem : ξ ∈ -B
  · rw [Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hmem, hξ (by simpa using hmem)]

/-- A finite randomized `Lᵖ` bound on continuous functions puts each of them in `Lᵖ`. -/
private theorem memLp_of_eLpNorm_steinhausMoment_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {g : Fin n → V → E}
    (hg : ∀ j, Continuous (g j))
    (hfin : eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ g j x)) (.ofReal p) volume < ∞)
    (j : Fin n) : MemLp (g j) (.ofReal p) volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by simpa using zero_lt_one.trans_le hp)]
  exact (eLpNorm_mono_real (hg j).aestronglyMeasurable fun x ↦
    norm_le_steinhausMoment hp (fun i ↦ g i x) j).trans_lt hfin

/-- **Lower Littlewood–Paley estimate by duality.** Let `p, q` be conjugate exponents and
`B₀, …, Bₙ₋₁` measurable frequency bands. Suppose the upper randomized estimate holds on
`L^q(V; X⋆)` for the reflected bands `-Bⱼ` with constant `C`, at least on inverse transforms of
integrable data that are themselves integrable. Then for integrable `aⱼ` vanishing
off `Bⱼ`, with inverse transforms in `Lᵖ`, the sum `∑ⱼ 𝓕⁻ aⱼ` has `Lᵖ` norm at most `C` times the
randomized `Lᵖ` norm `‖(∑ⱼ εⱼ 𝓕⁻ aⱼ)‖`, with independent uniform phases `εⱼ`. -/
theorem eLpNorm_sum_fourierInv_le_of_dual_randomized_bound {p q : ℝ} (hpq : p.HolderConjugate q)
    {n : ℕ} {B : Fin n → Set V} (hB : ∀ j, MeasurableSet (B j)) {C : ℝ≥0}
    (hdual : ∀ v : V → StrongDual ℂ X, Integrable v → Integrable (𝓕⁻ v) →
      MemLp (𝓕⁻ v) (.ofReal q) volume →
      eLpNorm (fun x ↦ steinhausMoment q (fun j ↦ 𝓕⁻ ((-B j).indicator v) x)) (.ofReal q)
        volume ≤ C * eLpNorm (𝓕⁻ v) (.ofReal q) volume)
    {a : Fin n → V → X} (ha : ∀ j, Integrable (a j)) (hs : ∀ j, ∀ᵐ ξ, ξ ∉ B j → a j ξ = 0)
    (hap : ∀ j, MemLp (𝓕⁻ (a j)) (.ofReal p) volume) :
    eLpNorm (fun x ↦ ∑ j, 𝓕⁻ (a j) x) (.ofReal p) volume ≤
      C * eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) (.ofReal p) volume := by
  have : (ENNReal.ofReal p).HolderConjugate (.ofReal q) := hpq.ennrealOfReal
  have hp1 : 1 ≤ p := (Real.holderConjugate_iff.1 hpq).1.le
  have hq1 : 1 ≤ q := (Real.holderConjugate_iff.1 hpq.symm).1.le
  have hq : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hF : MemLp (fun x ↦ ∑ j, 𝓕⁻ (a j) x) (.ofReal p) volume :=
    memLp_finsetSum _ fun j _ ↦ hap j
  have hSa : AEStronglyMeasurable (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) volume :=
    ((continuous_steinhausMoment hp1 n).comp
      (continuous_pi fun j ↦ (ha j).continuous_fourierInv)).aestronglyMeasurable
  refine hF.eLpNorm_le_of_forall_enorm_integral_fourierInv_apply_le hq
    fun v hv hvi hvq ↦ ?_
  -- The restricted test data are essentially bounded, with inverse transforms in `L^q`.
  have hvK : ∀ᵐ ξ, ‖v ξ‖ ≤ ∫ x, ‖𝓕⁻ v x‖ := by
    filter_upwards [hv.fourier_fourierInv_ae_eq hvi] with ξ hξ
    rw [← hξ]
    exact Real.norm_fourier_le_integral_norm _ _
  have hSv : AEStronglyMeasurable
      (fun x ↦ steinhausMoment q (fun j ↦ 𝓕⁻ ((-B j).indicator v) x)) volume :=
    ((continuous_steinhausMoment hq1 n).comp (continuous_pi fun j ↦
      (hv.indicator (hB j).neg).continuous_fourierInv)).aestronglyMeasurable
  have hBq := memLp_of_eLpNorm_steinhausMoment_lt_top hq1
    (fun j ↦ (hv.indicator (hB j).neg).continuous_fourierInv) ((hdual v hv hvi hvq).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hvq.eLpNorm_lt_top))
  -- Expand the pairing over the bands and restrict each test to its reflected band.
  have hsplit : ∫ x, 𝓕⁻ v x (∑ j, 𝓕⁻ (a j) x) =
      ∫ x, ∑ j, 𝓕⁻ ((-B j).indicator v) x (𝓕⁻ (a j) x) := by
    simp only [map_sum]
    rw [integral_finsetSum _ fun j _ ↦ hvq.integrable_apply (hap j),
      integral_finsetSum _ fun j _ ↦ (hBq j).integrable_apply (hap j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_fourierInv_apply_eq_indicator (hB j) hv
      hvK hvq (hBq j) (ha j) (hs j) (hap j)
  rw [hsplit]
  calc ‖∫ x, ∑ j, 𝓕⁻ ((-B j).indicator v) x (𝓕⁻ (a j) x)‖ₑ
      ≤ ∫⁻ x, ‖steinhausMoment q (fun j ↦ 𝓕⁻ ((-B j).indicator v) x)‖ₑ *
          ‖steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)‖ₑ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
        rw [← eNorm_mul, eNorm_le_iff_norm_le, Real.norm_of_nonneg
          (mul_nonneg (steinhausMoment_nonneg _) (steinhausMoment_nonneg _))]
        exact norm_sum_apply_le_steinhausMoment_mul hpq _ _
    _ ≤ eLpNorm (fun x ↦ steinhausMoment q (fun j ↦ 𝓕⁻ ((-B j).indicator v) x)) (.ofReal q)
          volume * eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) (.ofReal p)
          volume :=
        lintegral_enorm_mul_enorm_le hSv hSa
    _ ≤ C * eLpNorm (𝓕⁻ v) (.ofReal q) volume *
          eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) (.ofReal p) volume := by
        gcongr
        exact hdual v hv hvi hvq
    _ = C * eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) (.ofReal p) volume *
          eLpNorm (𝓕⁻ v) (.ofReal q) volume := by
        ring

end TauCeti
