/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Classical
public import TauCeti.Analysis.Pseudodifferential.Amplitude.LeftSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.Integral
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Cutoff
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod

/-!
# Integrals of compact parameter families of amplitudes

For a finite measure `μ` on a compact parameter space `Y`, `TauCeti.Amplitude.integral` integrates
the coefficients of a family `y ↦ a_y` of amplitudes of the same order `m`,

`(∫ a_y dμ(y))(x, z, ξ) = ∫ a_y(x, z, ξ) dμ(y)`.

Every jet of the coefficients must be jointly continuous in the parameter and in `(x, z, ξ)`, and
the amplitude estimates on each compact set of pairs of positions must hold with constants
independent of the parameter. Directional derivatives commute with the integral
(`TauCeti.Amplitude.iteratedFDerivAlong_integral_of_continuous_jets`), which gives the estimates
of the integral.

If moreover the amplitudes have **uniform proper input support** (for output positions in a
compact set, all of them vanish at input positions outside one compact set), then so does their
integral (`TauCeti.Amplitude.hasProperInputSupport_integral`), and quantization commutes with the
integral (`TauCeti.Amplitude.quantizeAmplitudeValue_integral`):

`Op(∫ a_y dμ(y)) u (x) = ∫ Op(a_y) u (x) dμ(y)`,

where `y ↦ Op(a_y) u (x)` is integrable (`TauCeti.Amplitude.integrable_quantizeAmplitudeValue`).

So the average of the operators `Op(a_y)` is the quantization of a symbol, the left symbol of the
integrated amplitude (`TauCeti.Amplitude.quantizeSchwartzValue_leftSymbol_integral`).

`TauCeti.ClassicalAmplitude.integral` does the same for classical amplitudes. The full
amplitudes must have jointly continuous jets, the homogeneous terms jointly continuous jets away
from the zero frequency, and the remainders after `N` terms, for one frequency cutoff, amplitude
estimates independent of the parameter for every `N`. The integral is classical of order `m`,
with homogeneous terms the integrals of the homogeneous terms
(`TauCeti.ClassicalAmplitude.term_integral`) and remainders the integrals of the remainders
(`TauCeti.ClassicalAmplitude.coefficient_remainder_integral`,
`TauCeti.ClassicalAmplitude.remainder_integral`). Its left symbol is therefore a classical symbol,
whose quantization is the average of the operators
(`TauCeti.ClassicalAmplitude.quantizeSchwartzValue_leftSymbol_integral`) and whose principal
symbol is the average of the restrictions `c_{y,m}(x, x, ξ)` of the leading terms to the diagonal
(`TauCeti.ClassicalAmplitude.coefficient_principal_leftSymbol_integral`).

## Motivation

Averaging a pseudodifferential operator `P` on a manifold over a compact group `G` acting by
diffeomorphisms produces `∫ g · P · g⁻¹ dg`. Read in a chart, each conjugate `g · P · g⁻¹` is, by
Kuranishi's trick (`TauCeti.Symbol.compAmplitude`), the quantization of an amplitude `c_g` given
by an explicit formula in the symbol of `P` and the chart transition maps, so the jets of `c_g`
depend continuously on `g`; continuity of its left symbol in `g` would instead need estimates of
the left symbol in terms of the amplitude. This file shows that the averaged operator
`∫ Op(c_g) dg` is the quantization of the integrated amplitude `∫ c_g dg`, and so of its left
symbol, which is classical when the `c_g` are. This is the analogue for amplitudes of
`TauCeti.Symbol.integral` and `TauCeti.Symbol.quantizeSchwartzValue_integral`.

## The argument

The coefficient integral is smooth, with the derivatives of the integrand, by differentiation
under the integral sign over a compact parameter space
(`TauCeti.iteratedFDeriv_integral_of_continuous_jets`). For the quantization at `x`, write
`Op(a) u (x) = ∫ exp(2πi ⟪ζ, x⟫) 𝓕(z ↦ a(x, z, 2πζ) u(z))(ζ) dζ`. The functions
`z ↦ a_y(x, z, 2πζ) u(z)` vanish outside a compact set `L` independent of `y` and `ζ`, and their
derivatives up to any order `N` are bounded by `B ⟨2πζ⟩ ^ m` with `B` independent of `y`, by the
Leibniz rule (`TauCeti.Amplitude.exists_norm_iteratedFDeriv_slice_apply_le`). Integration by
parts then bounds their Fourier transforms at `ζ` by `C ⟨ζ⟩ ^ (|m| - N)`
(`TauCeti.exists_norm_fourier_le_of_tsupport_subset`), which is integrable on `Y × ℝⁿ` for
`N > n + |m|`. Fubini's theorem exchanges the parameter integral first with the
Fourier transform and then with the frequency integral.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (amplitudes and
  their reduction to symbols).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
-/

public section

noncomputable section

open MeasureTheory Real Set Finset FourierTransform
open scoped ContDiff RealInnerProductSpace SchwartzMap

namespace TauCeti

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
  {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

namespace Amplitude

section ContinuousJets

variable (a : Y → Amplitude n V W m)
  (hjets : ∀ k : ℕ, Continuous
    (fun p : Y × (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (a p.1).coefficient p.2))

include hjets

omit [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] in
/-- The coefficients of a family of amplitudes with jointly continuous jets are jointly
continuous in the parameter and the variables. -/
private theorem continuous_coefficient_family :
    Continuous fun p : Y × (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) ↦
      (a p.1).coefficient p.2 := by
  have h := (hjets 0).eval
    (continuous_const (y := (0 : Fin 0 → CoordinateSpace n × CoordinateSpace n ×
      CoordinateSpace n)))
  simpa only [iteratedFDeriv_zero_apply] using h

/-- The coefficients of a family of amplitudes with jointly continuous jets are integrable in the
parameter. -/
private theorem integrable_coefficient_family
    (p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) :
    Integrable (fun y ↦ (a y).coefficient p) μ :=
  ((continuous_coefficient_family a hjets).comp
    (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem contDiff_coefficient_integral :
    ContDiff ℝ ∞ (fun p ↦ ∫ y, (a y).coefficient p ∂μ) :=
  contDiffOn_univ.1 <| contDiffOn_integral_of_continuous_jets (μ := μ) isOpen_univ
    (fun y ↦ (a y).contDiff_coefficient.contDiffOn) (fun k ↦ (hjets k).continuousOn)

/-- Directional derivatives commute with the coefficient integral of a compact family of
amplitudes whose jets are jointly continuous. -/
theorem iteratedFDerivAlong_integral_of_continuous_jets
    (vs : List (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n))
    (p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) :
    iteratedFDerivAlong ℝ vs (fun p ↦ ∫ y, (a y).coefficient p ∂μ) p =
      ∫ y, iteratedFDerivAlong ℝ vs (a y).coefficient p ∂μ := by
  have key (f : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
      (hf : ContDiff ℝ ∞ f) :
      iteratedFDerivAlong ℝ vs f p = iteratedFDeriv ℝ vs.length f p vs.get := by
    simpa only [List.ofFn_get] using
      iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hf.of_le (by simp)) vs.get p
  rw [key _ (contDiff_coefficient_integral μ a hjets),
    iteratedFDeriv_integral_of_continuous_jets (μ := μ) isOpen_univ
      (fun y ↦ (a y).contDiff_coefficient.contDiffOn) (fun k ↦ (hjets k).continuousOn)
      _ (mem_univ p)]
  have hi : Integrable (fun y ↦ iteratedFDeriv ℝ vs.length (a y).coefficient p) μ :=
    ((hjets vs.length).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [ContinuousMultilinearMap.integral_apply hi]
  exact integral_congr_ae (.of_forall fun y ↦ (key _ (a y).contDiff_coefficient).symm)

variable (hbound : ∀ K : Set (CoordinateSpace n × CoordinateSpace n), IsCompact K →
  ∀ α γ β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x z, (x, z) ∈ K → ∀ ξ,
    ‖iteratedFDerivAlong ℝ (amplitudeDirections α γ β) (a y).coefficient (x, z, ξ)‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))

/-- The coefficient integral `(x, z, ξ) ↦ ∫ a_y(x, z, ξ) dμ(y)` of a compact family of amplitudes
of order `m`, with jets jointly continuous in the parameter and amplitude estimates independent
of the parameter, is an amplitude of order `m`. -/
def integral : Amplitude n V W m where
  coefficient p := ∫ y, (a y).coefficient p ∂μ
  contDiff_coefficient := contDiff_coefficient_integral μ a hjets
  exists_bound K hK α γ β := by
    obtain ⟨C, hC, h⟩ := hbound K hK α γ β
    refine ⟨μ.real univ * C, mul_nonneg measureReal_nonneg hC, fun x z hxz ξ ↦ ?_⟩
    rw [iteratedFDerivAlong_integral_of_continuous_jets μ a hjets]
    exact (norm_integral_le_of_norm_le_const (.of_forall fun y ↦ h y x z hxz ξ)).trans_eq
      (by ring)

/-- The coefficient of the integral of amplitudes is the pointwise integral of the
coefficients. -/
@[simp]
theorem coefficient_integral (p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) :
    (integral μ a hjets hbound).coefficient p = ∫ y, (a y).coefficient p ∂μ :=
  (rfl)

variable (hsupp : ∀ K : Set (CoordinateSpace n), IsCompact K →
  ∃ L : Set (CoordinateSpace n), IsCompact L ∧
    ∀ y : Y, ∀ x ∈ K, ∀ z ∉ L, ∀ ξ, (a y).coefficient (x, z, ξ) = 0)

include hsupp in
/-- The integral of a family of amplitudes with uniform proper input support has proper input
support. -/
theorem hasProperInputSupport_integral : (integral μ a hjets hbound).HasProperInputSupport :=
  hasProperInputSupport_iff.2 fun K hK ↦ (hsupp K hK).imp fun _ hL ↦ ⟨hL.1, fun x hx z hz ξ ↦ by
    simp [hL.2 _ x hx z hz ξ]⟩

omit [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] hjets in
include hbound in
/-- If the family vanishes for input positions outside a compact set `L`, the Fourier transforms
at `ζ` of the slices `z ↦ a_y(x, z, 2πζ) (u z)` decay like `⟨ζ⟩ ^ (-r)` for some `r > n`,
uniformly in the parameter. -/
private theorem exists_norm_fourier_slice_apply_le {x : CoordinateSpace n}
    {L : Set (CoordinateSpace n)} (hL : IsCompact L)
    (hLa : ∀ y, ∀ z ∉ L, ∀ ξ, (a y).coefficient (x, z, ξ) = 0) (u : 𝓢(CoordinateSpace n, V)) :
    ∃ C r : ℝ, (Module.finrank ℝ (CoordinateSpace n) : ℝ) < r ∧ ∀ y ζ,
      ‖𝓕 (fun z ↦ (a y).coefficient (x, z, (2 * π) • ζ) (u z)) ζ‖ ≤
        C * (1 + ‖ζ‖ ^ 2) ^ (-r / 2) := by
  -- Parameter-uniform bounds on the derivatives of the slices, then of the applied slices.
  choose C hC0 hC using fun (l : ℕ) (r : Fin l → Fin n) ↦
    hbound ({x} ×ˢ L) (isCompact_singleton.prod hL) [] (List.ofFn r) []
  choose G _ hG using fun p ↦ exists_norm_iteratedFDeriv_slice_apply_le (W := W) (m := m) u p
    (D := fun l ↦ ∑ r, C l r) fun l ↦ Finset.sum_nonneg fun r _ ↦ hC0 l r
  exact exists_norm_fourier_le_of_tsupport_subset
    (f := fun y ζ z ↦ (a y).coefficient (x, z, (2 * π) • ζ) (u z))
    (fun y ζ ↦ (a y).contDiff_coefficient_slice_apply x _ u) hL.measure_lt_top.ne
    (fun y ζ ↦ closure_minimal (Function.support_subset_iff'.2 fun z hz ↦ by simp [hLa y z hz])
      hL.isClosed)
    fun p ↦ ⟨G p, fun y ζ z hz ↦ hG p (a y) x z _ fun l _ ↦ (a y).norm_iteratedFDeriv_slice_le
      fun r ↦ by simpa using hC l r y x z ⟨mem_singleton x, hz⟩ _⟩

/-- If the family vanishes for input positions outside a compact set, the parameter integral
commutes with the Fourier transform of the slices `z ↦ a_y(x, z, 2πζ) (u z)`. -/
private theorem fourier_integral_coefficient_slice_apply
    {x : CoordinateSpace n} {L : Set (CoordinateSpace n)} (hL : IsCompact L)
    (hLa : ∀ y, ∀ z ∉ L, ∀ ξ, (a y).coefficient (x, z, ξ) = 0) (u : 𝓢(CoordinateSpace n, V))
    (ζ : CoordinateSpace n) :
    𝓕 (fun z ↦ (∫ y, (a y).coefficient (x, z, (2 * π) • ζ) ∂μ) (u z)) ζ =
      ∫ y, 𝓕 (fun z ↦ (a y).coefficient (x, z, (2 * π) • ζ) (u z)) ζ ∂μ := by
  set g : CoordinateSpace n → Y → W :=
    fun z y ↦ 𝐞 (-⟪z, ζ⟫) • (a y).coefficient (x, z, (2 * π) • ζ) (u z) with hg
  have hgc : Continuous (Function.uncurry g) :=
    (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_const).neg).smul
      (((continuous_coefficient_family a hjets).comp (f := fun q : CoordinateSpace n × Y ↦
        (q.2, (x, q.1, (2 * π) • ζ))) (by fun_prop)).clm_apply (u.continuous.comp continuous_fst))
  -- `g` is continuous and vanishes outside the compact set `L × Y`, so it is integrable.
  obtain ⟨M, hM⟩ := (hL.prod isCompact_univ).exists_bound_of_continuousOn hgc.continuousOn
  have hint : Integrable (Function.uncurry g) (volume.prod μ) := by
    refine (((integrable_indicator_iff hL.measurableSet).2
      (integrableOn_const hL.measure_lt_top.ne (C := M))).mul_prod
      (integrable_const (1 : ℝ) (μ := μ))).mono'
      (Continuous.stronglyMeasurable_prod_of_sigmaCompact_of_compact hgc).aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    obtain ⟨z, y⟩ := q
    simp only [mul_one]
    by_cases hz : z ∈ L
    · rw [indicator_of_mem hz]
      exact hM (z, y) ⟨hz, mem_univ y⟩
    · rw [indicator_of_notMem hz]
      simp [hg, hLa y z hz]
  have hcoef (z : CoordinateSpace n) : (∫ y, (a y).coefficient (x, z, (2 * π) • ζ) ∂μ) (u z) =
      ∫ y, (a y).coefficient (x, z, (2 * π) • ζ) (u z) ∂μ :=
    ContinuousLinearMap.integral_apply (integrable_coefficient_family μ a hjets _) (u z)
  simp only [hcoef, Real.fourier_eq]
  rw [← integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [hg, Circle.smul_def]
  exact (MeasureTheory.integral_smul _ _).symm

include hbound hsupp in
/-- The integrand `(ζ, y) ↦ exp(2πi ⟪ζ, x⟫) 𝓕(z ↦ a_y(x, z, 2πζ) u(z))(ζ)` of the quantizations of
the family at `x`, as a function of the frequency and the parameter, is integrable: it is continuous
and dominated by `C ⟨ζ⟩ ^ (-r)` with `r > n`. -/
private theorem integrable_uncurry_fourier_slice (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    Integrable (Function.uncurry fun (ζ : CoordinateSpace n) (y : Y) ↦
      𝐞 ⟪ζ, x⟫ • 𝓕 (fun z ↦ (a y).coefficient (x, z, (2 * π) • ζ) (u z)) ζ) (volume.prod μ) := by
  obtain ⟨L, hL, hLa⟩ := hsupp {x} isCompact_singleton
  have hLx : ∀ y, ∀ z ∉ L, ∀ ξ, (a y).coefficient (x, z, ξ) = 0 :=
    fun y z hz ξ ↦ hLa y x rfl z hz ξ
  obtain ⟨C, r, hr, hC⟩ := exists_norm_fourier_slice_apply_le a hbound hL hLx u
  have hcF : Continuous (Function.uncurry fun (ζ : CoordinateSpace n) (y : Y) ↦
      𝐞 ⟪ζ, x⟫ • 𝓕 (fun z ↦ (a y).coefficient (x, z, (2 * π) • ζ) (u z)) ζ) := by
    have hI : Continuous fun q : CoordinateSpace n × Y ↦
        ∫ z, 𝐞 (-⟪z, q.1⟫) • (a q.2).coefficient (x, z, (2 * π) • q.1) (u z) := by
      refine continuousOn_univ.1 (continuousOn_integral_of_compact_support (μ := volume) hL
        (Continuous.continuousOn ?_) fun q z _ hz ↦ by simp [hLx q.2 z hz])
      exact (Real.continuous_fourierChar.comp
        (continuous_snd.inner (continuous_fst.comp continuous_fst)).neg).smul
        (((continuous_coefficient_family a hjets).comp
          (f := fun p : (CoordinateSpace n × Y) × CoordinateSpace n ↦
            (p.1.2, (x, p.2, (2 * π) • p.1.1))) (by fun_prop)).clm_apply
          (u.continuous.comp continuous_snd))
    simp only [Real.fourier_eq, Function.uncurry_def]
    exact (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_const)).smul hI
  refine (((integrable_rpow_neg_one_add_norm_sq hr).const_mul C).mul_prod
    (integrable_const (1 : ℝ) (μ := μ))).mono'
    (Continuous.stronglyMeasurable_prod_of_sigmaCompact_of_compact hcF).aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  obtain ⟨ζ, y⟩ := q
  simp only [Function.uncurry_apply_pair, Circle.norm_smul, mul_one]
  exact hC y ζ

include hbound hsupp in
/-- **The quantizations of a compact family of amplitudes are integrable in the parameter.** For a
compact family of amplitudes with jointly continuous jets, amplitude estimates independent of the
parameter and uniform proper input support, `y ↦ Op(a_y) u (x)` is integrable, so that its integral
is the quantization of the integrated amplitude
(`TauCeti.Amplitude.quantizeAmplitudeValue_integral`). -/
theorem integrable_quantizeAmplitudeValue (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    Integrable (fun y ↦ quantizeAmplitudeValue (a y).coefficient u x) μ := by
  simpa only [quantizeAmplitudeValue_def, Function.uncurry_apply_pair] using
    (integrable_uncurry_fourier_slice μ a hjets hbound hsupp u x).integral_prod_right

include hsupp in
/-- **Quantization commutes with the integral of amplitudes.** For a compact family of amplitudes
with jointly continuous jets, amplitude estimates independent of the parameter and uniform proper
input support, the quantization of the integral at `x` is the integral of the quantizations:
`Op(∫ a_y dμ(y)) u (x) = ∫ Op(a_y) u (x) dμ(y)`. -/
theorem quantizeAmplitudeValue_integral (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeAmplitudeValue (integral μ a hjets hbound).coefficient u x =
      ∫ y, quantizeAmplitudeValue (a y).coefficient u x ∂μ := by
  by_cases hW : CompleteSpace W; swap
  · simp [quantizeAmplitudeValue_of_not_completeSpace hW]
  obtain ⟨L, hL, hLa⟩ := hsupp {x} isCompact_singleton
  have hLx : ∀ y, ∀ z ∉ L, ∀ ξ, (a y).coefficient (x, z, ξ) = 0 :=
    fun y z hz ξ ↦ hLa y x rfl z hz ξ
  calc quantizeAmplitudeValue (integral μ a hjets hbound).coefficient u x
      = ∫ ζ, (∫ y, 𝐞 ⟪ζ, x⟫ • 𝓕 (fun z ↦ (a y).coefficient (x, z, (2 * π) • ζ) (u z)) ζ ∂μ) := by
        rw [quantizeAmplitudeValue_def]
        refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
        simp only [coefficient_integral,
          fourier_integral_coefficient_slice_apply μ a hjets hL hLx u ζ, Circle.smul_def,
          MeasureTheory.integral_smul]
    _ = ∫ y, (∫ ζ, 𝐞 ⟪ζ, x⟫ • 𝓕 (fun z ↦ (a y).coefficient (x, z, (2 * π) • ζ) (u z)) ζ) ∂μ :=
        integral_integral_swap (integrable_uncurry_fourier_slice μ a hjets hbound hsupp u x)
    _ = _ := by simp only [quantizeAmplitudeValue_def]

include hsupp in
/-- **The average of amplitude quantizations is the quantization of a symbol.** Under the
hypotheses of `TauCeti.Amplitude.quantizeAmplitudeValue_integral`, the quantization of the left
symbol of the integrated amplitude is the integral of the quantizations of the amplitudes. -/
theorem quantizeSchwartzValue_leftSymbol_integral [CompleteSpace V] (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue ((integral μ a hjets hbound).leftSymbol
        (hasProperInputSupport_integral μ a hjets hbound hsupp)).coefficient u x =
      ∫ y, quantizeAmplitudeValue (a y).coefficient u x ∂μ := by
  rw [quantizeSchwartzValue_leftSymbol, quantizeAmplitudeValue_integral μ a hjets hbound hsupp]

end ContinuousJets

end Amplitude

/-! ### Integrals of classical amplitudes -/

namespace HomogeneousSymbol

omit [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] in
/-- The cut-off terms `χ(ξ) t_y(x, z, ξ)` of a family of homogeneous terms with jets jointly
continuous away from the zero frequency have jointly continuous jets. -/
theorem continuous_iteratedFDeriv_cutoffAmplitude {m' : ℝ}
    (t : Y → HomogeneousSymbol (CoordinateSpace n × CoordinateSpace n) (CoordinateSpace n) V W m')
    (ht : ∀ k : ℕ, ContinuousOn
      (fun p : Y × ((CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n) ↦
        iteratedFDeriv ℝ k (t p.1).coefficient p.2)
      (univ ×ˢ {p | p.2 ≠ 0}))
    (χ : FrequencyCutoff (CoordinateSpace n)) (k : ℕ) :
    Continuous (fun p : Y × (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (cutoffAmplitude χ (t p.1)).coefficient p.2) := by
  set L : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n →L[ℝ]
      (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n :=
    (ContinuousLinearEquiv.prodAssoc ℝ (CoordinateSpace n) (CoordinateSpace n)
      (CoordinateSpace n)).symm.toContinuousLinearMap
  have hcomp (y : Y) : (cutoffAmplitude χ (t y)).coefficient =
      (fun q : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
        χ q.2 • (t y).coefficient q) ∘ L := by
    funext ⟨_, _, _⟩
    simp [L, ContinuousLinearEquiv.prodAssoc_symm_apply]
  have hc := HomogeneousSymbol.continuous_iteratedFDeriv_smul_coefficient t ht χ k
  simp_rw [hcomp]
  simp_rw [L.iteratedFDeriv_comp_right ((t _).contDiff_smul_coefficient χ) _
    (by exact_mod_cast le_top : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞)]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k ↦ L)).continuous.comp
    (hc.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)))

end HomogeneousSymbol

namespace ClassicalAmplitude

open HomogeneousSymbol

variable (a : Y → ClassicalAmplitude n V W m)
  (hjets : ∀ k : ℕ, Continuous
    (fun p : Y × (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k (a p.1).toAmplitude.coefficient p.2))
  (htjets : ∀ j k : ℕ, ContinuousOn
    (fun p : Y × ((CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k ((a p.1).term j).coefficient p.2)
    (univ ×ˢ {p | p.2 ≠ 0}))
  (hbound : ∃ χ : FrequencyCutoff (CoordinateSpace n), ∀ (N : ℕ)
    (K : Set (CoordinateSpace n × CoordinateSpace n)), IsCompact K →
    ∀ α γ β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x z, (x, z) ∈ K → ∀ ξ,
      ‖iteratedFDerivAlong ℝ (amplitudeDirections α γ β) ((a y).remainder χ N).coefficient
          (x, z, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2))

omit [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] in
include hjets htjets in
/-- The remainders of the family after `N` terms, for any cutoff, have jointly continuous jets. -/
theorem continuous_iteratedFDeriv_remainder (χ : FrequencyCutoff (CoordinateSpace n))
    (N k : ℕ) :
    Continuous (fun p : Y × (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) ↦
      iteratedFDeriv ℝ k ((a p.1).remainder χ N).coefficient p.2) := by
  have hk : ((k : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have heq (y : Y) : ((a y).remainder χ N).coefficient = (a y).toAmplitude.coefficient -
      ∑ j ∈ range N, (cutoffAmplitude χ ((a y).term j)).coefficient := by
    funext q
    simp [Finset.sum_apply]
  have hrw (p : Y × (CoordinateSpace n × CoordinateSpace n × CoordinateSpace n)) :
      iteratedFDeriv ℝ k ((a p.1).remainder χ N).coefficient p.2 =
        iteratedFDeriv ℝ k (a p.1).toAmplitude.coefficient p.2 - ∑ j ∈ range N,
          iteratedFDeriv ℝ k (cutoffAmplitude χ ((a p.1).term j)).coefficient p.2 := by
    have hsum : ContDiff ℝ ∞
        (∑ j ∈ range N, (cutoffAmplitude χ ((a p.1).term j)).coefficient) := by
      rw [Finset.sum_fn]
      exact ContDiff.sum fun j _ ↦ (cutoffAmplitude χ ((a p.1).term j)).contDiff_coefficient
    rw [heq, iteratedFDeriv_sub_apply
      ((a p.1).toAmplitude.contDiff_coefficient.contDiffAt.of_le hk) (hsum.contDiffAt.of_le hk),
      iteratedFDeriv_sum_apply fun j _ ↦
        (cutoffAmplitude χ ((a p.1).term j)).contDiff_coefficient.contDiffAt.of_le hk]
  simp_rw [hrw]
  exact (hjets k).sub (continuous_finsetSum _ fun j _ ↦
    continuous_iteratedFDeriv_cutoffAmplitude (fun y ↦ (a y).term j) (htjets j) χ k)

omit [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] in
include hbound in
/-- Parameter-uniform estimates on the remainders give the parameter-uniform estimates of
`TauCeti.Amplitude.integral` for the full amplitudes: the remainder after no terms is the full
amplitude. -/
theorem exists_uniform_bound_toAmplitude_of_remainder
    (K : Set (CoordinateSpace n × CoordinateSpace n)) (hK : IsCompact K) (α γ β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x z, (x, z) ∈ K → ∀ ξ,
      ‖iteratedFDerivAlong ℝ (amplitudeDirections α γ β) (a y).toAmplitude.coefficient
          (x, z, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  obtain ⟨χ, hχ⟩ := hbound
  have heq (y : Y) : ((a y).remainder χ 0).coefficient = (a y).toAmplitude.coefficient := by
    funext p
    simp
  simpa [heq] using hχ 0 K hK α γ β

include hjets htjets in
/-- The integrals of the remainders of the family are the remainders of the integrated
expansion. -/
private theorem integral_coefficient_remainder (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) :
    ∫ y, ((a y).remainder χ N).coefficient p ∂μ =
      ∫ y, (a y).toAmplitude.coefficient p ∂μ - ∑ j ∈ range N,
        (cutoffAmplitude χ (HomogeneousSymbol.integral μ (fun y ↦ (a y).term j) (htjets j))
          ).coefficient p := by
  have hint (j : ℕ) : Integrable (fun y ↦ (cutoffAmplitude χ ((a y).term j)).coefficient p) μ :=
    Amplitude.integrable_coefficient_family μ (fun y ↦ cutoffAmplitude χ ((a y).term j))
      (continuous_iteratedFDeriv_cutoffAmplitude (fun y ↦ (a y).term j) (htjets j) χ) p
  simp only [coefficient_remainder]
  rw [integral_sub (Amplitude.integrable_coefficient_family μ (fun y ↦ (a y).toAmplitude) hjets p)
      (integrable_finsetSum _ fun j _ ↦ hint j),
    integral_finsetSum _ fun j _ ↦ hint j]
  simp only [coefficient_cutoffAmplitude, HomogeneousSymbol.coefficient_integral,
    MeasureTheory.integral_smul]

/-- **Integration preserves classical amplitudes.** The integral of a compact family of classical
amplitudes of order `m` is classical of order `m`, with homogeneous terms the integrals of the
homogeneous terms. The full amplitudes must have jointly continuous jets, the homogeneous terms
jointly continuous jets away from the zero frequency, and the remainders after `N` terms, for
some frequency cutoff, amplitude estimates independent of the parameter for every `N`. -/
def integral : ClassicalAmplitude n V W m where
  toAmplitude := Amplitude.integral μ (fun y ↦ (a y).toAmplitude) hjets
    (exists_uniform_bound_toAmplitude_of_remainder a hbound)
  term j := HomogeneousSymbol.integral μ (fun y ↦ (a y).term j) (htjets j)
  exists_remainder' := by
    obtain ⟨χ, hχ⟩ := hbound
    refine ⟨χ, fun N ↦ ⟨Amplitude.integral μ (fun y ↦ (a y).remainder χ N)
      (continuous_iteratedFDeriv_remainder a hjets htjets χ N) (hχ N), fun p ↦ ?_⟩⟩
    rw [Amplitude.coefficient_integral, Amplitude.coefficient_integral]
    exact integral_coefficient_remainder μ a hjets htjets χ N p

/-- The full amplitude of the integral of classical amplitudes is the integral of the full
amplitudes. -/
@[simp]
theorem toAmplitude_integral :
    (integral μ a hjets htjets hbound).toAmplitude =
      Amplitude.integral μ (fun y ↦ (a y).toAmplitude) hjets
        (exists_uniform_bound_toAmplitude_of_remainder a hbound) :=
  (rfl)

/-- The homogeneous terms of the integral of classical amplitudes are the integrals of the
homogeneous terms. -/
@[simp]
theorem term_integral (j : ℕ) :
    (integral μ a hjets htjets hbound).term j =
      HomogeneousSymbol.integral μ (fun y ↦ (a y).term j) (htjets j) :=
  (rfl)

/-- The remainder of the integral of classical amplitudes after `N` terms, for any frequency
cutoff, is the integral of the remainders. -/
theorem coefficient_remainder_integral (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) :
    ((integral μ a hjets htjets hbound).remainder χ N).coefficient p =
      ∫ y, ((a y).remainder χ N).coefficient p ∂μ := by
  rw [coefficient_remainder, integral_coefficient_remainder μ a hjets htjets]
  simp

/-- The remainder of the integral of classical amplitudes after `N` terms, for any frequency
cutoff, is the amplitude integral of the remainders, given parameter-uniform estimates on them. -/
theorem remainder_integral (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ)
    (hb : ∀ K : Set (CoordinateSpace n × CoordinateSpace n), IsCompact K →
      ∀ α γ β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x z, (x, z) ∈ K → ∀ ξ,
        ‖iteratedFDerivAlong ℝ (amplitudeDirections α γ β) ((a y).remainder χ N).coefficient
            (x, z, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2)) :
    (integral μ a hjets htjets hbound).remainder χ N =
      Amplitude.integral μ (fun y ↦ (a y).remainder χ N)
        (continuous_iteratedFDeriv_remainder a hjets htjets χ N) hb :=
  Amplitude.ext (funext (coefficient_remainder_integral μ a hjets htjets hbound χ N))

variable (hsupp : ∀ K : Set (CoordinateSpace n), IsCompact K →
  ∃ L : Set (CoordinateSpace n), IsCompact L ∧
    ∀ y : Y, ∀ x ∈ K, ∀ z ∉ L, ∀ ξ, (a y).toAmplitude.coefficient (x, z, ξ) = 0)

include hsupp in
/-- The integral of a family of classical amplitudes with uniform proper input support has proper
input support. -/
theorem hasProperInputSupport_integral :
    (integral μ a hjets htjets hbound).toAmplitude.HasProperInputSupport :=
  Amplitude.hasProperInputSupport_integral μ (fun y ↦ (a y).toAmplitude) hjets
    (exists_uniform_bound_toAmplitude_of_remainder a hbound) hsupp

include hjets hbound hsupp in
/-- The quantizations `y ↦ Op(a_y) u (x)` of a compact family of classical amplitudes as in
`TauCeti.ClassicalAmplitude.integral`, with uniform proper input support, are integrable in the
parameter. -/
theorem integrable_quantizeAmplitudeValue (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    Integrable (fun y ↦ quantizeAmplitudeValue (a y).toAmplitude.coefficient u x) μ :=
  Amplitude.integrable_quantizeAmplitudeValue μ (fun y ↦ (a y).toAmplitude) hjets
    (exists_uniform_bound_toAmplitude_of_remainder a hbound) hsupp u x

include hsupp in
/-- **The average of classical amplitude quantizations is the quantization of a classical
symbol.** For a compact family of classical amplitudes as in
`TauCeti.ClassicalAmplitude.integral` with uniform proper input support, the classical left
symbol of the integrated amplitude quantizes to the integral of the quantizations of the
amplitudes. -/
theorem quantizeSchwartzValue_leftSymbol_integral [CompleteSpace V] [CompleteSpace W]
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue ((integral μ a hjets htjets hbound).leftSymbol
        (hasProperInputSupport_integral μ a hjets htjets hbound hsupp)).toSymbol.coefficient u x =
      ∫ y, quantizeAmplitudeValue (a y).toAmplitude.coefficient u x ∂μ := by
  rw [toSymbol_leftSymbol]
  exact Amplitude.quantizeSchwartzValue_leftSymbol_integral μ (fun y ↦ (a y).toAmplitude) hjets
    (exists_uniform_bound_toAmplitude_of_remainder a hbound) hsupp u x

/-- The principal symbol of the left symbol of the integral of classical amplitudes is the
integral of the restrictions `c_{y,m}(x, x, ξ)` of the leading terms to the diagonal. -/
theorem coefficient_principal_leftSymbol_integral [CompleteSpace W]
    (h : (integral μ a hjets htjets hbound).toAmplitude.HasProperInputSupport)
    (x ξ : CoordinateSpace n) :
    ((integral μ a hjets htjets hbound).leftSymbol h).principal.coefficient (x, ξ) =
      ∫ y, ((a y).term 0).coefficient ((x, x), ξ) ∂μ := by
  simp

end ClassicalAmplitude

end TauCeti
