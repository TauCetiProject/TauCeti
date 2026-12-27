/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Distribution.AELeOfIntegral.Basic
import TauCeti.Analysis.Distribution.OrderZero
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Weakly subharmonic functions and their Riesz measures

Let `E` be a finite-dimensional real inner product space with a measure `μ`, and let `Ω ⊆ E` be
open. A function `u` locally integrable on `Ω` is **weakly subharmonic** there
(`TauCeti.WeaklySubharmonicOn`) if its distributional Laplacian is nonnegative on `Ω`:

`0 ≤ ∫ Δφ * u ∂μ` for every nonnegative test function `φ ∈ 𝓓(Ω)`.

A nonnegative distribution is a positive Radon measure
(`Distribution.forall_nonneg_iff_exists_regular`), so the distributional Laplacian of a weakly
subharmonic function is a measure, its **Riesz measure**: there is exactly one regular measure
`ν` on `Ω` with `∫ Δφ * u ∂μ = ∫ φ dν` for every test function `φ`
(`TauCeti.WeaklySubharmonicOn.existsUnique_regular`), and conversely a locally integrable function
whose distributional Laplacian is a positive measure is weakly subharmonic
(`TauCeti.weaklySubharmonicOn_iff_exists_regular`). The measure is named
`TauCeti.rieszMeasure μ Ω u`
(`TauCeti.WeaklySubharmonicOn.integral_laplacian_mul_eq_integral_rieszMeasure`,
`TauCeti.WeaklySubharmonicOn.rieszMeasure_eq`); it depends only on the almost-everywhere class of
`u` on `Ω` and vanishes for weakly harmonic `u`. Testing against a cutoff bounds the mass of the
Riesz measure on a compact set by an `L¹` norm of `u`: if `0 ≤ ψ`, `ψ ≥ 1` on `K` and
`|Δψ| ≤ C`, then `ν(K) ≤ ∫ ψ dν = ∫ Δψ * u ∂μ ≤ C ∫_{tsupport ψ} |u| ∂μ`
(`TestFunction.measureReal_le_integral`,
`TauCeti.integral_laplacian_mul_le_mul_setIntegral_abs`,
`TauCeti.WeaklySubharmonicOn.measureReal_rieszMeasure_le`). This is the bound through which
`L¹_loc` bounds on families of subharmonic functions become bounds on their Riesz measures.

For a function of class `C²` on `Ω`, weak subharmonicity is the classical condition `0 ≤ Δu` on
`Ω` (`TauCeti.weaklySubharmonicOn_iff_laplacian_nonneg`). Weak subharmonicity depends only on
the almost-everywhere class of `u` on `Ω`. Every weakly harmonic function is weakly subharmonic,
and weakly subharmonic functions form a convex cone.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 2.1.7
  (positive distributions are measures) and §4.1 (the Laplacian of a subharmonic function is a
  positive measure).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Corollary 4.19
  and the proof of Proposition 4.21 (the Riesz measure and its mass bound).
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {u v : E → ℝ}

/-- `WeaklySubharmonicOn μ Ω u` says that `u` is **weakly subharmonic** on the open set `Ω`: it
is locally integrable on `Ω` and its distributional Laplacian is nonnegative there, that is,
`0 ≤ ∫ Δφ * u ∂μ` for every nonnegative test function `φ ∈ 𝓓(Ω)`.

Local integrability is part of the definition because `MeasureTheory.integral` is `0` on a
non-integrable function, so without it the inequality would hold for junk reasons. -/
def WeaklySubharmonicOn (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : Prop :=
  LocallyIntegrableOn u Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, Δ (φ : E → ℝ) x * u x ∂μ

/-- The constructor-and-eliminator form of `WeaklySubharmonicOn`. The definition is sealed by the
module system, so downstream modules use this theorem rather than unfolding it. -/
theorem weaklySubharmonicOn_iff :
    WeaklySubharmonicOn μ Ω u ↔ LocallyIntegrableOn u Ω μ ∧
      ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, Δ (φ : E → ℝ) x * u x ∂μ :=
  Iff.rfl

/-- A weakly subharmonic function on `Ω` is locally integrable on `Ω`. -/
theorem WeaklySubharmonicOn.locallyIntegrableOn (h : WeaklySubharmonicOn μ Ω u) :
    LocallyIntegrableOn u Ω μ := h.1

/-- The inequality defining weak subharmonicity: `0 ≤ ∫ Δφ * u ∂μ` for every nonnegative test
function on `Ω`. -/
theorem WeaklySubharmonicOn.integral_laplacian_mul_nonneg (h : WeaklySubharmonicOn μ Ω u)
    {φ : 𝓓(Ω, ℝ)} (hφ : ∀ x, 0 ≤ φ x) : 0 ≤ ∫ x, Δ (φ : E → ℝ) x * u x ∂μ := h.2 φ hφ

/-- A weakly subharmonic function on `Ω` is weakly subharmonic on every smaller open set. -/
theorem WeaklySubharmonicOn.mono {Ω' : Opens E} (h : WeaklySubharmonicOn μ Ω u) (hΩ : Ω' ≤ Ω) :
    WeaklySubharmonicOn μ Ω' u :=
  ⟨h.locallyIntegrableOn.mono_set hΩ, fun φ hφ ↦ h.integral_laplacian_mul_nonneg
    (φ := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩) hφ⟩

/-- Replacing `u` by a function agreeing with it almost everywhere on `Ω` preserves weak
subharmonicity: only the restriction of `u` to `Ω` is seen. -/
theorem WeaklySubharmonicOn.congr_ae (h : WeaklySubharmonicOn μ Ω u)
    (hu : u =ᵐ[μ.restrict Ω] v) : WeaklySubharmonicOn μ Ω v := by
  refine ⟨h.locallyIntegrableOn.congr hu, fun φ hφ ↦ ?_⟩
  refine (h.integral_laplacian_mul_nonneg hφ).trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_imp_of_ae_restrict hu] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [image_eq_zero_of_notMem_tsupport fun h' ↦
      hxΩ (φ.tsupport_subset (tsupport_laplacian_subset _ h')), zero_mul, zero_mul]

/-- A weakly harmonic function is weakly subharmonic. -/
theorem WeaklyHarmonicOn.weaklySubharmonicOn (h : WeaklyHarmonicOn μ Ω u) :
    WeaklySubharmonicOn μ Ω u :=
  ⟨h.locallyIntegrableOn, fun φ _ ↦ (h.integral_laplacian_smul_eq_zero φ).ge⟩

/-- The zero function is weakly subharmonic, for every `μ`. -/
@[simp]
theorem weaklySubharmonicOn_zero : WeaklySubharmonicOn μ Ω 0 :=
  weaklyHarmonicOn_zero.weaklySubharmonicOn

/-- Weak subharmonicity is preserved by multiplication by a nonnegative constant. -/
theorem WeaklySubharmonicOn.const_smul (h : WeaklySubharmonicOn μ Ω u) {c : ℝ} (hc : 0 ≤ c) :
    WeaklySubharmonicOn μ Ω (c • u) := by
  refine ⟨h.locallyIntegrableOn.smul c, fun φ hφ ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
  exact mul_nonneg hc (h.integral_laplacian_mul_nonneg hφ)

section OpensMeasurable

variable [OpensMeasurableSpace E]

/-- Weak subharmonicity is preserved by addition. -/
theorem WeaklySubharmonicOn.add (hu : WeaklySubharmonicOn μ Ω u)
    (hv : WeaklySubharmonicOn μ Ω v) : WeaklySubharmonicOn μ Ω (u + v) := by
  refine ⟨hu.locallyIntegrableOn.add hv.locallyIntegrableOn, fun φ hφ ↦ ?_⟩
  simp only [Pi.add_apply, mul_add]
  have hiu : Integrable (fun x ↦ Δ (φ : E → ℝ) x * u x) μ :=
    φ.integrable_laplacian_smul le_top hu.locallyIntegrableOn
  have hiv : Integrable (fun x ↦ Δ (φ : E → ℝ) x * v x) μ :=
    φ.integrable_laplacian_smul le_top hv.locallyIntegrableOn
  rw [integral_add hiu hiv]
  exact add_nonneg (hu.integral_laplacian_mul_nonneg hφ) (hv.integral_laplacian_mul_nonneg hφ)

/-- **The `L¹` bound for a pairing with a Laplacian.** If `u` is locally integrable on `Ω` and
`|Δψ| ≤ C` for a test function `ψ` on `Ω`, then `∫ Δψ * u ∂μ ≤ C ∫_{tsupport ψ} |u| ∂μ`. Together
with `TestFunction.measureReal_le_integral` it bounds the Riesz measure of a weakly
subharmonic function on a compact set by the `L¹` norm of the function near that set. -/
theorem integral_laplacian_mul_le_mul_setIntegral_abs (hu : LocallyIntegrableOn u Ω μ)
    (ψ : 𝓓(Ω, ℝ)) {C : ℝ} (hC : ∀ x, |Δ (ψ : E → ℝ) x| ≤ C) :
    ∫ x, Δ (ψ : E → ℝ) x * u x ∂μ ≤ C * ∫ x in tsupport ψ, |u x| ∂μ := by
  have hint : IntegrableOn |u| (tsupport ψ) μ :=
    (hu.integrableOn_compact_subset ψ.tsupport_subset ψ.hasCompactSupport).abs
  rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_laplacian_subset _ h), zero_mul]]
  refine setIntegral_mono_on (ψ.integrable_laplacian_smul le_top hu).integrableOn
    (hint.const_mul C) (isClosed_tsupport _).measurableSet fun x _ ↦ ?_
  calc Δ (ψ : E → ℝ) x * u x ≤ |Δ (ψ : E → ℝ) x * u x| := le_abs_self _
    _ = |Δ (ψ : E → ℝ) x| * |u x| := abs_mul _ _
    _ ≤ C * |u x| := mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)

variable [BorelSpace E]

/-- **A function is weakly subharmonic exactly when its distributional Laplacian is a positive
measure.** A function `u` locally integrable on `Ω` is weakly subharmonic there if and only if
there is a regular measure `ν` on `Ω` with `∫ Δφ * u ∂μ = ∫ φ dν` for every test function `φ`.
-/
theorem weaklySubharmonicOn_iff_exists_regular (hu : LocallyIntegrableOn u Ω μ) :
    WeaklySubharmonicOn μ Ω u ↔ ∃ ν : Measure Ω, ν.Regular ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x * u x ∂μ = ∫ x, φ x ∂ν := by
  -- The distributional Laplacian of `u` as a continuous linear functional on test functions.
  let T := (Distribution.ofFun Ω u μ ⊤).comp (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))
  have hT (φ : 𝓓(Ω, ℝ)) : T φ = ∫ x, Δ (φ : E → ℝ) x * u x ∂μ := by
    have h := Distribution.ofFun_apply (n := ⊤) hu (φ := LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) φ)
    simp only [TestFunction.laplacianCLM_apply, smul_eq_mul] at h
    exact h
  rw [weaklySubharmonicOn_iff, and_iff_right hu]
  simp only [← hT]
  exact Distribution.forall_nonneg_iff_exists_regular T

/-- **The Riesz measure of a weakly subharmonic function.** The distributional Laplacian of a
weakly subharmonic function `u` on `Ω` is a positive Radon measure: there is exactly one regular
measure `ν` on `Ω` with `∫ Δφ * u ∂μ = ∫ φ dν` for every test function `φ`. -/
theorem WeaklySubharmonicOn.existsUnique_regular (h : WeaklySubharmonicOn μ Ω u) :
    ∃! ν : Measure Ω, ν.Regular ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x * u x ∂μ = ∫ x, φ x ∂ν := by
  obtain ⟨ν, hν, hνu⟩ := (weaklySubharmonicOn_iff_exists_regular h.locallyIntegrableOn).1 h
  exact ⟨ν, ⟨hν, hνu⟩, fun ν' ⟨_, hν'u⟩ ↦
    Measure.ext_of_integral_eq_on_testFunction fun φ ↦ (hν'u φ).symm.trans (hνu φ)⟩

open Classical in
/-- The **Riesz measure** of `u` on `Ω`. When `u` is weakly subharmonic on `Ω` it is the
distributional Laplacian of `u`, the unique regular measure `ν` on `Ω` with
`∫ Δφ * u ∂μ = ∫ φ dν` for every test function `φ`
(`TauCeti.WeaklySubharmonicOn.integral_laplacian_mul_eq_integral_rieszMeasure`,
`TauCeti.WeaklySubharmonicOn.rieszMeasure_eq`). Otherwise it is the zero measure. -/
noncomputable def rieszMeasure (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : Measure Ω :=
  if h : WeaklySubharmonicOn μ Ω u then h.existsUnique_regular.exists.choose else 0

/-- The Riesz measure of a weakly subharmonic function is regular and represents its distributional
Laplacian. -/
private theorem WeaklySubharmonicOn.regular_rieszMeasure_and (h : WeaklySubharmonicOn μ Ω u) :
    (rieszMeasure μ Ω u).Regular ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x * u x ∂μ = ∫ x, φ x ∂rieszMeasure μ Ω u := by
  rw [rieszMeasure, dite_eq_left h]
  exact h.existsUnique_regular.exists.choose_spec

/-- The Riesz measure is a regular measure. -/
instance regular_rieszMeasure : (rieszMeasure μ Ω u).Regular := by
  by_cases h : WeaklySubharmonicOn μ Ω u
  · exact h.regular_rieszMeasure_and.1
  · rw [rieszMeasure, dite_eq_right h]
    infer_instance

/-- The Riesz measure of a function that is not weakly subharmonic is zero, by convention. -/
@[simp]
theorem rieszMeasure_of_not_weaklySubharmonicOn (h : ¬ WeaklySubharmonicOn μ Ω u) :
    rieszMeasure μ Ω u = 0 := by
  rw [rieszMeasure, dite_eq_right h]

/-- **The Riesz measure is the distributional Laplacian.** For `u` weakly subharmonic on `Ω`,
`∫ Δφ * u ∂μ = ∫ φ dν` for every test function `φ`, where `ν = rieszMeasure μ Ω u`. -/
theorem WeaklySubharmonicOn.integral_laplacian_mul_eq_integral_rieszMeasure
    (h : WeaklySubharmonicOn μ Ω u) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * u x ∂μ = ∫ x, φ x ∂rieszMeasure μ Ω u :=
  h.regular_rieszMeasure_and.2 φ

/-- **Uniqueness of the Riesz measure.** A regular measure on `Ω` representing the distributional
Laplacian of a weakly subharmonic function `u` is its Riesz measure. -/
theorem WeaklySubharmonicOn.rieszMeasure_eq (h : WeaklySubharmonicOn μ Ω u) {ν : Measure Ω}
    [ν.Regular] (hν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x * u x ∂μ = ∫ x, φ x ∂ν) :
    rieszMeasure μ Ω u = ν :=
  Measure.ext_of_integral_eq_on_testFunction fun φ ↦
    (h.integral_laplacian_mul_eq_integral_rieszMeasure φ).symm.trans (hν φ)

/-- **Identifying the Riesz measure from a distributional identity.** If `u` is locally integrable
on `Ω` and a regular measure `ν` on `Ω` represents its distributional Laplacian, then `u` is
weakly subharmonic on `Ω` and `ν` is its Riesz measure. -/
theorem rieszMeasure_eq_of_locallyIntegrableOn (hu : LocallyIntegrableOn u Ω μ) {ν : Measure Ω}
    [ν.Regular] (hν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x * u x ∂μ = ∫ x, φ x ∂ν) :
    rieszMeasure μ Ω u = ν :=
  ((weaklySubharmonicOn_iff_exists_regular hu).2 ⟨ν, inferInstance, hν⟩).rieszMeasure_eq hν

/-- The Riesz measure of a weakly harmonic function is zero. -/
@[simp]
theorem WeaklyHarmonicOn.rieszMeasure_eq_zero (h : WeaklyHarmonicOn μ Ω u) :
    rieszMeasure μ Ω u = 0 :=
  h.weaklySubharmonicOn.rieszMeasure_eq fun φ ↦ by
    simpa using h.integral_laplacian_smul_eq_zero φ

/-- The Riesz measure of the zero function is zero. -/
theorem rieszMeasure_zero : rieszMeasure μ Ω 0 = 0 :=
  weaklyHarmonicOn_zero.rieszMeasure_eq_zero

/-- The Riesz measure only depends on the almost-everywhere class of `u` on `Ω`. -/
theorem rieszMeasure_congr_ae (huv : u =ᵐ[μ.restrict Ω] v) :
    rieszMeasure μ Ω u = rieszMeasure μ Ω v := by
  by_cases h : WeaklySubharmonicOn μ Ω u
  · refine ((h.congr_ae huv).rieszMeasure_eq fun φ ↦ ?_).symm
    rw [← h.integral_laplacian_mul_eq_integral_rieszMeasure φ]
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict huv] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [hx hxΩ]
    · rw [image_eq_zero_of_notMem_tsupport fun h' ↦
        hxΩ (φ.tsupport_subset (tsupport_laplacian_subset _ h')), zero_mul, zero_mul]
  · rw [rieszMeasure_of_not_weaklySubharmonicOn h, rieszMeasure_of_not_weaklySubharmonicOn
      fun h' ↦ h (h'.congr_ae huv.symm)]

/-- The Riesz measure is additive on weakly subharmonic functions. -/
theorem WeaklySubharmonicOn.rieszMeasure_add (hu : WeaklySubharmonicOn μ Ω u)
    (hv : WeaklySubharmonicOn μ Ω v) :
    rieszMeasure μ Ω (u + v) = rieszMeasure μ Ω u + rieszMeasure μ Ω v :=
  (hu.add hv).rieszMeasure_eq fun φ ↦ by
    have hiu : Integrable (fun x ↦ Δ (φ : E → ℝ) x * u x) μ :=
      φ.integrable_laplacian_smul le_top hu.locallyIntegrableOn
    have hiv : Integrable (fun x ↦ Δ (φ : E → ℝ) x * v x) μ :=
      φ.integrable_laplacian_smul le_top hv.locallyIntegrableOn
    simp only [Pi.add_apply, mul_add]
    rw [integral_add hiu hiv, integral_add_measure φ.integrable_subtype φ.integrable_subtype,
      hu.integral_laplacian_mul_eq_integral_rieszMeasure,
      hv.integral_laplacian_mul_eq_integral_rieszMeasure]

/-- The Riesz measure of `c • u` is `c` times the Riesz measure of `u`, for `u` weakly
subharmonic and `0 ≤ c`. -/
theorem WeaklySubharmonicOn.rieszMeasure_const_smul (h : WeaklySubharmonicOn μ Ω u) {c : ℝ}
    (hc : 0 ≤ c) : rieszMeasure μ Ω (c • u) = ENNReal.ofReal c • rieszMeasure μ Ω u := by
  have := Measure.Regular.smul (μ := rieszMeasure μ Ω u) (ENNReal.ofReal_ne_top (r := c))
  refine (h.const_smul hc).rieszMeasure_eq fun φ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
    h.integral_laplacian_mul_eq_integral_rieszMeasure]

/-- **The mass bound of the Riesz measure.** Let `u` be weakly subharmonic on `Ω`, let `ψ` be a
nonnegative test function on `Ω` that is at least one on `K`, and let `|Δψ| ≤ C`. Then the Riesz
measure of `u` gives `K` mass at most `C ∫_{tsupport ψ} |u| ∂μ`. -/
theorem WeaklySubharmonicOn.measureReal_rieszMeasure_le (h : WeaklySubharmonicOn μ Ω u)
    {ψ : 𝓓(Ω, ℝ)} (hψ : ∀ x, 0 ≤ ψ x) {K : Set E} (hK : ∀ x ∈ K, 1 ≤ ψ x) {C : ℝ}
    (hC : ∀ x, |Δ (ψ : E → ℝ) x| ≤ C) :
    (rieszMeasure μ Ω u).real (((↑) : Ω → E) ⁻¹' K) ≤ C * ∫ x in tsupport ψ, |u x| ∂μ := by
  calc (rieszMeasure μ Ω u).real (((↑) : Ω → E) ⁻¹' K) ≤ ∫ x, ψ x ∂rieszMeasure μ Ω u :=
        TestFunction.measureReal_le_integral _ hψ hK
    _ = ∫ x, Δ (ψ : E → ℝ) x * u x ∂μ :=
        (h.integral_laplacian_mul_eq_integral_rieszMeasure ψ).symm
    _ ≤ C * ∫ x in tsupport ψ, |u x| ∂μ :=
        integral_laplacian_mul_le_mul_setIntegral_abs h.locallyIntegrableOn ψ hC

variable [μ.IsAddHaarMeasure]

/-- **A `C²` function is weakly subharmonic exactly when its Laplacian is nonnegative.** For `u`
of class `C²` on `Ω`, `u` is weakly subharmonic on `Ω` if and only if `0 ≤ Δu x` for every
`x ∈ Ω`. -/
theorem weaklySubharmonicOn_iff_laplacian_nonneg (hu : ContDiffOn ℝ 2 u Ω) :
    WeaklySubharmonicOn μ Ω u ↔ ∀ x ∈ Ω, 0 ≤ Δ u x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    fun φ hφ ↦ ?_⟩⟩
  · refine nonneg_of_forall_integral_sq_smul_nonneg (μ := μ) Ω.isOpen
      (hu.continuousOn_laplacian Ω.isOpen) (fun ψ hψ hψc hψΩ ↦ ?_) hx
    -- Test against the nonnegative test function `ψ ^ 2`.
    have hs : Function.support (fun x ↦ ψ x ^ 2) ⊆ Function.support ψ :=
      fun y hy h0 ↦ hy (by simp [h0])
    let φ : 𝓓(Ω, ℝ) :=
      ⟨fun x ↦ ψ x ^ 2, hψ.pow 2, hψc.mono hs, (closure_mono hs).trans hψΩ⟩
    have := h.integral_laplacian_mul_nonneg (φ := φ) fun x ↦ sq_nonneg (ψ x)
    have hφ := hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := μ) φ
    simp only [smul_eq_mul] at hφ
    rwa [hφ] at this
  · have hφu := hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := μ) φ
    simp only [smul_eq_mul] at hφu
    rw [hφu]
    refine integral_nonneg fun x ↦ ?_
    by_cases hx : x ∈ (Ω : Set E)
    · exact mul_nonneg (hφ x) (h x hx)
    · simp [φ.zero_on_compl hx]

end OpensMeasurable

end TauCeti
