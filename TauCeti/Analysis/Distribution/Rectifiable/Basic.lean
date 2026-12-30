/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Analysis.Distribution.TestFunction.IntegrationCurrent
public import TauCeti.Analysis.InnerProductSpace.Comass
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Alternating
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Currents of oriented sets with multiplicity

Let `V` be a finite-dimensional real inner product space with its normalized `k`-dimensional
Hausdorff measure `μHE[k]`, and let `Ω` be an open subset of `V`. A *multiplicity* `θ : V → ℝ`
and a field of *orientation frames* `τ : V → Fin k → V`, orthonormal wherever `θ` does not vanish,
define the `k`-current on `Ω`

`frameCurrent θ τ ω = ∫ θ(x) ω_x(τ(x)) dμHE[k](x)`

(`Distribution.frameCurrent`), integrating a test `k`-form over the set where `θ ≠ 0`, weighted by
`θ`, in the orientation of the frames. When the set where `θ ≠ 0` is countably `k`-rectifiable, `θ`
is integer-valued and the frames span its approximate tangent planes, these are the
integer-rectifiable currents of Federer and Fleming
(`TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic`). Pairing with a frame is the evaluation
of forms at the simple unit `k`-vector
`τ₁ ∧ ⋯ ∧ τₖ`, so this is the current `θ μHE[k] ∧ ξ` with orientation `ξ = τ₁ ∧ ⋯ ∧ τₖ`.

The current is the integral of the field of `k`-vectors `x ↦ θ(x) τ₁(x) ∧ ⋯ ∧ τₖ(x)` against
`μHE[k]`, paired with forms by `exteriorPower.formVectorPairing`, through Mathlib's
`TestFunction.integralAgainstBilinCLM`; it is defined to be zero when this field is not locally
integrable on `Ω`. It is so when `θ` is locally integrable on `Ω` and the
frames are measurable (`Distribution.frameCurrent_apply`), since a form of norm at most one takes
values of absolute value at most one on orthonormal frames.

The current only depends on the pointwise products `θ(x) ω_x(τ(x))` on `Ω`, up to null sets
(`Distribution.frameCurrent_eq_of_ae`). In particular it is additive in the multiplicity
(`Distribution.frameCurrent_eq_add_of_ae`), changes sign with it (`Distribution.frameCurrent_neg`),
and a change of orthonormal frame within the same plane multiplies the multiplicity by the
determinant `±1` of the change (`Distribution.frameCurrent_eq_det_inner_mul`): the frames enter only
through the orientations of the planes they span.

Conversely, the current determines the field of `k`-vectors almost everywhere on `Ω`
(`Distribution.ae_frameDensity_eq_of_frameCurrent_eq`).

The local mass of the current on a set `U` is at most `∫_U |θ| dμHE[k]`
(`Distribution.localMass_frameCurrent_le`), so the current has locally finite mass
(`Distribution.hasLocallyFiniteMass_frameCurrent`).

## Main declarations

* `Distribution.frameCurrent θ τ`: the current `ω ↦ ∫ θ(x) ω_x(τ(x)) dμHE[k](x)`.
* `Distribution.frameCurrent_apply`: its value on a test form, for locally integrable `θ`.
* `Distribution.frameCurrent_indicator_one_apply`: for multiplicity one on a set, the integral of
  the form over the set.
* `Distribution.frameCurrent_eq_of_ae`: data with almost everywhere equal pairings have the same
  current.
* `OrthonormalBasis.integrationCurrent_eq_frameCurrent`: the integration current of an open set is
  a frame current of multiplicity one.
* `Distribution.ae_frameDensity_eq_of_frameCurrent_eq`,
  `Distribution.ae_frameDensity_eq_of_comp_monoCLM_eq`: a current determines its field of
  `k`-vectors almost everywhere, also on the overlap of two open sets on which it is represented.
* `Distribution.frameCurrent_eq_add_of_ae`, `Distribution.frameCurrent_neg`: linearity in the
  multiplicity.
* `Distribution.frameCurrent_eq_det_inner_mul`: changing the frames within the same planes.
* `Distribution.localMass_frameCurrent_le`, `Distribution.hasLocallyFiniteMass_frameCurrent`: the
  mass bound.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.28 (rectifiable currents).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §3 (integer multiplicity
  rectifiable currents `τ(M, θ, ξ)`).
-/

public section

noncomputable section

open Set TopologicalSpace TestFunction MeasureTheory exteriorPower
open scoped Distributions ENNReal RealInnerProductSpace

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {n : ℕ∞} {k : ℕ}

/-- The field of `k`-vectors whose integral against `μHE[k]` is the frame current: at `x` it is
`θ(x) τ₁(x) ∧ ⋯ ∧ τₖ(x)`. -/
def frameDensity (θ : V → ℝ) (τ : V → Fin k → V) (x : V) : ⋀[ℝ]^k V :=
  θ x • ιMulti ℝ k (τ x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem frameDensity_apply (θ : V → ℝ) (τ : V → Fin k → V) (x : V) :
    frameDensity θ τ x = θ x • ιMulti ℝ k (τ x) :=
  (rfl)

/-- The **current of an oriented set with multiplicity**: the `k`-current on `Ω` sending a test
`k`-form `ω` to `∫ θ(x) ω_x(τ(x)) dμHE[k](x)`, for a multiplicity `θ` and orientation frames `τ`.
It is zero by convention when the field of `k`-vectors `x ↦ θ(x) τ₁(x) ∧ ⋯ ∧ τₖ(x)` is not locally
integrable on `Ω`; for locally integrable `θ` and measurable orthonormal frames, see
`Distribution.frameCurrent_apply`. -/
def frameCurrent (θ : V → ℝ) (τ : V → Fin k → V) : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  integralAgainstBilinCLM formVectorPairing μHE[k] (frameDensity θ τ)

/-- The frame current is the integral of the frame density against `μHE[k]`, paired with forms by
`exteriorPower.formVectorPairing`; it is zero when the density is not locally integrable on `Ω`. -/
theorem frameCurrent_def (θ : V → ℝ) (τ : V → Fin k → V) :
    (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      integralAgainstBilinCLM formVectorPairing μHE[k] (frameDensity θ τ) :=
  (rfl)

omit [MeasurableSpace V] [BorelSpace V] in
@[simp]
theorem formVectorPairing_frameDensity (θ : V → ℝ) (τ : V → Fin k → V) (x : V)
    (ω : V [⋀^Fin k]→L[ℝ] ℝ) : formVectorPairing ω (frameDensity θ τ x) = θ x * ω (τ x) := by
  simp [frameDensity]

omit [MeasurableSpace V] [BorelSpace V] in
/-- At an orthonormal frame the wedge has norm one, so the density has norm `|θ|`. -/
theorem norm_frameDensity {θ : V → ℝ} {τ : V → Fin k → V} {x : V}
    (hx : θ x ≠ 0 → Orthonormal ℝ (τ x)) : ‖frameDensity θ τ x‖ = ‖θ x‖ := by
  by_cases hθ : θ x = 0
  · simp [frameDensity, hθ]
  · simp [frameDensity, norm_smul, (hx hθ).norm_ιMulti]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- At an orthonormal frame, `|θ(x) φ(τ(x))| ≤ |θ(x)| ‖φ‖`. -/
private theorem norm_mul_apply_le {θ : V → ℝ} {τ : V → Fin k → V} {x : V}
    (hx : θ x ≠ 0 → Orthonormal ℝ (τ x)) (φ : V [⋀^Fin k]→L[ℝ] ℝ) :
    ‖θ x * φ (τ x)‖ ≤ ‖θ x‖ * ‖φ‖ := by
  by_cases hθ : θ x = 0
  · simp [hθ]
  rw [norm_mul]
  gcongr
  simpa [(hx hθ).1] using φ.le_opNorm (τ x)

/-- For a multiplicity locally integrable on `Ω` and measurable frames, orthonormal where the
multiplicity does not vanish, the field of `k`-vectors defining the frame current is locally
integrable on `Ω`. -/
theorem locallyIntegrableOn_frameDensity {θ : V → ℝ} {τ : V → Fin k → V}
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    LocallyIntegrableOn (frameDensity θ τ) Ω μHE[k] := fun x hx ↦ by
  obtain ⟨t, ht, hint⟩ := hθ x hx
  refine ⟨t, ht, Integrable.mono hint (hint.aestronglyMeasurable.smul ?_)
    (ae_of_all _ fun y ↦ (norm_frameDensity (hτo y)).le)⟩
  exact (exteriorPower.ιMulti ℝ k (M := V)).toMultilinearMap.continuous_of_finiteDimensional
    |>.comp_aestronglyMeasurable hτ.aestronglyMeasurable

/-- The value of the frame current on a test form, for a multiplicity locally integrable on `Ω`
and measurable frames, orthonormal where the multiplicity does not vanish. -/
theorem frameCurrent_apply {θ : V → ℝ} {τ : V → Fin k → V} (hθ : LocallyIntegrableOn θ Ω μHE[k])
    (hτ : Measurable τ) (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x))
    (ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    frameCurrent θ τ ω = ∫ x, θ x * ω x (τ x) ∂μHE[k] := by
  simp [frameCurrent, integralAgainstBilinCLM_eq_integral
    (locallyIntegrableOn_frameDensity hθ hτ hτo)]

/-- The frame current of the multiplicity one on a measurable set `S` integrates a test form over
`S`: its value on `ω` is `∫_S ω_x(τ(x)) dμHE[k](x)`, for measurable frames orthonormal on `S`. -/
theorem frameCurrent_indicator_one_apply {S : Set V} (hS : MeasurableSet S)
    (hSi : LocallyIntegrableOn (S.indicator (1 : V → ℝ)) Ω μHE[k]) {τ : V → Fin k → V}
    (hτ : Measurable τ) (hτo : ∀ x ∈ S, Orthonormal ℝ (τ x))
    (ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    frameCurrent (S.indicator 1) τ ω = ∫ x in S, ω x (τ x) ∂μHE[k] := by
  rw [frameCurrent_apply hSi hτ fun x hx ↦ hτo x (mem_of_indicator_ne_zero hx),
    ← integral_indicator hS]
  congr 1
  funext x
  by_cases hx : x ∈ S <;> simp [hx]

/-- The integrand of the frame current on a test form is integrable. -/
theorem integrable_frameCurrent_integrand {θ : V → ℝ} {τ : V → Fin k → V}
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) (ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    Integrable (fun x ↦ θ x * ω x (τ x)) μHE[k] := by
  simpa using ω.integrable_bilin formVectorPairing
    (locallyIntegrableOn_frameDensity hθ hτ hτo)

/-- **Additivity in the multiplicity.** If the pairing of `(θ, τ)` is almost everywhere on `Ω` the
sum of the pairings of `(θ₁, τ₁)` and `(θ₂, τ₂)`, the frame current of `(θ, τ)` is the sum of the
other two. -/
theorem frameCurrent_eq_add_of_ae {θ θ₁ θ₂ : V → ℝ} {τ τ₁ τ₂ : V → Fin k → V}
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) (hθ₁ : LocallyIntegrableOn θ₁ Ω μHE[k])
    (hτ₁ : Measurable τ₁) (hτo₁ : ∀ x, θ₁ x ≠ 0 → Orthonormal ℝ (τ₁ x))
    (hθ₂ : LocallyIntegrableOn θ₂ Ω μHE[k]) (hτ₂ : Measurable τ₂)
    (hτo₂ : ∀ x, θ₂ x ≠ 0 → Orthonormal ℝ (τ₂ x))
    (h : ∀ᵐ x ∂μHE[k], x ∈ Ω → ∀ ω : V [⋀^Fin k]→L[ℝ] ℝ,
      θ x * ω (τ x) = θ₁ x * ω (τ₁ x) + θ₂ x * ω (τ₂ x)) :
    (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      frameCurrent θ₁ τ₁ + frameCurrent θ₂ τ₂ := by
  ext ω
  rw [add_apply, frameCurrent_apply hθ hτ hτo, frameCurrent_apply hθ₁ hτ₁ hτo₁,
    frameCurrent_apply hθ₂ hτ₂ hτo₂,
    ← integral_add (integrable_frameCurrent_integrand hθ₁ hτ₁ hτo₁ ω)
      (integrable_frameCurrent_integrand hθ₂ hτ₂ hτo₂ ω)]
  refine integral_congr_ae (h.mono fun x hx ↦ ?_)
  by_cases hxΩ : x ∈ Ω
  · exact hx hxΩ (ω x)
  · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (ω.tsupport_subset hmem)]

/-- Negating the multiplicity negates the frame current. -/
@[simp]
theorem frameCurrent_neg (θ : V → ℝ) (τ : V → Fin k → V) :
    (frameCurrent (-θ) τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) = -frameCurrent θ τ := by
  have hd : frameDensity (-θ) τ = -frameDensity θ τ := by
    funext x
    simp [frameDensity]
  ext ω
  by_cases h : LocallyIntegrableOn (frameDensity θ τ) Ω μHE[k]
  · simp [frameCurrent, hd, integralAgainstBilinCLM_eq_integral h,
      integralAgainstBilinCLM_eq_integral h.neg, integral_neg]
  · have h' : ¬LocallyIntegrableOn (frameDensity (-θ) τ) Ω μHE[k] := fun h' ↦
      h (by simpa [hd] using h'.neg)
    simp [frameCurrent, integralAgainstBilinCLM_eq_zero h, integralAgainstBilinCLM_eq_zero h']

variable {Ω' : Opens V}

/-- Restriction to a smaller open set acts on a frame current by keeping its multiplicity and
frame and changing the domain of its test forms. -/
theorem frameCurrent_comp_monoCLM {θ : V → ℝ} {τ : V → Fin k → V}
    (h : Ω' ≤ Ω) (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) ∘L
      (monoCLM ℝ : 𝓓^{n}(Ω', V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) =
      (frameCurrent θ τ : 𝓓^{n}(Ω', V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  ext ω
  rw [ContinuousLinearMap.comp_apply, frameCurrent_apply hθ hτ hτo,
    frameCurrent_apply (hθ.mono_set h) hτ hτo]
  simp [monoCLM_apply, h]

/-- The frame current of the zero multiplicity is zero. -/
@[simp]
theorem frameCurrent_zero (τ : V → Fin k → V) :
    (frameCurrent 0 τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) = 0 := by
  ext ω
  simp [frameCurrent, frameDensity]

/-- Scaling the multiplicity scales its frame current, including the convention of zero
for a nonintegrable frame density. -/
@[simp]
theorem frameCurrent_smul (θ : V → ℝ) (τ : V → Fin k → V) (a : ℝ) :
    (frameCurrent (a • θ) τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      a • frameCurrent θ τ := by
  by_cases ha : a = 0
  · simp [ha]
  have hd : frameDensity (a • θ) τ = a • frameDensity θ τ := by
    funext x
    simp [frameDensity, smul_smul]
  ext ω
  by_cases h : LocallyIntegrableOn (frameDensity θ τ) Ω μHE[k]
  · simp [frameCurrent, hd, integralAgainstBilinCLM_eq_integral h,
      integralAgainstBilinCLM_eq_integral (h.smul a), integral_const_mul]
  · have h' : ¬LocallyIntegrableOn (frameDensity (a • θ) τ) Ω μHE[k] := by
      simpa only [hd, locallyIntegrableOn_smul_iff, ha, false_or] using h
    simp [frameCurrent, integralAgainstBilinCLM_eq_zero h, integralAgainstBilinCLM_eq_zero h']

/-- **The frame current depends only on the pairings on `Ω`.** If the pairings
`θ(x) ω(τ(x))` and `θ'(x) ω(τ'(x))` agree for almost every `x ∈ Ω` and every form `ω`, the two
frame currents agree. -/
theorem frameCurrent_eq_of_ae {θ θ' : V → ℝ} {τ τ' : V → Fin k → V}
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) (hθ' : LocallyIntegrableOn θ' Ω μHE[k])
    (hτ' : Measurable τ') (hτo' : ∀ x, θ' x ≠ 0 → Orthonormal ℝ (τ' x))
    (h : ∀ᵐ x ∂μHE[k], x ∈ Ω → ∀ ω : V [⋀^Fin k]→L[ℝ] ℝ, θ x * ω (τ x) = θ' x * ω (τ' x)) :
    (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) = frameCurrent θ' τ' := by
  simpa using frameCurrent_eq_add_of_ae hθ hτ hτo hθ' hτ' hτo' (θ₂ := 0) (τ₂ := τ')
    locallyIntegrableOn_zero hτ' (fun _ h ↦ absurd rfl h)
    (h.mono fun x hx hxΩ ω ↦ by simp [hx hxΩ ω])

/-- In top degree the integration current `[[Ω]]`, for the orientation of an orthonormal basis `b`,
is the frame current of the multiplicity one and the constant frame `b`. -/
theorem _root_.OrthonormalBasis.integrationCurrent_eq_frameCurrent
    (b : OrthonormalBasis (Fin k) ℝ V) :
    (b.toBasis.orientation.integrationCurrent Ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      frameCurrent 1 fun _ ↦ b := by
  have hμ : (μHE[k] : Measure V) = volume := by
    rw [← (by simpa using Module.finrank_eq_card_basis b.toBasis : Module.finrank ℝ V = k)]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have h1 : LocallyIntegrableOn (1 : V → ℝ) Ω μHE[k] := by
    rw [hμ]
    exact (locallyIntegrable_const 1).locallyIntegrableOn _
  ext ω
  rw [frameCurrent_apply h1 measurable_const (fun _ _ ↦ b.orthonormal),
    Orientation.integrationCurrent_apply_eq_integral_volume _ b rfl, hμ]
  simp

/-- **The data of a frame current are determined by the current.** If the frame currents of two
locally integrable multiplicities with measurable orthonormal frames agree on `Ω`, the fields of
`k`-vectors `θ τ₁ ∧ ⋯ ∧ τₖ` agree almost everywhere on `Ω`. -/
theorem ae_frameDensity_eq_of_frameCurrent_eq {θ θ' : V → ℝ} {τ τ' : V → Fin k → V}
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) (hθ' : LocallyIntegrableOn θ' Ω μHE[k])
    (hτ' : Measurable τ') (hτo' : ∀ x, θ' x ≠ 0 → Orthonormal ℝ (τ' x))
    (h : (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) = frameCurrent θ' τ') :
    ∀ᵐ x ∂μHE[k], x ∈ Ω → frameDensity θ τ x = frameDensity θ' τ' x := by
  have hd := locallyIntegrableOn_frameDensity hθ hτ hτo
  have hd' := locallyIntegrableOn_frameDensity hθ' hτ' hτo'
  have hz := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hd.sub hd')
    fun g hg hgc hgΩ ↦ ?_
  · exact hz.mono fun x hx hxΩ ↦ sub_eq_zero.1 (hx hxΩ)
  have hint {f : V → ⋀[ℝ]^k V} (hf : LocallyIntegrableOn f Ω μHE[k]) :
      Integrable (fun x ↦ g x • f x) μHE[k] :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_left g f).trans (subset_tsupport g))).1
      ((hf.integrableOn_compact_subset hgΩ hgc).continuousOn_smul hg.continuous.continuousOn hgc)
  -- A `k`-vector vanishes when all forms do on it, so test with `g ω₀` for constant forms `ω₀`.
  refine (formDualEquiv ℝ V k).injective ((ContinuousLinearMap.ext fun ω₀ ↦ ?_).trans
    (map_zero _).symm)
  let ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) :=
    ⟨fun x ↦ g x • ω₀, (hg.smul contDiff_const).of_le (by exact_mod_cast le_top), hgc.smul_right,
      (tsupport_smul_subset_left _ _).trans hgΩ⟩
  have hω (x : V) : ω x = g x • ω₀ := rfl
  have hval {ϑ : V → ℝ} {σ : V → Fin k → V} (hϑ : LocallyIntegrableOn ϑ Ω μHE[k])
      (hσ : Measurable σ) (hσo : ∀ x, ϑ x ≠ 0 → Orthonormal ℝ (σ x)) :
      formVectorPairing ω₀ (∫ x, g x • frameDensity ϑ σ x ∂μHE[k]) = frameCurrent ϑ σ ω := by
    rw [frameCurrent_apply hϑ hσ hσo, ← ContinuousLinearMap.integral_comp_comm _
      (hint (locallyIntegrableOn_frameDensity hϑ hσ hσo))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [map_smul, formVectorPairing_frameDensity, hω, smul_eq_mul]
    rw [_root_.smul_apply, smul_eq_mul]
    ring
  rw [← formVectorPairing_apply, zero_apply]
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub (hint hd) (hint hd'), map_sub, hval hθ hτ hτo, hval hθ' hτ' hτo', h, sub_self]

/-- If two frame currents represent a current on the open sets `W` and `W'`, their fields of
`k`-vectors agree almost everywhere on the overlap. -/
theorem ae_frameDensity_eq_of_comp_monoCLM_eq {T : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    {W W' : Opens V} (hW : W ≤ Ω) (hW' : W' ≤ Ω) {θ θ' : V → ℝ} {τ τ' : V → Fin k → V}
    (hθ : LocallyIntegrableOn θ W μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) (hθ' : LocallyIntegrableOn θ' W' μHE[k])
    (hτ' : Measurable τ') (hτo' : ∀ x, θ' x ≠ 0 → Orthonormal ℝ (τ' x))
    (hT : T ∘L (monoCLM ℝ : 𝓓^{n}(W, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) = frameCurrent θ τ)
    (hT' : T ∘L (monoCLM ℝ : 𝓓^{n}(W', V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) = frameCurrent θ' τ') :
    ∀ᵐ x ∂μHE[k], x ∈ W → x ∈ W' → frameDensity θ τ x = frameDensity θ' τ' x := by
  have h : (frameCurrent θ τ : 𝓓^{n}(W ⊓ W', V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      frameCurrent θ' τ' := by
    rw [← frameCurrent_comp_monoCLM inf_le_left hθ hτ hτo,
      ← frameCurrent_comp_monoCLM inf_le_right hθ' hτ' hτo', ← hT, ← hT',
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      monoCLM_comp_monoCLM le_rfl le_rfl inf_le_left hW,
      monoCLM_comp_monoCLM le_rfl le_rfl inf_le_right hW']
  exact (ae_frameDensity_eq_of_frameCurrent_eq (hθ.mono_set inter_subset_left) hτ hτo
    (hθ'.mono_set inter_subset_right) hτ' hτo' h).mono fun x hx hxW hxW' ↦ hx ⟨hxW, hxW'⟩

/-- **Change of frame within the same planes.** If, wherever `θ` does not vanish, the orthonormal
frame `τ' x` lies in the plane spanned by the orthonormal frame `τ x`, the frame current of
`(θ, τ')` is that of `(det (⟪τ i, τ' j⟫) θ, τ)`. The determinant is `±1`
(`Orthonormal.det_inner_eq_one_or_eq_neg_one`), so the current only depends on the orientations of
the planes spanned by the frames. -/
theorem frameCurrent_eq_det_inner_mul {θ : V → ℝ} {τ τ' : V → Fin k → V}
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) (hτ' : Measurable τ')
    (hτo' : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ' x))
    (h : ∀ x, θ x ≠ 0 → ∀ j, τ' x j ∈ Submodule.span ℝ (range (τ x))) :
    (frameCurrent θ τ' : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      frameCurrent (fun x ↦ (Matrix.of fun j i ↦ ⟪τ x i, τ' x j⟫).det * θ x) τ := by
  set d : V → ℝ := fun x ↦ (Matrix.of fun j i ↦ ⟪τ x i, τ' x j⟫).det
  have hd (x : V) (hx : θ x ≠ 0) : |d x| = 1 := by
    rcases Orthonormal.det_inner_eq_one_or_eq_neg_one (hτo x hx) (hτo' x hx) (h x hx)
      with h1 | h1 <;> simp [d, h1]
  have hdm : Measurable d := by fun_prop
  have hθ' : LocallyIntegrableOn (fun x ↦ d x * θ x) Ω μHE[k] :=
    hθ.bdd_mul_of_ne_zero hdm.aestronglyMeasurable
      (ae_of_all _ fun x hx ↦ (Real.norm_eq_abs _).trans_le (hd x hx).le)
  refine frameCurrent_eq_of_ae hθ hτ' hτo' hθ' hτ (fun x hx ↦ hτo x (right_ne_zero_of_mul hx))
    (ae_of_all _ fun x _ ω ↦ ?_)
  by_cases hx : θ x = 0
  · simp [hx]
  · have hω : ω (τ' x) = d x * ω (τ x) := by
      simpa [d] using ω.toAlternatingMap.map_eq_det_inner_smul_of_mem_span (hτo x hx) (h x hx)
    rw [hω]
    ring

/-- **The mass bound.** The local mass of the frame current on a set `U` is at most
`∫_U |θ| dμHE[k]`, whenever the frames are orthonormal where `θ` does not vanish. -/
theorem localMass_frameCurrent_le {θ : V → ℝ} {τ : V → Fin k → V}
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) (U : Set V) :
    localMass (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) U ≤
      ∫⁻ x in U, ‖θ x‖ₑ ∂μHE[k] := by
  refine localMass_le_iff.2 fun φ hφU hφ ↦ ?_
  by_cases h : LocallyIntegrableOn (frameDensity θ τ) Ω μHE[k]
  · rw [frameCurrent, integralAgainstBilinCLM_eq_integral h]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_mono fun x ↦ ?_).trans (lintegral_indicator_le _ _))
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, formVectorPairing_frameDensity, eNorm_le_iff_norm_le]
      exact (norm_mul_apply_le (hτo x) (φ x)).trans (mul_le_of_le_one_right (norm_nonneg _) (hφ x))
    · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hφU hmem)]
  · simp [frameCurrent, integralAgainstBilinCLM_eq_zero h]

/-- **Locally finite mass.** For a multiplicity locally integrable on `Ω` and frames orthonormal
where it does not vanish, the frame current has locally finite mass. -/
theorem hasLocallyFiniteMass_frameCurrent {θ : V → ℝ} {τ : V → Fin k → V}
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    HasLocallyFiniteMass (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :=
  (hasLocallyFiniteMass_iff_localMass_ne_top _).2 fun _K hK hKΩ ↦
    ((localMass_frameCurrent_le hτo _).trans_lt (hθ.integrableOn_compact_subset hKΩ hK).2).ne

end Distribution
