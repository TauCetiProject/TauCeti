/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.Circle.Basic
import TauCeti.Analysis.Fourier.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Slice pairings of sections of the cylinder with loops

Let `F` be a complex inner product space and `η : ℝ × ℝ → F` a section of the trivial bundle over
the cylinder, locally integrable on the strip `ℝ × [0, 1]`
(`TauCeti.CylinderSobolev.stripMeasure`), as every section in `Lᵠ`, `1 ≤ q ≤ ∞`, is. Its slice
pairing with a loop `ψ` is the function `s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫`. This file shows how the slice
pairing computes the pairing of `η` with product sections `φ(s) ψ(t)`, and that the slice pairings
with all continuous loops of period one determine `η`.

The slice pairings with all continuous loops vanish as soon as those with a family of loops of
class `H¹` vanish whose span is dense in `H¹(S¹, F)`
(`TauCeti.CylinderSobolev.slice_re_inner_ae_eq_zero_of_dense_span`). Indeed, for a test function
`φ`, the pairing `χ ↦ ∫ Re ⟪φ ⊗ χ, η⟫` is continuous for the uniform norm of the loop `χ`, with
bound `∫ |φ(s)| ‖η‖`; it is therefore continuous on `H¹`, through the Sobolev embedding
`H¹(S¹) ⊂ C⁰(S¹)` (`TauCeti.CircleSobolev.toContinuousMap`), and the continuous representatives of
`H¹` are uniformly dense (`TauCeti.CircleSobolev.denseRange_toContinuousMap`). No square
integrability of `η` is used, so the argument applies to the `Lᵠ` duals of `W^{1,p}` for every
`p`.

## Main results

* `TauCeti.CylinderSobolev.integrable_abs_mul_norm`,
  `TauCeti.CylinderSobolev.integrable_re_inner_smul`: the pairing of `η` with a product section
  `φ(s) ψ(t)` is integrable on the strip.
* `TauCeti.CylinderSobolev.integral_re_inner_smul_eq_integral_mul_slice`: Fubini's theorem for
  the pairing of `η` with a product section `φ(s) ψ(t)`.
* `TauCeti.CylinderSobolev.integrableOn_slice_re_inner` and
  `TauCeti.CylinderSobolev.locallyIntegrable_slice_re_inner`: the slice pairing with a bounded loop
  is locally integrable.
* `TauCeti.CylinderSobolev.integral_abs_slice_re_inner_le`: the integral of the absolute value of
  the slice pairing over `[a, b]` is at most `B ∫_{[a, b] × [0, 1]} ‖η‖` for a loop bounded by `B`.
* `TauCeti.CylinderSobolev.slice_re_inner_ae_eq_zero_of_dense_span`: if the slice pairings of `η`
  with loops of class `H¹` spanning a dense subspace of `H¹` vanish almost everywhere, so do its
  slice pairings with every continuous loop.
* `TauCeti.CylinderSobolev.ae_eq_zero_of_forall_slice_re_inner_ae_eq_zero`: if the slice pairings
  of `η` with every continuous loop vanish almost everywhere, then `η` vanishes almost everywhere.
-/

public section

noncomputable section

open MeasureTheory Set Filter Complex
open TauCeti.StripSobolev (stripMeasure stripMeasure_eq_prod stripMeasure_restrict_prod_Icc)

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [InnerProductSpace ℂ F] in
/-- The product of `|φ(s)|`, for `φ` continuous with compact support, with the norm of a locally
integrable section `η` of the strip is integrable on the strip. -/
theorem integrable_abs_mul_norm {η : ℝ × ℝ → F} (hη : LocallyIntegrable η stripMeasure)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z ↦ |φ z.1| * ‖η z‖) stripMeasure := by
  obtain ⟨R, -, hR⟩ := hφc.exists_pos_le_norm
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  -- On the window `[-R, R] × [0, 1]`, `|φ| ≤ C`; off it the function vanishes on the strip.
  have hK : IntegrableOn (fun z ↦ |φ z.1| * ‖η z‖) (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)
      stripMeasure :=
    ((hη.integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)).norm.const_mul C).mono'
      ((hφ.comp continuous_fst).abs.aestronglyMeasurable.mul
        hη.aestronglyMeasurable.norm).restrict
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by simpa using hC z.1) (norm_nonneg _))
  refine hK.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz hzK
  have hR' : R ≤ ‖z.1‖ := by
    rw [Real.norm_eq_abs]
    by_contra h
    exact hzK ⟨abs_le.1 (not_le.1 h).le, hz.2⟩
  simp [hR _ hR']

/-- The pairing of `η` with a product section `φ(s) ψ(t)`, for `φ` continuous with compact support
and `ψ` continuous, is integrable on the strip. -/
theorem integrable_re_inner_smul {η : ℝ × ℝ → F} (hη : LocallyIntegrable η stripMeasure)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {ψ : ℝ → F}
    (hψ : Continuous ψ) :
    Integrable (fun z ↦ (inner ℂ (φ z.1 • ψ z.2) (η z)).re) stripMeasure := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hψ.continuousOn
  refine ((integrable_abs_mul_norm hη hφ hφc).const_mul B).mono'
    (((hφ.comp continuous_fst).smul (hψ.comp continuous_snd)).aestronglyMeasurable.inner
      (𝕜 := ℂ) hη.aestronglyMeasurable).re ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  rw [Real.norm_eq_abs]
  refine ((abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
  calc ‖φ z.1 • ψ z.2‖ * ‖η z‖ = ‖ψ z.2‖ * (|φ z.1| * ‖η z‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        ring
    _ ≤ B * (|φ z.1| * ‖η z‖) := mul_le_mul_of_nonneg_right (hB z.2 hz.2) (by positivity)

/-- **Fubini for product sections.** Pairing `η` with `φ(s) ψ(t)` over the strip integrates `φ`
against the slice pairing `s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫`. -/
theorem integral_re_inner_smul_eq_integral_mul_slice {η : ℝ × ℝ → F}
    (hη : LocallyIntegrable η stripMeasure) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {ψ : ℝ → F} (hψ : Continuous ψ) :
    ∫ z, (inner ℂ (φ z.1 • ψ z.2) (η z)).re ∂stripMeasure =
      ∫ s, φ s * ∫ t in Icc (0 : ℝ) 1, (inner ℂ (ψ t) (η (s, t))).re := by
  have hint := integrable_re_inner_smul hη hφ hφc hψ
  rw [stripMeasure_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul]
  exact integral_const_mul _ _

/-- The pairing `z ↦ Re ⟪ψ(t), η(s, t)⟫` with a bounded continuous loop is integrable on the
window `[a, b] × [0, 1]`, for the product of Lebesgue measures. -/
private theorem integrable_re_inner_prod {η : ℝ × ℝ → F} (hη : LocallyIntegrable η stripMeasure)
    {ψ : ℝ → F} (hψ : Continuous ψ) {B : ℝ} (hB : ∀ t, ‖ψ t‖ ≤ B) (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ (inner ℂ (ψ z.2) (η z)).re)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hη' := hη.integrableOn_isCompact (isCompact_Icc (a := a) (b := b).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  rw [IntegrableOn, stripMeasure_restrict_prod_Icc] at hη'
  refine (hη'.norm.const_mul B).mono' ((hψ.comp continuous_snd).aestronglyMeasurable.inner
    (𝕜 := ℂ) hη'.aestronglyMeasurable).re (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact ((abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))

/-- The slice pairing `s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫` of `η` with a bounded continuous `ψ` is
integrable on every interval `[a, b]`. -/
theorem integrableOn_slice_re_inner {η : ℝ × ℝ → F} (hη : LocallyIntegrable η stripMeasure)
    {ψ : ℝ → F} (hψ : Continuous ψ) {B : ℝ} (hB : ∀ t, ‖ψ t‖ ≤ B) (a b : ℝ) :
    IntegrableOn (fun s ↦ ∫ t in Icc (0 : ℝ) 1, (inner ℂ (ψ t) (η (s, t))).re) (Icc a b) :=
  (integrable_re_inner_prod hη hψ hB a b).integral_prod_left

/-- **Growth of the slice pairing.** If `‖ψ‖ ≤ B`, the integral over `[a, b]` of the absolute value
of the slice pairing `s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫` is at most `B ∫_{[a, b] × [0, 1]} ‖η‖`. -/
theorem integral_abs_slice_re_inner_le {η : ℝ × ℝ → F} (hη : LocallyIntegrable η stripMeasure)
    {ψ : ℝ → F} (hψ : Continuous ψ) {B : ℝ} (hB : ∀ t, ‖ψ t‖ ≤ B) (a b : ℝ) :
    ∫ s in Icc a b, |∫ t in Icc (0 : ℝ) 1, (inner ℂ (ψ t) (η (s, t))).re| ≤
      B * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖η z‖ ∂stripMeasure := by
  set μ : Measure (ℝ × ℝ) := (volume.restrict (Icc a b)).prod (volume.restrict (Icc (0 : ℝ) 1))
  have hg := integrable_re_inner_prod hη hψ hB a b
  have hη' := hη.integrableOn_isCompact (isCompact_Icc (a := a) (b := b).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  rw [IntegrableOn, stripMeasure_restrict_prod_Icc] at hη'
  rw [stripMeasure_restrict_prod_Icc]
  calc ∫ s in Icc a b, |∫ t in Icc (0 : ℝ) 1, (inner ℂ (ψ t) (η (s, t))).re|
      ≤ ∫ s in Icc a b, ∫ t in Icc (0 : ℝ) 1, ‖(inner ℂ (ψ t) (η (s, t))).re‖ :=
        integral_mono hg.integral_prod_left.abs hg.norm.integral_prod_left fun s ↦ by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
    _ = ∫ z, ‖(inner ℂ (ψ z.2) (η z)).re‖ ∂μ := (integral_prod _ hg.norm).symm
    _ ≤ ∫ z, B * ‖η z‖ ∂μ := integral_mono hg.norm (hη'.norm.const_mul B) fun z ↦ by
        rw [Real.norm_eq_abs]
        exact ((abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    _ = B * ∫ z, ‖η z‖ ∂μ := integral_const_mul _ _

/-- The slice pairing `s ↦ ∫₀¹ Re ⟪χ(t), η(s, t)⟫` with a continuous loop `χ` of period one is
locally integrable. -/
theorem locallyIntegrable_slice_re_inner {η : ℝ × ℝ → F} (hη : LocallyIntegrable η stripMeasure)
    (χ : C(AddCircle (1 : ℝ), F)) :
    LocallyIntegrable fun s ↦ ∫ t in Icc (0 : ℝ) 1, (inner ℂ (χ t) (η (s, t))).re := by
  refine locallyIntegrable_iff.2 fun k hk ↦ ?_
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  refine (integrableOn_slice_re_inner hη (χ.continuous.comp (AddCircle.continuous_mk' 1))
    (fun t ↦ χ.norm_coe_le_norm _) (-|R|) |R|).mono_set fun x hx ↦ ?_
  have := hR hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  exact ⟨by linarith [neg_abs_le x, le_abs_self R], by linarith [le_abs_self x, le_abs_self R]⟩

/-- **From a dense family of `H¹` loops to all loops.** Let `a i` be elements of `H¹(S¹, F)`
spanning a dense subspace, such as an eigenbasis of an invertible elliptic operator
`H¹ → L²` mapped back from a Hilbert basis of `L²`. If the slice pairings
`s ↦ ∫₀¹ Re ⟪a i (t), η(s, t)⟫` with their continuous representatives vanish almost everywhere,
then the slice pairing of `η` with every continuous loop vanishes almost everywhere. -/
theorem slice_re_inner_ae_eq_zero_of_dense_span [FiniteDimensional ℂ F] {η : ℝ × ℝ → F}
    (hη : LocallyIntegrable η stripMeasure) {ι : Type*} (a : ι → CircleSobolev 1 F)
    (ha : Dense (Submodule.span ℝ (Set.range a) : Set (CircleSobolev 1 F)))
    (he : ∀ i, (fun s ↦ ∫ t in Icc (0 : ℝ) 1,
      (inner ℂ (CircleSobolev.toContinuousMap 1 (by norm_num) (a i) t) (η (s, t))).re) =ᵐ[volume]
        0)
    (ψ : C(AddCircle (1 : ℝ), F)) :
    (fun s ↦ ∫ t in Icc (0 : ℝ) 1, (inner ℂ (ψ t) (η (s, t))).re) =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (locallyIntegrable_slice_re_inner hη ψ)
    fun φ hφ hφc ↦ ?_
  have hint (χ : C(AddCircle (1 : ℝ), F)) :
      Integrable (fun z ↦ (inner ℂ (φ z.1 • χ z.2) (η z)).re) stripMeasure :=
    integrable_re_inner_smul hη hφ.continuous hφc (χ.continuous.comp (AddCircle.continuous_mk' 1))
  -- The functional `Λ χ = ∫ Re ⟪φ ⊗ χ, η⟫` is bounded by `(∫ |φ| ‖η‖) ‖χ‖` in the uniform norm.
  let Λ : C(AddCircle (1 : ℝ), F) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun χ ↦ ∫ z, (inner ℂ (φ z.1 • χ z.2) (η z)).re ∂stripMeasure
      map_add' := fun χ χ' ↦ by
        simp only [ContinuousMap.add_apply, smul_add, inner_add_left, add_re]
        exact integral_add (hint χ) (hint χ')
      map_smul' := fun c χ ↦ by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul, smul_comm (φ _) c,
          inner_smul_left_eq_smul, Complex.smul_re]
        exact integral_const_mul _ _ }
    (∫ z, |φ z.1| * ‖η z‖ ∂stripMeasure) fun χ ↦ by
      refine (norm_integral_le_of_norm_le ((integrable_abs_mul_norm hη hφ.continuous hφc).const_mul
        ‖χ‖) (ae_of_all _ fun z ↦ ?_)).trans_eq (by rw [integral_const_mul, mul_comm])
      rw [Real.norm_eq_abs]
      refine ((abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
      calc ‖φ z.1 • χ z.2‖ * ‖η z‖ = ‖χ z.2‖ * (|φ z.1| * ‖η z‖) := by
            rw [norm_smul, Real.norm_eq_abs]
            ring
        _ ≤ ‖χ‖ * (|φ z.1| * ‖η z‖) :=
            mul_le_mul_of_nonneg_right (χ.norm_coe_le_norm _) (by positivity)
  have hΛ (χ : C(AddCircle (1 : ℝ), F)) :
      Λ χ = ∫ s, φ s * ∫ t in Icc (0 : ℝ) 1, (inner ℂ (χ t) (η (s, t))).re :=
    integral_re_inner_smul_eq_integral_mul_slice (ψ := fun t : ℝ ↦ χ t) hη hφ.continuous hφc
      (χ.continuous.comp (AddCircle.continuous_mk' 1))
  -- `Λ` vanishes on the continuous representatives of `H¹`, by density of the span of the `a i`,
  -- and these are uniformly dense.
  set ι₁ : CircleSobolev 1 F →L[ℝ] C(AddCircle (1 : ℝ), F) :=
    (CircleSobolev.toContinuousMap 1 (by norm_num)).restrictScalars ℝ
  have h₁ : Λ.comp ι₁ = 0 := ContinuousLinearMap.ext_on ha <| by
    rintro _ ⟨i, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, hΛ]
    exact integral_eq_zero_of_ae ((he i).mono fun s hs ↦ by simp [ι₁, hs])
  have h₂ : (Λ : C(AddCircle (1 : ℝ), F) → ℝ) = 0 :=
    (CircleSobolev.denseRange_toContinuousMap (s := 1) (E := F) 1 (by norm_num)).equalizer
      Λ.continuous continuous_const (funext fun x ↦ by simpa [ι₁] using congrArg (· x) h₁)
  have h0 := congrFun h₂ ψ
  rw [Pi.zero_apply, hΛ] at h0
  simpa [smul_eq_mul] using h0

/-- **Vanishing slice pairings force vanishing.** If the slice pairing
`s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫` of `η` with every continuous loop `ψ` of period one vanishes almost
everywhere, then `η` vanishes almost everywhere on the strip: by separability of the space of
loops, for almost every `s` the slice pairing vanishes for all loops at once, so the slice
`η(s, ·)` vanishes, and Fubini's theorem applies. -/
theorem ae_eq_zero_of_forall_slice_re_inner_ae_eq_zero [SecondCountableTopology F]
    {η : ℝ × ℝ → F} (hη : LocallyIntegrable η stripMeasure)
    (h : ∀ ψ : C(AddCircle (1 : ℝ), F),
      (fun s ↦ ∫ t in Icc (0 : ℝ) 1, (inner ℂ (ψ t) (η (s, t))).re) =ᵐ[volume] 0) :
    η =ᵐ[stripMeasure] 0 := by
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hηm : AEStronglyMeasurable η ((volume : Measure ℝ).prod ν) :=
    stripMeasure_eq_prod ▸ hη.aestronglyMeasurable
  -- Almost every slice is integrable on `[0, 1]`.
  have hslice : ∀ᵐ s, Integrable (fun t ↦ η (s, t)) ν := StripSobolev.ae_integrable_slice hη
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense C(AddCircle (1 : ℝ), F)
  have hfin : ∀ᵐ s, ∀ᵐ t ∂ν, η (s, t) = 0 := by
    filter_upwards [hslice, (ae_ball_iff hDc).2 fun ψ _ ↦ h ψ] with s hs hsD
    have hs' : IntegrableOn (fun t ↦ η (s, t)) (Icc (0 : ℝ) 1) := hs
    exact hs'.ae_eq_zero_of_forall_integral_re_inner_continuousMap_eq_zero
      (hs'.integral_re_inner_continuousMap_eq_zero_of_dense hD hsD)
  -- Pass to a strongly measurable representative to apply Fubini's theorem to the zero set.
  have hηη' : η =ᵐ[(volume : Measure ℝ).prod ν] hηm.mk η := hηm.ae_eq_mk
  have h' : ∀ᵐ s, ∀ᵐ t ∂ν, hηm.mk η (s, t) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hηη', hfin] with s h1 h2
    filter_upwards [h1, h2] with t ht1 ht2
    rw [← ht1, ht2]
  have hmeas : MeasurableSet {z : ℝ × ℝ | hηm.mk η z = 0} :=
    hηm.stronglyMeasurable_mk.measurableSet_eq_fun stronglyMeasurable_const
  rw [stripMeasure_eq_prod]
  filter_upwards [hηη', (Measure.ae_prod_mem_iff_ae_ae_mem hmeas).2 h'] with z h1 h2
  rw [h1]
  exact h2

end TauCeti.CylinderSobolev
