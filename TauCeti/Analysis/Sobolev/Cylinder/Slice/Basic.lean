/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.Circle.Basic
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Sobolev.Strip.ProductSection
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Slice pairings of sections of the cylinder with loops

Let `F` be a complex inner product space and `η : ℝ × ℝ → F` a section of the trivial bundle over
the cylinder, locally integrable on the strip `ℝ × [0, 1]`
(`TauCeti.CylinderSobolev.stripMeasure`), as every section in `Lᵠ`, `1 ≤ q ≤ ∞`, is. Its slice
pairing with a loop `ψ` is the function `s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫`. This file shows that the
slice pairings with all continuous loops of period one determine `η`. The statements that do not
involve loops, such as Fubini's theorem for product sections
(`TauCeti.StripSobolev.integral_re_inner_smul_eq_integral_mul_slice`) and the local integrability
and growth of slice pairings (`TauCeti.StripSobolev.locallyIntegrable_slice_re_inner`,
`TauCeti.StripSobolev.integral_abs_slice_re_inner_le`), are stated over `ℝ` or `ℂ` in
`TauCeti.Analysis.Sobolev.Strip.ProductSection`.

The slice pairings with all continuous loops vanish as soon as those with a family of loops of
class `H¹` vanish whose span is dense in `H¹(S¹, F)`
(`TauCeti.CylinderSobolev.slice_re_inner_ae_eq_zero_of_dense_span`). Indeed, for a test function
`φ`, the pairing `χ ↦ ∫ Re ⟪φ ⊗ χ, η⟫` is continuous for the uniform norm of the loop `χ`, with
bound `∫ |φ(s)| ‖η‖` (`TauCeti.StripSobolev.abs_integral_re_inner_smul_le`); it is therefore
continuous on `H¹`, through the Sobolev embedding `H¹(S¹) ⊂ C⁰(S¹)`
(`TauCeti.CircleSobolev.toContinuousMap`), and the continuous representatives of `H¹` are uniformly
dense (`TauCeti.CircleSobolev.denseRange_toContinuousMap`). No square integrability of `η` is used,
so the argument applies to sections in `Lᵠ`, the dual of `Lᵖ`, for every `1 < p < ∞`.

## Main results

* `TauCeti.CylinderSobolev.slice_re_inner_ae_eq_zero_of_dense_span`: if the slice pairings of `η`
  with loops of class `H¹` spanning a dense subspace of `H¹` vanish almost everywhere, so do its
  slice pairings with every continuous loop.
* `TauCeti.CylinderSobolev.ae_eq_zero_of_forall_slice_re_inner_ae_eq_zero`: if the slice pairings
  of `η` with every continuous loop vanish almost everywhere, then `η` vanishes almost everywhere.
-/

public section

noncomputable section

open MeasureTheory Set Filter Complex
open TauCeti.StripSobolev (stripMeasure)

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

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
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (StripSobolev.locallyIntegrable_slice_re_inner (𝕜 := ℂ) hη
      (ψ.continuous.comp (AddCircle.continuous_mk' 1))) fun φ hφ hφc ↦ ?_
  have hint (χ : C(AddCircle (1 : ℝ), F)) :
      Integrable (fun z ↦ (inner ℂ (φ z.1 • χ z.2) (η z)).re) stripMeasure :=
    StripSobolev.integrable_re_inner_smul (𝕜 := ℂ) hη hφ.continuous hφc
      (χ.continuous.comp (AddCircle.continuous_mk' 1))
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
      rw [Real.norm_eq_abs, mul_comm]
      exact StripSobolev.abs_integral_re_inner_smul_le (𝕜 := ℂ) (ψ := fun t : ℝ ↦ χ t) hη
        hφ.continuous hφc fun t _ ↦ χ.norm_coe_le_norm _
  have hΛ (χ : C(AddCircle (1 : ℝ), F)) :
      Λ χ = ∫ s, φ s * ∫ t in Icc (0 : ℝ) 1, (inner ℂ (χ t) (η (s, t))).re :=
    StripSobolev.integral_re_inner_smul_eq_integral_mul_slice (𝕜 := ℂ) (ψ := fun t : ℝ ↦ χ t) hη
      hφ.continuous hφc (χ.continuous.comp (AddCircle.continuous_mk' 1))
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
  -- Almost every slice is integrable on `[0, 1]`.
  have hslice : ∀ᵐ s, Integrable (fun t ↦ η (s, t)) ν := StripSobolev.ae_integrable_slice hη
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense C(AddCircle (1 : ℝ), F)
  refine StripSobolev.ae_eq_zero_of_ae_ae_eq_zero hη.aestronglyMeasurable ?_
  filter_upwards [hslice, (ae_ball_iff hDc).2 fun ψ _ ↦ h ψ] with s hs hsD
  have hs' : IntegrableOn (fun t ↦ η (s, t)) (Icc (0 : ℝ) 1) := hs
  exact hs'.ae_eq_zero_of_forall_integral_re_inner_continuousMap_eq_zero
    (hs'.integral_re_inner_continuousMap_eq_zero_of_dense hD hsD)

end TauCeti.CylinderSobolev
