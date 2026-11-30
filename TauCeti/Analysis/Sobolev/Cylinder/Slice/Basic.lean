/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Sobolev.Strip.ProductSection
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Slice pairings of sections of the cylinder with loops

Let `F` be a complex inner product space and `η : ℝ × ℝ → F` a section of the trivial bundle over
the cylinder, square integrable on the strip `ℝ × [0, 1]`
(`TauCeti.CylinderSobolev.stripMeasure`). Its slice pairing with a loop `ψ` is the function
`s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫`. This file shows that the slice pairings with all continuous loops
of period one determine `η`. The statements that do not involve loops, such as Fubini's theorem
for product sections (`TauCeti.StripSobolev.integral_re_inner_smul_eq_integral_mul_slice`) and the
local integrability and growth of slice pairings
(`TauCeti.StripSobolev.locallyIntegrable_slice_re_inner`,
`TauCeti.StripSobolev.integral_abs_slice_re_inner_le`), are stated over `ℝ` or `ℂ` in
`TauCeti.Analysis.Sobolev.Strip.ProductSection`.

## Main results

* `TauCeti.CylinderSobolev.abs_integral_re_inner_smul_le`: Cauchy–Schwarz for product sections,
  `|∫ Re ⟪φ ⊗ χ, η⟫| ≤ ‖φ‖_{L²} ‖η‖_{L²} ‖χ‖_{H⁰}`.
* `TauCeti.CylinderSobolev.slice_re_inner_ae_eq_zero_of_hilbertBasis`: if the slice pairings of
  `η` with continuous loops forming a Hilbert basis of `H⁰` vanish almost everywhere, so do its
  slice pairings with every continuous loop.
* `TauCeti.CylinderSobolev.ae_eq_zero_of_forall_slice_re_inner_ae_eq_zero`: if the slice pairings
  of `η` with every continuous loop vanish almost everywhere, then `η` vanishes almost everywhere.
-/

public section

noncomputable section

open MeasureTheory Set Filter Complex
open TauCeti.StripSobolev (memLp_smul_of_hasCompactSupport stripMeasure stripMeasure_eq_prod)

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Cauchy–Schwarz for product sections.** The pairing of `η` with `φ(s) χ(t)` is bounded by
`‖φ‖_{L²} ‖η‖_{L²} ‖χ‖_{H⁰}`, by Cauchy–Schwarz on the strip and Parseval's identity. -/
theorem abs_integral_re_inner_smul_le [FiniteDimensional ℂ F] {η : ℝ × ℝ → F}
    (hη : MemLp η 2 stripMeasure) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (χ : C(AddCircle (1 : ℝ), F)) :
    |∫ z, (inner ℂ (φ z.1 • χ z.2) (η z)).re ∂stripMeasure| ≤
      Real.sqrt (∫ s, φ s ^ 2) * ‖hη.toLp η‖ * ‖CircleSobolev.ofContinuousMap 1 χ‖ := by
  have hu := memLp_smul_of_hasCompactSupport (ψ := fun t : ℝ ↦ χ t) hφ hφc
    (χ.continuous.comp (AddCircle.continuous_mk' 1)) 2
  -- `‖φ ⊗ χ‖² = ‖φ‖² ‖χ‖²`, by Fubini and Parseval's identity.
  have hnorm : ‖hu.toLp _‖ = Real.sqrt (∫ s, φ s ^ 2) * ‖CircleSobolev.ofContinuousMap 1 χ‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun s ↦ sq_nonneg _), MemLp.norm_toLp_sq,
      stripMeasure_eq_prod]
    simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_prod_mul (μ := volume) (ν := volume.restrict (Icc (0 : ℝ) 1))
      (fun s ↦ φ s ^ 2) fun t : ℝ ↦ ‖χ t‖ ^ 2,
      CircleSobolev.integral_norm_sq_eq_mul_norm_ofContinuousMap_sq, one_mul]
  have hu' : (fun z ↦ inner ℂ (hu.toLp _ z) (η z)) =ᵐ[stripMeasure]
      fun z ↦ inner ℂ (φ z.1 • χ z.2) (η z) :=
    hu.coeFn_toLp.mono fun z hz ↦ congrArg (inner ℂ · (η z)) hz
  have hre : ∫ z, (inner ℂ (φ z.1 • χ z.2) (η z)).re ∂stripMeasure =
      RCLike.re (inner ℂ (hu.toLp _) (hη.toLp η)) := by
    rw [L2.inner_toLp (hu.toLp _) hη, integral_congr_ae hu']
    exact integral_re (hu.integrable_inner (𝕜 := ℂ) hη)
  rw [hre]
  refine ((abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans (le_of_eq ?_)
  rw [hnorm]
  ring

/-- **From a Hilbert basis of loops to all loops.** If `H⁰` has a Hilbert basis of continuous
loops `e i` whose slice pairings `s ↦ ∫₀¹ Re ⟪e i (t), η(s, t)⟫` vanish almost everywhere, then
the slice pairing of `η` with every continuous loop vanishes almost everywhere. -/
theorem slice_re_inner_ae_eq_zero_of_hilbertBasis [FiniteDimensional ℂ F] {η : ℝ × ℝ → F}
    (hη : MemLp η 2 stripMeasure) {ι : Type*} (b : HilbertBasis ι ℝ (CircleSobolev 0 F))
    (e : ι → C(AddCircle (1 : ℝ), F)) (hb : ∀ i, b i = CircleSobolev.ofContinuousMap 1 (e i))
    (he : ∀ i, (fun s ↦ ∫ t in Icc (0 : ℝ) 1, (inner ℂ (e i t) (η (s, t))).re) =ᵐ[volume] 0)
    (ψ : C(AddCircle (1 : ℝ), F)) :
    (fun s ↦ ∫ t in Icc (0 : ℝ) 1, (inner ℂ (ψ t) (η (s, t))).re) =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (StripSobolev.locallyIntegrable_slice_re_inner (𝕜 := ℂ) hη
      (ψ.continuous.comp (AddCircle.continuous_mk' 1))) fun φ hφ hφc ↦ ?_
  have hint (χ : C(AddCircle (1 : ℝ), F)) :
      Integrable (fun z ↦ (inner ℂ (φ z.1 • χ z.2) (η z)).re) stripMeasure :=
    StripSobolev.integrable_re_inner_smul (𝕜 := ℂ) hη hφ.continuous hφc
      (χ.continuous.comp (AddCircle.continuous_mk' 1))
  -- The functional `Λ χ = ∫ ⟪φ ⊗ χ, η⟫` on continuous loops is real-linear.
  let Λ : C(AddCircle (1 : ℝ), F) →ₗ[ℝ] ℝ :=
    { toFun := fun χ ↦ ∫ z, (inner ℂ (φ z.1 • χ z.2) (η z)).re ∂stripMeasure
      map_add' := fun χ χ' ↦ by
        simp only [ContinuousMap.add_apply, smul_add, inner_add_left, add_re]
        exact integral_add (hint χ) (hint χ')
      map_smul' := fun c χ ↦ by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul, smul_comm (φ _) c,
          inner_smul_left_eq_smul, Complex.smul_re]
        exact integral_const_mul _ _ }
  have hΛ (χ : C(AddCircle (1 : ℝ), F)) :
      Λ χ = ∫ s, φ s * ∫ t in Icc (0 : ℝ) 1, (inner ℂ (χ t) (η (s, t))).re :=
    StripSobolev.integral_re_inner_smul_eq_integral_mul_slice (𝕜 := ℂ) (ψ := fun t : ℝ ↦ χ t) hη
      hφ.continuous hφc (χ.continuous.comp (AddCircle.continuous_mk' 1))
  have h0 := CircleSobolev.eq_zero_of_abs_le_of_hilbertBasis 1 Λ
    (abs_integral_re_inner_smul_le hη hφ.continuous hφc) b e hb
    (fun i ↦ by rw [hΛ]; exact integral_eq_zero_of_ae ((he i).mono fun s hs ↦ by simp [hs])) ψ
  rw [hΛ] at h0
  simpa [smul_eq_mul] using h0

/-- **Vanishing slice pairings force vanishing.** If the slice pairing
`s ↦ ∫₀¹ Re ⟪ψ(t), η(s, t)⟫` of `η` with every continuous loop `ψ` of period one vanishes almost
everywhere, then `η` vanishes almost everywhere on the strip: by separability of the space of
loops, for almost every `s` the slice pairing vanishes for all loops at once, so the slice
`η(s, ·)` vanishes, and Fubini's theorem applies. -/
theorem ae_eq_zero_of_forall_slice_re_inner_ae_eq_zero [SecondCountableTopology F]
    {η : ℝ × ℝ → F}
    (hη : MemLp η 2 stripMeasure)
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
