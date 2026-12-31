/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Radial
import TauCeti.Analysis.Complex.CircleInvariantWeight

/-!
# Convolution of entire functions with circle-invariant kernels

Let `V` be a finite-dimensional complex normed space and `ρ` a continuous real function on `V` with
compact support and `ρ (c x) = ρ x` for all complex `c` of modulus one. By the mean value property
for such weights (`Differentiable.integral_smul_eq_smul_apply_zero`), convolution with `ρ`
multiplies every entire function by the constant `∫ ρ`: a circle-invariant probability density
reproduces entire functions. This file proves this and constructs smooth densities of this kind that
are positive on a given compact set.

## Main results

* `Differentiable.convolution_lsmul_eq_smul`: `ρ ⋆ g = (∫ ρ) • g` for entire `g`.
* `MeasureTheory.Measure.exists_contDiff_circleInvariant_mollifier`: smooth circle-invariant
  probability densities of compact support, bounded below by a positive constant on a given compact
  set.
-/

public section

open Function MeasureTheory Metric Set
open scoped Convolution ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- **A circle-invariant kernel reproduces entire functions**, up to its integral: if `ρ` is
continuous with compact support and `ρ (c x) = ρ x` whenever `‖c‖ = 1`, then `ρ ⋆ g = (∫ ρ) • g` for
every entire function `g`. -/
theorem Differentiable.convolution_lsmul_eq_smul {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {g : V → W} (hg : Differentiable ℂ g) {ρ : V → ℝ}
    (hρ : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hρc : ∀ (c : ℂ) (x : V), ‖c‖ = 1 → ρ (c • x) = ρ x) (x : V) :
    (ρ ⋆[.lsmul ℝ ℝ, μ] g) x = (∫ y, ρ y ∂μ) • g x := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hi : Integrable (fun t ↦ ρ t • g (x - t)) μ :=
    hρs.convolutionExists_left (.lsmul ℝ ℝ) hρ hg.continuous.locallyIntegrable x
  have hd : Differentiable ℂ fun t ↦ g (x - t) := by fun_prop
  rw [convolution_lsmul, hd.integral_smul_eq_smul_apply_zero hρc hi, sub_zero]

/-- **Smooth circle-invariant mollifiers.** On a finite-dimensional complex normed space there is,
for every compact set `K`, a smooth nonnegative function `ρ` of compact support and integral `1`,
invariant under multiplication by complex numbers of modulus one, and bounded below by a positive
constant on `K`. -/
theorem MeasureTheory.Measure.exists_contDiff_circleInvariant_mollifier {K : Set V}
    (hK : IsCompact K) :
    ∃ ρ : V → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂μ = 1 ∧
      (∀ (c : ℂ) (x : V), ‖c‖ = 1 → ρ (c • x) = ρ x) ∧ ∃ ε > 0, ∀ x ∈ K, ε ≤ ρ x := by
  -- Transport a radial mollifier from `ℂⁿ`, with support a ball containing the image of `K`.
  let e : V ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) := .ofFinrankEq (by simp)
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  obtain ⟨R, hR⟩ := (hK.image e.continuous).isBounded.subset_ball_lt 0 0
  obtain ⟨ρ, hρ, hρr, hρ₀, hρ₁, hρs, hρc⟩ :=
    (μ.map e).exists_contDiff_radial_mollifier hR.1
  have hpos (x : V) (hx : x ∈ K) : 0 < ρ (e x) := (hρ₀ _).lt_of_ne' <| by
    simpa only [← hρs, mem_support] using hR.2 (mem_image_of_mem e hx)
  refine ⟨ρ ∘ e, hρ.comp (e.contDiff.restrict_scalars ℝ), hρc.comp_homeomorph e.toHomeomorph,
    fun x ↦ hρ₀ _, ?_, fun c x hc ↦ (Function.isRadial_def ρ).1 hρr ?_, ?_⟩
  · rw [← hρ₁]
    exact (e.toHomeomorph.measurableEmbedding.integral_map ρ).symm
  · rw [map_smul, norm_smul, hc, one_mul]
  · exact hK.exists_forall_le' (hρ.continuous.comp e.continuous).continuousOn hpos
