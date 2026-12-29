/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The orthogonal complement of the range of an operator on conformal jets

Let `ρ` be a conformal weight on an open set `U ⊆ ℝ²`, and let `V` and `W` be real normed spaces,
`W` an inner product space. An essentially bounded field `M` of linear maps on jets defines the
bounded operator `D : W^{1,2}_0(U, V) → L²(U, W)` sending `ξ` to `z ↦ M z (√ρ ξ, ∂_s ξ, ∂_t ξ)`
(`TauCeti.jetOperator` on `TauCeti.ConformalSobolev.H1`). This file shows that an element
`h ∈ L²(U, W)` orthogonal to its range annihilates `M z (√ρ ξ, ∂_s ξ, ∂_t ξ)` for every test section
`ξ` (`TauCeti.ConformalSobolev.setIntegral_inner_apply_jet_eq_zero_of_mem_orthogonal_range`).
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- **Elements orthogonal to the range annihilate the operator on test sections.** Let `M` be an
essentially bounded field of linear maps on jets over `U`. An element `h ∈ L²(U, W)` orthogonal to
the range of the operator `W^{1,2}_0(U, V) → L²(U, W)` with coefficient field `M` satisfies
`∫_U ⟪M z (√ρ ξ, ∂_s ξ, ∂_t ξ), h z⟫ = 0` for every test section `ξ` on `U`. -/
theorem setIntegral_inner_apply_jet_eq_zero_of_mem_orthogonal_range [NormedSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (hρ : IsWeight U ρ)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    {h : Lp W 2 (volume.restrict U)}
    (hh : h ∈ ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).rangeᗮ)
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V U) :
    ∫ z in U, ⟪M z (jet ρ ξ z), h z⟫_ℝ = 0 := by
  have h0 := (Submodule.mem_orthogonal _ _).1 hh _ (LinearMap.mem_range_self _
    ⟨(memLp_jet hρ hξ).toLp (jet ρ ξ), jetSubmodule_le_H1 (toLp_jet_mem_jetSubmodule hρ hξ)⟩)
  rw [MeasureTheory.L2.inner_def] at h0
  rw [← h0]
  exact integral_congr_ae ((jetOperator_toLp_jet_ae_eq hρ hM hξ).mono
    fun z hz ↦ congrArg (fun v ↦ ⟪v, h z⟫_ℝ) hz.symm)

end TauCeti.ConformalSobolev
