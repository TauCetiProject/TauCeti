/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.UniqueContinuation

/-!
# Unique continuation for the cokernel of a Cauchy–Riemann operator on `W^{1,2}`

Let `ρ` be a conformal weight on an open set `U ⊆ ℝ²`, and let `V` be a finite-dimensional real
inner product space. An essentially bounded field `M` of linear maps on jets defines the bounded
operator `D : W^{1,2}_0(U, V) → L²(U, V)` sending `ξ` to `z ↦ M z (√ρ ξ, ∂_s ξ, ∂_t ξ)`
(`TauCeti.jetOperator` on `TauCeti.ConformalSobolev.H1`). This file describes the orthogonal
complement of its range:

* an element `h ∈ L²(U, V)` orthogonal to the range annihilates `M z (√ρ ξ, ∂_s ξ, ∂_t ξ)` for every
  test section `ξ`
  (`TauCeti.ConformalSobolev.setIntegral_inner_apply_jet_eq_zero_of_mem_orthogonal_range`);
* **unique continuation**: when `D = ∂_s + A ∂_t + √ρ C` is a real Cauchy–Riemann operator, with `A`
  a `C¹` field of complex structures, and `U` is connected, an element orthogonal to the range which
  vanishes almost everywhere on a nonempty open subset of `U` is zero
  (`TauCeti.ConformalSobolev.eq_zero_of_mem_orthogonal_range_jetOperator_firstOrderJetCoeff`).

The coefficient `C` is only essentially bounded. This covers the linearized Floer operator along a
map of class `C¹` read in a `C¹` frame, whose zeroth-order coefficient is only continuous.

The second statement is unique continuation for the annihilator of a real Cauchy–Riemann operator
with rough coefficients,
`TauCeti.ae_eq_zero_of_forall_integral_inner_eq_zero_of_contDiffOn`.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Distributions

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

/-- **Unique continuation for the cokernel of a real Cauchy–Riemann operator on `W^{1,2}`.** Let `U`
be a connected open set with a conformal weight `ρ`, let `A` be a `C¹` field of complex structures
on `V` over `U`, and let `C` be a field of endomorphisms such that the coefficient field on jets of
`∂_s + A ∂_t + C` is essentially bounded. An element of `L²(U, V)` which is orthogonal to the range
of the operator `ξ ↦ ∂_s ξ + A ∂_t ξ + √ρ C ξ` on `W^{1,2}_0(U, V)` and vanishes almost everywhere
on a nonempty open subset of `U` is zero. -/
theorem eq_zero_of_mem_orthogonal_range_jetOperator_firstOrderJetCoeff [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hρ : IsWeight U ρ) (hU : IsPreconnected U)
    {A C : ℝ × ℝ → V →L[ℝ] V} (hA : ContDiffOn ℝ 1 A U) (hA2 : ∀ z ∈ U, A z * A z = -1)
    (hM : MemLp (fun z ↦ firstOrderJetCoeff (A z) (C z)) ∞ (volume.restrict U))
    {h : Lp V 2 (volume.restrict U)}
    (hh : h ∈ ((jetOperator 2 (volume.restrict U) fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
      (H1 V U ρ).subtypeL).rangeᗮ)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    (hhO : h =ᵐ[volume.restrict O] 0) : h = 0 := by
  -- The zeroth-order coefficient `√ρ C` is locally bounded on `U`.
  have hC : MemLpLoc ∞ U C :=
    (hM.memLpLoc.clm_comp_continuousOn (E := fun _ ↦ ContinuousLinearMap.inl ℝ V (V × V))
      continuousOn_const).congr fun z _ ↦ by ext v; simp
  have hS : MemLpLoc ∞ U fun z ↦ √(ρ z) • C z := hC.continuousOn_smul hρ.continuousOn.sqrt
  refine Lp.eq_zero_iff_ae_eq_zero.2 (ae_eq_zero_of_forall_integral_inner_eq_zero_of_contDiffOn
    (Ω := ⟨U, hρ.isOpen⟩) (q := 2) ENNReal.ofNat_lt_top hU hA hA2 hS
    (by simp) (Lp.memLp h).memLpLoc (fun φ ↦ ?_) hO hOne hOU hhO)
  -- The test function `φ` is a test section, and the integrand vanishes off its support.
  have hφ : (φ : ℝ × ℝ → V) ∈ testSection V U :=
    mem_testSection_iff.2 ⟨φ.contDiff.of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset⟩
  refine Eq.trans ?_ (setIntegral_inner_apply_jet_eq_zero_of_mem_orthogonal_range hρ hM hh hφ)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ ?_]
  · simp [jet_apply]
  · have hzφ : z ∉ tsupport (φ : ℝ × ℝ → V) := fun h' ↦ hz (φ.tsupport_subset h')
    simp [image_eq_zero_of_notMem_tsupport hzφ, fderiv_of_notMem_tsupport ℝ hzφ]

end TauCeti.ConformalSobolev
