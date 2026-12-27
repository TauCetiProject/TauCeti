/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.Conformal.Orthogonal
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.UniqueContinuation

/-!
# Unique continuation for the cokernel of a Cauchy–Riemann operator on conformal jets

Let `ρ` be a conformal weight on an open set `U ⊆ ℝ²`, and let `V` be a finite-dimensional real
inner product space. An essentially bounded field `M` of linear maps on jets defines the bounded
operator `D : W^{1,2}_0(U, V) → L²(U, V)` sending `ξ` to `z ↦ M z (√ρ ξ, ∂_s ξ, ∂_t ξ)`
(`TauCeti.jetOperator` on `TauCeti.ConformalSobolev.H1`). This file proves **unique continuation**
for the orthogonal complement of its range: when `D = ∂_s + A ∂_t + √ρ C` is a real Cauchy–Riemann
operator, with `A` a `C¹` field of complex structures, and `U` is connected, an element orthogonal
to the range which vanishes almost everywhere on a nonempty open subset of `U` is zero
(`TauCeti.ConformalSobolev.eq_zero_of_mem_orthogonal_range_jetOperator_firstOrderJetCoeff`).

The coefficient `C` is only essentially bounded. This covers the linearized Floer operator along a
map of class `C¹` read in a `C¹` frame, whose zeroth-order coefficient is only continuous.

An element orthogonal to the range annihilates the operator on test sections
(`TauCeti.ConformalSobolev.setIntegral_inner_apply_jet_eq_zero_of_mem_orthogonal_range`), so the
statement is unique continuation for the annihilator of a real Cauchy–Riemann operator with rough
coefficients,
`TauCeti.ae_eq_zero_of_forall_integral_inner_cauchyRiemann_eq_zero_of_ae_restrict_eq_zero`.

For the operator on `W^{1,p}_0(U, V)` with values in `Lᵖ` of the area measure `ρ ds dt`, `p < ∞`,
functionals are represented by covector fields `η` in `L^{p'}`, `p' > 1`. The corresponding
statement is
`TauCeti.ConformalSobolev.ae_eq_zero_of_forall_integral_firstOrderJetCoeff_orthonormalJet_eq_zero`.
There `η` need only annihilate the operator on the test sections supported in a connected open set
of full measure, such as the complement of finitely many points; this is the form needed for
operators with constraints at points.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Distributions

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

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
  refine Lp.eq_zero_iff_ae_eq_zero.2 <|
    ae_eq_zero_of_forall_integral_inner_cauchyRiemann_eq_zero_of_ae_restrict_eq_zero
      (Ω := ⟨U, hρ.isOpen⟩) (q := 2) ENNReal.ofNat_lt_top hU hA hA2 hS
      (by simp) (Lp.memLp h).memLpLoc (fun φ ↦ ?_) hO hOne hOU hhO
  -- The test function `φ` is a test section, and the integrand vanishes off its support.
  have hφ : (φ : ℝ × ℝ → V) ∈ testSection V U :=
    mem_testSection_iff.2 ⟨φ.contDiff.of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset⟩
  refine Eq.trans ?_ (setIntegral_inner_apply_jet_eq_zero_of_mem_orthogonal_range hρ hM hh hφ)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ ?_]
  · simp [jet_apply]
  · have hzφ : z ∉ tsupport (φ : ℝ × ℝ → V) := fun h' ↦ hz (φ.tsupport_subset h')
    simp [image_eq_zero_of_notMem_tsupport hzφ, fderiv_of_notMem_tsupport ℝ hzφ]

/-- **Unique continuation for the annihilator of a real Cauchy–Riemann operator in the orthonormal
frame.** Let `ρ` be a conformal weight on `U` and `Ω ⊆ U` a connected open set with `U \ Ω` a null
set, such as the complement of finitely many points of a connected `U`. Let `A` be a `C¹` field of
complex structures on `V` over `Ω`, and `C` a field of endomorphisms such that the coefficient field
`M` on jets of `∂_s + A ∂_t + C` is essentially bounded. Let `η` be a covector field in `L^q` of the
area measure `ρ ds dt`, `q > 1`, with `∫ η (M (ξ, ρ^(-1/2) ∂_s ξ, ρ^(-1/2) ∂_t ξ)) ρ ds dt = 0` for
every test section `ξ` supported in `Ω`. If `η` vanishes almost everywhere on a nonempty open subset
of `U`, it vanishes almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_firstOrderJetCoeff_orthonormalJet_eq_zero
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hρ : IsWeight U ρ) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hΩU : Ω ⊆ U) (hUΩ : volume (U \ Ω) = 0)
    {A C : ℝ × ℝ → V →L[ℝ] V} (hA : ContDiffOn ℝ 1 A Ω) (hA2 : ∀ z ∈ Ω, A z * A z = -1)
    (hM : MemLp (fun z ↦ firstOrderJetCoeff (A z) (C z)) ∞ (areaMeasure U ρ)) {q : ℝ≥0∞}
    (hq : 1 < q) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : MemLp η q (areaMeasure U ρ))
    (h : ∀ ξ : testSection V U, tsupport (ξ : ℝ × ℝ → V) ⊆ Ω →
      ∫ z, η z (firstOrderJetCoeff (A z) (C z) (orthonormalJet ρ ξ z)) ∂areaMeasure U ρ = 0)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    (hηO : η =ᵐ[volume.restrict O] 0) : η =ᵐ[areaMeasure U ρ] 0 := by
  -- Against Lebesgue measure `η` becomes the field `v` of vectors dual to `√ρ η`.
  set v : ℝ × ℝ → V := fun z ↦ (InnerProductSpace.toDual ℝ V).symm (√(ρ z) • η z)
  have hv (z : ℝ × ℝ) (w : V) : ⟪w, v z⟫_ℝ = √(ρ z) * η z w := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, smul_apply, smul_eq_mul]
  have hvq : MemLpLoc q Ω v := by
    have h₁ := ((memLpLoc_of_memLp_areaMeasure hρ hη).continuousOn_smul
      hρ.continuousOn.sqrt).mono_set hΩU
    exact h₁.of_le ((InnerProductSpace.toDual ℝ V).symm.continuous.comp_aestronglyMeasurable
      (h₁.aestronglyMeasurable_restrict hΩ.isLocallyClosed))
      (.of_forall fun z ↦ (LinearIsometryEquiv.norm_map _ _).le)
  -- The zeroth-order coefficient `√ρ C` is locally bounded on `Ω`.
  have hC : MemLpLoc ∞ U C :=
    ((memLpLoc_of_memLp_areaMeasure hρ hM).clm_comp_continuousOn
      (E := fun _ ↦ ContinuousLinearMap.inl ℝ V (V × V)) continuousOn_const).congr
        fun z _ ↦ by ext v; simp
  have hS : MemLpLoc ∞ Ω fun z ↦ √(ρ z) • C z :=
    (hC.continuousOn_smul hρ.continuousOn.sqrt).mono_set hΩU
  have hOΩ : (O ∩ Ω).Nonempty := by
    rw [← not_disjoint_iff_nonempty_inter]
    exact fun hd ↦ hOne.ne_empty (hO.eq_empty_of_measure_zero (μ := volume)
      (measure_mono_null (subset_sdiff.2 ⟨hOU, hd⟩) hUΩ))
  have h0 := ae_eq_zero_of_forall_integral_inner_cauchyRiemann_eq_zero_of_ae_restrict_eq_zero
    (Ω := ⟨Ω, hΩ⟩) (q := q) ENNReal.ofNat_lt_top hΩc hA hA2 hS (by simpa using hq) hvq
    (fun φ ↦ ?_) (hO.inter hΩ) hOΩ inter_subset_right
    ((ae_restrict_of_ae_restrict_of_subset inter_subset_left hηO).mono fun z hz ↦ by simp [v, hz])
  · have hUae : volume.restrict U ≤ volume.restrict Ω :=
      Measure.restrict_mono_ae ((ae_subset (μ := volume)).2 hUΩ)
    filter_upwards [areaMeasure_absolutelyContinuous.ae_le (ae_mono hUae h0),
      ae_areaMeasure_mem hρ.isOpen.measurableSet] with z hz hzU
    have hs : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hρ.pos z hzU)).ne'
    simpa [v, hs] using hz
  · -- The test function `φ` is a test section, and the integrand vanishes off its support.
    have hφ : (φ : ℝ × ℝ → V) ∈ testSection V U := mem_testSection_iff.2
      ⟨φ.contDiff.of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset.trans hΩU⟩
    refine Eq.trans ?_ (h ⟨φ, hφ⟩ φ.tsupport_subset)
    have hsupp (z : ℝ × ℝ) (hz : z ∉ U) : fderiv ℝ (φ : ℝ × ℝ → V) z (1, 0) +
        A z (fderiv ℝ (φ : ℝ × ℝ → V) z (0, 1)) + (√(ρ z) • C z) ((φ : ℝ × ℝ → V) z) = 0 := by
      have hzφ : z ∉ tsupport (φ : ℝ × ℝ → V) := fun h' ↦ hz (hΩU (φ.tsupport_subset h'))
      simp [image_eq_zero_of_notMem_tsupport hzφ, fderiv_of_notMem_tsupport ℝ hzφ]
    refine Eq.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
      ((integral_sqrt_smul_apply_eq_integral_areaMeasure hρ η hsupp).trans (integral_congr_ae ?_))
    · exact (hv z _).trans (by simp only [smul_apply, smul_eq_mul])
    · filter_upwards [ae_areaMeasure_mem hρ.isOpen.measurableSet] with z hzU
      have hs : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hρ.pos z hzU)).ne'
      simp [orthonormalJet_apply, smul_smul, inv_mul_cancel₀ hs]

end TauCeti.ConformalSobolev
