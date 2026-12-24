/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.OrderZero
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Measures with vanishing derivative

Let `Ω` be a connected open subset of a finite-dimensional real normed space and let `ν` be a
measure that is finite on the compact subsets of `Ω`. If `ν` integrates the directional derivatives
of all smooth functions with compact support in `Ω` to zero, then on `Ω` it is a constant multiple
of additive Haar measure
(`MeasureTheory.Measure.exists_restrict_eq_smul_of_integral_fderiv_eq_zero`). No absolute continuity
is assumed. The proof applies the constancy theorem for distributions
(`Distribution.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero`) to `φ ↦ ∫ φ dν`, and
measures are determined by their integrals of test functions. The case of an interval is
`MeasureTheory.Measure.exists_restrict_Ioo_eq_smul_volume_of_integral_deriv_eq_zero`.
-/

public section

open Set
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-- **Measures with vanishing derivatives.** Let `Ω` be a preconnected open subset of a
finite-dimensional real normed space and let the measure `ν` be finite on the compact subsets of
`Ω`. If `ν` integrates every directional derivative of every smooth function with compact support in
`Ω` to zero, then on `Ω` it is a constant multiple of any additive Haar measure `μ`. -/
theorem exists_restrict_eq_smul_of_integral_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ν : Measure E} {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hfin : ∀ K, IsCompact K → K ⊆ Ω → ν K < ⊤)
    (h : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∀ v, ∫ x, fderiv ℝ ψ x v ∂ν = 0) :
    ∃ c : ℝ≥0, ν.restrict Ω = c • μ.restrict Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  let O : TopologicalSpace.Opens E := ⟨Ω, hΩ⟩
  have hloc : LocallyIntegrableOn (fun _ : E ↦ (1 : ℝ)) O ν :=
    (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hK hKc ↦
      integrableOn_const (hfin K hKc hK).ne
  have hT (φ : 𝓓(O, ℝ)) : Distribution.ofFun O (fun _ ↦ (1 : ℝ)) ν ⊤ φ = ∫ x, φ x ∂ν := by
    simp [Distribution.ofFun_apply hloc]
  -- The distribution `φ ↦ ∫ φ dν` has vanishing derivatives, so it is integration against `c`.
  obtain ⟨c, hc, -⟩ := (Distribution.ofFun O (fun _ ↦ (1 : ℝ)) ν ⊤
    ).existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero μ ⟨hne, hΩc⟩ fun v ↦ by
      ext φ
      rw [Distribution.lineDerivOp_apply_apply, map_neg, hT, _root_.zero_apply, neg_eq_zero]
      simpa only [TestFunction.lineDerivOp_apply_eq_fderiv] using
        h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset v
  have hint (φ : 𝓓(O, ℝ)) : ∫ x, φ x ∂ν = c * ∫ x, φ x ∂μ := by
    rw [← hT, hc, Distribution.ofFun_apply (locallyIntegrableOn_const _)]
    simp [integral_const_mul, mul_comm]
  obtain ⟨χ, -, hχ0, hχ1⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤) (Ω := O) (μ := μ)
    hΩ hne Subset.rfl
  have hc0 : 0 ≤ c := by
    have := hint χ
    rw [hχ1, mul_one] at this
    exact this ▸ integral_nonneg hχ0
  lift c to ℝ≥0 using hc0
  have hO := hΩ.measurableSet
  have hι : MeasurableEmbedding ((↑) : O → E) := .subtypeVal hO
  have : IsFiniteMeasureOnCompacts (ν.comap ((↑) : O → E)) := ⟨fun K hK ↦ by
    rw [hι.comap_apply]
    exact hfin _ (hK.image continuous_subtypeVal) (Subtype.coe_image_subset _ K)⟩
  have : IsFiniteMeasureOnCompacts (μ.comap ((↑) : O → E)) := ⟨fun K hK ↦ by
    rw [hι.comap_apply]
    exact (hK.image continuous_subtypeVal).measure_lt_top⟩
  have := hΩ.locallyCompactSpace
  have hO' (φ : 𝓓(O, ℝ)) (m : Measure E) : ∫ x : O, φ x ∂m.comap (↑) = ∫ x, φ x ∂m :=
    (integral_subtype_comap hO φ).trans <| setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx ↦ φ.zero_on_compl hx
  have hcomap : ν.comap ((↑) : O → E) = c • μ.comap ((↑) : O → E) :=
    ext_of_integral_eq_on_testFunction fun φ ↦ by
      rw [integral_smul_nnreal_measure, hO', hO', hint, NNReal.smul_def, smul_eq_mul]
  refine ⟨c, ?_⟩
  have hr (m : Measure E) : (m.comap ((↑) : O → E)).map (↑) = m.restrict Ω := by
    rw [hι.map_comap, Subtype.range_coe]; rfl
  rw [← hr, ← hr, hcomap, Measure.map_smul _ hι.measurable.aemeasurable]

/-- A measure finite on compact subsets of a bounded open interval whose distributional derivative
vanishes there is a constant multiple of Lebesgue measure on that interval. -/
theorem exists_restrict_Ioo_eq_smul_volume_of_integral_deriv_eq_zero (μ : Measure ℝ)
    {a b : ℝ} (hfin : ∀ K, IsCompact K → K ⊆ Ioo a b → μ K < ⊤)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ Ioo a b →
      ∫ x, deriv ψ x ∂μ = 0) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ.restrict (Ioo a b) = c • volume.restrict (Ioo a b) := by
  obtain ⟨c, hc⟩ := exists_restrict_eq_smul_of_integral_fderiv_eq_zero volume isOpen_Ioo
    isPreconnected_Ioo hfin fun ψ hψ _ hψs v ↦ by
      simp only [fderiv_eq_smul_deriv, integral_smul, h ψ (hψ.of_le (by simp)) hψs, smul_zero]
  exact ⟨c, ENNReal.coe_ne_top, hc⟩

end MeasureTheory.Measure
