/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Manifold.ContMDiffMap.Integrable

/-!
# The fundamental lemma for complex-valued smooth functions

A smooth complex-valued function `h` on a σ-compact Hausdorff manifold modelled on a
finite-dimensional real normed space is determined by its integrals `∫ g h dμ` against the
compactly supported smooth complex-valued functions `g`, for a locally finite measure `μ` that
charges every nonempty open set. Locally, if these integrals vanish for every `g` supported in an
open set `U`, then `h` vanishes on `U`.

This is Mathlib's `IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero`, tested against the
complex-valued functions `ContMDiffMap.ofReal φ` and upgraded from almost everywhere to everywhere
by continuity (`MeasureTheory.Measure.eqOn_open_of_ae_eq`).

## Main results

* `ContMDiffMap.apply_eq_zero_of_forall_integral_mul_eq_zero`: the fundamental lemma on an open
  set.
* `ContMDiffMap.eq_of_forall_integral_mul_eq`: the fundamental lemma.
-/

public section

open MeasureTheory Set
open scoped ContDiff Manifold

namespace ContMDiffMap

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- **The fundamental lemma, locally.** If `∫ g h dμ = 0` for every compactly supported smooth
complex-valued function `g` supported in an open set `U`, then `h` vanishes on `U`. -/
theorem apply_eq_zero_of_forall_integral_mul_eq_zero
    {h : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} {U : Set M} (hU : IsOpen U)
    (H : ∀ g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport g → tsupport g ⊆ U →
      ∫ x, g x * h x ∂μ = 0) {x : M} (hx : x ∈ U) : h x = 0 := by
  have hae : ∀ᵐ y ∂μ, y ∈ U → h y = 0 :=
    hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      (h.contMDiff.continuous.locallyIntegrable.locallyIntegrableOn U) fun φ hφ hφc hφU ↦ by
        -- The anonymous constructor `⟨φ, hφ⟩` elaborates as a subtype, so the `ofReal` lemmas are
        -- instantiated explicitly rather than found by `simp`.
        have hg := H (ofReal ⟨φ, hφ⟩)
          (by rw [HasCompactSupport, tsupport_ofReal (n := ∞) ⟨φ, hφ⟩]; exact hφc)
          ((tsupport_ofReal (n := ∞) ⟨φ, hφ⟩).trans_subset hφU)
        simpa [Complex.real_smul, ofReal_apply (n := ∞) ⟨φ, hφ⟩] using hg
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 hae) hU
    h.contMDiff.continuous.continuousOn continuousOn_const hx

/-- **The fundamental lemma.** A smooth complex-valued function `h` is determined by the integrals
`∫ g h dμ` against the compactly supported smooth functions `g`. -/
theorem eq_of_forall_integral_mul_eq {h₁ h₂ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}
    (H : ∀ g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport g →
      ∫ x, g x * h₁ x ∂μ = ∫ x, g x * h₂ x ∂μ) : h₁ = h₂ := by
  ext x
  refine sub_eq_zero.1 (apply_eq_zero_of_forall_integral_mul_eq_zero (μ := μ) (h := h₁ - h₂)
    isOpen_univ (fun g hg _ ↦ ?_) (mem_univ x))
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply, mul_sub]
  rw [integral_sub (integrable_mul_of_hasCompactSupport (.inl hg))
    (integrable_mul_of_hasCompactSupport (.inl hg)), H g hg, sub_self]

end ContMDiffMap
