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
import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# The fundamental lemma against smooth test functions

A continuous complex-valued function `h` on a σ-compact Hausdorff manifold modelled on a
finite-dimensional real normed space is determined by its integrals `∫ g h dμ` against the
compactly supported smooth complex-valued functions `g`, for a locally finite measure `μ` that
charges every nonempty open set. Locally, if these integrals vanish for every `g` supported in an
open set `U`, then `h` vanishes on `U`.

This is Mathlib's `IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero`, tested against the
complex-valued functions `ContMDiffMap.ofReal φ` and upgraded from almost everywhere to everywhere
by continuity (`MeasureTheory.Measure.eqOn_open_of_ae_eq`).

## Main results

* `TauCeti.apply_eq_zero_of_forall_integral_contMDiffMap_mul_eq_zero`: the fundamental lemma on
  an open set.
* `TauCeti.eq_of_forall_integral_contMDiffMap_mul_eq`: the fundamental lemma.
* `TauCeti.tsupport_subset_prod_of_forall_integral_mul_eq_zero`: the support of a kernel on
  `M × M` from its pairings with the compactly supported smooth functions.
* `TauCeti.eq_zero_of_forall_integral_contMDiffMap_smul_eq_zero`: the Banach-valued case on
  a vector space, for a measure defined on a σ-algebra containing the Borel sets.
-/

public section

open MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- **The fundamental lemma, locally.** If `∫ g h dμ = 0` for every compactly supported smooth
complex-valued function `g` supported in an open set `U`, then a function `h` continuous on `U`
vanishes on `U`. -/
theorem apply_eq_zero_of_forall_integral_contMDiffMap_mul_eq_zero
    {h : M → ℂ} {U : Set M} (hh : ContinuousOn h U) (hU : IsOpen U)
    (H : ∀ g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport g → tsupport g ⊆ U →
      ∫ x, g x * h x ∂μ = 0) {x : M} (hx : x ∈ U) : h x = 0 := by
  have hae : ∀ᵐ y ∂μ, y ∈ U → h y = 0 :=
    hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      (hh.locallyIntegrableOn hU.measurableSet) fun φ hφ hφc hφU ↦ by
        -- The anonymous constructor `⟨φ, hφ⟩` elaborates as a subtype, so the `ofReal` lemmas are
        -- instantiated explicitly rather than found by `simp`.
        have hg := H (.ofReal ⟨φ, hφ⟩) (ContMDiffMap.hasCompactSupport_ofReal (f := ⟨φ, hφ⟩).2 hφc)
          ((ContMDiffMap.tsupport_ofReal (n := ∞) ⟨φ, hφ⟩).trans_subset hφU)
        simpa [Complex.real_smul, ContMDiffMap.ofReal_apply (n := ∞) ⟨φ, hφ⟩] using hg
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 hae) hU
    hh continuousOn_const hx

/-- **The fundamental lemma.** A continuous complex-valued function `h` is determined by the
integrals `∫ g h dμ` against the compactly supported smooth functions `g`. -/
theorem eq_of_forall_integral_contMDiffMap_mul_eq {h₁ h₂ : M → ℂ} (hh₁ : Continuous h₁)
    (hh₂ : Continuous h₂)
    (H : ∀ g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport g →
      ∫ x, g x * h₁ x ∂μ = ∫ x, g x * h₂ x ∂μ) : h₁ = h₂ := by
  ext x
  refine sub_eq_zero.1 (apply_eq_zero_of_forall_integral_contMDiffMap_mul_eq_zero (I := I) (μ := μ)
    (hh₁.sub hh₂).continuousOn isOpen_univ (fun g hg _ ↦ ?_) (mem_univ x))
  have hint (h : M → ℂ) (hh : Continuous h) : Integrable (fun x ↦ g x * h x) μ :=
    (g.contMDiff.continuous.mul hh).integrable_of_hasCompactSupport hg.mul_right
  simp only [Pi.sub_apply, mul_sub]
  rw [integral_sub (hint h₁ hh₁) (hint h₂ hh₂), H g hg, sub_self]

/-- A continuous Banach-valued function on a finite-dimensional real normed space
vanishes if it pairs to zero with every compactly supported smooth function against a
measure finite on compact sets and positive on nonempty open sets. -/
theorem eq_zero_of_forall_integral_contMDiffMap_smul_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hf : Continuous f)
    (h : ∀ χ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯, HasCompactSupport χ → (∫ x, χ x • f x ∂ν) = 0) :
    f = 0 := by
  have hz := isOpen_univ.eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := ν)
    hf.continuousOn fun χ hχ hc _ ↦ h ⟨χ, hχ.contMDiff⟩ hc
  exact funext fun x ↦ hz (Set.mem_univ x)

/-- **The support of a kernel from its pairings.** A continuous function `k` on `M × M` is
supported in `A ×ˢ B`, for closed sets `A` and `B`, if `∫ k(x, y) u(y) dμ(y) = 0` for every
compactly supported smooth `u` when `x ∉ A`, and for every `x` when `u` is supported off `B`. -/
theorem tsupport_subset_prod_of_forall_integral_mul_eq_zero {k : M × M → ℂ} (hk : Continuous k)
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hkA : ∀ x ∉ A, ∀ u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      ∫ y, k (x, y) * u y ∂μ = 0)
    (hkB : ∀ x, ∀ u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u → tsupport u ⊆ Bᶜ →
      ∫ y, k (x, y) * u y ∂μ = 0) :
    tsupport k ⊆ A ×ˢ B := by
  refine closure_minimal (fun p hp ↦ ?_) (hA.prod hB)
  by_contra hpAB
  have hkp : Continuous fun y ↦ k (p.1, y) := hk.comp (continuous_const.prodMk continuous_id)
  refine hp ?_
  rcases not_and_or.1 hpAB with h | h
  · exact apply_eq_zero_of_forall_integral_contMDiffMap_mul_eq_zero (I := I) (μ := μ)
      hkp.continuousOn isOpen_univ
      (fun u hu _ ↦ by simpa only [mul_comm (u _)] using hkA p.1 h u hu) (mem_univ p.2)
  · exact apply_eq_zero_of_forall_integral_contMDiffMap_mul_eq_zero (I := I) (μ := μ)
      hkp.continuousOn hB.isOpen_compl
      (fun u hu huB ↦ by simpa only [mul_comm (u _)] using hkB p.1 u hu huB) h

end TauCeti
