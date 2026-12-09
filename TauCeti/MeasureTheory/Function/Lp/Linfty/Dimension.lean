/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Infinite dimensionality on a σ-finite support

The support-restricted space `TauCeti.linftySigma` is infinite-dimensional exactly when native
`L∞` on some measurable σ-finite restriction is infinite-dimensional. Thus arguments detecting
infinite dimensionality by disjoint measurable sets can first work on a σ-finite measure, even
when the original measure is arbitrary.

A countable linearly independent family has a common σ-finite support. Restriction preserves
its linear independence because extension by zero recovers every member. In the other direction,
extension by zero embeds the native space of any σ-finite restriction into `linftySigma`.
Both directions use the restriction and extension maps of `Lp/ExtendByZero` and the support
characterization `TauCeti.mem_linftySigma_iff_exists_sigmaFinite`. The independent sequence comes
from a Hamel basis, so the scalar field need not be nontrivially normed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  §2.4 (disjoint indicators in infinite-dimensional Lebesgue spaces), with the σ-finite-support
  convention of Definition 1.2.15.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure α}

/-- Infinite dimensionality of the support-restricted `L∞` space is witnessed on a single
measurable σ-finite support. The fibre need not be complete or finite-dimensional, and the
scalar field may carry the trivial norm. -/
theorem not_finiteDimensional_linftySigma_iff_exists_sigmaFinite_restrict :
    ¬ FiniteDimensional 𝕜 (linftySigma 𝕜 E μ) ↔
      ∃ s : Set α, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧
        ¬ FiniteDimensional 𝕜 (Lp E ∞ (μ.restrict s)) := by
  classical
  constructor
  · intro h
    let b := Module.Basis.ofVectorSpace 𝕜 (linftySigma 𝕜 E μ)
    have : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 (linftySigma 𝕜 E μ)) :=
      not_finite_iff_infinite.1 fun _ ↦ h (.of_basis b)
    let v : ℕ → linftySigma 𝕜 E μ := b ∘ Infinite.natEmbedding _
    have hv : LinearIndependent 𝕜 v :=
      b.linearIndependent.comp _ (Infinite.natEmbedding _).injective
    choose s hs hσ hvs using fun n ↦
      mem_linftySigma_iff_exists_sigmaFinite.1 (v n).property
    let S := ⋃ n : ℕ, s n
    have hS : MeasurableSet S := .iUnion hs
    have hsupport (n : ℕ) : ∀ᵐ x ∂μ, x ∉ S → (v n).val x = 0 := by
      filter_upwards [hvs n] with x hx hxS
      exact hx fun hxs ↦ hxS (mem_iUnion_of_mem n hxs)
    let J := (extendByZeroRestrict (F := E) (p := ∞) 𝕜 μ hS.nullMeasurableSet).toLinearMap
    have hrecover (n : ℕ) :
        J (LpToLpRestrictCLM α E 𝕜 μ ∞ S (v n).val) = (v n).val := by
      simpa only [J, LinearIsometry.coe_toLinearMap, extendByZeroRestrict_apply] using
        castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero
          𝕜 hS.nullMeasurableSet (hsupport n)
    have hv' := hv.map' (linftySigma 𝕜 E μ).subtype (by simp)
    have hrestricted : LinearIndependent 𝕜
        (fun n ↦ LpToLpRestrictCLM α E 𝕜 μ ∞ S (v n).val) := by
      apply LinearIndependent.of_comp J
      simpa only [Function.comp_def, hrecover, Submodule.subtype_apply] using hv'
    exact ⟨S, hS, Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite,
      fun _ ↦ Module.Finite.not_linearIndependent_of_infinite _ hrestricted⟩
  · rintro ⟨s, hs, hσ, h⟩ hfin
    let J := extendByZeroRestrict (F := E) (p := ∞) 𝕜 μ hs.nullMeasurableSet
    have hJ (f : Lp E ∞ (μ.restrict s)) : J f ∈ linftySigma 𝕜 E μ := by
      rw [extendByZeroRestrict_apply]
      apply (castLpₗᵢ_mem_linftySigma_iff Measure.restrict_univ).2
      apply (extendByZeroLpₗᵢ_mem_linftySigma_iff hs.nullMeasurableSet (subset_univ s)).2
      simp [linftySigma_eq_top]
    exact h (FiniteDimensional.of_injective
      (J.toLinearMap.codRestrict (linftySigma 𝕜 E μ) hJ)
      (fun f g hfg ↦ J.injective (congrArg Subtype.val hfg)))

end TauCeti
