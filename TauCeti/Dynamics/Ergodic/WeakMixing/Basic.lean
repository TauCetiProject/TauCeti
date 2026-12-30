/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MixingOfOrder
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Dynamics.Ergodic.Function

/-!
# Weak mixing of a map

A self-map `T` of a measure space `(X, μ)` is *weakly mixing* if it preserves `μ` and the product
system `T × T` is ergodic for `μ × μ` (`TauCeti.WeakMixing`). The definition is stated for every
measure and is meant for s-finite ones: otherwise `μ × μ` is `0` by convention, and every map that
preserves `μ` satisfies it. This file has the results that follow directly from the definition:

* `TauCeti.weakMixing_iff_weakMixingSMul_iterateMulAct`: `T` is weakly mixing exactly when the
  action of its iterates is weakly mixing in the sense of `TauCeti.WeakMixingSMul`;
* `TauCeti.WeakMixing.ergodic`: a weakly mixing map of an s-finite measure space is ergodic;
* `TauCeti.IsMixingOfOrder.weakMixing`: a strongly mixing map of a probability space is weakly
  mixing;
* `TauCeti.WeakMixing.exists_ae_eq_const_of_comp_ae_eq_mul`: an eigenfunction of a weakly mixing map
  of an s-finite measure space whose eigenvalue has modulus one is almost everywhere constant. If
  `f ∘ T = c f` with `|c| = 1`, then `f x * conj (f y)` is invariant under `T × T`, hence constant,
  and by Fubini `f` is constant.

The characterizations by eigenfunctions, spectral measures and Cesàro means are in
`WeakMixing.Spectral` and `WeakMixing.Cesaro`.

## References

* O. Sarig, *Lecture notes on ergodic theory*, 2023, Theorem 3.2, p. 91, for the
  characterizations; weak mixing is defined there by the absence of nonconstant eigenfunctions.
-/

public section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- A map `T` is *weakly mixing* for a measure `μ` if it preserves `μ` and the product system
`T × T` is ergodic for `μ × μ`. It is meant for s-finite `μ`: otherwise `μ × μ` is `0` by
convention, and every map that preserves `μ` satisfies the definition. -/
structure WeakMixing (T : X → X) (μ : Measure X) : Prop extends MeasurePreserving T μ μ where
  /-- The square of the system is ergodic. -/
  ergodic_prodMap : Ergodic (Prod.map T T) (μ.prod μ)

/-- **Weak mixing of a map and of its iterates.** A measure-preserving map is weakly mixing exactly
when the action of its iterates is. -/
theorem weakMixing_iff_weakMixingSMul_iterateMulAct (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ WeakMixingSMul (IterateMulAct T) X μ := by
  rw [weakMixingSMul_iterateMulAct_iff hT.measurable]
  exact ⟨fun h ↦ h.ergodic_prodMap, fun h ↦ ⟨hT, h⟩⟩

/-- **Weak mixing implies ergodicity.** A weakly mixing map of an s-finite measure is ergodic. -/
theorem WeakMixing.ergodic [SFinite μ] (h : WeakMixing T μ) : Ergodic T μ := by
  -- If `s` is invariant under `T` then `s × s` is invariant under `T × T`, so `μ(s)² = 0` or
  -- `μ(sᶜ)² ≤ (μ × μ)((s × s)ᶜ) = 0`.
  refine .of_preimage_eq h.toMeasurePreserving fun s hs hinv ↦ ?_
  have hinv₂ : Prod.map T T ⁻¹' s ×ˢ s = s ×ˢ s := by rw [Set.preimage_prod_map_prod, hinv]
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  refine (h.ergodic_prodMap.measure_self_or_compl_eq_zero (hs.prod hs).nullMeasurableSet
    (.of_eq hinv₂)).imp (fun h₀ ↦ ?_) fun h₀ ↦ ?_
  · rwa [Measure.prod_prod, mul_self_eq_zero] at h₀
  · have hsub : sᶜ ×ˢ sᶜ ⊆ (s ×ˢ s)ᶜ := fun _ hp hp' ↦ hp.1 hp'.1
    have h₁ := measure_mono_null hsub h₀
    rwa [Measure.prod_prod, mul_self_eq_zero] at h₁

/-- **Strong mixing implies weak mixing**, on a probability space. -/
theorem IsMixingOfOrder.weakMixing [IsProbabilityMeasure μ] (h : IsMixingOfOrder T μ 1) :
    WeakMixing T μ := by
  obtain ⟨hT, hmix⟩ := isMixingOfOrder_one_iff.1 h
  have := hT.measurable.measurableSMul₂_iterateMulAct
  have : SMulInvariantMeasure (IterateMulAct T) X μ := hT.smulInvariantMeasure_iterateMulAct
  exact (weakMixing_iff_weakMixingSMul_iterateMulAct hT).2 hmix.weakMixingSMul

/-- **Eigenfunctions of a weakly mixing map are constant.** If `μ` is s-finite, `f` is a.e. strongly
measurable and `f ∘ T = c f` almost everywhere, with `‖c‖ = 1`, then `f` is almost everywhere
constant. -/
theorem WeakMixing.exists_ae_eq_const_of_comp_ae_eq_mul [SFinite μ] (h : WeakMixing T μ)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {c : ℂ} (hc : ‖c‖ = 1)
    (heig : f ∘ T =ᵐ[μ] fun x ↦ c * f x) : ∃ a : ℂ, f =ᵐ[μ] Function.const X a := by
  -- `f x * conj (f y)` is invariant under `T × T`, hence constant.
  obtain ⟨b, hb⟩ := h.ergodic_prodMap.ae_eq_const_of_ae_eq_comp_ae
    (g := fun p : X × X ↦ f p.1 * conj (f p.2))
    ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae heig,
        Measure.quasiMeasurePreserving_snd.ae heig] with p h₁ h₂
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd] at h₁ h₂ ⊢
      rw [h₁, h₂, map_mul, mul_mul_mul_comm, Complex.mul_conj', hc]
      simp)
  by_cases h0 : ∀ᵐ x ∂μ, f x = 0
  · exact ⟨0, h0⟩
  -- Fix a point `x` with `f x ≠ 0` for which `f x * conj (f y) = b` for almost every `y`.
  obtain ⟨x, hx, hxb⟩ := ((not_eventually.1 h0).and_eventually
    (Measure.ae_ae_of_ae_prod hb)).exists
  refine ⟨conj (b / f x), hxb.mono fun y hy ↦ ?_⟩
  rw [Function.const_apply, ← show f x * conj (f y) = b from hy, mul_div_cancel_left₀ _ hx,
    Complex.conj_conj]

end TauCeti
