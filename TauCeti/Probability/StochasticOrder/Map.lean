/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Probability.StochasticOrder.HazardRate

/-!
# Monotone maps preserve the likelihood ratio order

For a nondecreasing map `φ : ℝ → ℝ` and finite measures `μ, ν` on `ℝ`, the image measures
`μ.map φ` and `ν.map φ` are in the likelihood ratio order when `μ` and `ν` are.

## Main results

* `TauCeti.LikelihoodRatioLE.map`: nondecreasing maps preserve the likelihood ratio order.

## Implementation notes

The preimages `A = φ ⁻¹' s` and `B = φ ⁻¹' t` of sets `s` below `t` need not lie one below the
other: when `φ` is not injective, a fibre of `φ` over a point of `s ∩ t` lies in both. The proof
splits them into `A \ B`, `A ∩ B` and `B \ A`; each of these three sets lies below each later
one, and three instances of the order on `μ, ν` add up to the claim.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007: Theorem 1.C.8, p. 46.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Nondecreasing maps preserve the likelihood ratio order. -/
theorem LikelihoodRatioLE.map (h : LikelihoodRatioLE μ ν) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    LikelihoodRatioLE (μ.map φ) (ν.map φ) := by
  have hm : Measurable φ := hφ.measurable
  rw [likelihoodRatioLE_iff_measure_mul_le] at h ⊢
  intro s t hs ht hst
  rw [Measure.map_apply hm hs, Measure.map_apply hm ht, Measure.map_apply hm hs,
    Measure.map_apply hm ht]
  have hA : MeasurableSet (φ ⁻¹' s) := hm hs
  have hB : MeasurableSet (φ ⁻¹' t) := hm ht
  -- A point of `A` strictly above a point of `B` lies in `B`, and the lower point lies in `A`.
  have below : ∀ x ∈ φ ⁻¹' s, ∀ y ∈ φ ⁻¹' t, (x ∉ φ ⁻¹' t ∨ y ∉ φ ⁻¹' s) → x ≤ y := by
    intro x hx y hy hxy
    by_contra! hyx
    have heq : φ x = φ y := le_antisymm (hst _ hx _ hy) (hφ hyx.le)
    rcases hxy with hxy | hxy
    · exact hxy (show φ x ∈ t from heq ▸ hy)
    · exact hxy (show φ y ∈ s from heq ▸ hx)
  have h₁ := h _ _ (hA.diff hB) (hA.inter hB)
    fun x hx y hy ↦ below x hx.1 y hy.2 (Or.inl hx.2)
  have h₂ := h _ _ (hA.diff hB) (hB.diff hA)
    fun x hx y hy ↦ below x hx.1 y hy.1 (Or.inl hx.2)
  have h₃ := h _ _ (hA.inter hB) (hB.diff hA)
    fun x hx y hy ↦ below x hx.1 y hy.1 (Or.inr hy.2)
  rw [← measure_sdiff_add_inter (μ := μ) (φ ⁻¹' s) hB,
    ← measure_sdiff_add_inter (μ := μ) (φ ⁻¹' t) hA,
    ← measure_sdiff_add_inter (μ := ν) (φ ⁻¹' s) hB,
    ← measure_sdiff_add_inter (μ := ν) (φ ⁻¹' t) hA, inter_comm (φ ⁻¹' t)]
  calc (μ (φ ⁻¹' t \ φ ⁻¹' s) + μ (φ ⁻¹' s ∩ φ ⁻¹' t)) *
        (ν (φ ⁻¹' s \ φ ⁻¹' t) + ν (φ ⁻¹' s ∩ φ ⁻¹' t))
      = μ (φ ⁻¹' t \ φ ⁻¹' s) * ν (φ ⁻¹' s \ φ ⁻¹' t) +
          μ (φ ⁻¹' t \ φ ⁻¹' s) * ν (φ ⁻¹' s ∩ φ ⁻¹' t) +
          μ (φ ⁻¹' s ∩ φ ⁻¹' t) * ν (φ ⁻¹' s \ φ ⁻¹' t) +
          μ (φ ⁻¹' s ∩ φ ⁻¹' t) * ν (φ ⁻¹' s ∩ φ ⁻¹' t) := by ring
    _ ≤ μ (φ ⁻¹' s \ φ ⁻¹' t) * ν (φ ⁻¹' t \ φ ⁻¹' s) +
          μ (φ ⁻¹' s ∩ φ ⁻¹' t) * ν (φ ⁻¹' t \ φ ⁻¹' s) +
          μ (φ ⁻¹' s \ φ ⁻¹' t) * ν (φ ⁻¹' s ∩ φ ⁻¹' t) +
          μ (φ ⁻¹' s ∩ φ ⁻¹' t) * ν (φ ⁻¹' s ∩ φ ⁻¹' t) :=
      add_le_add (add_le_add (add_le_add h₂ h₃) h₁) le_rfl
    _ = (μ (φ ⁻¹' s \ φ ⁻¹' t) + μ (φ ⁻¹' s ∩ φ ⁻¹' t)) *
        (ν (φ ⁻¹' t \ φ ⁻¹' s) + ν (φ ⁻¹' s ∩ φ ⁻¹' t)) := by ring

end TauCeti
