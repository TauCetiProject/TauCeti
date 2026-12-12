/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic

/-!
# Independent families on a product of two probability spaces

Mathlib's `ProbabilityTheory.indepFun_prod` says that a random variable read off the first factor
of a product of two probability spaces is independent of one read off the second factor. This file
gives the corresponding statement for families: an independent family on the first factor and an
independent family on the second factor form together, on the product space, one independent
family indexed by the disjoint union of the two index types. No measurability of the random
variables is needed.

This is how a model built from several independent sources of noise, each realized on its own
probability space, is seen to be driven by one independent family on the product space.

## Main results

* `TauCeti.Probability.iIndepFun_sumElim_prod`: the family `Sum.elim` of an independent family on
  the first factor and an independent family on the second factor is independent for the product
  measure.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω Ω' ι κ E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mE : MeasurableSpace E} {P : Measure Ω} {P' : Measure Ω'} {X : ι → Ω → E} {Y : κ → Ω' → E}

/-- An independent family `X` on a probability space `Ω` and an independent family `Y` on a
probability space `Ω'` give one independent family on `Ω × Ω'` with the product measure, indexed
by the disjoint union of the two index types: the member at `Sum.inl i` is `X i` of the first
coordinate, and the member at `Sum.inr j` is `Y j` of the second coordinate. -/
theorem iIndepFun_sumElim_prod (hX : iIndepFun X P) (hY : iIndepFun Y P') :
    iIndepFun (Sum.elim (fun i (ω : Ω × Ω') => X i ω.1) (fun j ω => Y j ω.2)) (P.prod P') := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  -- The event is a rectangle: the left indices constrain the first coordinate only, and the right
  -- indices the second coordinate only.
  have hrect : ⋂ s ∈ S, Sum.elim (fun i (ω : Ω × Ω') => X i ω.1) (fun j ω => Y j ω.2) s ⁻¹' A s =
      (⋂ i ∈ S.toLeft, X i ⁻¹' A (.inl i)) ×ˢ (⋂ j ∈ S.toRight, Y j ⁻¹' A (.inr j)) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Finset.mem_toLeft,
      Finset.mem_toRight]
    refine ⟨fun h => ⟨fun i hi => h (.inl i) hi, fun j hj => h (.inr j) hj⟩, ?_⟩
    rintro ⟨h₁, h₂⟩ (i | j) hs
    exacts [h₁ i hs, h₂ j hs]
  have hleft (i : ι) : (fun ω : Ω × Ω' => X i ω.1) ⁻¹' A (.inl i) =
      (X i ⁻¹' A (.inl i)) ×ˢ Set.univ := by
    ext ω
    simp
  have hright (j : κ) : (fun ω : Ω × Ω' => Y j ω.2) ⁻¹' A (.inr j) =
      Set.univ ×ˢ (Y j ⁻¹' A (.inr j)) := by
    ext ω
    simp
  rw [hrect, Measure.prod_prod,
    hX.measure_inter_preimage_eq_mul S.toLeft fun i hi => hA _ (Finset.mem_toLeft.1 hi),
    hY.measure_inter_preimage_eq_mul S.toRight fun j hj => hA _ (Finset.mem_toRight.1 hj),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Sum.elim_inr, hleft, hright, Measure.prod_prod, measure_univ, mul_one,
    one_mul]

end TauCeti.Probability
