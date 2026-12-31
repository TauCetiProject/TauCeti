/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Constructions.Pi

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

The product space also carries independent copies: replacing one member of an independent family on
the first factor by a variable on the second factor with the same law does not change the joint law.

## Main results

* `ProbabilityTheory.iIndepFun.sumElim_prod`: the family `Sum.elim` of an independent family on
  the first factor and an independent family on the second factor is independent for the product
  measure.
* `ProbabilityTheory.iIndepFun.identDistrib_update_prod`: resampling one member of an independent
  family preserves the joint law.
-/

public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

namespace iIndepFun

/-- **Resampling one member of an independent family.** Let `X` be a finite independent family on
a probability space `Ω` and `Y` a variable on a probability space `Ω'` with the law of the member
`X i`. On `Ω × Ω'` with the product measure, replacing `X i` of the first coordinate by `Y` of the
second coordinate does not change the joint law of the family. -/
theorem identDistrib_update_prod {Ω Ω' ι : Type*} {β : ι → Type*} [Finite ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {P' : Measure Ω'} {X : ∀ i, Ω → β i}
    (h : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {i : ι} {Y : Ω' → β i}
    (hY : IdentDistrib (X i) Y P P') :
    IdentDistrib (fun (z : Ω × Ω') j => X j z.1)
      (fun z => Function.update (fun j => X j z.1) i (Y z.2)) (P.prod P') (P.prod P') := by
  have := h.isProbabilityMeasure
  have := Fintype.ofFinite ι
  have hprob (j : ι) : IsProbabilityMeasure (P.map (X j)) :=
    (Measure.isProbabilityMeasure_map_iff (hX j)).2 ‹_›
  -- `Y` has the law of `X i`, so its source is a probability space too
  have : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable_snd).1 (hY.map_eq ▸ hprob i)
  have hpi : HasLaw (fun ω j => X j ω) (Measure.pi fun j => P.map (X j)) P :=
    h.hasLaw_pi fun j => ⟨hX j, rfl⟩
  have hpair : HasLaw (Prod.map (fun ω j => X j ω) Y)
      ((Measure.pi fun j => P.map (X j)).prod (P.map (X i))) (P.prod P') :=
    ⟨hpi.aemeasurable.prodMap hY.aemeasurable_snd, by
      rw [← hpi.map_eq, hY.map_eq,
        Measure.map_prod_map_of_aemeasurable _ _ hpi.aemeasurable hY.aemeasurable_snd]⟩
  exact (hpi.comp measurePreserving_fst.hasLaw).identDistrib
    ((TauCeti.measurePreserving_update_prod_pi (fun j => P.map (X j)) i).hasLaw.comp hpair)

variable {Ω Ω' ι κ E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mE : MeasurableSpace E} {P : Measure Ω} {P' : Measure Ω'} {X : ι → Ω → E} {Y : κ → Ω' → E}

/-- An independent family `X` on a probability space `Ω` and an independent family `Y` on a
probability space `Ω'` give one independent family on `Ω × Ω'` with the product measure, indexed
by the disjoint union of the two index types: the member at `Sum.inl i` is `X i` of the first
coordinate, and the member at `Sum.inr j` is `Y j` of the second coordinate. -/
theorem sumElim_prod (hX : iIndepFun X P) (hY : iIndepFun Y P') :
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
      Finset.mem_toRight, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  have hleft (i : ι) : (fun ω : Ω × Ω' => X i ω.1) ⁻¹' A (.inl i) =
      (X i ⁻¹' A (.inl i)) ×ˢ Set.univ :=
    (Set.prod_univ (s := X i ⁻¹' A (.inl i))).symm
  have hright (j : κ) : (fun ω : Ω × Ω' => Y j ω.2) ⁻¹' A (.inr j) =
      Set.univ ×ˢ (Y j ⁻¹' A (.inr j)) :=
    (Set.univ_prod (t := Y j ⁻¹' A (.inr j))).symm
  rw [hrect, Measure.prod_prod,
    hX.measure_inter_preimage_eq_mul S.toLeft fun i hi => hA _ (Finset.mem_toLeft.1 hi),
    hY.measure_inter_preimage_eq_mul S.toRight fun j hj => hA _ (Finset.mem_toRight.1 hj),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Sum.elim_inr, hleft, hright, Measure.prod_prod, measure_univ, mul_one,
    one_mul]

end iIndepFun

end ProbabilityTheory
