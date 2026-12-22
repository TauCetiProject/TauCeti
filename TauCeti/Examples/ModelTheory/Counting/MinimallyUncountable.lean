/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Counting.EquivalenceRelation
public import TauCeti.ModelTheory.Counting.MinimallyUncountable
public import TauCeti.ModelTheory.RelationalConfiguration.WellOrder
public import TauCeti.SetTheory.Ordinal.Type

/-!
# Classes that are not minimally uncountable

A set `K` of codes is minimally uncountable (`TauCeti.MinimallyUncountableOn`) when it meets
uncountably many isomorphism classes and every `L_{ω₁ω}` sentence cuts it into two sides, one of
which meets only countably many classes. This file checks minimal uncountability on two classes
of codes on a countably infinite carrier that meet uncountably many isomorphism classes, and
checks scatteredness and concentration at back-and-forth levels only on the second of them, the
models of `TauCeti.equivalenceRelationSentence`.

**Coded well-orders.** For a binary relation symbol `lt`, the first-order sentence
`lastElementSentence lt` says that some element is not `lt`-below any element. A coded well-order
satisfies it exactly when its order type is a successor ordinal
(`mem_modelsOf_lastElementSentence_iff_type_mem_range_succ`). Every order type in `[ω, ω₁)` is
coded (`TauCeti.RelationalConfiguration.exists_mem_wellOrderClass_type_eq`), and isomorphic codes
have equal order types. The successors `γ + 1` and the limits `ω * γ`, for `ω ≤ γ < ω₁`, are
uncountably many distinct order types, so the sentence leaves uncountably many isomorphism classes
of coded well-orders on each side, and the coded well-orders are not minimally uncountable
(`not_minimallyUncountableOn_wellOrderClass`), in every relational language. The coded well-orders
are not a measurable set of codes
(`TauCeti.RelationalConfiguration.not_measurableSet_wellOrderClass`), so they are not the models of
a sentence, and the characterizations of minimal uncountability for Borel classes do not apply to
them.

**Equivalence relations.** The models on `ℕ` of `TauCeti.equivalenceRelationSentence` carry a
Cantor family of pairwise non-isomorphic codes
(`TauCeti.hasCantorAntichainOn_modelsOf_equivalenceRelationSentence`). So they are not thin, hence
not back-and-forth scattered (`TauCeti.bfScattered_modelsOf_iff_isThinOnNatModels`) and not
concentrated at back-and-forth levels (`TauCeti.ConcentratedAtBFLevels.bfScattered`), and the
sentence is not minimally uncountable, since minimally uncountable sentences are thin
(`TauCeti.MinimallyUncountable.isThinOnNatModels`).

## Main definitions

All declarations are in the namespace `TauCeti.MinimallyUncountableExamples`.

* `lastElementSentence`: the sentence saying that some element is not `lt`-below any element.

## Main results

* `not_countable_image_wellOrderClass_inter_modelsOf` and
  `not_countable_image_wellOrderClass_sdiff_modelsOf`: the coded well-orders with, respectively
  without, a last element meet uncountably many isomorphism classes.
* `not_minimallyUncountableOn_wellOrderClass`: the coded well-orders are not minimally uncountable.
* `not_bfScattered_modelsOf_equivalenceRelationSentence`,
  `not_concentratedAtBFLevels_modelsOf_equivalenceRelationSentence` and
  `not_minimallyUncountable_equivalenceRelationSentence`: the models on `ℕ` of the sentence of
  equivalence relations are not scattered, not concentrated, and not minimally uncountable.

## References

* Antonio Montalbán, *Computable Structure Theory: Beyond the Arithmetic*, Cambridge University
  Press, 2021, Part 2, Chapter XII, §XII.2 (minimally unbounded sentences).
-/

public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language Order Ordinal Set

namespace TauCeti.MinimallyUncountableExamples

open RelationalConfiguration

/-! ### Coded well-orders -/

section WellOrder

variable {L : Language.{u, v}} {V : Type w} {lt : L.Relations 2}

/-- For a binary relation symbol `lt`, the first-order sentence saying that some element is not
`lt`-below any element. For a strict linear order (e.g. a coded well-order), this says that there
is a last element. -/
def lastElementSentence (lt : L.Relations 2) : L.Sentenceω :=
  (∃' ∀' ∼(lt.boundedFormula₂ &0 &1)).toInf

/-- A structure satisfies `lastElementSentence lt` exactly when some element is not `lt`-below any
element. -/
@[simp]
theorem realize_lastElementSentence_iff {M : Type*} [L.Structure M] :
    SentenceInf.Realize (lastElementSentence lt) M ↔
      ∃ x : M, ∀ y, ¬ Structure.RelMap lt ![x, y] := by
  simp [lastElementSentence, Fin.snoc]

variable [L.IsRelational]

/-- A configuration satisfies `lastElementSentence lt` exactly when some element is not
`codeRel lt`-below any element. -/
theorem mem_modelsOf_lastElementSentence {c : RelationalConfiguration L V} :
    c ∈ modelsOf (lastElementSentence lt) ↔ ∃ x, ∀ y, ¬ codeRel lt c x y := by
  simp only [mem_modelsOf, realize_lastElementSentence_iff, relMap_toStructure_iff_codeRel]

/-- A coded well-order satisfies `lastElementSentence lt` exactly when its order type is a
successor ordinal. -/
theorem mem_modelsOf_lastElementSentence_iff_type_mem_range_succ
    {c : RelationalConfiguration L V} (hc : c ∈ wellOrderClass lt) :
    c ∈ modelsOf (lastElementSentence lt) ↔
      @Ordinal.type V (codeRel lt c) (mem_wellOrderClass.1 hc) ∈ range succ := by
  have := mem_wellOrderClass.1 hc
  rw [mem_modelsOf_lastElementSentence, type_mem_range_succ_iff]

variable [Countable V] [Infinite V]

/-- **Coded well-orders with a last element.** On a countably infinite carrier, the coded
well-orders satisfying `lastElementSentence lt` meet uncountably many isomorphism classes: those of
the successor order types `γ + 1` for `ω ≤ γ < ω₁`. -/
theorem not_countable_image_wellOrderClass_inter_modelsOf :
    ¬ (Quotient.mk (isoSetoid L V) ''
      (wellOrderClass lt ∩ modelsOf (lastElementSentence lt))).Countable := by
  refine not_countable_image_mk_of_forall_exists_type_eq inter_subset_left
    (fun h => omega0_lt_omega_one.not_ge <| countable_Ico_omega_one_iff.1 <|
      countable_of_injective_of_countable_image succ_injective.injOn h) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨c, hc, hct⟩ := exists_mem_wellOrderClass_type_eq (V := V) lt
    (hγ.1.trans (le_succ γ)) ((isSuccLimit_omega 1).succ_lt hγ.2)
  exact ⟨c, ⟨hc, (mem_modelsOf_lastElementSentence_iff_type_mem_range_succ hc).2
    ⟨γ, hct.symm⟩⟩, hct⟩

/-- **Coded well-orders without a last element.** On a countably infinite carrier, the coded
well-orders not satisfying `lastElementSentence lt` meet uncountably many isomorphism classes:
those of the limit order types `ω * γ` for `ω ≤ γ < ω₁`. -/
theorem not_countable_image_wellOrderClass_sdiff_modelsOf :
    ¬ (Quotient.mk (isoSetoid L V) ''
      (wellOrderClass lt \ modelsOf (lastElementSentence lt))).Countable := by
  refine not_countable_image_mk_of_forall_exists_type_eq sdiff_subset
    (fun h => omega0_lt_omega_one.not_ge <| countable_Ico_omega_one_iff.1 <|
      countable_of_injective_of_countable_image
        (fun β _ γ _ h => mul_left_cancel₀ omega0_ne_zero h) h) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ0 : 0 < γ := omega0_pos.trans_le hγ.1
  obtain ⟨c, hc, hct⟩ := exists_mem_wellOrderClass_type_eq (V := V) lt
    (le_mul_left ω hγ0) (isPrincipal_mul_omega 1 omega0_lt_omega_one hγ.2)
  refine ⟨c, ⟨hc, fun hlast => ?_⟩, hct⟩
  obtain ⟨δ, hδ⟩ := (mem_modelsOf_lastElementSentence_iff_type_mem_range_succ hc).1 hlast
  exact not_isSuccLimit_succ δ (hδ.trans hct ▸ isSuccLimit_mul_left isSuccLimit_omega0 hγ0)

/-- On a countably infinite carrier, the coded well-orders meet uncountably many isomorphism
classes. -/
theorem not_countable_image_wellOrderClass :
    ¬ (Quotient.mk (isoSetoid L V) '' wellOrderClass lt).Countable :=
  fun h => not_countable_image_wellOrderClass_inter_modelsOf
    (h.mono (image_mono inter_subset_left))

/-- **The coded well-orders are not minimally uncountable.** On a countably infinite carrier, in
any relational language, the sentence `lastElementSentence lt` leaves uncountably many isomorphism
classes of coded well-orders on each side. -/
theorem not_minimallyUncountableOn_wellOrderClass :
    ¬ MinimallyUncountableOn (wellOrderClass (V := V) lt) := fun h =>
  (h.countable_inter_or_sdiff (lastElementSentence lt)).elim
    not_countable_image_wellOrderClass_inter_modelsOf
    not_countable_image_wellOrderClass_sdiff_modelsOf

end WellOrder

/-! ### Equivalence relations -/

/-- The models on `ℕ` of the sentence of equivalence relations are not thin: they carry a Cantor
family of pairwise non-isomorphic codes. -/
theorem not_isThinOnNatModels_equivalenceRelationSentence :
    ¬ IsThinOnNatModels equivalenceRelationSentence :=
  isThinOnNatModels_iff_not_hasCantorAntichainOn.not_left.2
    hasCantorAntichainOn_modelsOf_equivalenceRelationSentence

/-- The models on `ℕ` of the sentence of equivalence relations are not back-and-forth
scattered. -/
theorem not_bfScattered_modelsOf_equivalenceRelationSentence :
    ¬ BFScattered (modelsOf (V := ℕ) equivalenceRelationSentence) :=
  bfScattered_modelsOf_iff_isThinOnNatModels.not.2
    not_isThinOnNatModels_equivalenceRelationSentence

/-- The models on `ℕ` of the sentence of equivalence relations are not concentrated at
back-and-forth levels. -/
theorem not_concentratedAtBFLevels_modelsOf_equivalenceRelationSentence :
    ¬ ConcentratedAtBFLevels (modelsOf (V := ℕ) equivalenceRelationSentence) :=
  fun h => not_bfScattered_modelsOf_equivalenceRelationSentence h.bfScattered

/-- The sentence of equivalence relations is not minimally uncountable: minimally uncountable
sentences are thin. -/
theorem not_minimallyUncountable_equivalenceRelationSentence :
    ¬ MinimallyUncountable equivalenceRelationSentence :=
  fun h => not_isThinOnNatModels_equivalenceRelationSentence h.isThinOnNatModels

end TauCeti.MinimallyUncountableExamples
