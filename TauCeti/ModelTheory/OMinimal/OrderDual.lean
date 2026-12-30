/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Basic

/-!
# The order dual of an o-minimal structure

Reversing the order of `R` does not change which subsets of `Rⁿ` are definable in an o-minimal
structure on `R`: the strict order of `Rᵒᵈ` is a permutation of that of `R`, and an open interval
is an open interval for both orders. This gives an o-minimal structure
`TauCeti.OMinimalStructure.orderDual` on `Rᵒᵈ`, through which a statement about right
neighbourhoods, greatest lower bounds or increasing functions yields its mirror image.

## Main results

* `TauCeti.OMinimalStructure.orderDual`: the o-minimal structure on `Rᵒᵈ` with the same definable
  sets.
* `TauCeti.OMinimalStructure.definable_orderDual_iff`: a subset of `(Rᵒᵈ)ⁿ` is definable in the
  dual structure exactly when the corresponding subset of `Rⁿ` is definable.
-/

public section

open OrderDual Set

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] (S : OMinimalStructure R) {n : ℕ}

/-- The o-minimal structure on `Rᵒᵈ` whose definable sets are those of `S`. -/
def orderDual : OMinimalStructure Rᵒᵈ where
  Definable' n s := S.Definable n {x | toDual ∘ x ∈ s}
  isSetAlgebra' n :=
    { empty_mem := S.definable_empty n
      compl_mem := fun _ hs => hs.compl
      union_mem := fun _ _ hs ht => hs.union ht }
  definable_setOf_tail_mem' hs := hs.setOf_tail_mem
  definable_setOf_init_mem' hs := hs.setOf_init_mem
  definable_setOf_eq' n i j := by simp
  definable_setOf_lt' := by simp
  definable_image_tail' {n s} hs := by
    convert hs.image_tail using 1
    ext x
    exact ⟨fun ⟨z, hz, hzx⟩ => ⟨ofDual ∘ z, hz, congrArg (ofDual ∘ ·) hzx⟩,
      fun ⟨z, hz, hzx⟩ => ⟨toDual ∘ z, hz, congrArg (toDual ∘ ·) hzx⟩⟩
  definable_one_iff' {s} := by
    classical
    rw [S.definable_one_iff]
    constructor
    · rintro ⟨F, J, h⟩
      refine ⟨F.map toDual.toEmbedding,
        J.image fun p => (WithTop.toDual p.2, WithBot.toDual p.1), ?_⟩
      ext x
      simpa [Function.comp_def, WithTop.toDual_lt_iff, WithBot.lt_toDual_iff, and_comm] using
        Set.ext_iff.1 h (ofDual ∘ x)
    · rintro ⟨F, J, rfl⟩
      refine ⟨F.map ofDual.toEmbedding,
        J.image fun p => (WithTop.ofDual p.2, WithBot.ofDual p.1), ?_⟩
      ext x
      simp [WithTop.ofDual_lt_iff, WithBot.lt_ofDual_iff, and_comm]

/-- A subset of `(Rᵒᵈ)ⁿ` is definable in the dual structure exactly when the corresponding subset
of `Rⁿ` is definable. -/
@[simp]
theorem definable_orderDual_iff {s : Set (Fin n → Rᵒᵈ)} :
    S.orderDual.Definable n s ↔ S.Definable n {x | toDual ∘ x ∈ s} :=
  S.orderDual.definable_def.trans Iff.rfl

end TauCeti.OMinimalStructure
