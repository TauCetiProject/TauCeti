/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Counting.EquivalenceRelation
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Few classes below a limit level do not bound the classes at the limit

Back-and-forth equivalence at a limit depth `λ` is equivalence at every depth below `λ`, so a
class at depth `λ` is a coherent choice of one class at each smaller depth. Countably many classes
at every depth below `λ` therefore do not bound the classes at `λ`, since a countable product of
countable sets can have the size of the continuum. This file checks this on the models on `ℕ` of
`TauCeti.equivalenceRelationSentence`, in the language of graphs.

The language of graphs has a single relation symbol, so at every finite depth the codes on `ℕ`
fall into finitely many back-and-forth classes
(`TauCeti.RelationalConfiguration.finite_quotient_bfEquivSetoid_natCast`), and so do the models of
the sentence (`finite_quotient_comap_bfEquivSetoid_natCast`). But the Cantor family
`TauCeti.equivalenceRelationCantorFamily` of models is injective up to equivalence at depth `ω`
(`TauCeti.bfEquivSetoid_omega0_equivalenceRelationCantorFamily_iff`): a class with exactly
`k + 2` elements is seen at depth `k + 3`. So the models meet continuum many classes at depth `ω`
(`mk_quotient_comap_bfEquivSetoid_omega0`).

In the level-by-level smallness conditions `TauCeti.BFSmall`, depth `0` and the successor steps are
controlled by counting, and the limit depths by isolation (`Setoid.IsolatedBy`): every point must
be pinned, up to equivalence at the limit depth, by its class at some smaller depth. Isolation
fails here at depth `ω` (`not_isolatedBy_comap_bfEquivSetoid_omega0`), and it is exactly the
hypothesis that closes the gap between the finite depths and the limit.

## Main results

All in the namespace `TauCeti.LimitLevelExamples`, for the models on `ℕ` of
`TauCeti.equivalenceRelationSentence`:

* `finite_quotient_comap_bfEquivSetoid_natCast`: finitely many classes at every finite depth.
* `mk_quotient_comap_bfEquivSetoid_omega0`: continuum many classes at depth `ω`.
* `not_isolatedBy_comap_bfEquivSetoid_omega0`: depth `ω` is not isolated by the finite depths.
-/

public section

open FirstOrder FirstOrder.Language Cardinal Ordinal Set

namespace TauCeti.LimitLevelExamples

open RelationalConfiguration

/-- At every finite depth, the models on `ℕ` of `equivalenceRelationSentence` fall into finitely
many back-and-forth classes. -/
theorem finite_quotient_comap_bfEquivSetoid_natCast (k : ℕ) :
    Finite (Quotient ((bfEquivSetoid Language.graph ℕ (k : Ordinal.{0})).comap
      (Subtype.val : modelsOf (V := ℕ) equivalenceRelationSentence → _))) := by
  have : Finite (Quotient (bfEquivSetoid Language.graph ℕ (k : Ordinal.{0}))) :=
    finite_quotient_bfEquivSetoid_natCast k
  refine Finite.of_injective (Quotient.map' Subtype.val fun _ _ h => h) fun q₁ q₂ hq => ?_
  induction q₁ using Quotient.inductionOn
  induction q₂ using Quotient.inductionOn
  exact Quotient.sound (Quotient.exact (s := bfEquivSetoid Language.graph ℕ (k : Ordinal.{0})) hq)

/-- The models on `ℕ` of `equivalenceRelationSentence` meet continuum many back-and-forth classes
at depth `ω`. -/
theorem mk_quotient_comap_bfEquivSetoid_omega0 :
    #(Quotient ((bfEquivSetoid Language.graph ℕ Ordinal.omega0.{0}).comap
      (Subtype.val : modelsOf (V := ℕ) equivalenceRelationSentence → _))) = 𝔠 := by
  refine le_antisymm (mk_quotient_le.trans ((mk_subtype_le _).trans
    (RelationalConfiguration.mk_le_continuum Language.graph ℕ))) ?_
  -- The Cantor family is injective up to equivalence at depth `ω`.
  let f (z : ℕ → Bool) : Quotient ((bfEquivSetoid Language.graph ℕ Ordinal.omega0.{0}).comap
      (Subtype.val : modelsOf (V := ℕ) equivalenceRelationSentence → _)) :=
    Quotient.mk _ ⟨_, equivalenceRelationCantorFamily_mem_modelsOf z⟩
  have hf : Function.Injective f := fun _ _ h =>
    bfEquivSetoid_omega0_equivalenceRelationCantorFamily_iff.mp (Quotient.exact h :)
  simpa using mk_le_of_injective hf

/-- On the models on `ℕ` of `equivalenceRelationSentence`, back-and-forth equivalence at depth
`ω` is not isolated by the finite depths: countably many relations with finitely many classes
each would isolate only countably many classes. -/
theorem not_isolatedBy_comap_bfEquivSetoid_omega0 :
    ¬ ((bfEquivSetoid Language.graph ℕ Ordinal.omega0.{0}).comap
        (Subtype.val : modelsOf (V := ℕ) equivalenceRelationSentence → _)).IsolatedBy
      fun β : Iio Ordinal.omega0.{0} => (bfEquivSetoid Language.graph ℕ β.val).comap
        (Subtype.val : modelsOf (V := ℕ) equivalenceRelationSentence → _) := by
  intro h
  have : Countable (Iio Ordinal.omega0.{0}) :=
    (countable_Iio_of_lt_omega_one omega0_lt_omega_one).to_subtype
  have (β : Iio Ordinal.omega0.{0}) : Countable (Quotient
      ((bfEquivSetoid Language.graph ℕ β.val).comap
        (Subtype.val : modelsOf (V := ℕ) equivalenceRelationSentence → _))) := by
    obtain ⟨k, hk⟩ := lt_omega0.mp β.property
    rw [hk]
    have := finite_quotient_comap_bfEquivSetoid_natCast k
    infer_instance
  have hc := mk_le_aleph0_iff.mpr h.countable_quotient
  rw [mk_quotient_comap_bfEquivSetoid_omega0] at hc
  exact aleph0_lt_continuum.not_ge hc

end TauCeti.LimitLevelExamples
