/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import TauCeti.ModelTheory.RelationalConfiguration.BorelIsomorphism
public import TauCeti.ModelTheory.Scott.Unary

/-!
# Examples: Borel isomorphism needs countably many relation symbols

Take a unary predicate `P_r` for every real `r` and the carrier `ℕ`. Every structure in this
language has Scott height at most `ω`, so on `ℕ` isomorphism is back-and-forth equivalence at the
countable level `ω`. Yet isomorphism is not Borel, as there are uncountably many relation symbols.
So the characterisation `TauCeti.RelationalConfiguration.measurableSet_iso_inter_iff_exists_bfLevel`
of Borel isomorphism by one countable level fails without its countability hypothesis.

With a binary relation symbol `R_r` for every real `r` instead, the configurations on `ℕ` whose
decoded structure has internal stabilization ordinal `0` do not form a Borel set, so the Borel
strata `TauCeti.RelationalConfiguration.measurableSet_setOf_selfStabilizationOrdinal_le` need the
countability hypothesis too.
-/

public section

open FirstOrder FirstOrder.Language TauCeti RelationalConfiguration Set
open scoped Ordinal

namespace TauCeti.Examples.BorelIsomorphism

/-- The relation symbols of the language with one unary predicate for each real number. -/
inductive RealPredicateRel : ℕ → Type
  | pred : ℝ → RealPredicateRel 1

/-- The relational language with one unary predicate `P_r` for each real number `r`. -/
def realPredicateLanguage : Language := ⟨fun _ => Empty, RealPredicateRel⟩
  deriving IsRelational

instance (n : ℕ) : IsEmpty (realPredicateLanguage.Relations (n + 2)) :=
  ⟨by rintro ⟨⟩⟩

instance : Uncountable (Σ n, realPredicateLanguage.Relations n) :=
  (show Function.Injective fun r : ℝ =>
      (⟨1, RealPredicateRel.pred r⟩ : Σ n, realPredicateLanguage.Relations n) from
    fun _ _ h => by cases h; rfl).uncountable

/-- The relation symbols of the language with one binary relation for each real number. -/
inductive RealRelationRel : ℕ → Type
  | rel : ℝ → RealRelationRel 2

/-- The relational language with one binary relation symbol `R_r` for each real number `r`. -/
def realRelationLanguage : Language := ⟨fun _ => Empty, RealRelationRel⟩
  deriving IsRelational

instance : Uncountable (Σ n, realRelationLanguage.Relations (n + 2)) :=
  (show Function.Injective fun r : ℝ =>
      (⟨0, RealRelationRel.rel r⟩ : Σ n, realRelationLanguage.Relations (n + 2)) from
    fun _ _ h => by cases h; rfl).uncountable

-- Isomorphism of configurations of uncountably many unary predicates is back-and-forth
-- equivalence at level `ω`, whatever the configurations.
example (c d : RelationalConfiguration realPredicateLanguage ℕ) :
    isoSetoid realPredicateLanguage ℕ c d ↔
      bfEquivSetoid realPredicateLanguage ℕ (ω : Ordinal.{0}) c d :=
  isoSetoid_iff_bfEquivSetoid_of_scottHeight_le
    (@scottHeight_le_omega0_of_unary realPredicateLanguage _ _ ℕ c.toStructure)

-- But it is not Borel: the characterisation by one countable level fails for `K = univ`.
example :
    ¬ (MeasurableSet
          ({p : RelationalConfiguration realPredicateLanguage ℕ ×
              RelationalConfiguration realPredicateLanguage ℕ |
            isoSetoid realPredicateLanguage ℕ p.1 p.2} ∩ univ ×ˢ univ) ↔
        ∃ β : Ordinal.{0}, β < Ordinal.omega 1 ∧
          {p : RelationalConfiguration realPredicateLanguage ℕ ×
              RelationalConfiguration realPredicateLanguage ℕ |
            isoSetoid realPredicateLanguage ℕ p.1 p.2} ∩ univ ×ˢ univ =
            {p | bfEquivSetoid realPredicateLanguage ℕ β p.1 p.2} ∩ univ ×ˢ univ) := by
  simp only [univ_prod_univ, inter_univ]
  refine fun h => not_measurableSet_setOf_isoSetoid (h.2 ⟨ω, Ordinal.omega0_lt_omega_one, ?_⟩)
  ext p
  exact isoSetoid_iff_bfEquivSetoid_of_scottHeight_le
    (@scottHeight_le_omega0_of_unary realPredicateLanguage _ _ ℕ p.1.toStructure)

-- With uncountably many binary relation symbols the stratum at `0` is not Borel.
example :
    ¬ MeasurableSet {c : RelationalConfiguration realRelationLanguage ℕ |
      @selfStabilizationOrdinal realRelationLanguage _ ℕ c.toStructure ≤ 0} :=
  not_measurableSet_setOf_selfStabilizationOrdinal_le_zero

end TauCeti.Examples.BorelIsomorphism
