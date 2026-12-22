/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Real.Cardinality
public import TauCeti.ModelTheory.RelationalConfiguration.AnalyticPC
import TauCeti.ModelTheory.RelationalConfiguration.Countability

/-!
# Examples: an invariant analytic class that is not a projective class

Take unary predicates `P_r`, one for each real number `r`. The code on `ℕ` in which every `P_r` is
empty is fixed by every permutation of `ℕ`, so its singleton is an isomorphism-invariant class of
codes, and the singleton is analytic. It is also closed, hence Borel for the product topology,
but is not measurable for the product σ-algebra. A single `L_{ω₁ω}` sentence mentions only
countably many of the `P_r`, so the singleton is not the projective class of any sentence along
`LHom.sumInl : L →ᴸ L.sum W`. The forward direction of the analytic characterization (an invariant
analytic class is a projective class) therefore needs countably many relation symbols.
-/

public section

open FirstOrder FirstOrder.Language TauCeti RelationalConfiguration MeasureTheory TopologicalSpace

namespace TauCeti.AnalyticPCExample

/-- The relational language with one unary predicate `P_r` for each real number `r`. -/
@[expose] def realPredicates : Language where
  Functions _ := Empty
  Relations
    | 1 => ℝ
    | _ => Empty

instance : realPredicates.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- `realPredicates` has no nullary relation symbols. -/
instance : IsEmpty (realPredicates.Relations 0) := inferInstanceAs (IsEmpty Empty)

/-- `realPredicates` has no relation symbols of arity two or more. -/
instance (n : ℕ) : IsEmpty (realPredicates.Relations (n + 2)) := inferInstanceAs (IsEmpty Empty)

/-- The predicates `P_r` are uncountably many. -/
theorem not_countable_relations : ¬ Countable (Σ n, realPredicates.Relations n) := fun _ =>
  Cardinal.not_countable_real (Set.countable_univ_iff.2
    ((show Function.Injective fun r : ℝ => (⟨1, r⟩ : Σ n, realPredicates.Relations n) from
      fun _ _ hrs => eq_of_heq (Sigma.mk.inj_iff.1 hrs).2).countable))

/-- The code on `ℕ` in which every predicate `P_r` is empty. -/
def emptyCode : RelationalConfiguration realPredicates ℕ :=
  RelationalConfiguration.mk fun _ => false

/-- Every atom is false in the empty code. -/
@[simp]
theorem eval_emptyCode (a : Atom realPredicates ℕ) : emptyCode.eval a = false :=
  eval_mk _ a

-- Every permutation of `ℕ` fixes the empty code, so its singleton is isomorphism invariant.
example : IsomorphismInvariant ({emptyCode} : Set (RelationalConfiguration realPredicates ℕ)) := by
  rw [isomorphismInvariant_iff]
  intro c d h hc
  obtain ⟨σ, rfl⟩ := isoSetoid_iff_exists_perm_smul_eq.1 h
  rw [Set.mem_singleton_iff.1 hc, Set.mem_singleton_iff]
  exact RelationalConfiguration.ext fun a => by simp [emptyCode]

-- The singleton of the empty code is analytic: it is the range of a constant map.
example : AnalyticSet ({emptyCode} : Set (RelationalConfiguration realPredicates ℕ)) := by
  rw [← Set.range_const (c := emptyCode) (ι := ℕ → ℕ)]
  exact analyticSet_range_of_polishSpace continuous_const

private theorem not_countable_atoms : ¬ Countable (Atom realPredicates ℕ) := by
  intro h
  have := countable_atom_iff.1 h
  exact not_countable_relations inferInstance

-- The closed singleton is Borel for the topology.
example : MeasurableSet[borel (RelationalConfiguration realPredicates ℕ)]
    ({emptyCode} : Set (RelationalConfiguration realPredicates ℕ)) := by
  let : MeasurableSpace (RelationalConfiguration realPredicates ℕ) := borel _
  have : BorelSpace (RelationalConfiguration realPredicates ℕ) := ⟨rfl⟩
  exact isClosed_singleton.measurableSet

-- With the product σ-algebra, the very same singleton is not measurable.
example : ¬ MeasurableSet ({emptyCode} : Set (RelationalConfiguration realPredicates ℕ)) :=
  fun h => not_countable_atoms ((measurableSet_singleton_iff_countable_atom emptyCode).1 h)

-- Thus the closed, invariant class is also a counterexample to the topological Borel version
-- of López–Escobar for arbitrary languages.
example (φ : realPredicates.Sentenceω) :
    (modelsOf φ : Set (RelationalConfiguration realPredicates ℕ)) ≠ {emptyCode} :=
  fun h => not_countable_atoms ((measurableSet_singleton_iff_countable_atom emptyCode).1
    (h ▸ measurableSet_modelsOf φ))

-- The distinction also precludes metrizability and equality of the two σ-algebras.
example : ¬ MetrizableSpace (RelationalConfiguration realPredicates ℕ) :=
  fun h => not_countable_atoms (metrizableSpace_iff_countable_atom.1 h)

example : (inferInstance : MeasurableSpace (RelationalConfiguration realPredicates ℕ)) <
    borel (RelationalConfiguration realPredicates ℕ) :=
  measurableSpace_lt_borel_iff.2 (not_countable_iff.1 not_countable_atoms)

-- On the empty carrier there are no atoms, even in this uncountable unary vocabulary.
example : BorelSpace (RelationalConfiguration realPredicates Empty) :=
  borelSpace_iff_countable_atom.2 (countable_atom_iff_of_isEmpty.2 inferInstance)

-- It is not the projective class of any sentence, whatever the language `W` of added symbols.
example (W : Language) [W.IsRelational] (ψ : (realPredicates.sum W).Sentenceω) :
    {c : RelationalConfiguration realPredicates ℕ |
        @LHom.PCMem _ _ LHom.sumInl ψ ℕ c.toStructure} ≠ {emptyCode} :=
  LHom.setOf_pcMem_ne_singleton LHom.sumInl LHom.sumInl_injective not_countable_relations ψ
    emptyCode

end TauCeti.AnalyticPCExample
