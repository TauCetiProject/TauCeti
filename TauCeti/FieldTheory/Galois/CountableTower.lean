/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Order.PartialSups
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Cofinal towers of finite Galois subextensions

Cofinality lets us compute colimits over the directed system of finite subextensions
using a single increasing sequence. Every finite intermediate field lies in a level,
even if the intermediate field is not normal.

* `TauCeti.FiniteGaloisIntermediateField.exists_monotone_cofinal_of_adjoin_eq_top`
  constructs such a tower from a sequence of generators of a Galois extension.
* `TauCeti.FiniteGaloisIntermediateField.exists_monotone_cofinal_of_countable`
  specializes this construction to a countable extension field.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §10.
* `FiniteGaloisIntermediateField.adjoin`, `partialSups` and
  `IntermediateField.exists_le_of_le_iSup_of_directed`.
-/

public section

open FiniteGaloisIntermediateField

namespace TauCeti.FiniteGaloisIntermediateField

variable (F K : Type*) [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- A sequence generating a Galois extension gives an increasing sequence of finite Galois
subextensions covering the extension and cofinal among all finite intermediate fields. -/
theorem exists_monotone_cofinal_of_adjoin_eq_top (e : ℕ → K)
    (he : IntermediateField.adjoin F (Set.range e) = ⊤) :
    ∃ L : ℕ →o FiniteGaloisIntermediateField F K,
      (∀ x : K, ∃ n, x ∈ (L n).toIntermediateField) ∧
      ∀ E : IntermediateField F K, FiniteDimensional F E → ∃ n, E ≤ (L n).toIntermediateField := by
  let A := fun n ↦ adjoin F {e n}
  let S := fun n ↦ (partialSups A n).toIntermediateField
  have hS : Monotone S := fun _ _ h ↦ (le_iff _ _).mp ((partialSups A).monotone h)
  have dir := hS.directed_le
  have cover : (⊤ : IntermediateField F K) ≤ ⨆ n, S n := by
    rw [← he, IntermediateField.adjoin_le_iff]
    rintro _ ⟨n, rfl⟩
    exact (IntermediateField.mem_iSup_of_directed dir).mpr
      ⟨n, adjoin_simple_le_iff.mp (le_partialSups A n)⟩
  refine ⟨partialSups A, fun x ↦ (IntermediateField.mem_iSup_of_directed dir).mp
    (cover (IntermediateField.mem_top (x := x))), ?_⟩
  intro E hE
  exact IntermediateField.exists_le_of_le_iSup_of_directed dir (F := E) (le_top.trans cover)

/-- A countable Galois extension is exhausted by an increasing sequence of finite Galois
subextensions cofinal among all finite intermediate fields. -/
theorem exists_monotone_cofinal_of_countable [Countable K] :
    ∃ L : ℕ →o FiniteGaloisIntermediateField F K,
      (∀ x : K, ∃ n, x ∈ (L n).toIntermediateField) ∧
      ∀ E : IntermediateField F K, FiniteDimensional F E → ∃ n, E ≤ (L n).toIntermediateField := by
  obtain ⟨e, he⟩ := exists_surjective_nat K
  exact exists_monotone_cofinal_of_adjoin_eq_top F K e (by
    rw [Set.range_eq_univ.mpr he, IntermediateField.adjoin_univ])

end TauCeti.FiniteGaloisIntermediateField
