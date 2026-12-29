/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Order.PartialSups

/-!
# Finite Galois towers in countable Galois extensions

`FiniteGaloisIntermediateField.exists_monotone_cofinal_of_countable` enumerates the extension
and takes successive composita of the Galois closures of the individual elements.
A primitive element places each finite subextension in a single level.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §10.
* Mathlib's `FiniteGaloisIntermediateField.adjoin`, `partialSups` and
  `Field.exists_primitive_element`.
-/

public section

namespace FiniteGaloisIntermediateField

/-- A countable Galois extension is exhausted by an increasing sequence of finite Galois
subextensions. Every finite intermediate field, even one that is not normal, lies in a level. -/
theorem exists_monotone_cofinal_of_countable (F K : Type*) [Field F] [Field K] [Algebra F K]
    [IsGalois F K] [Countable K] :
    ∃ L : ℕ →o FiniteGaloisIntermediateField F K,
      (∀ x : K, ∃ n, x ∈ (L n).toIntermediateField) ∧
      ∀ E : IntermediateField F K, FiniteDimensional F E → ∃ n, E ≤ (L n).toIntermediateField := by
  obtain ⟨e, he⟩ := exists_surjective_nat K
  let A := fun n ↦ adjoin F {e n}
  have cover : ∀ x : K, ∃ n, x ∈ (partialSups A n).toIntermediateField := by
    intro x
    obtain ⟨n, rfl⟩ := he x
    exact ⟨n, adjoin_simple_le_iff.mp (le_partialSups A n)⟩
  refine ⟨partialSups A, cover, ?_⟩
  intro E hE
  obtain ⟨x, hx⟩ := Field.exists_primitive_element F E
  obtain ⟨n, hn⟩ := cover (E.val x)
  refine ⟨n, IntermediateField.comap_val_eq_top.mp ?_⟩
  rw [eq_top_iff, ← hx, IntermediateField.adjoin_simple_le_iff]
  exact IntermediateField.mem_comap.mpr hn

end FiniteGaloisIntermediateField
