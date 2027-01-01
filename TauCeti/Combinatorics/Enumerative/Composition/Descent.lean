/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition

/-!
# Recognizing descent compositions

The composition `Composition.ofDescentSet n D` of `n` with a given set `D` of descent positions is
recognized by its interior boundaries (`Composition.ofDescentSet_eq_iff`). For `0 < n`, no descents
give the composition `(n)` (`Composition.ofDescentSet_empty`). For every `n`, all the descents
`0, …, n - 2` give `(1, …, 1)` (`Composition.ofDescentSet_range`).

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.1.
-/

public section

namespace Composition

variable {n : ℕ}

/-- **Recognizing a descent composition**: `ofDescentSet n D` is `c` exactly when the interior
boundaries `k = i + 1` of `c` are those with `i ∈ D`. For a concrete composition this is a finite
check. -/
theorem ofDescentSet_eq_iff {D : Finset ℕ} {c : Composition n} :
    ofDescentSet n D = c ↔
      ∀ i k : Fin n, (k : ℕ) = i + 1 → ((i : ℕ) ∈ D ↔ k.castSucc ∈ c.boundaries) := by
  refine ⟨?_, fun h => eq_of_forall_castSucc_mem_boundaries_iff fun i k hik => ?_⟩
  · rintro rfl i k hik
    exact (castSucc_mem_boundaries_ofDescentSet hik).symm
  · rw [castSucc_mem_boundaries_ofDescentSet hik, h i k hik]

/-- The composition of a positive `n` with no descents is `(n)`. -/
@[simp]
theorem ofDescentSet_empty (h : 0 < n) : ofDescentSet n ∅ = single n h :=
  ofDescentSet_eq_iff.mpr fun i k hik => by
    have := k.isLt
    simp only [boundaries_single, Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_zero, Fin.val_last, false_iff]
    omega

/-- The composition of `n` with all the descents `0, …, n - 2` is `(1, …, 1)`. -/
@[simp]
theorem ofDescentSet_range (n : ℕ) : ofDescentSet n (Finset.range (n - 1)) = ones n :=
  ofDescentSet_eq_iff.mpr fun i k hik => by
    simp only [boundaries_ones, Finset.mem_range, Finset.mem_univ, iff_true]
    omega

variable {m : ℕ} {L : Type*} [LT L] [DecidableLT L]

/-- Cutting a word's descent composition on the left retains the descents of its prefix. -/
@[simp] theorem restrictLeft_ofDescentSet_descentSet (u : Fin (m + n) → L) :
    restrictLeft (ofDescentSet (m + n) (TauCeti.descentSet u)) =
      ofDescentSet m (TauCeti.descentSet (u ∘ Fin.castAdd n)) := by
  symm
  refine ofDescentSet_eq_iff.mpr fun i j hij ↦ ?_
  rw [TauCeti.mem_descentSet_comp_castAdd, and_iff_right (by omega),
    mem_boundaries_restrictLeft_iff, or_iff_right (show (j.castSucc : ℕ) ≠ m from j.isLt.ne)]
  exact (castSucc_mem_boundaries_ofDescentSet (i := i.castAdd n) (k := j.castAdd n) hij).symm

/-- Cutting a word's descent composition on the right retains the descents of its suffix. -/
@[simp] theorem restrictRight_ofDescentSet_descentSet (u : Fin (m + n) → L) :
    restrictRight (ofDescentSet (m + n) (TauCeti.descentSet u)) =
      ofDescentSet n (TauCeti.descentSet (u ∘ Fin.natAdd m)) := by
  symm
  refine ofDescentSet_eq_iff.mpr fun i j hij ↦ ?_
  rw [TauCeti.mem_descentSet_comp_natAdd, mem_boundaries_restrictRight_iff,
    or_iff_right (by simp [hij] : (j.castSucc : ℕ) ≠ 0)]
  exact (castSucc_mem_boundaries_ofDescentSet (i := Fin.natAdd m i) (k := Fin.natAdd m j)
    (by simp [hij, add_assoc])).symm

end Composition
