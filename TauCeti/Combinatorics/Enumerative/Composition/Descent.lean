/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition

/-!
# Recognizing and cutting descent compositions

The composition `Composition.ofDescentSet n D` of `n` with a given set `D` of descent positions is
recognized by its interior boundaries (`Composition.ofDescentSet_eq_iff`). For `0 < n`, no descents
give the composition `(n)` (`Composition.ofDescentSet_empty`). For every `n`, all the descents
`0, …, n - 2` give `(1, …, 1)` (`Composition.ofDescentSet_range`).

A nonempty word over a linear order has descent composition `(n)` exactly when it is weakly
increasing (`Composition.ofDescentSet_descentSet_eq_single_iff`). If adjacent letters are
distinct, this is equivalent to strict increase
(`Composition.ofDescentSet_descentSet_eq_single_iff_strictMono_of_adjacent_ne`).

At a cut after `m` letters, `Composition.restrictLeft_ofDescentSet` keeps the descent positions
internal to the prefix, while `Composition.restrictRight_ofDescentSet` shifts those internal to
the suffix back by `m`. For a word, these restrictions give the descent compositions of its
prefix and suffix, whether or not the cut is a descent
(`Composition.restrictLeft_ofDescentSet_descentSet` and
`Composition.restrictRight_ofDescentSet_descentSet`).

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

/-- A nonempty word has one descent-composition block exactly
when it is weakly increasing. -/
theorem ofDescentSet_descentSet_eq_single_iff {L : Type*} [LinearOrder L] {u : Fin n → L}
    (hn : 0 < n) :
    ofDescentSet n (TauCeti.descentSet u) = single n hn ↔ Monotone u := by
  have hsub : (single n hn).boundaries ⊆ (ofDescentSet n (TauCeti.descentSet u)).boundaries := by
    simp [Finset.subset_iff, boundaries_single, zero_mem_boundaries, last_mem_boundaries]
  rw [← boundaries_injective.eq_iff, Finset.Subset.antisymm_iff, and_iff_left hsub,
    (single n hn).ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_le]
  have : Subsingleton (Fin (single n hn).length) := by rw [single_length]; infer_instance
  exact ⟨fun hs _ _ hij ↦ hs hij (Subsingleton.elim _ _), fun hs _ _ hij _ ↦ hs hij⟩

/-- A nonempty word with distinct neighbors has one descent-composition block exactly
when it is strictly increasing. -/
theorem ofDescentSet_descentSet_eq_single_iff_strictMono_of_adjacent_ne
    {L : Type*} [LinearOrder L] {u : Fin n → L}
    (hn : 0 < n) (hu : ∀ ⦃i j : Fin n⦄, (j : ℕ) = i + 1 → u i ≠ u j) :
    ofDescentSet n (TauCeti.descentSet u) = single n hn ↔ StrictMono u := by
  rw [ofDescentSet_descentSet_eq_single_iff]
  refine ⟨fun hm ↦ ?_, StrictMono.monotone⟩
  obtain _ | n := n
  · omega
  exact Fin.strictMono_iff_lt_succ.mpr fun i ↦
    lt_of_le_of_ne (hm i.castSucc_lt_succ.le) (hu rfl)

variable {m : ℕ}

/-- The left restriction keeps the positions interior to the prefix. -/
theorem restrictLeft_ofDescentSet (D : Finset ℕ) :
    restrictLeft (ofDescentSet (m + n) D) = ofDescentSet m D := by
  symm
  refine ofDescentSet_eq_iff.mpr fun i j hij ↦ ?_
  rw [mem_boundaries_restrictLeft_iff, or_iff_right (by rw [Fin.val_castSucc]; exact j.isLt.ne)]
  have he : (⟨j.castSucc, by omega⟩ : Fin (m + n + 1)) = (j.castAdd n).castSucc := by
    apply Fin.ext
    simp only [Fin.val_castSucc, Fin.val_castAdd]
  rw [he]
  exact (castSucc_mem_boundaries_ofDescentSet (i := i.castAdd n) (k := j.castAdd n)
    (by simp only [Fin.val_castAdd, hij])).symm

/-- The right restriction shifts suffix positions back by the length of the prefix. -/
theorem restrictRight_ofDescentSet (D : Finset ℕ) :
    restrictRight (ofDescentSet (m + n) D) =
      ofDescentSet n (D.preimage (m + ·) (add_right_injective m).injOn) := by
  symm
  refine ofDescentSet_eq_iff.mpr fun i j hij ↦ ?_
  rw [Finset.mem_preimage, mem_boundaries_restrictRight_iff,
    or_iff_right (by simp [hij] : (j.castSucc : ℕ) ≠ 0)]
  have he : (⟨m + j.castSucc, by omega⟩ : Fin (m + n + 1)) = (Fin.natAdd m j).castSucc := by
    apply Fin.ext
    simp only [Fin.val_castSucc, Fin.val_natAdd]
  rw [he]
  exact (castSucc_mem_boundaries_ofDescentSet (i := Fin.natAdd m i) (k := Fin.natAdd m j)
    (by simp [hij, add_assoc])).symm

variable {L : Type*} [LT L] [DecidableLT L]

/-- Cutting a word's descent composition on the left retains the descents of its prefix. -/
@[simp] theorem restrictLeft_ofDescentSet_descentSet (u : Fin (m + n) → L) :
    restrictLeft (ofDescentSet (m + n) (TauCeti.descentSet u)) =
      ofDescentSet m (TauCeti.descentSet (u ∘ Fin.castAdd n)) := by
  rw [restrictLeft_ofDescentSet]
  refine ofDescentSet_eq_iff.mpr fun i j hij ↦ ?_
  rw [castSucc_mem_boundaries_ofDescentSet hij, TauCeti.mem_descentSet_comp_castAdd,
    and_iff_right (by omega)]

/-- Cutting a word's descent composition on the right retains the descents of its suffix. -/
@[simp] theorem restrictRight_ofDescentSet_descentSet (u : Fin (m + n) → L) :
    restrictRight (ofDescentSet (m + n) (TauCeti.descentSet u)) =
      ofDescentSet n (TauCeti.descentSet (u ∘ Fin.natAdd m)) := by
  rw [restrictRight_ofDescentSet]
  refine ofDescentSet_eq_iff.mpr fun i j hij ↦ ?_
  rw [castSucc_mem_boundaries_ofDescentSet hij, Finset.mem_preimage,
    TauCeti.mem_descentSet_comp_natAdd]

end Composition
