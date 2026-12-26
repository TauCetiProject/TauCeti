/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Basic
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Tau

/-!
# The Coxeter group acting on linear extensions

The operators `τ_i` on the linear extensions of a poset with `n` elements, which exchange the
elements in the positions `i` and `i + 1` when these are incomparable, are involutions, and
`τ_i`, `τ_j` commute when `|i - j| > 1`. These are the defining relations of the Coxeter group on
the generators `0, …, n - 2` in which neighbouring generators have a product of infinite order and
all other distinct generators commute (`TauCeti.promotionCoxeterMatrix`). So this group maps to the
permutations of the linear extensions, the `i`-th generator going to `τ_i`
(`TauCeti.LinExt.promotionGroupHom`), and it acts pretransitively: any two linear
extensions are related by an element of the group. An identity between words that holds in the group
therefore holds for the operators on the linear extensions of every poset with `n` elements.

## Main definitions

* `TauCeti.promotionCoxeterMatrix m`: the Coxeter matrix on `Fin m` with entry `0` for neighbouring
  indices and `2` for other distinct indices.
* `TauCeti.LinExt.promotionGroupHom`: the homomorphism from its group to the permutations of the
  linear extensions.

## Main results

* `TauCeti.LinExt.isPretransitive_range_promotionGroupHom`: the group acts pretransitively.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012,
  §3.20, where the group is presented by the relations (3.101).
* R. P. Stanley, *Promotion and evacuation*, Electron. J. Combin. 16(2) (2009), #R9, §2.
* The passage from the relations to an abstract group, whose word identities then hold for the
  operators, follows AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0),
  `EnumerativeCombinatorics/Poset/Promotion/TauOperator.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `EnumerativeCombinatorics.TauGroup`,
  `EnumerativeCombinatorics.isTauFamily_tauOp` and `EnumerativeCombinatorics.tauAct_eq_of_prod_eq`.
  There the group is given by an explicit presentation; the pretransitivity is not in that file.
-/

public section

namespace TauCeti

/-- The Coxeter matrix on `Fin m` with entry `0`, that is, no relation, between the neighbouring
indices `i` and `i + 1`, and entry `2` between any other two distinct indices. -/
def promotionCoxeterMatrix (m : ℕ) : CoxeterMatrix (Fin m) where
  M := Matrix.of fun i j : Fin m =>
    if i = j then 1 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 0 else 2
  isSymm := by grind [Matrix.IsSymm, Matrix.transpose_of]
  diagonal := by simp
  off_diagonal := by grind [Matrix.of_apply]

theorem promotionCoxeterMatrix_apply {m : ℕ} (i j : Fin m) :
    promotionCoxeterMatrix m i j =
      if i = j then 1 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 0 else 2 :=
  (rfl)

namespace LinExt

variable {P : Type*} [Preorder P] {n : ℕ}

/-- The permutations `τ_i` satisfy the relations of the matrix `promotionCoxeterMatrix`. -/
private theorem isLiftable_tauPerm (P : Type*) [Preorder P] (n : ℕ) :
    (promotionCoxeterMatrix (n - 1)).IsLiftable fun i => tauPerm P n i := by
  intro i j
  rw [promotionCoxeterMatrix_apply]
  split_ifs with hij hadj
  · simp [hij]
  · simp
  · have hcomm : Commute (tauPerm P n i) (tauPerm P n j) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact commute_tauPerm (by omega)
      · exact (commute_tauPerm (by omega)).symm
    simp [hcomm.mul_pow, pow_two]

/-- The homomorphism from the group of `TauCeti.promotionCoxeterMatrix (n - 1)` to the permutations
of the linear extensions of `P` that sends the `i`-th generator to `τ_i`. -/
noncomputable def promotionGroupHom (P : Type*) [Preorder P] (n : ℕ) :
    (promotionCoxeterMatrix (n - 1)).Group →* Equiv.Perm (LinExt P n) :=
  (promotionCoxeterMatrix (n - 1)).toCoxeterSystem.lift ⟨_, isLiftable_tauPerm P n⟩

@[simp]
theorem promotionGroupHom_simple (i : Fin (n - 1)) :
    promotionGroupHom P n ((promotionCoxeterMatrix (n - 1)).simple i) = tauPerm P n i := by
  rw [promotionGroupHom, ← CoxeterMatrix.toCoxeterSystem_simple, CoxeterSystem.lift_apply_simple]

/-- Any linear extension is carried to any other one by an element of the group. -/
theorem exists_promotionGroupHom_apply_eq (w v : LinExt P n) :
    ∃ g, promotionGroupHom P n g w = v := by
  obtain ⟨l, rfl⟩ := w.exists_foldl_tau_eq v
  induction l generalizing w with
  | nil => exact ⟨1, by simp⟩
  | cons i l ih =>
    obtain ⟨g, hg⟩ := ih (w.tau i)
    rcases lt_or_ge (i + 1) n with hi | hi
    · refine ⟨g * (promotionCoxeterMatrix (n - 1)).simple ⟨i, by omega⟩, ?_⟩
      simpa using hg
    · exact ⟨g, by simpa [w.tau_of_le hi] using hg⟩

/-- **The group acts pretransitively** on the linear extensions of `P`: any two are related by an
element of the group. There may be no linear extensions, for instance if `P` does not have `n`
elements. -/
theorem isPretransitive_range_promotionGroupHom :
    MulAction.IsPretransitive (promotionGroupHom P n).range (LinExt P n) where
  exists_smul_eq w v := by
    obtain ⟨g, hg⟩ := exists_promotionGroupHom_apply_eq w v
    exact ⟨(promotionGroupHom P n).rangeRestrict g, by simpa [Subgroup.smul_def] using hg⟩

end LinExt

end TauCeti
