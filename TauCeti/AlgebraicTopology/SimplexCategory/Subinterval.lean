/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

import TauCeti.Data.Fin.SuccAbove

/-!
# Faces of subintervals in the simplex category

Mathlib's `SimplexCategory.subinterval j l h : ⦋l⦌ ⟶ ⦋n⦌` is the inert map onto the vertices
`j, …, j + l`.  This file records how it interacts with the coface maps `SimplexCategory.δ`:
a face of a subinterval is again a subinterval, possibly of a face.  With `j = 0` the
subinterval is the front face of a simplex and with `j + l = n` it is the back face, so these are
the identities behind the Alexander–Whitney formula and its compatibility with the simplicial
boundary.  It also records that a subinterval of a subinterval is a subinterval and that the
front face of full length is the identity, the identities behind associativity and the unit laws
of the cup product.  Finally, a subinterval containing two consecutive vertices is not injective
after the codegeneracy collapsing them (`SimplexCategory.not_mono_subinterval_comp_σ`): a front or
back face of a degenerate simplex is degenerate as soon as it contains the collapsed edge, which
is why the Alexander–Whitney map preserves degenerate chains.

The retraction `SimplexCategory.subintervalRetraction` sends vertices outside a subinterval
to its nearest endpoint and recovers the local coordinates of vertices inside it.

For `p + q = n + 1` and `i < p`, the map `TauCeti.SimplexCategory.jump i q : ⦋p⦌ ⟶ ⦋n⦌` has the
vertices `0, …, i, i + q, …, n`: it jumps over the vertices strictly inside the subinterval
`i, …, i + q`. Together with these subintervals it defines Steenrod's cup-one product.
-/

public section

open CategoryTheory Simplicial

namespace SimplexCategory

@[simp]
lemma val_subinterval_toOrderHom_apply {n : ℕ} (j l : ℕ) (hjl : j + l ≤ n) (i : Fin (l + 1)) :
    ((subinterval j l hjl).toOrderHom i : ℕ) = i + j := (rfl)

/-- Truncate the distance from `j` at `l`. When `j + l ≤ n` this retracts onto
the subinterval starting at `j` of length `l`. -/
def subintervalRetraction (n j l : ℕ) : ⦋n⦌ ⟶ ⦋l⦌ :=
  mkHom ⟨fun a ↦ ⟨min (a.val - j) l, by omega⟩,
    fun _ _ h ↦ min_le_min_right l (Nat.sub_le_sub_right h j)⟩

@[simp]
lemma val_subintervalRetraction_apply (n j l : ℕ) (k : Fin (n + 1)) :
    ((subintervalRetraction n j l).toOrderHom k).val = min (k.val - j) l :=
  (rfl)

/-- The retraction is a left inverse to the subinterval inclusion. -/
@[reassoc (attr := simp)]
lemma subinterval_comp_subintervalRetraction {n : ℕ} (j l : ℕ) (h : j + l ≤ n) :
    subinterval j l h ≫ subintervalRetraction n j l = 𝟙 ⦋l⦌ := by
  ext k
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    id_toOrderHom, OrderHom.id_coe, id_eq, val_subintervalRetraction_apply,
    val_subinterval_toOrderHom_apply, Nat.add_sub_cancel, min_eq_left k.is_le]

/-- Retracting and including fixes a vertex in the subinterval. -/
lemma subinterval_subintervalRetraction_apply {n j l : ℕ} (h : j + l ≤ n)
    (k : Fin (n + 1)) (hjk : j ≤ k.val) (hkl : k.val ≤ j + l) :
    (subinterval j l h).toOrderHom ((subintervalRetraction n j l).toOrderHom k) = k := by
  rw [Fin.ext_iff, val_subinterval_toOrderHom_apply, val_subintervalRetraction_apply,
    min_eq_left (by omega), Nat.sub_add_cancel hjk]

/-- A subinterval containing two consecutive vertices `i` and `i + 1` is not injective after the
codegeneracy `σ i`, which identifies them. -/
lemma not_mono_subinterval_comp_σ {n j l : ℕ} (h : j + l ≤ n + 1) (i : Fin (n + 1))
    (hji : j ≤ i) (hil : (i : ℕ) < j + l) : ¬ Mono (subinterval j l h ≫ σ i) := by
  rw [mono_iff_injective]
  intro hinj
  have h₁ : (subinterval j l h).toOrderHom ⟨i - j, by dsimp; omega⟩ = i.castSucc := by
    ext; simp; omega
  have h₂ : (subinterval j l h).toOrderHom ⟨i - j + 1, by dsimp; omega⟩ = i.succ := by
    ext; simp; omega
  have := @hinj ⟨i - j, by dsimp; omega⟩ ⟨i - j + 1, by dsimp; omega⟩ (by simp [σ, h₁, h₂])
  simp [Fin.ext_iff] at this

end SimplexCategory

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory

/-- A face of a subinterval is a subinterval of the corresponding face: the `i`-th face of the
subinterval `j, …, j + q + 1`, which omits its vertex `k = j + i`, is the subinterval `j, …, j + q`
followed by the coface map skipping `k`. -/
lemma δ_comp_subinterval {n j q : ℕ} (i : Fin (q + 2)) (k : Fin (n + 2))
    (hik : j + (i : ℕ) = k) (h : j + (q + 1) ≤ n + 1) :
    δ i ≫ subinterval j (q + 1) h = subinterval j q (by omega) ≫ δ k := by
  refine ConcreteCategory.hom_ext _ _ fun l => ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, δ_apply, δ_apply, Fin.ext_iff]
  -- `ConcreteCategory.hom` is `Hom.toOrderHom`, as in `val_subinterval_toOrderHom_apply`.
  simp only [ConcreteCategory.hom, val_subinterval_toOrderHom_apply, Fin.val_succAbove, ← hik,
    add_comm j, Nat.add_lt_add_iff_right]
  split_ifs <;> omega

/-- Deleting a vertex before a subinterval shifts the subinterval. -/
@[simp]
lemma subinterval_comp_δ_of_le {n j q : ℕ} (k : Fin (n + 2)) (hk : (k : ℕ) ≤ j)
    (h : j + q ≤ n) :
    subinterval j q h ≫ δ k = subinterval (j + 1) q (by omega) := by
  refine ConcreteCategory.hom_ext _ _ fun l => ?_
  rw [ConcreteCategory.comp_apply, δ_apply, Fin.ext_iff]
  have hnot : ¬(l : ℕ) + j < k := by omega
  -- `ConcreteCategory.hom` is `Hom.toOrderHom`, as in `val_subinterval_toOrderHom_apply`.
  simp [ConcreteCategory.hom, Fin.val_succAbove, hnot]
  omega

/-- Deleting a vertex after a subinterval does not change it. -/
@[simp]
lemma subinterval_comp_δ_of_lt {n j q : ℕ} (k : Fin (n + 2)) (hk : j + q < k)
    (h : j + q ≤ n) :
    subinterval j q h ≫ δ k = subinterval j q (by omega) := by
  refine ConcreteCategory.hom_ext _ _ fun l => ?_
  rw [ConcreteCategory.comp_apply, δ_apply, Fin.ext_iff]
  -- `ConcreteCategory.hom` is `Hom.toOrderHom`, as in `val_subinterval_toOrderHom_apply`.
  simp [ConcreteCategory.hom, Fin.val_succAbove]
  omega

/-- The last face of the subinterval `j, …, j + q + 1` is the subinterval `j, …, j + q`. -/
@[simp]
lemma δ_last_comp_subinterval {n j q : ℕ} (h : j + (q + 1) ≤ n) :
    δ (Fin.last (q + 1)) ≫ subinterval j (q + 1) h = subinterval j q (by omega) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by omega)
  rw [δ_comp_subinterval _ ⟨j + q + 1, by omega⟩ (by simp; omega),
    subinterval_comp_δ_of_lt _ (by simp)]

/-- The zeroth face of the subinterval starting at `j` is the subinterval starting at `j + 1`. -/
@[simp]
lemma δ_zero_comp_subinterval {n j q : ℕ} (h : j + (q + 1) ≤ n) :
    δ 0 ≫ subinterval j (q + 1) h = subinterval (j + 1) q (by omega) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by omega)
  rw [δ_comp_subinterval _ ⟨j, by omega⟩ (by simp), subinterval_comp_δ_of_le (j := j) _ le_rfl]

/-- A subinterval of a subinterval is a subinterval: the vertices `i, …, i + l` of the
subinterval `j, …, j + m` are the vertices `j + i, …, j + i + l`. -/
lemma subinterval_comp_subinterval {n m : ℕ} (i l j j' : ℕ) (h : i + l ≤ m) (h' : j + m ≤ n)
    (hj' : j + i = j') :
    subinterval i l h ≫ subinterval j m h' = subinterval j' l (by omega) := by
  ext v : 3
  rw [Fin.ext_iff]
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    val_subinterval_toOrderHom_apply]
  omega

/-- The front face of full length is the identity. -/
@[simp]
lemma subinterval_zero_eq_id {n : ℕ} (h : 0 + n ≤ n) : subinterval 0 n h = 𝟙 ⦋n⦌ := by
  ext v : 3
  rw [Fin.ext_iff]
  simp

/-! ### Faces of a front face followed by a back face

The coface maps `⦋k + q⦌ ⟶ ⦋k + q + 1⦌` omit either a vertex `i ≤ k` (the index `Fin.castAdd`)
or a vertex `k + 1 + j` (the index `Fin.natAdd`). The following identities say how such a face
meets the front face `0, …, k` and the back face `k, …, k + q` of `⦋k + q⦌`. They are the
bookkeeping behind the coboundary formulas of the Alexander–Whitney cap and cup products. -/

/-- A positive face of the back face is the back face of a face omitting a later vertex. -/
lemma δ_succ_comp_subinterval {k q : ℕ} (j : Fin (q + 1)) :
    δ j.succ ≫ subinterval k (q + 1) (by omega) =
      subinterval k q (by omega) ≫
        δ (Fin.cast (by omega : k + 1 + (q + 1) = k + q + 2) (Fin.natAdd (k + 1) j)) :=
  δ_comp_subinterval _ _ (by simp only [Fin.val_succ, Fin.val_cast, Fin.val_natAdd]; omega) _

/-- A face omitting a vertex of the front `k`-face restricts it to a face of the front
`(k + 1)`-face. -/
lemma subinterval_zero_comp_δ_castAdd {k q : ℕ} (i : Fin (k + 1)) :
    subinterval 0 k (by omega) ≫
        δ (Fin.cast (by omega : k + 1 + (q + 1) = k + q + 2) (Fin.castAdd (q + 1) i)) =
      δ i.castSucc ≫ subinterval 0 (k + 1) (by omega) :=
  (δ_comp_subinterval _ _ (by simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd]; omega)
    _).symm

/-- A face omitting a vertex of the front `k`-face shifts the back `q`-face. -/
lemma subinterval_comp_δ_castAdd {k q : ℕ} (i : Fin (k + 1)) :
    subinterval k q (by omega) ≫
        δ (Fin.cast (by omega : k + 1 + (q + 1) = k + q + 2) (Fin.castAdd (q + 1) i)) =
      subinterval (k + 1) q (by omega) :=
  subinterval_comp_δ_of_le _ (by simp only [Fin.val_cast, Fin.val_castAdd]; omega) _

/-- A face omitting a vertex after the front `k`-face keeps it. -/
lemma subinterval_zero_comp_δ_natAdd {k q : ℕ} (j : Fin (q + 1)) :
    subinterval 0 k (by omega) ≫
        δ (Fin.cast (by omega : k + 1 + (q + 1) = k + q + 2) (Fin.natAdd (k + 1) j)) =
      subinterval 0 k (by omega) :=
  subinterval_comp_δ_of_lt _ (by simp only [Fin.val_cast, Fin.val_natAdd]; omega) _

/-! ### Jumping over the inside of a subinterval -/

/-- For `p + q = n + 1` and `i < p`, the map `⦋p⦌ ⟶ ⦋n⦌` with vertices `0, …, i, i + q, …, n`: it
fixes `j ≤ i` and sends `j > i` to `j + q - 1`, jumping over the vertices strictly between `i` and
`i + q` (for `q = 0` it repeats the vertex `i`). -/
def jump {p n : ℕ} (i q : ℕ) (hi : i < p) (h : p + q = n + 1) : ⦋p⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun j ↦ ⟨if (j : ℕ) ≤ i then (j : ℕ) else j + q - 1, by
      have := j.isLt
      split_ifs <;> omega⟩, fun x y hxy ↦ by
      rw [Fin.le_def] at hxy
      rw [Fin.mk_le_mk]
      split_ifs <;> omega⟩

/-- The values of `TauCeti.SimplexCategory.jump i q`: `j` for `j ≤ i` and `j + q - 1` otherwise. -/
@[simp]
lemma val_jump_toOrderHom_apply {p n : ℕ} (i q : ℕ) (hi : i < p) (h : p + q = n + 1)
    (j : Fin (p + 1)) :
    ((jump i q hi h).toOrderHom j : ℕ) = if (j : ℕ) ≤ i then (j : ℕ) else j + q - 1 :=
  (rfl)

end TauCeti.SimplexCategory
