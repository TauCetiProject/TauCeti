/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import TauCeti.GroupTheory.Perm.Subgroup
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Option

/-!
# Endpoint families of refinements

For refinements of rank `n + 1`, indexed by `Equiv.Perm (Fin (n + 1))`, `endFamily` and
`startFamily` place the last parameter at the last and first positions, respectively.
The theorem `smul_endFamily_eq_startFamily` identifies the start family as a left coset
of the end family. Restriction to the first `n` positions identifies the end family with the
permutations of `Fin n` (`endFamilyMulEquiv`), so both families have `n !` elements
(`card_endFamily`, `ncard_startFamily`). The two families coincide exactly in rank one
(`coe_endFamily_eq_startFamily_iff`) and are disjoint otherwise; in rank two they are the identity
and the transposition of the two positions (`endFamily_one`, `startFamily_one`).
The theorem `exists_mem_stabilizer_mul_mem_endFamily_union_startFamily` uses `Equiv.swap`
to move that parameter to the endpoint in its block, as in Ding (2025), proof of Theorem 3.21,
pp. 48–49.

## References

* Yiwen Ding, *p-adic Hodge parameters in the crystabelline representations of GL_n*,
  Publ. Math. IHÉS 142 (2025), 1–74, [DOI: 10.1007/s10240-025-00156-2](
  https://doi.org/10.1007/s10240-025-00156-2).
-/

public section

open scoped Nat Pointwise

namespace TauCeti

/-- The point stabilizer of `Fin.last n` in the group of refinement permutations. -/
def endFamily (n : ℕ) : Subgroup (Equiv.Perm (Fin (n + 1))) :=
  MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) (Fin.last n)

/-- The refinement permutations sending the last position `Fin.last n` to the first. -/
def startFamily (n : ℕ) : Set (Equiv.Perm (Fin (n + 1))) :=
  {w | w (Fin.last n) = 0}

/-- Membership in `endFamily` means that the last position is fixed. -/
@[simp] theorem mem_endFamily_iff {n : ℕ} {w : Equiv.Perm (Fin (n + 1))} :
    w ∈ endFamily n ↔ w (Fin.last n) = Fin.last n :=
  MulAction.mem_stabilizer_iff

/-- Membership in `startFamily` means that the last position is sent to the first. -/
@[simp] theorem mem_startFamily_iff {n : ℕ} {w : Equiv.Perm (Fin (n + 1))} :
    w ∈ startFamily n ↔ w (Fin.last n) = 0 :=
  Iff.rfl

/-- Left translation by any permutation sending `Fin.last n` to `0` takes
`endFamily` to `startFamily`. -/
@[simp] theorem smul_endFamily_eq_startFamily {n : ℕ} {c : Equiv.Perm (Fin (n + 1))}
    (hc : c (Fin.last n) = 0) :
    c • (↑(endFamily n) : Set (Equiv.Perm (Fin (n + 1)))) = startFamily n := by
  refine Set.ext fun w ↦ ?_
  -- Test membership in the translate by evaluating the inverse translate at `Fin.last n`.
  rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, mem_endFamily_iff,
    mem_startFamily_iff, smul_eq_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [c.symm_apply_eq, hc]

/-- The families `endFamily` and `startFamily` are disjoint in rank at least two. -/
theorem disjoint_endFamily_startFamily {n : ℕ} (hn : 0 < n) :
    Disjoint (↑(endFamily n) : Set (Equiv.Perm (Fin (n + 1)))) (startFamily n) := by
  refine Set.disjoint_left.mpr ?_
  intro w hend hstart
  have heq : Fin.last n = 0 :=
    (mem_endFamily_iff.mp hend).symm.trans (mem_startFamily_iff.mp hstart)
  have hnzero : n = 0 := by
    simpa only [Fin.val_last, Fin.val_zero] using congrArg Fin.val heq
  exact (Nat.ne_of_gt hn) hnzero

/-- A permutation preserving the block below `j` can move the last image of `w` to the
endpoint in its block, as in Ding (2025), proof of Theorem 3.21, p. 49. -/
theorem exists_mem_stabilizer_mul_mem_endFamily_union_startFamily {n : ℕ}
    (j : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    ∃ σ ∈ MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) {x : Fin (n + 1) | x.val < j},
      σ * w ∈ (endFamily n : Set (Equiv.Perm (Fin (n + 1)))) ∪ startFamily n := by
  by_cases h : (w (Fin.last n)).val < j
  · let σ := Equiv.swap (w (Fin.last n)) 0
    have hblock : (w (Fin.last n)).val < j ↔ (0 : Fin (n + 1)).val < j := by
      simp only [Fin.val_zero]
      omega
    have heq : (σ * w) (Fin.last n) = 0 := by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact ⟨σ, Equiv.swap_mem_stabilizer.mpr hblock, Or.inr (mem_startFamily_iff.mpr heq)⟩
  · let σ := Equiv.swap (w (Fin.last n)) (Fin.last n)
    have hblock : (w (Fin.last n)).val < j ↔ (Fin.last n).val < j := by
      have := (w (Fin.last n)).isLt
      simp only [Fin.val_last]
      omega
    have heq : (σ * w) (Fin.last n) = Fin.last n := by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact ⟨σ, Equiv.swap_mem_stabilizer.mpr hblock, Or.inl (mem_endFamily_iff.mpr heq)⟩

/-- Restriction to the first `n` positions identifies `endFamily n` with the permutations of
`Fin n`: an element of `endFamily n` permutes the positions `Fin.castSucc i`, `i : Fin n`. -/
def endFamilyMulEquiv (n : ℕ) : endFamily n ≃* Equiv.Perm (Fin n) :=
  (Equiv.Perm.stabilizerMulEquiv (Fin.last n)).trans
    (Equiv.permCongrHom (finSuccAboveEquiv (Fin.last n)).symm)

/-- `endFamilyMulEquiv` is the restriction of a permutation to the positions `Fin.castSucc i`. -/
@[simp]
theorem castSucc_endFamilyMulEquiv_apply {n : ℕ} (w : endFamily n) (i : Fin n) :
    (endFamilyMulEquiv n w i).castSucc = (w : Equiv.Perm (Fin (n + 1))) i.castSucc := by
  -- `endFamilyMulEquiv n w` is `w` conjugated by `finSuccAboveEquiv (Fin.last n)`.
  have h : finSuccAboveEquiv (Fin.last n) (endFamilyMulEquiv n w i) =
      Equiv.Perm.stabilizerMulEquiv _ w (finSuccAboveEquiv (Fin.last n) i) :=
    Equiv.apply_symm_apply _ _
  -- `w` is read as an element of the stabilizer of `Fin.last n`, which `endFamily n` unfolds to.
  have hw := Equiv.Perm.stabilizerMulEquiv_apply_coe (a := Fin.last n) w
    (finSuccAboveEquiv (Fin.last n) i)
  rw [h.symm, finSuccAboveEquiv_last_apply, finSuccAboveEquiv_last_apply] at hw
  exact hw

/-- The inverse of `endFamilyMulEquiv` acts on the positions `Fin.castSucc i` as the given
permutation of `Fin n`. -/
@[simp]
theorem endFamilyMulEquiv_symm_apply_castSucc {n : ℕ} (f : Equiv.Perm (Fin n)) (i : Fin n) :
    ((endFamilyMulEquiv n).symm f : Equiv.Perm (Fin (n + 1))) i.castSucc = (f i).castSucc := by
  -- The inverse of `endFamilyMulEquiv` conjugates `f` back by `finSuccAboveEquiv (Fin.last n)`.
  have h : (endFamilyMulEquiv n).symm f = (Equiv.Perm.stabilizerMulEquiv _).symm
      ((finSuccAboveEquiv (Fin.last n)).permCongr f) :=
    rfl
  have hf := Equiv.Perm.stabilizerMulEquiv_symm_apply_coe
    ((finSuccAboveEquiv (Fin.last n)).permCongr f) (finSuccAboveEquiv (Fin.last n) i)
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hf
  simpa only [h, finSuccAboveEquiv_last_apply] using hf

/-- The inverse of `endFamilyMulEquiv` fixes the last position. -/
@[simp]
theorem endFamilyMulEquiv_symm_apply_last {n : ℕ} (f : Equiv.Perm (Fin n)) :
    ((endFamilyMulEquiv n).symm f : Equiv.Perm (Fin (n + 1))) (Fin.last n) = Fin.last n :=
  mem_endFamily_iff.mp ((endFamilyMulEquiv n).symm f).property

/-- The end family of permutations of `Fin (n + 1)` has `n !` elements. -/
theorem card_endFamily (n : ℕ) : Nat.card (endFamily n) = n ! := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_endFamily_iff),
    Nat.card_subtype_equiv_apply_eq rfl, Nat.card_fin, Nat.add_sub_cancel]

/-- The start family of permutations of `Fin (n + 1)` has `n !` elements. -/
theorem ncard_startFamily (n : ℕ) : (startFamily n).ncard = n ! := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_startFamily_iff),
    Nat.card_subtype_equiv_apply_eq rfl, Nat.card_fin, Nat.add_sub_cancel]

/-- The end and start families coincide exactly in rank one, where both consist of the identity
alone; in higher rank they are disjoint (`disjoint_endFamily_startFamily`). -/
theorem coe_endFamily_eq_startFamily_iff {n : ℕ} :
    (↑(endFamily n) : Set (Equiv.Perm (Fin (n + 1)))) = startFamily n ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hn
    have h1 : (1 : Equiv.Perm (Fin (n + 1))) ∈ startFamily n := h ▸ (endFamily n).one_mem
    exact Set.disjoint_left.mp (disjoint_endFamily_startFamily (Nat.pos_of_ne_zero hn))
      (endFamily n).one_mem h1
  · rintro rfl
    ext w
    simp [Fin.last_zero]

/-- In rank two the end family is trivial. -/
theorem endFamily_one : endFamily 1 = ⊥ :=
  Subgroup.eq_bot_of_card_eq _ (card_endFamily 1)

/-- In rank two the start family consists of the transposition of the two positions alone. -/
theorem startFamily_one : startFamily 1 = {Equiv.swap 0 1} := by
  refine (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr ?_) ?_).symm
  · simp
  · rw [ncard_startFamily, Set.ncard_singleton, Nat.factorial_one]

end TauCeti
