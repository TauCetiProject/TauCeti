/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.GroupTheory.Perm.Cycle.Insert.Last

/-!
# Inserting the largest label into a cycle of a permutation

A permutation `σ` of `Fin n` gives `n + 1` permutations of `Fin (n + 1)`: the new label
`Fin.last n` either becomes a fixed point, or is inserted into a cycle of `σ` immediately after one
of the `n` old labels. We record the choice by an element of `Option (Fin n)`, where `none` stands
for the fixed point, and write `σ.insertAfter p` for the result.

Every permutation of `Fin (n + 1)` arises in this way from exactly one pair `(p, σ)`: the choice `p`
is read off the preimage of `Fin.last n`, and `σ` is recovered by splicing `Fin.last n` out of its
cycle. The cycles of `σ.insertAfter p` meet the old labels in the cycles of `σ`, and `Fin.last n`
joins the cycle of the label it was inserted after. Iterated from the empty permutation, this is
the construction of a uniform permutation cycle by cycle, known as the Chinese restaurant process.

Mathlib's `Equiv.Perm.decomposeOption` multiplies by the transposition on the other side, and so
inserts the new point immediately *before* the chosen one; the two constructions are exchanged by
inversion. The module `TauCeti.GroupTheory.Perm.Cycle.Insert.Last` studies a permutation `τ` that
arises from `σ` by inserting `Fin.last n` just before a label `k`, or as a fixed point; insertion
after `i` is the case `k = σ i`, and its cycles are obtained from there. The insertion
`Equiv.Perm.insertLastEquiv` is a different one: it inserts a new value into the word of a
permutation and does not respect cycles.

## Main definitions

* `Equiv.Perm.insertAfter`: insert the label `Fin.last n` after a given label, or as a fixed point.
* `Equiv.Perm.insertAfterEquiv`: insertion as a bijection from `Option (Fin n) × Perm (Fin n)` to
  `Perm (Fin (n + 1))`.

## Main results

* `Equiv.Perm.insertAfter_none_castSucc`, `Equiv.Perm.insertAfter_none_last`,
  `Equiv.Perm.insertAfter_some_castSucc`, `Equiv.Perm.insertAfter_some_last`: the values of the new
  permutation.
* `Equiv.Perm.insertAfter_eq_permCongr_decomposeOption_symm_inv`: the relation to Mathlib's
  `Equiv.Perm.decomposeOption`.
* `Equiv.Perm.insertAfterEquiv_symm_apply_fst`, `Equiv.Perm.insertAfterEquiv_symm_apply_snd`: how
  the choice and the old permutation are read off the new one.
* `Equiv.Perm.insertAfter_inj`: the choice and the old permutation are determined by the new one.
* `Equiv.Perm.sameCycle_insertAfter_castSucc_castSucc_iff`,
  `Equiv.Perm.sameCycle_insertAfter_last_castSucc_iff`,
  `Equiv.Perm.sameCycle_insertAfter_castSucc_last_iff`: the cycles of the new permutation.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  proof of Lemma 1.3.6.
* N. Curien, *A random walk among random graphs*, version 1 (2024), §10.1.1.
-/

public section

namespace Equiv.Perm

variable {n : ℕ} {p q : Option (Fin n)} {σ τ : Perm (Fin n)} {i j : Fin n}

/-- Insert the label `Fin.last n` into a permutation `σ` of `Fin n`: as a fixed point for
`p = none`, and into the cycle of `i`, immediately after `i`, for `p = some i`. -/
def insertAfter (σ : Perm (Fin n)) (p : Option (Fin n)) : Perm (Fin (n + 1)) :=
  finSuccEquivLast.symm.permCongr (optionCongr σ) *
    swap (finSuccEquivLast.symm p) (Fin.last n)

/-- Inserting a fixed point does not change the values at the old labels. -/
@[simp]
theorem insertAfter_none_castSucc (σ : Perm (Fin n)) (i : Fin n) :
    σ.insertAfter none i.castSucc = (σ i).castSucc := by
  simp [insertAfter]

/-- Inserting a fixed point fixes the new label. -/
@[simp]
theorem insertAfter_none_last (σ : Perm (Fin n)) :
    σ.insertAfter none (Fin.last n) = Fin.last n := by
  simp [insertAfter]

/-- The label after which the new label was inserted is sent to the new label, and the other old
labels keep their images. -/
@[simp]
theorem insertAfter_some_castSucc (σ : Perm (Fin n)) (i j : Fin n) :
    σ.insertAfter (some i) j.castSucc = if j = i then Fin.last n else (σ j).castSucc := by
  split_ifs with h
  · simp [insertAfter, h]
  · have : swap i.castSucc (Fin.last n) j.castSucc = j.castSucc :=
      swap_apply_of_ne_of_ne (by simpa using h) (Fin.castSucc_ne_last j)
    simp [insertAfter, this]

/-- The new label takes over the old image of the label after which it was inserted. -/
@[simp]
theorem insertAfter_some_last (σ : Perm (Fin n)) (i : Fin n) :
    σ.insertAfter (some i) (Fin.last n) = (σ i).castSucc := by
  simp [insertAfter]

/-- Inserting a fixed point into the identity gives the identity. -/
@[simp]
theorem insertAfter_one_none : (1 : Perm (Fin n)).insertAfter none = 1 := by
  ext i
  cases i using Fin.lastCases <;> simp

/-- Insertion after a label is the inverse of Mathlib's insertion before that label into the inverse
permutation. -/
theorem insertAfter_eq_permCongr_decomposeOption_symm_inv (σ : Perm (Fin n)) (p : Option (Fin n)) :
    σ.insertAfter p =
      finSuccEquivLast.symm.permCongr (decomposeOption.symm (p, σ⁻¹))⁻¹ := by
  ext i
  obtain ⟨x, rfl⟩ := finSuccEquivLast.symm.surjective i
  rw [insertAfter, ← finSuccEquivLast_symm_none, Perm.mul_apply,
    finSuccEquivLast.symm.injective.swap_apply]
  simp [swap_comm p, Perm.inv_def]

/-- **Insertion is a bijection.** Every permutation of `Fin (n + 1)` arises exactly once by
inserting `Fin.last n` into a permutation of `Fin n`, as a fixed point or after an old label. -/
def insertAfterEquiv (n : ℕ) : Option (Fin n) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  ((Equiv.refl _).prodCongr (Equiv.inv _)).trans <|
    decomposeOption.symm.trans <| (Equiv.inv _).trans finSuccEquivLast.symm.permCongr

/-- The bijection `insertAfterEquiv` is insertion. -/
@[simp]
theorem insertAfterEquiv_apply (x : Option (Fin n) × Perm (Fin n)) :
    insertAfterEquiv n x = x.2.insertAfter x.1 :=
  (insertAfter_eq_permCongr_decomposeOption_symm_inv x.2 x.1).symm

/-- The choice made at an insertion is read off the preimage of the new label. -/
@[simp]
theorem insertAfterEquiv_symm_apply_fst (ρ : Perm (Fin (n + 1))) :
    ((insertAfterEquiv n).symm ρ).1 = finSuccEquivLast (ρ.symm (Fin.last n)) := by
  simp [insertAfterEquiv, Equiv.symm_apply_eq]

/-- The permutation before an insertion is recovered by splicing the new label out of its cycle:
the label sent to `Fin.last n` is sent to the image of `Fin.last n` instead. -/
@[simp]
theorem insertAfterEquiv_symm_apply_snd (ρ : Perm (Fin (n + 1))) :
    ((insertAfterEquiv n).symm ρ).2 = removeNone (finSuccEquivLast.permCongr ρ) := by
  simp [insertAfterEquiv, Perm.inv_def]

/-- The choice made at an insertion, and the permutation before it, are determined by the
permutation after it. -/
@[simp]
theorem insertAfter_inj : σ.insertAfter p = τ.insertAfter q ↔ σ = τ ∧ p = q := by
  simpa [Prod.ext_iff, and_comm] using (insertAfterEquiv n).injective.eq_iff (a := (p, σ))
    (b := (q, τ))

/-- Every permutation of `Fin (n + 1)` is obtained by an insertion. -/
theorem exists_insertAfter_eq (ρ : Perm (Fin (n + 1))) : ∃ σ p, insertAfter σ p = ρ := by
  obtain ⟨⟨p, σ⟩, h⟩ := (insertAfterEquiv n).surjective ρ
  exact ⟨σ, p, by simpa using h⟩

/-- **Insertion does not change the cycles of the old labels.** -/
@[simp]
theorem sameCycle_insertAfter_castSucc_castSucc_iff :
    (σ.insertAfter p).SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j := by
  cases p with
  | none =>
    exact sameCycle_castSucc_castSucc_iff_of_forall
      (apply_castSucc_pow_apply_of_fix (insertAfter_none_castSucc σ) i) j
  | some k =>
    exact sameCycle_castSucc_castSucc_iff_of_insert (k := σ k) (by simp)
      (insertAfter_some_last σ k) i j

/-- **The new label joins the cycle of the label after which it was inserted**, and lies in the
cycle of no old label if it was inserted as a fixed point. -/
@[simp]
theorem sameCycle_insertAfter_last_castSucc_iff :
    (σ.insertAfter p).SameCycle (Fin.last n) j.castSucc ↔ ∃ i ∈ p, σ.SameCycle i j := by
  cases p with
  | none =>
    simpa using fun h : (σ.insertAfter none).SameCycle _ _ ↦
      Fin.castSucc_ne_last j (h.eq_of_left (insertAfter_none_last σ)).symm
  | some i =>
    simpa using sameCycle_last_castSucc_iff_of_insert (σ := σ) (k := σ i) (by simp)
      (insertAfter_some_last σ i) j

/-- An old label lies in the cycle of the new label exactly when it lies in the cycle of the label
after which the new one was inserted. -/
@[simp]
theorem sameCycle_insertAfter_castSucc_last_iff :
    (σ.insertAfter p).SameCycle j.castSucc (Fin.last n) ↔ ∃ i ∈ p, σ.SameCycle i j := by
  rw [sameCycle_comm, sameCycle_insertAfter_last_castSucc_iff]

end Equiv.Perm
