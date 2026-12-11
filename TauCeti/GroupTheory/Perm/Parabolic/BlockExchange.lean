/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic
import TauCeti.Data.Fin.Rev
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.GroupTheory.Perm.LongestElement
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# The block exchange is the longest shuffle

Let `W = S_(k+l)` be the symmetric group on `Fin (k + l)`, the Coxeter group
`TauCeti.permCoxeterSystem (k + l)`, and `W_P = S_k × S_l` the standard parabolic subgroup
preserving the first `k` and the last `l` letters (`TauCeti.blockParabolicSet k l`). Its minimal
coset representatives `W^P` are the `(k, l)`-shuffles, the permutations increasing on both blocks
(`TauCeti.isMinimalCosetRep_blockParabolicSet_iff`).

The **block exchange** `finAddFlip.trans (finCongr _)` moves the first `k` letters, in order, to
the last `k` positions, and the last `l` letters, in order, to the first `l` positions. It is the
product `w₀ * w₀,P` of the longest element `w₀ = Fin.revPerm` of `W` and the longest element
`w₀,P = finSumPerm Fin.revPerm Fin.revPerm` of `W_P`, reversing each block. As in any finite
Coxeter group (`CoxeterSystem.IsLongest.length_add_length_eq_iff_of_isMinimalCosetRep`), this
product is the unique longest element of `W^P`. Its length is `k * l`: it inverts every pair of a
letter of the first block and a letter of the second, and no other pair. So every shuffle has at
most `k * l` inversions, and the block exchange is the only shuffle with `k * l` inversions.

For two blocks of the same size `n`, as for the Siegel parabolic of `GL_(2n)` with Levi
`GL_n × GL_n`, the block exchange is `finAddFlip` itself. It is then an involution
(`TauCeti.finAddFlip_inv`), so it is also a minimal representative of its right coset
`W_P * finAddFlip`: it is the longest element of the minimal double coset representatives `ᴾW^P`,
and the products of the two longest elements in either order agree with it.

## Main results

* `TauCeti.isMinimalCosetRep_blockParabolicSet_finAddFlip_trans_finCongr`: the block exchange is
  a shuffle.
* `TauCeti.permCoxeterSystem_length_finAddFlip_trans_finCongr`: its length is `k * l`.
* `TauCeti.finSumPerm_revPerm_revPerm_mem_parabolic_blockParabolicSet` and
  `TauCeti.permCoxeterSystem_length_le_length_finSumPerm_revPerm_revPerm`: reversing each block is
  the longest element `w₀,P` of `S_k × S_l`.
* `TauCeti.permCoxeterSystem_length_revPerm_eq_mul_add_length_finSumPerm_revPerm_revPerm`:
  `ℓ w₀ = k * l + ℓ w₀,P`.
* `TauCeti.permCoxeterSystem_length_le_of_isMinimalCosetRep_blockParabolicSet`: every shuffle has
  length at most `k * l`.
* `TauCeti.permCoxeterSystem_length_eq_mul_iff_of_isMinimalCosetRep_blockParabolicSet`: a shuffle
  has length `k * l` exactly when it is the block exchange.
* `TauCeti.revPerm_mul_finSumPerm_revPerm_revPerm`: the block exchange is `w₀ * w₀,P`.
* `TauCeti.isMinimalCosetRep_blockParabolicSet_finAddFlip_inv` and
  `TauCeti.finSumPerm_revPerm_revPerm_mul_revPerm`: for two blocks of the same size, the inverse
  of `finAddFlip` is a shuffle, and `finAddFlip` is also `w₀,P * w₀`.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 2.4 (the longest element `w₀ w₀,J` of the minimal coset representatives `W^J`).
* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.11 (the Siegel block exchange `w₀^P`, the product of the longest elements of
  the Weyl groups of `GL_n × GL_n` and of the unitary group).
-/

public section

open Equiv Equiv.Perm

namespace TauCeti

variable {k l : ℕ}

/-- The block exchange of `Fin (k + l)` is a `(k, l)`-shuffle: it is increasing on the first `k`
letters and on the last `l` letters. -/
theorem isMinimalCosetRep_blockParabolicSet_finAddFlip_trans_finCongr :
    (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l)
      (finAddFlip.trans (finCongr (add_comm l k))) := by
  rw [isMinimalCosetRep_blockParabolicSet_iff]
  constructor <;> intro i j hij <;>
    simpa only [Equiv.trans_apply, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd,
      finCongr_apply, Fin.lt_def, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
      Nat.add_lt_add_iff_left] using hij

/-- The block exchange of `Fin (k + l)` has length `k * l`: it inverts every pair of a letter of
the first block and a letter of the second. -/
theorem permCoxeterSystem_length_finAddFlip_trans_finCongr :
    (permCoxeterSystem (k + l)).length (finAddFlip.trans (finCongr (add_comm l k))) = k * l := by
  rw [permCoxeterSystem_length_eq_card_inversion, card_inversion_finAddFlip_trans_finCongr]

/-- **The block exchange is `w₀ * w₀,P`.** Reversing each block and then reversing `Fin (k + l)`
is the block exchange. -/
theorem revPerm_mul_finSumPerm_revPerm_revPerm :
    Fin.revPerm * finSumPerm Fin.revPerm Fin.revPerm =
      finAddFlip.trans (finCongr (add_comm l k)) := by
  ext x
  induction x using Fin.addCases <;> simp [Fin.val_rev] <;> omega

/-- Reversing each block, `w₀,P = finSumPerm Fin.revPerm Fin.revPerm`, lies in the parabolic
subgroup `S_k × S_l` of `S_(k+l)`. -/
theorem finSumPerm_revPerm_revPerm_mem_parabolic_blockParabolicSet :
    finSumPerm Fin.revPerm Fin.revPerm ∈
      (permCoxeterSystem (k + l)).parabolic (blockParabolicSet k l) := by
  rw [permCoxeterSystem_parabolic_blockParabolicSet]
  exact ⟨(Fin.revPerm, Fin.revPerm), finSumPermHom_apply _⟩

/-- **Reversing each block is the longest element of `S_k × S_l`.** Every element of the parabolic
subgroup `S_k × S_l` of `S_(k+l)` has length at most that of
`finSumPerm Fin.revPerm Fin.revPerm`. -/
theorem permCoxeterSystem_length_le_length_finSumPerm_revPerm_revPerm {v : Perm (Fin (k + l))}
    (hv : v ∈ (permCoxeterSystem (k + l)).parabolic (blockParabolicSet k l)) :
    (permCoxeterSystem (k + l)).length v ≤
      (permCoxeterSystem (k + l)).length (finSumPerm Fin.revPerm Fin.revPerm) := by
  rw [permCoxeterSystem_parabolic_blockParabolicSet] at hv
  obtain ⟨⟨σ, τ⟩, rfl⟩ := hv
  rw [finSumPermHom_apply, permCoxeterSystem_length_finSumPerm,
    permCoxeterSystem_length_finSumPerm]
  exact add_le_add ((isLongest_permCoxeterSystem_revPerm k).length_le σ)
    ((isLongest_permCoxeterSystem_revPerm l).length_le τ)

/-- The length of the longest element of `S_(k+l)` is `k * l` more than that of the longest
element `finSumPerm Fin.revPerm Fin.revPerm` of `S_k × S_l`. -/
theorem permCoxeterSystem_length_revPerm_eq_mul_add_length_finSumPerm_revPerm_revPerm :
    (permCoxeterSystem (k + l)).length Fin.revPerm =
      k * l + (permCoxeterSystem (k + l)).length (finSumPerm Fin.revPerm Fin.revPerm) := by
  rw [← permCoxeterSystem_length_finAddFlip_trans_finCongr,
    ((isLongest_permCoxeterSystem_revPerm (k + l)).length_add_length_eq_iff_of_isMinimalCosetRep
      finSumPerm_revPerm_revPerm_mem_parabolic_blockParabolicSet
      (fun _ ↦ permCoxeterSystem_length_le_length_finSumPerm_revPerm_revPerm)
      isMinimalCosetRep_blockParabolicSet_finAddFlip_trans_finCongr).mpr
      revPerm_mul_finSumPerm_revPerm_revPerm.symm]

/-- **Shuffles have length at most `k * l`.** A minimal coset representative of `S_k × S_l` in
`S_(k+l)` has Coxeter length at most `k * l`. -/
theorem permCoxeterSystem_length_le_of_isMinimalCosetRep_blockParabolicSet
    {d : Perm (Fin (k + l))}
    (hd : (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) d) :
    (permCoxeterSystem (k + l)).length d ≤ k * l := by
  have h := (isLongest_permCoxeterSystem_revPerm (k + l)).length_add_length_le_of_isMinimalCosetRep
    finSumPerm_revPerm_revPerm_mem_parabolic_blockParabolicSet hd
  have h' :=
    permCoxeterSystem_length_revPerm_eq_mul_add_length_finSumPerm_revPerm_revPerm (k := k) (l := l)
  omega

/-- **The block exchange is the unique longest shuffle.** A minimal coset representative of
`S_k × S_l` in `S_(k+l)` has Coxeter length `k * l` exactly when it is the block exchange. -/
theorem permCoxeterSystem_length_eq_mul_iff_of_isMinimalCosetRep_blockParabolicSet
    {d : Perm (Fin (k + l))}
    (hd : (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) d) :
    (permCoxeterSystem (k + l)).length d = k * l ↔
      d = finAddFlip.trans (finCongr (add_comm l k)) := by
  rw [← revPerm_mul_finSumPerm_revPerm_revPerm,
    ← (isLongest_permCoxeterSystem_revPerm (k + l)).length_add_length_eq_iff_of_isMinimalCosetRep
      finSumPerm_revPerm_revPerm_mem_parabolic_blockParabolicSet
      (fun _ ↦ permCoxeterSystem_length_le_length_finSumPerm_revPerm_revPerm) hd,
    permCoxeterSystem_length_revPerm_eq_mul_add_length_finSumPerm_revPerm_revPerm]
  omega

/-! ### Two blocks of the same size -/

variable {n : ℕ}

/-- For two blocks of the same size, the block exchange `finAddFlip.trans (finCongr _)` is
`finAddFlip`. -/
private theorem finAddFlip_trans_finCongr_self :
    (finAddFlip : Fin (n + n) ≃ Fin (n + n)).trans (finCongr (add_comm n n)) = finAddFlip := by
  rw [finCongr_refl, Equiv.trans_refl]

/-- For two blocks of the same size, `finAddFlip` is also a minimal representative of its right
coset `(S_n × S_n) * finAddFlip`: it is a minimal double coset representative. -/
theorem isMinimalCosetRep_blockParabolicSet_finAddFlip_inv :
    (permCoxeterSystem (n + n)).IsMinimalCosetRep (blockParabolicSet n n)
      (finAddFlip : Perm (Fin (n + n)))⁻¹ := by
  rw [finAddFlip_inv, ← finAddFlip_trans_finCongr_self]
  exact isMinimalCosetRep_blockParabolicSet_finAddFlip_trans_finCongr

/-- **The Siegel block exchange is `w₀,P * w₀`.** For two blocks of the same size, reversing
`Fin (n + n)` and then reversing each block is `finAddFlip`. -/
theorem finSumPerm_revPerm_revPerm_mul_revPerm :
    finSumPerm Fin.revPerm Fin.revPerm * Fin.revPerm = (finAddFlip : Perm (Fin (n + n))) := by
  ext x
  induction x using Fin.addCases <;>
    simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_castAdd_eq_cast_natAdd,
      Fin.rev_natAdd_eq_cast_castAdd, Fin.cast_eq_self, finSumPerm_apply_castAdd,
      finSumPerm_apply_natAdd, Fin.rev_rev, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]

end TauCeti
