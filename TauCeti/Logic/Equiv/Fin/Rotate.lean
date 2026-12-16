/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Rotate

/-!
# Cyclic rotation of consecutive blocks

Through `finProdFinEquiv`, the pair `(b, i)` of `Fin m × Fin n` is the position `i + n * b` of
`Fin (m * n)`: the `i`-th position of the `b`-th of `m` consecutive blocks of length `n`. The
cyclic rotation `finRotate (m * n)` moves to the next position of the same block, except that it
moves from the last position of a block to the first position of the next block, and from the last
position of the last block back to the first position of the first block. Words of length `m * n`
read cyclically are thereby the concatenations of `m` words of length `n`, the last letter of each
word followed by the first letter of the next. The position of `finProdFinEquiv (b, i)` within its
block, `Fin.modNat`, is `i`. Within a single block `Fin (n + 1)`, away from the last position, the
rotation `finRotate (n + 1)` is the successor `Fin.succ` read back through `Fin.castSucc`.
-/

public section

namespace Fin

/-- Away from the last position, the cyclic rotation of `Fin (n + 1)` is the successor. -/
theorem castSucc_finRotate_of_ne_last {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ last n) :
    (finRotate (n + 1) i).castSucc = i.succ :=
  Fin.ext (by rw [val_succ, val_castSucc, coe_finRotate_of_ne_last hi])

/-- The position within its block of the index `finProdFinEquiv (b, i)` is `i`. -/
@[simp]
theorem modNat_finProdFinEquiv {m n : ℕ} (b : Fin m) (i : Fin n) :
    (finProdFinEquiv (b, i)).modNat = i := by
  simpa only [finProdFinEquiv_symm_apply] using
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (b, i))

/-- Rotating the positions of `m` consecutive blocks of length `n` cyclically by one moves to the
next position within the same block, and from the last position of a block to the first position
of the cyclically next block. -/
theorem finRotate_finProdFinEquiv {m n : ℕ} (b : Fin m) (i : Fin n) :
    finRotate (m * n) (finProdFinEquiv (b, i)) =
      finProdFinEquiv (if (i : ℕ) + 1 = n then finRotate m b else b, finRotate n i) := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨i, hi⟩ := i
  ext
  simp only [finProdFinEquiv_apply_val, coe_finRotate_eq_ite, apply_ite Fin.val]
  -- The position `i + n * b` is the last one of `Fin (m * n)` exactly when `i` is the last
  -- position of the last block `b`.
  have hlast : i + n * b + 1 = m * n ↔ i + 1 = n ∧ b + 1 = m := by
    refine ⟨fun h ↦ ?_, fun ⟨hi, hb⟩ ↦ by subst hi hb; ring⟩
    have hn : i + 1 = n := by
      by_contra hn
      have : i + 1 < n := by omega
      nlinarith [Nat.mul_le_mul_left n (Nat.succ_le_of_lt hb)]
    refine ⟨hn, ?_⟩
    subst hn
    nlinarith [Nat.mul_le_mul_left (i + 1) (Nat.succ_le_of_lt hb)]
  split_ifs with h₁ h₂ h₃ h₂ h₃
  · simp
  · exact absurd (hlast.1 h₁).2 h₃
  · exact absurd (hlast.1 h₁).1 h₂
  · exact absurd (hlast.2 ⟨h₂, h₃⟩) h₁
  · rw [Nat.mul_succ]
    omega
  · omega

/-- Away from the last position of a block, rotating the positions of consecutive blocks moves to
the next position of the same block. -/
theorem finRotate_finProdFinEquiv_of_ne_last {m n : ℕ} (b : Fin m) {i : Fin (n + 1)}
    (hi : i ≠ last n) :
    finRotate (m * (n + 1)) (finProdFinEquiv (b, i)) = finProdFinEquiv (b, finRotate _ i) := by
  rw [finRotate_finProdFinEquiv, ite_eq_right fun h ↦ hi (Fin.ext (by simp only [val_last]; omega))]

/-- Rotating the positions of consecutive blocks moves from the last position of a block to the
first position of the cyclically next block. -/
theorem finRotate_finProdFinEquiv_last {m n : ℕ} (b : Fin m) :
    finRotate (m * (n + 1)) (finProdFinEquiv (b, last n)) = finProdFinEquiv (finRotate m b, 0) := by
  rw [finRotate_finProdFinEquiv, ite_eq_left (by simp), finRotate_last]

end Fin
