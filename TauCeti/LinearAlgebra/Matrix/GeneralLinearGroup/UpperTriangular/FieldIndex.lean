/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.LevelIndex

/-!
# Block triangular level indices over finite fields

Dividing the two-block index times the order of the initial general linear group by
the number of rectangular matrices leaves a q-Pochhammer product. In a chain, the
entries between distinct later blocks give an additional inverse power of the field order.
-/

public section

open Matrix

namespace TauCeti

variable (N T : Type*) [Fintype N] [DecidableEq N] [Fintype T] [DecidableEq T]
variable (F : Type*) [Field F] [Finite F]

/-- Divide the order of the initial general linear group times the two-block index by
`q ^ (r * (r + t))` to obtain `∏_{i=t+1}^{t+r} (1 - q⁻ⁱ)`, where `r` and `t` are the block sizes. -/
theorem blockTriangularGroup_index_one_mul_card_GL_div_eq_qPochhammer :
    let q : ℚ := Nat.card F
    let r := Fintype.card N
    let t := Fintype.card T
    ((blockTriangularGroup F
      (Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin 1 × T → Fin 2)).index : ℚ) *
      Nat.card (GL N F) / q ^ (r * (r + t)) = qPochhammer (q⁻¹ ^ (t + 1)) q⁻¹ r := by
  intro q r t
  let b : N ⊕ Fin 1 × T → Fin 2 := Sum.elim (fun _ ↦ 0) (·.1.succ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hGL : (Nat.card (GL T F) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hindex := (blockTriangularGroup F b).index_mul_card
  rw [natCard_blockTriangularGroup_sum N T 1 F] at hindex
  have hindex' : ((blockTriangularGroup F b).index : ℚ) *
      (Nat.card (GL N F) * (Nat.card (GL T F) * q ^ (r * t))) =
      Nat.card (GL (N ⊕ Fin 1 × T) F) := by
    simpa [q, r, t, Nat.card_eq_fintype_card, mul_assoc] using congrArg (Nat.cast : ℕ → ℚ) hindex
  have hfull : (Nat.card (GL (N ⊕ Fin 1 × T) F) : ℚ) =
      q ^ ((r + t) * (r + t)) * (qPochhammer q⁻¹ q⁻¹ t *
        qPochhammer (q⁻¹ ^ (t + 1)) q⁻¹ r) := by
    rw [Matrix.natCast_card_GL_eq_pow_mul_qPochhammer hq]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, one_mul]
    have hsplit : qPochhammer q⁻¹ q⁻¹ (r + t) =
        qPochhammer q⁻¹ q⁻¹ t * qPochhammer (q⁻¹ ^ (t + 1)) q⁻¹ r := by
      rw [add_comm r t, qPochhammer_add, pow_succ']
    exact congrArg (q ^ ((r + t) * (r + t)) * ·) hsplit
  apply (div_eq_iff (pow_ne_zero _ hq)).mpr
  apply mul_right_cancel₀ (mul_ne_zero hGL (pow_ne_zero (r * t) hq))
  calc
    _ = (Nat.card (GL (N ⊕ Fin 1 × T) F) : ℚ) := (mul_assoc _ _ _).trans hindex'
    _ = _ := by
      rw [hfull, Matrix.natCast_card_GL_eq_pow_mul_qPochhammer (ι := T) hq]
      have hexp : (r + t) * (r + t) = r * (r + t) + t * t + r * t := by ring
      rw [hexp, pow_add, pow_add]
      ring

/-- Normalize the last block level index by the row weights and the rectangular-matrix
count for each first lift. The result is the `m`th power of the two-block product
`∏_{i=t+1}^{t+r} (1 - q⁻ⁱ)` divided by the field order to the power `m.choose 2 * t²`. -/
theorem blockTriangularGroup_index_ratio_eq_qPochhammer (m : ℕ) :
    let q : ℚ := Nat.card F
    let r := Fintype.card N
    let t := Fintype.card T
    let G (j : ℕ) := (Nat.card (GL (N ⊕ Fin j × T) F) : ℚ)
    let I := ((blockTriangularGroup F
      (Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin m × T → Fin (m + 1))).index : ℚ)
    (I * Nat.card (GL N F) * G 1 ^ m / G m) / (q ^ (r * (r + t))) ^ m =
      qPochhammer (q⁻¹ ^ (t + 1)) q⁻¹ r ^ m / q ^ (m.choose 2 * t ^ 2) := by
  intro q r t G I
  have h := blockTriangularGroup_index_ratio N T m F
  dsimp only at h
  rw [h, div_right_comm, ← div_pow, blockTriangularGroup_index_one_mul_card_GL_div_eq_qPochhammer]
  rw [Nat.card_eq_fintype_card (α := T)]

end TauCeti
