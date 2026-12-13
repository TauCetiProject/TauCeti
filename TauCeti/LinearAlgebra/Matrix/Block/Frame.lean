/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# A vector in each of the two blocks of `n ⊕ n`

For a vector `w : n → R`, `TauCeti.blockFrame w` is the `(n ⊕ n) × 2` matrix whose first column
is `w` in the first block and zero in the second, and whose second column is zero in the first
block and `w` in the second. It sends `v : Fin 2 → R` to `(v 0 • w, v 1 • w)`
(`TauCeti.blockFrame_mulVec`), so its columns span the submodule `R w ⊕ R w` of `n ⊕ n → R`.
When some entry of `w` is a unit (as for an additive character `ψ`, where `ψ 0 = 1`), the two
columns are linearly independent and this submodule is a copy of `R²`.

If `w` is an eigenvector of `A` with eigenvalue `μ`, the block unipotents `[[1, A], [0, 1]]` and
`[[1, 0], [A, 1]]` preserve `R w ⊕ R w`, and are intertwined by `blockFrame w` with the
transvections `[[1, μ], [0, 1]]` and `[[1, 0], [μ, 1]]`: for instance
`blockFrame w * [[1, μ], [0, 1]] = [[1, A], [0, 1]] * blockFrame w`
(`TauCeti.blockFrame_mul_transvection_zero_one` and
`TauCeti.blockFrame_mul_transvection_one_zero`, with their powers
`TauCeti.blockFrame_mul_transvection_zero_one_pow` and
`TauCeti.blockFrame_mul_transvection_one_zero_pow`). When the columns are independent, this says
that the block unipotents act on `R w ⊕ R w`, in the basis of the two columns, by these
transvections. This computes such block unipotents on an eigenline of `A`, for instance the local
monodromies of a cyclic cover on a character part of its homology.
-/

public section

open Matrix

namespace TauCeti

variable {n R : Type*}

section Zero

variable [Zero R]

/-- The `(n ⊕ n) × 2` matrix whose first column is `w` in the first block and whose second column
is `w` in the second block, all other entries being zero. -/
def blockFrame (w : n → R) : Matrix (n ⊕ n) (Fin 2) R :=
  of fun i k ↦ Sum.elim (fun a ↦ if k = 0 then w a else 0) (fun b ↦ if k = 1 then w b else 0) i

@[simp]
theorem blockFrame_apply_inl (w : n → R) (a : n) (k : Fin 2) :
    blockFrame w (Sum.inl a) k = if k = 0 then w a else 0 :=
  (rfl)

@[simp]
theorem blockFrame_apply_inr (w : n → R) (b : n) (k : Fin 2) :
    blockFrame w (Sum.inr b) k = if k = 1 then w b else 0 :=
  (rfl)

end Zero

section CommSemiring

variable [CommSemiring R]

/-- `blockFrame w` sends `v` to `w` scaled by `v 0` in the first block and by `v 1` in the
second. -/
@[simp]
theorem blockFrame_mulVec (w : n → R) (v : Fin 2 → R) :
    blockFrame w *ᵥ v = Sum.elim (v 0 • w) (v 1 • w) := by
  ext (a | b) <;> simp [mulVec, dotProduct, mul_comm]

end CommSemiring

section CommRing

variable [Fintype n] [DecidableEq n] [CommRing R] {A : Matrix n n R} {w : n → R} {μ : R}

/-- If `w` is an eigenvector of `A` with eigenvalue `μ`, the block matrix `[[1, A], [0, 1]]` acts
on the span of the columns of `blockFrame w` by the transvection `[[1, μ], [0, 1]]`. -/
theorem blockFrame_mul_transvection_zero_one (h : A *ᵥ w = μ • w) :
    blockFrame w * transvection (0 : Fin 2) 1 μ = fromBlocks 1 A 0 1 * blockFrame w := by
  ext (a | b) k
  · have ha := congrFun h a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at ha
    fin_cases k <;>
      simp [Matrix.mul_apply, transvection, Matrix.one_apply, Matrix.single_apply,
        Fintype.sum_sum_type, ha, mul_comm]
  · fin_cases k <;>
      simp [Matrix.mul_apply, transvection, Matrix.one_apply, Matrix.single_apply,
        Fintype.sum_sum_type]

/-- If `w` is an eigenvector of `A` with eigenvalue `μ`, the block matrix `[[1, 0], [A, 1]]` acts
on the span of the columns of `blockFrame w` by the transvection `[[1, 0], [μ, 1]]`. -/
theorem blockFrame_mul_transvection_one_zero (h : A *ᵥ w = μ • w) :
    blockFrame w * transvection (1 : Fin 2) 0 μ = fromBlocks 1 0 A 1 * blockFrame w := by
  ext (a | b) k
  · fin_cases k <;>
      simp [Matrix.mul_apply, transvection, Matrix.one_apply, Matrix.single_apply,
        Fintype.sum_sum_type]
  · have hb := congrFun h b
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hb
    fin_cases k <;>
      simp [Matrix.mul_apply, transvection, Matrix.one_apply, Matrix.single_apply,
        Fintype.sum_sum_type, hb, mul_comm]

/-- The power form of `TauCeti.blockFrame_mul_transvection_zero_one`: if `w` is an eigenvector
of `A` with eigenvalue `μ`, then `blockFrame w` intertwines `[[1, μ], [0, 1]]ʲ` with
`[[1, A], [0, 1]]ʲ`. -/
theorem blockFrame_mul_transvection_zero_one_pow (h : A *ᵥ w = μ • w) (j : ℕ) :
    blockFrame w * transvection (0 : Fin 2) 1 μ ^ j = fromBlocks 1 A 0 1 ^ j * blockFrame w := by
  induction j with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ j ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      blockFrame_mul_transvection_zero_one h, ← Matrix.mul_assoc, ← pow_succ]

/-- The power form of `TauCeti.blockFrame_mul_transvection_one_zero`: if `w` is an eigenvector
of `A` with eigenvalue `μ`, then `blockFrame w` intertwines `[[1, 0], [μ, 1]]ʲ` with
`[[1, 0], [A, 1]]ʲ`. -/
theorem blockFrame_mul_transvection_one_zero_pow (h : A *ᵥ w = μ • w) (j : ℕ) :
    blockFrame w * transvection (1 : Fin 2) 0 μ ^ j = fromBlocks 1 0 A 1 ^ j * blockFrame w := by
  induction j with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ j ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      blockFrame_mul_transvection_one_zero h, ← Matrix.mul_assoc, ← pow_succ]

end CommRing

end TauCeti
