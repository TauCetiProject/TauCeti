/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Translates of rows and columns under a matrix representation

A group homomorphism `π : G →* GL n k` moves a column `z` to `π(a) z` and a row `x` to
`x π(a)⁻¹`. Two translates of a column agree exactly when `π(a⁻¹ b)` fixes the column, and two
translates of a row agree exactly when `π(a⁻¹ b)` fixes the row; so the translates of a vector are
indexed by the cosets of its stabiliser.

## Main results

* `MonoidHom.vecMul_inv_eq_vecMul_inv_iff`: `x π(a)⁻¹ = x π(b)⁻¹ ↔ x π(a⁻¹ b) = x`.
* `MonoidHom.mulVec_eq_mulVec_iff`: `π(a) z = π(b) z ↔ π(a⁻¹ b) z = z`.
* `MonoidHom.mem_map_conj_iff_vecMul_eq`, `MonoidHom.mem_map_conj_iff_mulVec_eq`: if `S` is the
  stabiliser of a vector, then `a S a⁻¹` is the stabiliser of its translate by `a`.

## Provenance

These lemmas supply the stabiliser bookkeeping of grh-lean's
`New.norm_sq_sum_tmul_eq_card_mul_sum` and `New.re_sum_addChar_dotProduct_mul_le`
(https://github.com/lsernau/grh-lean at commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC, file `src/New/Spanning/SecondMoment/PositiveType.lean`), where the row translates are
expressed with the inverse transpose `New.invTransposeGL`.
-/

public section

open Matrix

namespace MonoidHom

variable {G : Type*} [Group G]

variable {n k : Type*} [Fintype n] [DecidableEq n] [Semiring k]

/-- The translates `x π(a)⁻¹` of a row agree exactly when `π(a⁻¹ b)` fixes the row. -/
theorem vecMul_inv_eq_vecMul_inv_iff (π : G →* GL n k) (x : n → k) (a b : G) :
    x ᵥ* (π a⁻¹ : Matrix n n k) = x ᵥ* (π b⁻¹ : Matrix n n k) ↔
      x ᵥ* (π (a⁻¹ * b) : Matrix n n k) = x := by
  have hvm (v : n → k) (g h : G) :
      v ᵥ* (π g : Matrix n n k) ᵥ* (π h : Matrix n n k) = v ᵥ* (π (g * h) : Matrix n n k) := by
    rw [vecMul_vecMul, map_mul, Units.val_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [hvm] using congrArg (· ᵥ* (π b : Matrix n n k)) h
  · simpa [hvm, h] using congrArg (· ᵥ* (π b⁻¹ : Matrix n n k)) h

/-- The translates `π(a) z` of a column agree exactly when `π(a⁻¹ b)` fixes the column. -/
theorem mulVec_eq_mulVec_iff (π : G →* GL n k) (z : n → k) (a b : G) :
    (π a : Matrix n n k) *ᵥ z = (π b : Matrix n n k) *ᵥ z ↔
      (π (a⁻¹ * b) : Matrix n n k) *ᵥ z = z := by
  have hmv (v : n → k) (g h : G) :
      (π g : Matrix n n k) *ᵥ (π h : Matrix n n k) *ᵥ v = (π (g * h) : Matrix n n k) *ᵥ v := by
    rw [mulVec_mulVec, map_mul, Units.val_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [hmv] using (congrArg ((π a⁻¹ : Matrix n n k) *ᵥ ·) h).symm
  · simpa [hmv, h] using (congrArg ((π a : Matrix n n k) *ᵥ ·) h).symm

/-- If the subgroup `S` is the stabiliser of a row `x`, then the conjugate `a S a⁻¹` is the
stabiliser of its translate `x π(a)⁻¹`. -/
theorem mem_map_conj_iff_vecMul_eq (π : G →* GL n k) {S : Subgroup G} {x : n → k}
    (hS : ∀ g, g ∈ S ↔ x ᵥ* (π g : Matrix n n k) = x) (a g : G) :
    g ∈ S.map (MulAut.conj a).toMonoidHom ↔
      x ᵥ* (π a⁻¹ : Matrix n n k) ᵥ* (π g : Matrix n n k) = x ᵥ* (π a⁻¹ : Matrix n n k) := by
  have h := vecMul_inv_eq_vecMul_inv_iff π x (g⁻¹ * a) a
  rw [_root_.mul_inv_rev, inv_inv, map_mul, Units.val_mul, ← vecMul_vecMul] at h
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hS, h]

/-- If the subgroup `S` is the stabiliser of a column `z`, then the conjugate `a S a⁻¹` is the
stabiliser of its translate `π(a) z`. -/
theorem mem_map_conj_iff_mulVec_eq (π : G →* GL n k) {S : Subgroup G} {z : n → k}
    (hS : ∀ g, g ∈ S ↔ (π g : Matrix n n k) *ᵥ z = z) (a g : G) :
    g ∈ S.map (MulAut.conj a).toMonoidHom ↔
      (π g : Matrix n n k) *ᵥ (π a : Matrix n n k) *ᵥ z = (π a : Matrix n n k) *ᵥ z := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hS, mul_assoc, ← mulVec_eq_mulVec_iff,
    map_mul, Units.val_mul, ← mulVec_mulVec]
  exact eq_comm

end MonoidHom
