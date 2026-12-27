/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Products with block diagonal matrices

Restricting a product with a block diagonal factor only requires the corresponding diagonal
block of that factor. In particular, commutation with a block diagonal matrix preserves
vanishing on the diagonal blocks.
-/

public section

namespace Matrix

section BlockProducts

variable {n o κ R : Type*} [Fintype n] {p : n → κ}

/-- If `M` is block diagonal for the partition `p`, the block of `M * Λ` with rows labelled `a`
and columns selected by `q` is the diagonal block `a` of `M` times that block of `Λ`. -/
theorem toBlock_mul_of_forall_ne_apply_eq_zero_left [NonUnitalNonAssocSemiring R]
    [DecidableEq κ] {M : Matrix n n R} {Λ : Matrix n o R} (hM : ∀ i j, p i ≠ p j → M i j = 0)
    (a : κ) (q : o → Prop) :
    (M * Λ).toBlock (p · = a) q = M.toSquareBlock p a * Λ.toBlock (p · = a) q := by
  refine toBlock_mul_of_mul_eq_zero M Λ _ (p · = a) q fun i j _ hi hj _ ↦ ?_
  rw [hM i j (hi.trans_ne (Ne.symm hj)), zero_mul]

/-- If `M` is block diagonal for the partition `p`, the block of `Λ * M` with rows selected by `q`
and columns labelled `b` is the corresponding block of `Λ` times the diagonal block `b` of `M`. -/
theorem toBlock_mul_of_forall_ne_apply_eq_zero_right [NonUnitalNonAssocSemiring R]
    [DecidableEq κ] {M : Matrix n n R} {Λ : Matrix o n R} (hM : ∀ i j, p i ≠ p j → M i j = 0)
    (q : o → Prop) (b : κ) :
    (Λ * M).toBlock q (p · = b) = Λ.toBlock q (p · = b) * M.toSquareBlock p b := by
  refine toBlock_mul_of_mul_eq_zero Λ M q (p · = b) _ fun _ i j _ hi hj ↦ ?_
  rw [hM i j (fun h ↦ hi (h.trans hj)), mul_zero]

end BlockProducts

/-- If `M` is block diagonal and `Λ` vanishes on the diagonal blocks of the partition `p`, then
so does the commutator `M * Λ - Λ * M`. -/
theorem mul_sub_mul_apply_eq_zero_of_forall_ne_apply_eq_zero
    {n κ R : Type*} [Fintype n] [NonUnitalNonAssocRing R] {p : n → κ}
    {M Λ : Matrix n n R} (hM : ∀ i j, p i ≠ p j → M i j = 0)
    (hΛ : ∀ i j, p i = p j → Λ i j = 0) {i j : n} (hij : p i = p j) : (M * Λ - Λ * M) i j = 0 := by
  classical
  have hz : Λ.toBlock (p · = p i) (p · = p i) = 0 := by
    ext a b
    exact hΛ a b (a.property.trans b.property.symm)
  have hl := toBlock_mul_of_forall_ne_apply_eq_zero_left (Λ := Λ) hM (p i) (p · = p i)
  have hr := toBlock_mul_of_forall_ne_apply_eq_zero_right (Λ := Λ) hM (p · = p i) (p i)
  rw [hz, Matrix.mul_zero] at hl
  rw [hz, Matrix.zero_mul] at hr
  rw [Matrix.sub_apply, sub_eq_zero]
  exact congrFun₂ (hl.trans hr.symm) ⟨i, rfl⟩ ⟨j, hij.symm⟩

end Matrix
