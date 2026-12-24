/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Composition

/-!
# Flattening block matrices: products, columns and elementary perturbations of the identity

Mathlib's `Matrix.comp` flattens an `m × m` matrix whose entries are `ι × ι` matrices to an
`(m × ι) × (m × ι)` matrix. This file records that flattening is multiplicative also for
rectangular outer matrices, where Mathlib's `Matrix.compRingEquiv` covers only square ones, that a
flattened matrix acts separately on each inner column of a vector of matrices, that flattening
respects a decomposition of the outer matrix into four blocks, and how flattening acts on the
identity plus a single block entry that is itself a single entry: `1 + (r Eₐᵦ) Eᵢⱼ` flattens to
`1 + r E₍ᵢ,ₐ₎₍ⱼ,ᵦ₎`.

## Main results

* `Matrix.comp_mul`: `Matrix.comp` of a product of rectangular block matrices.
* `Matrix.comp_mulVec_apply`: a flattened matrix acting on one inner column of a vector of matrices.
* `Matrix.comp_fromBlocks_submatrix_sumProdDistrib`: `Matrix.comp` of `Matrix.fromBlocks A B C D`
  has the flattenings of `A`, `B`, `C` and `D` as its blocks.
* `TauCeti.Matrix.comp_one_add_single_single`: `Matrix.comp` of `1 + (r Eₐᵦ) Eᵢⱼ`.
-/

public section

open Matrix

namespace Matrix

variable {R : Type*} {I J L M : Type*} [Fintype J] [Fintype L]

/-- Flattening `M_{I×J}(M_L(R)) → M_{(I×L)×(J×L)}(R)` is multiplicative, also for rectangular
outer matrices. -/
theorem comp_mul [NonUnitalNonAssocSemiring R] (A : Matrix I J (Matrix L L R))
    (B : Matrix J M (Matrix L L R)) :
    comp I M L L R (A * B) = comp I J L L R A * comp J M L L R B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [comp_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- The flattening of `A` sends the `b`-th inner column `(j, c) ↦ w j c b` of a vector `w` of
matrices to the `b`-th inner column of `A *ᵥ w`. -/
theorem comp_mulVec_apply [NonUnitalNonAssocSemiring R] (A : Matrix I J (Matrix L L R))
    (w : J → Matrix L M R) (i : I) (a : L) (b : M) :
    (comp I J L L R A *ᵥ fun p ↦ w p.1 p.2 b) (i, a) = ∑ j, (A i j * w j) a b := by
  simp only [mulVec, dotProduct, comp_apply, Matrix.mul_apply, Fintype.sum_prod_type]

/-- Flattening a matrix made of four blocks gives the matrix made of the flattened blocks, once the
row indices `(n ⊕ o) × ι` are rewritten as `n × ι ⊕ o × ι`, and the column indices `(l ⊕ m) × κ` as
`l × κ ⊕ m × κ`. -/
theorem comp_fromBlocks_submatrix_sumProdDistrib {n o l m ι κ : Type*}
    (A : Matrix n l (Matrix ι κ R)) (B : Matrix n m (Matrix ι κ R))
    (C : Matrix o l (Matrix ι κ R)) (D : Matrix o m (Matrix ι κ R)) :
    (comp (n ⊕ o) (l ⊕ m) ι κ R (fromBlocks A B C D)).submatrix
        (Equiv.sumProdDistrib n o ι).symm (Equiv.sumProdDistrib l m κ).symm =
      fromBlocks (comp n l ι κ R A) (comp n m ι κ R B) (comp o l ι κ R C) (comp o m ι κ R D) := by
  ext (_ | _) (_ | _) <;> rfl

end Matrix

namespace TauCeti.Matrix

variable {m ι R : Type*} [DecidableEq m] [DecidableEq ι] [Semiring R]

/-- `Matrix.comp` flattens `1 + (r Eₐᵦ) Eᵢⱼ` to `1 + r E₍ᵢ,ₐ₎₍ⱼ,ᵦ₎`. -/
theorem comp_one_add_single_single (i j : m) (a b : ι) (r : R) :
    comp m m ι ι R (1 + single i j (single a b r)) = 1 + single (i, a) (j, b) r := by
  rw [← compAddEquiv_apply, map_add, compAddEquiv_apply, compAddEquiv_apply, comp_one,
    comp_single_single]

end TauCeti.Matrix
