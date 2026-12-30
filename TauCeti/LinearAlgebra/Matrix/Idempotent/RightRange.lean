/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
import TauCeti.Algebra.Group.Idempotent

/-!
# Finitely generated projective right modules from column ranges of idempotent matrices

Let `R` be a semiring. A matrix `M : Matrix m n R` acts on column vectors `n → R` on the left by
`v ↦ M *ᵥ v`, which is linear for the right `R`-module structure (`Module Rᵐᵒᵖ`), given by
`M.mulVecBilin R Rᵐᵒᵖ`. Transferring across `Matrix.rangeVecMulLinearTransposeMapOpEquiv`, this
file proves projectivity of the column range of an idempotent matrix
(`IsIdempotentElem.mem_range_mulVecBilin_iff`,
`IsIdempotentElem.projective_range_mulVecBilin`, `IsIdempotentElem.eq_sum_smul_col`) and the
projective presentation `Module.Finite.exists_linearEquiv_range_mulVecBilin`.

For a finite pairwise commuting family of idempotent matrices, the fixed vectors of their product
are the vectors fixed by every factor (`Matrix.noncommProd_mulVec_eq_self_iff`), and the column
range of the product is the intersection of the column ranges for any compatible scalar action
(`Matrix.range_mulVecBilin_noncommProd`) and in particular for `Matrix.mulVecLin` over a commutative
semiring (`Matrix.range_mulVecLin_noncommProd`).

## References

* J. Rosenberg, *Algebraic K-Theory and Its Applications*, §1.2.
* C. A. Weibel, *The K-book*, Chapter I, §2, and Chapter II, §2.
* B. Blackadar, *K-Theory for Operator Algebras*, §4.6.
-/

public section

open LinearMap Matrix MulOpposite

section ColumnRange

variable {R : Type*} [Semiring R] {ι : Type*} [Fintype ι]

/-- The column range of an idempotent matrix `e` consists of the column vectors fixed by `e`. -/
theorem IsIdempotentElem.mem_range_mulVecBilin_iff {e : Matrix ι ι R} (he : IsIdempotentElem e)
    {v : ι → R} : v ∈ range (e.mulVecBilin R Rᵐᵒᵖ) ↔ e *ᵥ v = v :=
  (he.mulVecBilin R Rᵐᵒᵖ).mem_range_iff

/-- The column range of an idempotent matrix over `R` is a projective right `R`-module. -/
theorem IsIdempotentElem.projective_range_mulVecBilin {e : Matrix ι ι R}
    (he : IsIdempotentElem e) : Module.Projective Rᵐᵒᵖ (range (e.mulVecBilin R Rᵐᵒᵖ)) :=
  letI : Module.Projective Rᵐᵒᵖ (range (e.transpose.map op).vecMulLinear) :=
    he.matrix_transpose_map_op.projective_range_vecMulLinear
  Module.Projective.of_equiv (rangeVecMulLinearTransposeMapOpEquiv e)

/-- Every vector `v` in the column range of an idempotent matrix `e` is the right-linear
combination `∑ j, op (v j) • e.col j` of the columns of `e`. -/
theorem IsIdempotentElem.eq_sum_smul_col {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (v : range (e.mulVecBilin R Rᵐᵒᵖ)) :
    v = ∑ j, op ((v : ι → R) j) •
      (⟨e.col j, e.col_mem_range_mulVecBilin j⟩ : range (e.mulVecBilin R Rᵐᵒᵖ)) := by
  ext1
  rw [Submodule.coe_sum]
  simp_rw [Submodule.coe_smul]
  exact (he.mem_range_mulVecBilin_iff.mp v.property).symm.trans (Matrix.mulVec_eq_sum _ _)

end ColumnRange

section NoncommProd

open Function

variable {n ι R : Type*} [Fintype n] [DecidableEq n]

/-- A vector is fixed by a finite product of pairwise commuting idempotent matrices iff it is fixed
by every factor. -/
theorem Matrix.noncommProd_mulVec_eq_self_iff [Semiring R] (s : Finset ι)
    (P : ι → Matrix n n R) (hP : ∀ i ∈ s, IsIdempotentElem (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) (v : n → R) :
    s.noncommProd P hC *ᵥ v = v ↔ ∀ i ∈ s, P i *ᵥ v = v :=
  ⟨fun hv i hi => by rw [← hv, mulVec_mulVec, Finset.mul_noncommProd_of_mem s P hC hi (hP i hi)],
   fun hv => Finset.noncommProd_induction s P hC (fun X => X *ᵥ v = v)
     (fun _ _ ha hb => by rw [← mulVec_mulVec, hb, ha]) (one_mulVec v) hv⟩

/-- The column range of a finite product of pairwise commuting idempotent matrices is the
intersection of the column ranges of the factors, for any compatible scalar action
`Matrix.mulVecBilin R S`. -/
theorem Matrix.range_mulVecBilin_noncommProd (R S : Type*) {A : Type*}
    [Semiring R] [Semiring S] [Semiring A] [Module R A] [Module S A]
    [SMulCommClass S R A] [SMulCommClass S A A] [IsScalarTower R A A]
    (s : Finset ι) (P : ι → Matrix n n A) (hP : ∀ i ∈ s, IsIdempotentElem (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) :
    LinearMap.range ((s.noncommProd P hC).mulVecBilin R S) =
      ⨅ i ∈ s, LinearMap.range ((P i).mulVecBilin R S) := by
  ext v
  simp only [Submodule.mem_iInf,
    ((s.isIdempotentElem_noncommProd P hP hC).mulVecBilin R S).mem_range_iff,
    mulVecBilin_apply, Matrix.noncommProd_mulVec_eq_self_iff s P hP hC]
  exact forall₂_congr fun i hi => by
    rw [((hP i hi).mulVecBilin R S).mem_range_iff, mulVecBilin_apply]

/-- The column range of a finite product of pairwise commuting idempotent matrices over a
commutative semiring is the intersection of the column ranges of the factors. -/
theorem Matrix.range_mulVecLin_noncommProd [CommSemiring R] (s : Finset ι)
    (P : ι → Matrix n n R) (hP : ∀ i ∈ s, IsIdempotentElem (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) :
    LinearMap.range (s.noncommProd P hC).mulVecLin =
      ⨅ i ∈ s, LinearMap.range (P i).mulVecLin :=
  Matrix.range_mulVecBilin_noncommProd R R s P hP hC

end NoncommProd

namespace Module.Finite

variable (R P : Type*) [Semiring R] [AddCommMonoid P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P]
  [Module.Projective Rᵐᵒᵖ P]

/-- **Finitely generated projective right modules come from idempotent matrices.** Every finitely
generated projective right `R`-module is `Rᵐᵒᵖ`-linearly isomorphic to the column range of an
idempotent square matrix over `R`. -/
theorem exists_linearEquiv_range_mulVecBilin :
    ∃ (n : ℕ) (e : Matrix (Fin n) (Fin n) R), IsIdempotentElem e ∧
      Nonempty (P ≃ₗ[Rᵐᵒᵖ] LinearMap.range (e.mulVecBilin R Rᵐᵒᵖ)) := by
  obtain ⟨n, e', he', ⟨ψ⟩⟩ := exists_linearEquiv_range_vecMulLinear Rᵐᵒᵖ P
  let e : Matrix (Fin n) (Fin n) R := (RingEquiv.mopMatrix e').unop
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem, ← op_inj, op_mul, op_unop]
    exact (he'.map RingEquiv.mopMatrix).eq
  have htr : e.transpose.map op = e' := by
    ext i j; simp [e]
  exact ⟨n, e, he, ⟨ψ.trans (htr ▸ rangeVecMulLinearTransposeMapOpEquiv e)⟩⟩

end Module.Finite
