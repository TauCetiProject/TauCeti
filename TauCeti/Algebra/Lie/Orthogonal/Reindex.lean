/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
import TauCeti.Algebra.Lie.Orthogonal.Basic

/-!
# Exchanging the two blocks of the indefinite orthogonal Lie algebra

Exchanging the two blocks of indices of `p ⊕ q` turns the Gram matrix `diag(1_p, -1_q)` into the
negative of `diag(1_q, -1_p)`. A form and its negative have the same skew-adjoint matrices, so
the isomorphism `Matrix.reindexLieEquiv` for `Equiv.sumComm p q` carries `𝔰𝔬(p, q)` onto
`𝔰𝔬(q, p)`.

## Main definitions

* `LieAlgebra.Orthogonal.so'Comm`: the isomorphism `𝔰𝔬(p, q) ≃ 𝔰𝔬(q, p)`.

## Main results

* `LieAlgebra.Orthogonal.map_reindexLieEquiv_sumComm_so'`: exchanging the blocks carries
  `𝔰𝔬(p, q)` onto `𝔰𝔬(q, p)`.
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Orthogonal

variable (p q R : Type*) [CommRing R] [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- Exchanging the two blocks of indices carries `𝔰𝔬(p, q)` onto `𝔰𝔬(q, p)`. -/
@[simp]
theorem map_reindexLieEquiv_sumComm_so' :
    (so' p q R).map (reindexLieEquiv (Equiv.sumComm p q)).toLieHom = so' q p R := by
  ext A
  obtain ⟨B, rfl⟩ := (reindexLieEquiv (Equiv.sumComm p q)).surjective A
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right]
  simp only [mem_so'_iff_forall, reindexLieEquiv_apply, reindex_apply, submatrix_apply,
    Sum.forall, indefiniteDiagonal, diagonal_apply_eq, Equiv.sumComm_symm, Equiv.sumComm_apply,
    Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr, mul_one, one_mul, mul_neg, neg_mul,
    neg_neg, neg_eq_iff_eq_neg, forall_and]
  tauto

/-- The isomorphism `𝔰𝔬(p, q) ≃ 𝔰𝔬(q, p)` exchanging the two blocks of indices. -/
def so'Comm : so' p q R ≃ₗ⁅R⁆ so' q p R :=
  LieEquiv.ofSubalgebras _ _ (reindexLieEquiv (Equiv.sumComm p q))
    (map_reindexLieEquiv_sumComm_so' p q R)

variable {p q R}

/-- The underlying matrix of `so'Comm p q R X` is that of `X` with its two blocks of indices
exchanged. -/
@[simp]
theorem coe_so'Comm_apply (X : so' p q R) :
    (so'Comm p q R X : Matrix (q ⊕ p) (q ⊕ p) R) =
      (X : Matrix (p ⊕ q) (p ⊕ q) R).submatrix Sum.swap Sum.swap :=
  (rfl)

/-- The inverse of the exchange of blocks is the exchange of blocks. -/
@[simp]
theorem so'Comm_symm : (so'Comm p q R).symm = so'Comm q p R :=
  (rfl)

end LieAlgebra.Orthogonal
