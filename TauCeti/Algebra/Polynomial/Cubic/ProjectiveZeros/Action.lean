/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.ProjectiveZeros.Basic
public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
public import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Transport of projective zeros under the twisted cubic action

For the row-vector convention on binary cubics, a zero of `g • P` is carried to a zero of `P`
by right multiplication by `g`. Mathlib acts on column vectors, so the corresponding projective
map is the action of the transpose of `g`. Restricting this bijection gives
`Cubic.projectiveZerosEquivSmul`, and in particular the number of rational projective zeros is
constant on each twisted `GL₂`-orbit. The statements hold over every field and include the zero
form and zeros at infinity.

## References

* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. **193** (2013), 439–499, §4.
-/

public section

open scoped MatrixGroups LinearAlgebra.Projectivization
open Matrix

namespace Cubic

variable {K : Type*} [Field K] (P : Cubic K)

/-- With row-vector substitution on forms, transposed matrix action transports zeros of the
transformed form to zeros of the original form. -/
@[simp]
theorem transpose_smul_mem_projectiveZeros_iff (g : GL (Fin 2) K)
    (x : ℙ K (Fin 2 → K)) :
    (GeneralLinearGroup.transposeMulEquiv (Fin 2) g).unop • x ∈ P.projectiveZeros ↔
      x ∈ (g • P).projectiveZeros := by
  induction x using Projectivization.ind with
  | h v hv =>
    simp only [Projectivization.smul_mk, mk_mem_projectiveZeros_iff,
      eval_homogenize_toPoly_smul, Units.smul_def,
      GeneralLinearGroup.coe_unop_transposeMulEquiv]
    simp [mulVec_transpose, g.det_ne_zero]

/-- The projective zeros of a transformed cubic are in bijection with those of the original
cubic, by right multiplication of their homogeneous row coordinates. -/
def projectiveZerosEquivSmul (g : GL (Fin 2) K) :
    (g • P).projectiveZeros ≃ P.projectiveZeros :=
  (MulAction.toPerm (GeneralLinearGroup.transposeMulEquiv (Fin 2) g).unop).subtypeEquiv
    fun x ↦ (P.transpose_smul_mem_projectiveZeros_iff g x).symm

/-- The zero-set equivalence has the expected transposed projective action on points. -/
@[simp]
theorem projectiveZerosEquivSmul_apply (g : GL (Fin 2) K)
    (x : (g • P).projectiveZeros) :
    (P.projectiveZerosEquivSmul g x : ℙ K (Fin 2 → K)) =
      (GeneralLinearGroup.transposeMulEquiv (Fin 2) g).unop • (x : ℙ K (Fin 2 → K)) :=
  (rfl)

/-- The inverse zero-set equivalence acts by the inverse transpose matrix. -/
@[simp]
theorem projectiveZerosEquivSmul_symm_apply (g : GL (Fin 2) K)
    (x : P.projectiveZeros) :
    ((P.projectiveZerosEquivSmul g).symm x : ℙ K (Fin 2 → K)) =
      (GeneralLinearGroup.transposeMulEquiv (Fin 2) g).unop⁻¹ • (x : ℙ K (Fin 2 → K)) :=
  (rfl)

/-- Twisted change of variables preserves the number of distinct rational projective zeros.
This holds without a finiteness assumption on the field or a nonzero assumption on the form. -/
@[simp]
theorem ncard_projectiveZeros_smul (g : GL (Fin 2) K) :
    (g • P).projectiveZeros.ncard = P.projectiveZeros.ncard := by
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr (P.projectiveZerosEquivSmul g)

end Cubic
