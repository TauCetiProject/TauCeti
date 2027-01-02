/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Module (Matrix n n R) (n → R)` through `Matrix.mulVec` is the action restricted below.
public import Mathlib.LinearAlgebra.Matrix.Action
-- `GL` occurs in every statement below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `SpecialLinearGroup` occurs in the transitivity statement over a field.
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
-- `SubMulAction` carries the action on the nonzero vectors.
public import Mathlib.GroupTheory.GroupAction.SubMulAction
-- `Subgroup.index` and `MulAction.index_stabilizer_of_transitive` occur in the stabilizer-index
-- formula below.
public import Mathlib.GroupTheory.Index
-- `Nat.card` occurs in the count below.
public import Mathlib.SetTheory.Cardinal.Finite
-- Non-public: `Units.mem_nonZeroSubMul`, `Units.coe_nonZeroSubMul`, `Units.natCard_nonZeroSubMul`,
-- `SubMulAction.isPretransitive_iff`, and `SubMulAction.orbit_eq_coe`, inside proofs only.
import TauCeti.GroupTheory.GroupAction.SubMulAction
-- Non-public: extending an isomorphism of lines to the whole space, inside the transitivity proof.
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
-- Non-public: a right-linear automorphism of coordinate vectors is an invertible matrix, inside the
-- transitivity proof.
import TauCeti.LinearAlgebra.Matrix.ToLin
-- Non-public: transposition into the opposite ring, inside the
-- transitivity proof for rows.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Opposite

/-!
# The general linear group permuting the nonzero vectors

An invertible matrix carries a nonzero vector to a nonzero vector, because it has an inverse; so
`GL n R` acts on the nonzero vectors of `n → R`. The underlying `GL n R`-set is Mathlib's
`Units.nonZeroSubMul (Matrix n n R) (n → R)`, the nonzero vectors under the units of
`Matrix n n R` acting through the `Matrix.mulVec` action of `Mathlib.LinearAlgebra.Matrix.Action`,
and the permutation representation it carries is Mathlib's `MulAction.toPermHom`.

Faithfulness of that representation follows from `Matrix.instFaithfulSMul` (in
`TauCeti.LinearAlgebra.Matrix.Action`), `Units.instFaithfulSMul`, and
`Units.nonZeroSubMul.faithfulSMul` (in `TauCeti.GroupTheory.GroupAction.SubMulAction`); import
those modules to obtain it. Over a finite semiring the set being permuted has
`|R| ^ |n| - 1` elements, which can make the representation surjective in small cases; the
two-dimensional worked case, `GL₂(𝔽₂) ≅ S₃`, is in
`TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/FieldCardTwo.lean`.

## Main definitions

* `TauCeti.nonZeroSubMulEquivFinThree`: a numbering of the three nonzero vectors in dimension two
  over a semiring with two elements.

## Main results

* `TauCeti.natCard_nonZeroSubMul_fin_two_of_card_eq_two`: in dimension two over a semiring with
  two elements, there are three nonzero vectors. In general there are `|R| ^ |n| - 1` of them, by
  `Units.natCard_nonZeroSubMul` and `Nat.card_fun`.
* `TauCeti.exists_smul_eq_of_ne_zero` and `TauCeti.isPretransitive_nonZeroSubMul`: over a
  division ring the action on the nonzero vectors is transitive.
* `TauCeti.exists_row_eq_of_ne_zero`: over a division ring, every nonzero vector is a prescribed
  row of some invertible matrix; `TauCeti.exists_row_eq_of_ne_zero_fin_two` is the case of a pair
  of coordinates.
* `TauCeti.exists_vecMul_eq_of_ne_zero`: over a division ring, `GL n D` acts transitively on the
  nonzero rows from the right.
* `TauCeti.exists_specialLinearGroup_smul_eq_of_ne_zero`: over a field, when `Fintype.card n ≠ 1`,
  already the determinant-one matrices act transitively on the nonzero vectors.
* `TauCeti.orbit_eq_compl_zero`: over a division ring, the `GL n D`-orbit of any nonzero vector is
  `{0}ᶜ`.
* `TauCeti.index_stabilizer_vector_eq_card_pow_sub_one`: over a division ring `D`, the stabilizer
  in `GL n D` of a nonzero vector has index `Nat.card D ^ Fintype.card n - 1` (counting the
  nonzero vectors when `D` is finite, and equal to `0` when `D` is infinite since `Subgroup.index`
  returns `0` for an infinite quotient).

## Provenance

`TauCeti.orbit_eq_compl_zero` and `TauCeti.index_stabilizer_vector_eq_card_pow_sub_one` are
adapted from `New.index_stabilizer_GL_vector` in
`grh/src/Lib/General/LinearAlgebra/TensorChains.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/TensorChains.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from finite fields to
arbitrary division rings.
-/

public section

open Matrix

namespace TauCeti

section FinTwo

variable {R : Type*} [Semiring R]

/-- **A plane over a semiring with two elements has three nonzero vectors.** -/
theorem natCard_nonZeroSubMul_fin_two_of_card_eq_two (hR : Nat.card R = 2) :
    Nat.card (Units.nonZeroSubMul (Matrix (Fin 2) (Fin 2) R) (Fin 2 → R)) = 3 := by
  rw [Units.natCard_nonZeroSubMul, Nat.card_fun, hR, Nat.card_fin]
  decide

/-- **A numbering of the three nonzero vectors of a plane over a semiring with two elements.**
The numbering is an arbitrary choice. -/
noncomputable def nonZeroSubMulEquivFinThree (hR : Nat.card R = 2) :
    Units.nonZeroSubMul (Matrix (Fin 2) (Fin 2) R) (Fin 2 → R) ≃ Fin 3 := by
  have : Finite R := Nat.finite_of_card_ne_zero (by omega)
  exact Finite.equivFinOfCardEq (natCard_nonZeroSubMul_fin_two_of_card_eq_two hR)

end FinTwo

variable {n : Type*} [Fintype n] [DecidableEq n]

section DivisionRing

variable {D : Type*} [DivisionRing D]

/-- **Invertible matrices act transitively on the nonzero vectors** over a division ring: any
nonzero vector of `n → D` is carried to any other by some element of `GL n D`. -/
theorem exists_smul_eq_of_ne_zero {v w : n → D} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : GL n D, g • v = w := by
  -- `Matrix.mulVec` commutes with the right scalar action of `D`, so we work over `Dᵐᵒᵖ`. Extend
  -- the `Dᵐᵒᵖ`-linear isomorphism of the right lines through `v` and `w` sending `v` to `w` to an
  -- automorphism `f` of `n → D`, as in `Projectivization.linearEquiv_is_two_pretransitive` of
  -- `Mathlib.LinearAlgebra.Projectivization.Action`, and take the invertible matrix of `f`.
  obtain ⟨f, hf⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton Dᵐᵒᵖ _ v hv).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton Dᵐᵒᵖ _ w hw))
  have hfv : f v = w := by
    have h1 : (LinearEquiv.toSpanNonzeroSingleton Dᵐᵒᵖ _ v hv).symm _ = 1 :=
      LinearEquiv.coord_self Dᵐᵒᵖ _ v hv
    simpa [h1] using (hf ⟨v, Submodule.mem_span_singleton_self v⟩).symm
  refine ⟨matrixLinearEquivOp.symm f, ?_⟩
  rw [Units.smul_def, Matrix.smul_eq_mulVec, ← matrixLinearEquivOp_apply,
    MulEquiv.apply_symm_apply, hfv]

/-- **Invertible matrices act transitively on the nonzero rows** over a division ring: any nonzero
row `v` is carried to any other by right multiplication by some element of `GL n D`. -/
theorem exists_vecMul_eq_of_ne_zero {v w : n → D} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : GL n D, v ᵥ* (g : Matrix n n D) = w := by
  -- Over `Dᵐᵒᵖ` some `h` carries the column `v` to the column `w`; transpose it back to `D`.
  have hop {u : n → D} (hu : u ≠ 0) : MulOpposite.op ∘ u ≠ 0 := fun h ↦
    hu (funext fun j ↦ MulOpposite.op_injective (congrFun h j))
  obtain ⟨h, hh⟩ := exists_smul_eq_of_ne_zero (hop hv) (hop hw)
  obtain ⟨g, hg⟩ := GeneralLinearGroup.transposeOpEquiv.surjective (MulOpposite.op h)
  obtain rfl : (GeneralLinearGroup.transposeOpEquiv g).unop = h := congrArg MulOpposite.unop hg
  refine ⟨g, funext fun j ↦ MulOpposite.op_injective ?_⟩
  simpa [Units.smul_def, mulVec, vecMul, dotProduct] using congrFun hh j

/-- **Completing a nonzero row to an invertible matrix** over a division ring: any nonzero vector
of `n → D` is the row `i` of some element of `GL n D`. -/
theorem exists_row_eq_of_ne_zero {v : n → D} (hv : v ≠ 0) (i : n) :
    ∃ g : GL n D, (g : Matrix n n D).row i = v := by
  obtain ⟨g, hg⟩ := exists_vecMul_eq_of_ne_zero
    (Pi.single_ne_zero_iff.mpr one_ne_zero : (Pi.single i 1 : n → D) ≠ 0) hv
  exact ⟨g, by rw [← hg, single_one_vecMul]⟩

/-- **Completing a nonzero pair to an invertible `2 × 2` matrix** over a division ring: a pair
`(x, y)` that is not `(0, 0)` is the row `i` of some element of `GL (Fin 2) D`. This is
`exists_row_eq_of_ne_zero` in coordinates. -/
theorem exists_row_eq_of_ne_zero_fin_two {x y : D} (hxy : x ≠ 0 ∨ y ≠ 0) (i : Fin 2) :
    ∃ g : GL (Fin 2) D, g i 0 = x ∧ g i 1 = y := by
  obtain ⟨g, hg⟩ := exists_row_eq_of_ne_zero (v := ![x, y]) (by simpa [← not_and_or] using hxy) i
  exact ⟨g, congrFun hg 0, congrFun hg 1⟩

/-- The action of `GL n D` on the nonzero vectors of `n → D` is transitive. -/
instance isPretransitive_nonZeroSubMul :
    MulAction.IsPretransitive (GL n D) (Units.nonZeroSubMul (Matrix n n D) (n → D)) :=
  SubMulAction.isPretransitive_iff.2 fun _ _ hv hw ↦
    exists_smul_eq_of_ne_zero (Units.mem_nonZeroSubMul.1 hv) (Units.mem_nonZeroSubMul.1 hw)

/-- The orbit of a nonzero vector `u : n → D` under `GL n D` is the set `{0}ᶜ` of all nonzero
vectors. -/
theorem orbit_eq_compl_zero {u : n → D} (hu : u ≠ 0) :
    MulAction.orbit (GL n D) u = {0}ᶜ := by
  rw [SubMulAction.orbit_eq_coe (p := Units.nonZeroSubMul (Matrix n n D) (n → D))
    (Units.mem_nonZeroSubMul.2 hu), Units.coe_nonZeroSubMul]

/-- Over a division ring `D`, the stabilizer in `GL n D` of a nonzero vector `u : n → D` has index
`Nat.card D ^ Fintype.card n - 1`: when `D` is finite this counts the nonzero vectors in `n → D`,
and when `D` is infinite both sides are `0` (`Subgroup.index` returns `0` for an infinite
quotient). -/
theorem index_stabilizer_vector_eq_card_pow_sub_one {u : n → D} (hu : u ≠ 0) :
    (MulAction.stabilizer (GL n D) u).index = Nat.card D ^ Fintype.card n - 1 := by
  rw [← SubMulAction.stabilizer_of_subMul
      (⟨u, Units.mem_nonZeroSubMul.2 hu⟩ : Units.nonZeroSubMul (Matrix n n D) (n → D)),
    MulAction.index_stabilizer_of_transitive, Units.natCard_nonZeroSubMul, Nat.card_fun,
    Nat.card_eq_fintype_card (α := n)]

end DivisionRing

section Field

variable {K : Type*} [Field K]

/-- **Determinant-one matrices act transitively on the nonzero vectors** over a field when
`Fintype.card n ≠ 1`: any nonzero vector of `n → K` is carried to any other by some element of
`SpecialLinearGroup n K`. -/
theorem exists_specialLinearGroup_smul_eq_of_ne_zero (hn : Fintype.card n ≠ 1) {v w : n → K}
    (hv : v ≠ 0) (hw : w ≠ 0) : ∃ g : SpecialLinearGroup n K, g • v = w := by
  -- A nonzero vector gives a coordinate `i`; since `|n| ≠ 1`, there is a second coordinate `j ≠ i`.
  obtain ⟨i, -⟩ := Function.ne_iff.mp hv
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp <|
    lt_of_le_of_ne (Fintype.card_pos_iff.mpr ⟨i⟩) hn.symm
  obtain ⟨j, hji⟩ := exists_ne i
  -- Move `eᵢ` to `v` and `w` in `GL n K`, then adjust the determinant on coordinate `j` while
  -- fixing `eᵢ`.
  have hei : (Pi.single i (1 : K) : n → K) ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  obtain ⟨g₁, hg₁⟩ := exists_smul_eq_of_ne_zero hei hv
  obtain ⟨g₂, hg₂⟩ := exists_smul_eq_of_ne_zero hei hw
  let d : K := g₂.val.det⁻¹ * g₁.val.det
  let D : Matrix n n K := Matrix.diagonal (Function.update 1 j d)
  have hDdet : D.det = d := by
    simp [D, Matrix.det_diagonal, Finset.prod_update_of_mem]
  have hDei : D *ᵥ Pi.single i 1 = Pi.single i 1 := by
    ext k
    by_cases hk : k = i <;>
      simp [D, Matrix.mulVec_diagonal, Function.update_apply, hk, hji.symm]
  refine ⟨SpecialLinearGroup.mk (g₂.val * D * (g₁⁻¹ : GL n K).val) ?_, ?_⟩
  · simp [Matrix.det_mul, hDdet, d, mul_assoc, g₁.det_ne_zero, g₂.det_ne_zero]
  · have hg₁' : (g₁⁻¹ : GL n K).val *ᵥ v = Pi.single i 1 := by
      simpa only [Units.smul_def, Matrix.smul_eq_mulVec] using
        (inv_smul_eq_iff.mpr hg₁.symm : g₁⁻¹ • v = Pi.single i 1)
    rw [SpecialLinearGroup.smul_def, SpecialLinearGroup.coe_mk, Matrix.smul_eq_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg₁', hDei]
    simpa only [Units.smul_def, Matrix.smul_eq_mulVec] using hg₂

end Field

end TauCeti
