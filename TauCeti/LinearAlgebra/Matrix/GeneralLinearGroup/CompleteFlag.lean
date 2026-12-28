/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.LinearAlgebra.GeneralLinearGroup.CompleteFlag
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit

/-!
# The complete flag of an invertible matrix

Let `K` be a field and let `E` be the standard complete flag of `Kⁿ`, whose `i`-th member is spanned
by the first `i` standard basis vectors. An invertible matrix `g` defines the complete flag `g E`,
whose members are the spans of the initial segments of the columns of `g`. This file shows that the
stabilizer of `E` in `GLₙ(K)` is the group `B` of upper triangular matrices, so that `g E = g' E`
exactly when `g⁻¹ g' ∈ B`. Hence `g B ↦ g E` embeds the quotient `GLₙ(K) ⧸ B` into the complete
flags of `Kⁿ`, with image the set of the flags of the bases of `Kⁿ`.

## Main definitions

* `Matrix.GeneralLinearGroup.flagOf g`: the complete flag `g E`.
* `TauCeti.flagQuotientEmbedding K n`: the embedding `g B ↦ g E` of `GLₙ(K) ⧸ B` into the complete
  flags of `Kⁿ`.

## Main results

* `TauCeti.stabilizer_toFlag_basisFun`: the stabilizer of `E` in `GLₙ(K)` is `B`.
* `Matrix.GeneralLinearGroup.mem_flagOf_iff_span_col`: the members of `g E` are the spans of the
  initial segments of the columns of `g`.
* `Matrix.GeneralLinearGroup.flagOf_eq_flagOf_iff`: `g E = g' E` exactly when `g⁻¹ g' ∈ B`.
* `Matrix.GeneralLinearGroup.range_flagOf`: the flags `g E` are the flags of the bases of `Kⁿ`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.10. Stanley uses the flag of row spaces and lower triangular matrices; the statements
  here are the transposes.
* The flag of an invertible matrix is, up to this transposition, `rowCompleteFlag` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/BruhatDecomposition.lean` of
  `AxiomMath/EnumerativeCombinatorics` (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Matrix Module MulAction
open scoped Pointwise

variable {K : Type*} [Field K] {n : ℕ}

namespace Matrix.GeneralLinearGroup

/-- An invertible matrix acts on the flags of subspaces of `Kᵐ` as the automorphism `toLin g`. -/
theorem toLin_smul_flag {m : Type*} [Fintype m] [DecidableEq m] (g : GL m K)
    (Φ : Flag (Submodule K (m → K))) : toLin g • Φ = g • Φ := by
  ext p
  simp only [Flag.coe_pointwise_smul, Set.mem_smul_set, toLin_smul_submodule]

/-- The complete flag `g E` of `Kⁿ` attached to an invertible matrix `g`, where `E` is the standard
complete flag: its `i`-th member is spanned by the first `i` columns of `g`. -/
noncomputable def flagOf (g : GL (Fin n) K) : Flag (Submodule K (Fin n → K)) :=
  ((Pi.basisFun K (Fin n)).map (LinearMap.GeneralLinearGroup.toLinearEquiv (toLin g))).toFlag

/-- The flag `g E` is the flag of the image of the standard basis under `g`. -/
theorem flagOf_def (g : GL (Fin n) K) :
    flagOf g = ((Pi.basisFun K (Fin n)).map
      (LinearMap.GeneralLinearGroup.toLinearEquiv (toLin g))).toFlag :=
  (rfl)

/-- The flag `g E` is the translate of the standard complete flag `E` by `g`. -/
theorem flagOf_eq_smul (g : GL (Fin n) K) : flagOf g = g • (Pi.basisFun K (Fin n)).toFlag := by
  rw [← toLin_smul_flag, Basis.units_smul_toFlag, flagOf_def]

/-- If the flag of a basis `b` is `g E`, then the `i`-th member of the flag of `b` is the image
under `g` of the `i`-th member of the standard flag. -/
theorem flag_eq_map_of_flagOf_eq_toFlag {g : GL (Fin n) K} {b : Basis (Fin n) K (Fin n → K)}
    (h : flagOf g = b.toFlag) (i : Fin (n + 1)) :
    b.flag i = ((Pi.basisFun K (Fin n)).flag i).map (g : Matrix (Fin n) (Fin n) K).mulVecLin := by
  have hg : (LinearMap.GeneralLinearGroup.toLinearEquiv (toLin g) : (Fin n → K) →ₗ[K] Fin n → K) =
      (g : Matrix (Fin n) (Fin n) K).mulVecLin := by
    ext; simp
  rw [← Basis.toFlag_eq_toFlag_iff.mp ((flagOf_def g).symm.trans h), Basis.flag_map, hg]

/-- The members of the flag `g E` are the images under `g` of the members of the standard complete
flag. -/
@[simp]
theorem mem_flagOf {g : GL (Fin n) K} {p : Submodule K (Fin n → K)} :
    p ∈ flagOf g ↔
      ∃ i, ((Pi.basisFun K (Fin n)).flag i).map (g : Matrix (Fin n) (Fin n) K).mulVecLin = p := by
  rw [flagOf_def, Basis.mem_toFlag]
  simp only [flag_eq_map_of_flagOf_eq_toFlag (flagOf_def g)]

/-- The members of the flag `g E` are the spans of the initial segments of the columns of `g`. -/
theorem mem_flagOf_iff_span_col {g : GL (Fin n) K} {p : Submodule K (Fin n → K)} :
    p ∈ flagOf g ↔ ∃ i : Fin (n + 1),
      Submodule.span K ((g : Matrix (Fin n) (Fin n) K).col '' {j | j.castSucc < i}) = p := by
  simp [Basis.flag, Submodule.map_span, Set.image_image]

@[simp]
theorem flagOf_one : flagOf (1 : GL (Fin n) K) = (Pi.basisFun K (Fin n)).toFlag := by
  rw [flagOf_eq_smul, one_smul]

/-- The map `g ↦ g E` is equivariant for left multiplication. -/
theorem flagOf_mul (g h : GL (Fin n) K) : flagOf (g * h) = g • flagOf h := by
  rw [flagOf_eq_smul, flagOf_eq_smul, mul_smul]

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix.GeneralLinearGroup

variable (K n) in
/-- **The stabilizer of the standard complete flag** of `Kⁿ` in `GLₙ(K)` is the group of upper
triangular matrices. -/
theorem stabilizer_toFlag_basisFun :
    stabilizer (GL (Fin n) K) (Pi.basisFun K (Fin n)).toFlag = upperTriangularGroup (Fin n) K := by
  ext g
  rw [mem_stabilizer_iff, ← toLin_smul_flag, ← mem_stabilizer_iff,
    Basis.mem_stabilizer_units_toFlag_iff, UpperTriangularGroup.mem_iff, coe_toLin,
    LinearMap.toMatrix_eq_toMatrix', toMatrix'_mulVecLin]

end TauCeti

namespace Matrix.GeneralLinearGroup

/-- **Two invertible matrices have the same flag** exactly when they differ by an upper triangular
matrix on the right. -/
theorem flagOf_eq_flagOf_iff {g g' : GL (Fin n) K} :
    flagOf g = flagOf g' ↔ g⁻¹ * g' ∈ TauCeti.upperTriangularGroup (Fin n) K := by
  rw [← TauCeti.stabilizer_toFlag_basisFun, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff,
    flagOf_eq_smul, flagOf_eq_smul, eq_comm]

/-- The flags `g E` of invertible matrices are the complete flags of the bases of `Kⁿ`. -/
theorem range_flagOf :
    Set.range (flagOf : GL (Fin n) K → _) =
      Set.range (Basis.toFlag : Basis (Fin n) K (Fin n → K) → _) := by
  ext Φ
  rw [Set.mem_range, Set.mem_range, ← (Pi.basisFun K (Fin n)).mem_orbit_units_toFlag_iff,
    mem_orbit_iff, toLin.surjective.exists]
  simp only [flagOf_eq_smul, toLin_smul_flag]

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix.GeneralLinearGroup

variable (K n) in
/-- The embedding `g B ↦ g E` of the quotient of `GLₙ(K)` by the group `B` of upper triangular
matrices into the complete flags of `Kⁿ`, where `E` is the standard complete flag. -/
noncomputable def flagQuotientEmbedding :
    GL (Fin n) K ⧸ upperTriangularGroup (Fin n) K ↪ Flag (Submodule K (Fin n → K)) where
  toFun x := Quotient.liftOn' x flagOf fun _ _ h ↦
    flagOf_eq_flagOf_iff.mpr (QuotientGroup.leftRel_apply.mp h)
  inj' := by
    rintro ⟨g⟩ ⟨g'⟩ h
    exact QuotientGroup.eq.mpr (flagOf_eq_flagOf_iff.mp h)

@[simp]
theorem flagQuotientEmbedding_mk (g : GL (Fin n) K) :
    flagQuotientEmbedding K n (QuotientGroup.mk g) = flagOf g :=
  (rfl)

/-- The embedding `g B ↦ g E` is equivariant for the action of `GLₙ(K)`. -/
@[simp]
theorem flagQuotientEmbedding_smul (g : GL (Fin n) K)
    (x : GL (Fin n) K ⧸ upperTriangularGroup (Fin n) K) :
    flagQuotientEmbedding K n (g • x) = g • flagQuotientEmbedding K n x := by
  induction x using QuotientGroup.induction_on with
  | H h => rw [MulAction.Quotient.smul_mk, flagQuotientEmbedding_mk, flagQuotientEmbedding_mk,
      smul_eq_mul, flagOf_mul]

/-- The image of the embedding `g B ↦ g E` consists of the flags `g E`. -/
@[simp]
theorem range_flagQuotientEmbedding :
    Set.range (flagQuotientEmbedding K n) = Set.range flagOf := by
  rw [← QuotientGroup.mk_surjective.range_comp]
  exact congrArg Set.range (funext flagQuotientEmbedding_mk)

end TauCeti
