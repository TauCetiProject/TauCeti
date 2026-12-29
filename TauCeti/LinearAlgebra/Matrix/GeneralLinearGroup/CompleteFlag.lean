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
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit

/-!
# The complete flag of an invertible matrix

Let `K` be a field and let `E` be the standard complete flag of `Kⁿ`, whose `i`-th member is spanned
by the first `i` standard basis vectors. An invertible matrix `g` defines the complete flag `g E`,
whose members are the spans of the initial segments of the columns of `g`. This file shows that the
stabilizer of `E` in `GLₙ(K)` is the group `B` of upper triangular matrices, so that `g E = g' E`
exactly when `g⁻¹ g' ∈ B`, and that every complete flag of `Kⁿ` is of the form `g E`. Hence
`g B ↦ g E` is a bijection from the quotient `GLₙ(K) ⧸ B` onto the complete flags of `Kⁿ`.

## Main definitions

* `Matrix.GeneralLinearGroup.flagOf g`: the complete flag `g E`.
* `TauCeti.flagQuotientEquiv K n`: the bijection `g B ↦ g E` from `GLₙ(K) ⧸ B` onto the complete
  flags of `Kⁿ`.

## Main results

* `TauCeti.stabilizer_toFlag_basisFun`: the stabilizer of `E` in `GLₙ(K)` is `B`.
* `Matrix.GeneralLinearGroup.mem_flagOf_iff_span_col`: the members of `g E` are the spans of the
  initial segments of the columns of `g`.
* `Matrix.GeneralLinearGroup.flagOf_eq_flagOf_iff`: `g E = g' E` exactly when `g⁻¹ g' ∈ B`.
* `Matrix.GeneralLinearGroup.instIsPretransitiveFlag`: for a finite type `ι`, the invertible
  matrices indexed by `ι` act transitively on the complete flags of `K^ι`.
* `Matrix.GeneralLinearGroup.flagOf_surjective`: every complete flag of `Kⁿ` is `g E` for some `g`.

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

/-- An invertible matrix over a commutative ring `R` acts on the flags of submodules of `Rᵐ` as the
automorphism `toLin g`. -/
theorem toLin_smul_flag {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m] (g : GL m R)
    (Φ : Flag (Submodule R (m → R))) : toLin g • Φ = g • Φ := by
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
      (g : Matrix (Fin n) (Fin n) K).mulVecLin :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap (toLin g)).trans (coe_toLin g)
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
  rw [flagOf_eq_smul, flagOf_eq_smul, TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer,
    TauCeti.stabilizer_toFlag_basisFun]

/-- For a finite type `ι`, the group of invertible matrices indexed by `ι` acts transitively on the
complete flags of `K^ι`. -/
instance instIsPretransitiveFlag {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsPretransitive (GL ι K) (Flag (Submodule K (ι → K))) :=
  .of_smul_eq toLin.symm fun {h Φ} ↦ by rw [← toLin_smul_flag, MulEquiv.apply_symm_apply]

/-- **Every complete flag of `Kⁿ` is the flag `g E` of an invertible matrix** `g`. -/
theorem flagOf_surjective :
    Function.Surjective (flagOf : GL (Fin n) K → Flag (Submodule K (Fin n → K))) :=
  fun Φ ↦ (surjective_smul (GL (Fin n) K) (Pi.basisFun K (Fin n)).toFlag Φ).imp
    fun g hg ↦ (flagOf_eq_smul g).trans hg

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix.GeneralLinearGroup

variable (K n) in
/-- **The complete flags of `Kⁿ` as a quotient of `GLₙ(K)`**: the bijection `g B ↦ g E` from the
quotient of `GLₙ(K)` by the group `B` of upper triangular matrices onto the complete flags of `Kⁿ`,
where `E` is the standard complete flag. -/
noncomputable def flagQuotientEquiv :
    GL (Fin n) K ⧸ upperTriangularGroup (Fin n) K ≃ Flag (Submodule K (Fin n → K)) :=
  (Subgroup.quotientEquivOfEq (stabilizer_toFlag_basisFun K n).symm).trans
    (quotientStabilizerEquiv (GL (Fin n) K) (Pi.basisFun K (Fin n)).toFlag)

end TauCeti

namespace Matrix.GeneralLinearGroup

open TauCeti

@[simp]
theorem flagQuotientEquiv_mk (g : GL (Fin n) K) :
    flagQuotientEquiv K n (QuotientGroup.mk g) = flagOf g := by
  rw [flagQuotientEquiv, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    quotientStabilizerEquiv_mk, flagOf_eq_smul]

/-- The coset of the flag `g E` is `g B`. -/
@[simp]
theorem flagQuotientEquiv_symm_flagOf (g : GL (Fin n) K) :
    (flagQuotientEquiv K n).symm (flagOf g) = QuotientGroup.mk g := by
  rw [Equiv.symm_apply_eq, flagQuotientEquiv_mk]

/-- The bijection `g B ↦ g E` is equivariant for the action of `GLₙ(K)`. -/
@[simp]
theorem flagQuotientEquiv_smul (g : GL (Fin n) K)
    (x : GL (Fin n) K ⧸ upperTriangularGroup (Fin n) K) :
    flagQuotientEquiv K n (g • x) = g • flagQuotientEquiv K n x := by
  induction x using QuotientGroup.induction_on with
  | H h => rw [MulAction.Quotient.smul_mk, flagQuotientEquiv_mk, flagQuotientEquiv_mk,
      smul_eq_mul, flagOf_mul]

end Matrix.GeneralLinearGroup
