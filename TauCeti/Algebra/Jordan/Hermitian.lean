/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Symmetrized
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Quaternion.Basic
public import TauCeti.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum

/-!
# Jordan algebras of Hermitian matrices

This file defines the Jordan algebra `TauCeti.Jordan.HermitianMatrix n K` of `n × n` Hermitian
matrices over a star ring `K` with `Invertible (2 : K)` as a type synonym of
`selfAdjoint (Matrix n n K)`, equipped with the symmetrized Jordan product
`A * B = ⅟2 * (A * B + B * A)` transported from Mathlib's `SymAlg`.

## Main definitions

* `TauCeti.Jordan.HermitianMatrix n K`: type synonym of `selfAdjoint (Matrix n n K)` carrying the
  Jordan product.
* `TauCeti.Jordan.HermitianMatrix.invertibleTwoMatrix`: the inverse `diagonal (fun _ ↦ ⅟2)` of `2`
  in `Matrix n n K` when `2` is invertible in `K`.
* `TauCeti.Jordan.HermitianMatrix.coordsEquiv`: the `R`-linear equivalence separating diagonal
  self-adjoint entries from strict upper-triangular entries for any linearly ordered index type `n`.

## Main results

* `TauCeti.Jordan.HermitianMatrix.instNonAssocCommRing`,
  `TauCeti.Jordan.HermitianMatrix.instIsCommJordan`,
  `TauCeti.Jordan.HermitianMatrix.instSMulCommClass`,
  `TauCeti.Jordan.HermitianMatrix.instIsScalarTower`: `HermitianMatrix n K` is a unital
  commutative Jordan algebra over any ground ring `R` acting trivially under `star`.
* `TauCeti.Jordan.HermitianMatrix.re_trace_mul_self` and
  `TauCeti.Jordan.HermitianMatrix.re_trace_mul_self_quaternion`: for `RCLike K` (in particular
  `ℝ` and `ℂ`) and `Quaternion ℝ`, the real part of `trace (A * A)` equals the sum of squared
  norms of the entries, yielding `IsFormallyReal (HermitianMatrix n K)`.
* `TauCeti.Jordan.HermitianMatrix.finrank_eq`,
  `TauCeti.Jordan.HermitianMatrix.finrank_eq_of_finrank_selfAdjoint_eq_one`,
  `TauCeti.Jordan.HermitianMatrix.finrank_rclike`, and
  `TauCeti.Jordan.HermitianMatrix.finrank_quaternion`: the real dimension formula
  `dim Herm_m(K) = m + (dim K) * m * (m - 1) / 2` for `K = ℝ, ℂ, Quaternion ℝ`.
-/

public section

namespace TauCeti.Jordan

open Matrix

/-- The Jordan algebra of `n × n` Hermitian matrices over a star additive group `K`, defined as a
type synonym of `selfAdjoint (Matrix n n K)` so that it inherits the additive and module structure
while equipping the carrier with the Jordan product. -/
@[expose] def HermitianMatrix (n K : Type*) [AddGroup K] [StarAddMonoid K] : Type _ :=
  selfAdjoint (Matrix n n K)

namespace HermitianMatrix

section Basic

variable {n K : Type*} [AddGroup K] [StarAddMonoid K]

/-- Construct a `HermitianMatrix` from a Hermitian matrix. -/
def mk (A : Matrix n n K) (h : A.IsHermitian) : HermitianMatrix n K :=
  Subtype.mk A h

/-- The underlying matrix of a Hermitian matrix. -/
def val (A : HermitianMatrix n K) : Matrix n n K := Subtype.val A

@[simp]
theorem val_mk (A : Matrix n n K) (h : A.IsHermitian) : (mk A h).val = A := by rfl

/-- The underlying matrix is Hermitian. -/
theorem isHermitian (A : HermitianMatrix n K) : A.val.IsHermitian :=
  selfAdjoint.mem_iff.mp A.property

/-- Two Hermitian matrices are equal if and only if their underlying matrices are equal. -/
@[ext]
theorem ext {A B : HermitianMatrix n K} (h : A.val = B.val) : A = B :=
  Subtype.ext h

theorem val_injective : Function.Injective (HermitianMatrix.val (n := n) (K := K)) :=
  Subtype.val_injective

/-- Diagonal entries of a Hermitian matrix are self-adjoint. -/
theorem isSelfAdjoint_apply_self (A : HermitianMatrix n K) (i : n) :
    IsSelfAdjoint (A.val i i) :=
  A.isHermitian.apply i i

end Basic

section Additive

variable {n K : Type*} [AddCommGroup K] [StarAddMonoid K]

instance instAddCommGroup : AddCommGroup (HermitianMatrix n K) :=
  inferInstanceAs (AddCommGroup (selfAdjoint (Matrix n n K)))

instance instInhabited : Inhabited (HermitianMatrix n K) :=
  inferInstanceAs (Inhabited (selfAdjoint (Matrix n n K)))

@[simp] theorem val_zero : (0 : HermitianMatrix n K).val = 0 := by rfl
@[simp] theorem val_add (A B : HermitianMatrix n K) : (A + B).val = A.val + B.val := by rfl
@[simp] theorem val_neg (A : HermitianMatrix n K) : (-A).val = -A.val := by rfl
@[simp] theorem val_sub (A B : HermitianMatrix n K) : (A - B).val = A.val - B.val := by rfl
@[simp] theorem val_nsmul (k : ℕ) (A : HermitianMatrix n K) : (k • A).val = k • A.val := by rfl
@[simp] theorem val_zsmul (k : ℤ) (A : HermitianMatrix n K) : (k • A).val = k • A.val := by rfl

section Module

variable {R : Type*} [Semiring R] [Star R] [TrivialStar R] [Module R K] [StarModule R K]

instance instModule : Module R (HermitianMatrix n K) :=
  inferInstanceAs (Module R (selfAdjoint (Matrix n n K)))

@[simp]
theorem val_smul (r : R) (A : HermitianMatrix n K) : (r • A).val = r • A.val := by rfl

/-- The inclusion of `HermitianMatrix n K` into `Matrix n n K` as an `R`-linear map. -/
def toMatrixLinearMap (R : Type*) [Semiring R] [StarMul R] [TrivialStar R]
    [Module R K] [StarModule R K] : HermitianMatrix n K →ₗ[R] Matrix n n K :=
  (selfAdjoint.submodule R (Matrix n n K)).subtype

@[simp]
theorem toMatrixLinearMap_apply (R : Type*) [Semiring R] [StarMul R] [TrivialStar R]
    [Module R K] [StarModule R K] (A : HermitianMatrix n K) :
    toMatrixLinearMap R A = A.val := by rfl

theorem toMatrixLinearMap_injective (R : Type*) [Semiring R] [StarMul R] [TrivialStar R]
    [Module R K] [StarModule R K] :
    Function.Injective (toMatrixLinearMap (n := n) (K := K) R) :=
  Subtype.val_injective

end Module

end Additive

section Jordan

/-- The explicit inverse `diagonal (fun _ ↦ ⅟2)` of `2` in `Matrix n n K`. -/
@[instance_reducible]
def invertibleTwoMatrix (n K : Type*) [Fintype n] [DecidableEq n] [Semiring K]
    [Invertible (2 : K)] : Invertible (2 : Matrix n n K) where
  invOf := Matrix.diagonal fun _ : n ↦ ⅟(2 : K)
  invOf_mul_self := by
    rw [← Matrix.diagonal_ofNat, diagonal_mul_diagonal]
    simp [diagonal_one]
  mul_invOf_self := by
    rw [← Matrix.diagonal_ofNat, diagonal_mul_diagonal]
    simp [diagonal_one]

private theorem diagonal_invOf_two_mul_comm {n K : Type*} [Fintype n] [DecidableEq n] [Semiring K]
    [Invertible (2 : K)] (M : Matrix n n K) :
    Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * M =
      M * Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) := by
  ext i j
  simp only [diagonal_mul, mul_diagonal]
  exact (Commute.ofNat_left 2 (M i j)).invOf_left.eq

/-- The symmetrized product `⅟2 * (A * B + B * A)` of two Hermitian matrices is Hermitian. -/
theorem isHermitian_symMul {n K : Type*} [Fintype n] [DecidableEq n] [Ring K] [StarRing K]
    [Invertible (2 : K)] {A B : Matrix n n K} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A * B + B * A)).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, hA.eq, hB.eq, diagonal_conjTranspose]
  have hdiag : Matrix.diagonal (star fun _ : n ↦ ⅟(2 : K)) =
      Matrix.diagonal fun _ : n ↦ ⅟(2 : K) := by
    congr 1; ext _
    exact ((IsSelfAdjoint.invOf_iff (2 : K)).2 (IsSelfAdjoint.ofNat 2)).star_eq
  rw [hdiag, add_comm (B * A) (A * B), ← diagonal_invOf_two_mul_comm]

section ToSymAlg

/-- Embedding `HermitianMatrix n K` into the symmetrized matrix algebra `(Matrix n n K)ˢʸᵐ`. -/
def toSymAlg {n K : Type*} [AddGroup K] [StarAddMonoid K] (A : HermitianMatrix n K) :
    (Matrix n n K)ˢʸᵐ :=
  SymAlg.sym A.val

theorem toSymAlg_injective {n K : Type*} [AddGroup K] [StarAddMonoid K] :
    Function.Injective (toSymAlg (n := n) (K := K)) :=
  SymAlg.sym_injective.comp val_injective

@[simp]
theorem toSymAlg_zero {n K : Type*} [AddCommGroup K] [StarAddMonoid K] :
    toSymAlg (0 : HermitianMatrix n K) = 0 :=
  SymAlg.sym_zero

@[simp]
theorem toSymAlg_add {n K : Type*} [AddCommGroup K] [StarAddMonoid K]
    (A B : HermitianMatrix n K) :
    toSymAlg (A + B) = toSymAlg A + toSymAlg B :=
  SymAlg.sym_add A.val B.val

@[simp]
theorem toSymAlg_neg {n K : Type*} [AddCommGroup K] [StarAddMonoid K] (A : HermitianMatrix n K) :
    toSymAlg (-A) = -toSymAlg A :=
  SymAlg.sym_neg A.val

@[simp]
theorem toSymAlg_sub {n K : Type*} [AddCommGroup K] [StarAddMonoid K]
    (A B : HermitianMatrix n K) :
    toSymAlg (A - B) = toSymAlg A - toSymAlg B :=
  SymAlg.sym_sub A.val B.val

end ToSymAlg

section OneAndCast

variable {n K : Type*} [DecidableEq n] [Ring K] [StarRing K]

instance instOne : One (HermitianMatrix n K) where
  one := mk 1 isHermitian_one

instance instNatCast : NatCast (HermitianMatrix n K) where
  natCast k := mk (k : Matrix n n K) (by
    rw [Matrix.IsHermitian, ← diagonal_natCast, diagonal_conjTranspose]
    simp)

instance instIntCast : IntCast (HermitianMatrix n K) where
  intCast k := mk (k : Matrix n n K) (by
    rw [Matrix.IsHermitian, ← diagonal_intCast, diagonal_conjTranspose]
    simp)

@[simp] theorem val_one : (1 : HermitianMatrix n K).val = 1 := by rfl
@[simp] theorem val_natCast (k : ℕ) : (k : HermitianMatrix n K).val = (k : Matrix n n K) := by rfl
@[simp] theorem val_intCast (k : ℤ) : (k : HermitianMatrix n K).val = (k : Matrix n n K) := by rfl

@[simp]
theorem toSymAlg_one : toSymAlg (1 : HermitianMatrix n K) = 1 :=
  SymAlg.sym_one

end OneAndCast

section RingStructure

variable {n K : Type*} [Fintype n] [DecidableEq n] [Ring K] [StarRing K] [Invertible (2 : K)]

instance instMul : Mul (HermitianMatrix n K) where
  mul A B :=
    mk (Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A.val * B.val + B.val * A.val))
      (isHermitian_symMul A.isHermitian B.isHermitian)

@[simp]
theorem val_mul (A B : HermitianMatrix n K) :
    (A * B).val = Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A.val * B.val + B.val * A.val) := by
  rfl

theorem val_mul_self (A : HermitianMatrix n K) : (A * A).val = A.val * A.val := by
  let _ : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
  exact SymAlg.unsym_mul_self (SymAlg.sym A.val)

theorem val_mul_eq_smul {R : Type*} [CommRing R] [Invertible (2 : R)] [Module R K]
    [IsScalarTower R K K] [SMulCommClass R K K] (A B : HermitianMatrix n K) :
    (A * B).val = ⅟(2 : R) • (A.val * B.val + B.val * A.val) := by
  ext i j
  simp only [val_mul, diagonal_mul]
  have hinv : ⅟(2 : K) = ⅟(2 : R) • (1 : K) := by
    apply invOf_eq_right_inv
    have h2 : (2 : K) = (2 : R) • (1 : K) := by
      rw [← one_add_one_eq_two, ← one_add_one_eq_two, add_smul, one_smul]
    rw [h2, smul_mul_smul_comm, mul_invOf_self, one_mul, one_smul]
  rw [hinv, smul_mul_assoc, one_mul]
  rfl

@[simp]
theorem toSymAlg_mul (A B : HermitianMatrix n K) :
    letI : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
    toSymAlg (A * B) = toSymAlg A * toSymAlg B := by
  let _ : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
  exact (SymAlg.sym_mul_sym A.val B.val).symm

instance instNonAssocCommRing : NonAssocCommRing (HermitianMatrix n K) where
  __ := instAddCommGroup
  one := 1
  mul := (· * ·)
  natCast := Nat.cast
  intCast := Int.cast
  natCast_zero := ext (by simp)
  natCast_succ k := ext (by simp)
  intCast_ofNat k := ext (by simp)
  intCast_negSucc k := ext (by simp [Int.cast_negSucc])
  one_mul A := by
    let _ : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
    exact toSymAlg_injective (by rw [toSymAlg_mul, toSymAlg_one, one_mul])
  mul_one A := by
    let _ : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
    exact toSymAlg_injective (by rw [toSymAlg_mul, toSymAlg_one, mul_one])
  zero_mul A := by
    let _ : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
    exact toSymAlg_injective (by rw [toSymAlg_mul, toSymAlg_zero, zero_mul])
  mul_zero A := by
    let _ : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
    exact toSymAlg_injective (by rw [toSymAlg_mul, toSymAlg_zero, mul_zero])
  left_distrib A B C := by
    let _ : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
    exact toSymAlg_injective (by
      rw [toSymAlg_mul, toSymAlg_add, toSymAlg_add, toSymAlg_mul, toSymAlg_mul, left_distrib])
  right_distrib A B C := by
    let _ : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
    exact toSymAlg_injective (by
      rw [toSymAlg_mul, toSymAlg_add, toSymAlg_add, toSymAlg_mul, toSymAlg_mul, right_distrib])
  mul_comm A B := by
    let _ : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
    exact toSymAlg_injective (by rw [toSymAlg_mul, toSymAlg_mul, mul_comm])

instance instIsCommJordan : IsCommJordan (HermitianMatrix n K) where
  lmul_comm_rmul_rmul A B := by
    let _ : Invertible (2 : Matrix n n K) := invertibleTwoMatrix n K
    have hmul (X Y : HermitianMatrix n K) : toSymAlg (X * Y) = toSymAlg X * toSymAlg Y :=
      (SymAlg.sym_mul_sym X.val Y.val).symm
    apply toSymAlg_injective
    simp only [hmul]
    exact IsCommJordan.lmul_comm_rmul_rmul (toSymAlg A) (toSymAlg B)

instance instSMulCommClass {R : Type*} [CommSemiring R] [Star R] [TrivialStar R]
    [Module R K] [StarModule R K] [SMulCommClass R K K] [IsScalarTower R K K] :
    SMulCommClass R (HermitianMatrix n K) (HermitianMatrix n K) where
  smul_comm r A B := by
    ext i j
    simp only [smul_eq_mul, val_smul, val_mul, Matrix.smul_mul, ← smul_add,
      diagonal_mul, Matrix.smul_apply, mul_smul_comm]

instance instIsScalarTower {R : Type*} [CommSemiring R] [Star R] [TrivialStar R]
    [Module R K] [StarModule R K] [IsScalarTower R K K] [SMulCommClass R K K] :
    IsScalarTower R (HermitianMatrix n K) (HermitianMatrix n K) where
  smul_assoc r A B := by
    ext i j
    simp only [smul_eq_mul, val_smul, val_mul, Matrix.smul_mul, ← smul_add,
      diagonal_mul, Matrix.smul_apply, mul_smul_comm]

end RingStructure

end Jordan

section RealDiagonalAndTrace

section RCLike

variable {n K : Type*} [RCLike K]

/-- Diagonal entries of a Hermitian matrix over an `RCLike` field have zero imaginary part. -/
theorem im_apply_self (A : HermitianMatrix n K) (i : n) : RCLike.im (A.val i i) = 0 :=
  RCLike.conj_eq_iff_im.mp (A.isHermitian.apply i i)

/-- Diagonal entries of a Hermitian matrix over an `RCLike` field are real. -/
theorem ofReal_re_apply_self (A : HermitianMatrix n K) (i : n) :
    ((RCLike.re (A.val i i) : ℝ) : K) = A.val i i :=
  RCLike.conj_eq_iff_re.mp (A.isHermitian.apply i i)

/-- For a Hermitian matrix over an `RCLike` field, `re (trace (A * A))` equals the sum of squared
norms of its entries. -/
theorem re_trace_mul_self [Fintype n] [DecidableEq n] (A : HermitianMatrix n K) :
    RCLike.re (Matrix.trace (A * A).val) = ∑ i, ∑ j, ‖A.val i j‖ ^ 2 := by
  rw [val_mul_self, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A.val j i = star (A.val i j) := by
    simpa [star_star] using congrArg star (A.isHermitian.apply i j)
  rw [hij, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

instance instIsFormallyRealRCLike [Fintype n] [DecidableEq n] :
    IsFormallyReal (HermitianMatrix n K) := by
  let f : HermitianMatrix n K →+ ℝ :=
    { toFun := fun A ↦ RCLike.re (Matrix.trace A.val)
      map_zero' := by simp
      map_add' := fun A B ↦ by simp [Matrix.trace_add] }
  refine IsFormallyReal.of_map_mul_self_pos f fun A hA ↦ ?_
  change 0 < RCLike.re (Matrix.trace (A * A).val)
  rw [re_trace_mul_self]
  have hnonneg : 0 ≤ ∑ i : n, ∑ j : n, ‖A.val i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hA ?_
  have hsum := hzero.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsum
  ext i j
  have hi := hsum i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hi
  simpa using hi j (Finset.mem_univ j)

end RCLike

section Quaternion

variable {n : Type*}

/-- `2` is invertible in a quaternion algebra whenever `2` is invertible in the base ring. -/
instance instInvertibleTwoQuaternion {R : Type*} [CommRing R] [Invertible (2 : R)]
    {c₁ c₂ c₃ : R} : Invertible (2 : QuaternionAlgebra R c₁ c₂ c₃) :=
  IsScalarTower.invertibleAlgebraCoeNat R (QuaternionAlgebra R c₁ c₂ c₃) 2

/-- Diagonal entries of a quaternionic Hermitian matrix have zero `i`-component. -/
theorem imI_apply_self (A : HermitianMatrix n (Quaternion ℝ)) (i : n) :
    (A.val i i).imI = 0 := by
  have h := congrArg QuaternionAlgebra.imI (A.isHermitian.apply i i)
  simp only [QuaternionAlgebra.imI_star] at h
  exact eq_zero_of_neg_eq h

/-- Diagonal entries of a quaternionic Hermitian matrix have zero `j`-component. -/
theorem imJ_apply_self (A : HermitianMatrix n (Quaternion ℝ)) (i : n) :
    (A.val i i).imJ = 0 := by
  have h := congrArg QuaternionAlgebra.imJ (A.isHermitian.apply i i)
  simp only [QuaternionAlgebra.imJ_star] at h
  exact eq_zero_of_neg_eq h

/-- Diagonal entries of a quaternionic Hermitian matrix have zero `k`-component. -/
theorem imK_apply_self (A : HermitianMatrix n (Quaternion ℝ)) (i : n) :
    (A.val i i).imK = 0 := by
  have h := congrArg QuaternionAlgebra.imK (A.isHermitian.apply i i)
  simp only [QuaternionAlgebra.imK_star] at h
  exact eq_zero_of_neg_eq h

/-- Diagonal entries of a quaternionic Hermitian matrix are real scalars. -/
theorem coe_re_apply_self (A : HermitianMatrix n (Quaternion ℝ)) (i : n) :
    ((A.val i i).re : Quaternion ℝ) = A.val i i :=
  (QuaternionAlgebra.star_eq_self.mp (A.isHermitian.apply i i)).symm

/-- For a quaternionic Hermitian matrix, `(trace (A * A)).re` equals the sum of squared quaternion
norms of its entries. -/
theorem re_trace_mul_self_quaternion [Fintype n] [DecidableEq n]
    (A : HermitianMatrix n (Quaternion ℝ)) :
    (Matrix.trace (A * A).val).re = ∑ i, ∑ j, Quaternion.normSq (A.val i j) := by
  rw [val_mul_self, Matrix.trace]
  change (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1 : ℝ)) (∑ i, (A.val * A.val).diag i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A.val j i = star (A.val i j) := by
    simpa [star_star] using congrArg star (A.isHermitian.apply i j)
  rw [hij]
  exact (Quaternion.normSq_def (a := A.val i j)).symm

instance instIsFormallyRealQuaternion [Fintype n] [DecidableEq n] :
    IsFormallyReal (HermitianMatrix n (Quaternion ℝ)) := by
  let f : HermitianMatrix n (Quaternion ℝ) →+ ℝ :=
    { toFun := fun A ↦ (Matrix.trace A.val).re
      map_zero' := by simp
      map_add' := fun A B ↦ by simp [Matrix.trace_add] }
  refine IsFormallyReal.of_map_mul_self_pos f fun A hA ↦ ?_
  change 0 < (Matrix.trace (A * A).val).re
  rw [re_trace_mul_self_quaternion]
  have hnonneg : 0 ≤ ∑ i : n, ∑ j : n, Quaternion.normSq (A.val i j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Quaternion.normSq_nonneg (a := A.val i j)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hA ?_
  have hsum := hzero.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Quaternion.normSq_nonneg (a := A.val i j))] at hsum
  refine ext (Matrix.ext fun i j ↦ ?_)
  have hi := hsum i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Quaternion.normSq_nonneg (a := A.val i j)] at hi
  exact Quaternion.normSq_eq_zero.mp (hi j (Finset.mem_univ j))

end Quaternion

end RealDiagonalAndTrace

section CoordinatesAndDimension

/-- Linear equivalence decomposing a Hermitian matrix over a linearly ordered index type into its
self-adjoint diagonal entries and its strict upper-triangular entries. -/
def coordsEquiv (R : Type*) [CommRing R] [StarRing R] [TrivialStar R]
    {n K : Type*} [LinearOrder n] [AddCommGroup K] [StarAddMonoid K]
    [Module R K] [StarModule R K] :
    HermitianMatrix n K ≃ₗ[R] (n → selfAdjoint K) × ({p : n × n // p.fst < p.snd} → K) where
  toFun A := (fun i ↦ ⟨A.val i i, A.isHermitian.apply i i⟩, fun p ↦ A.val p.val.fst p.val.snd)
  invFun x :=
    mk (Matrix.of fun i j ↦
      if h : i = j then (x.fst i).val
      else if hlt : i < j then x.snd ⟨(i, j), hlt⟩
      else star (x.snd ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩)) (by
      rw [Matrix.IsHermitian]
      ext i j
      simp only [conjTranspose_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hne1 : j ≠ i := ne_of_gt hlt
        have hlt1 : ¬ j < i := not_lt.mpr (le_of_lt hlt)
        have hne2 : i ≠ j := ne_of_lt hlt
        simp [hne1, hlt1, hne2, hlt]
      · simp [(x.fst i).property.star_eq]
      · have hne1 : j ≠ i := ne_of_lt hgt
        have hne2 : i ≠ j := ne_of_gt hgt
        have hlt2 : ¬ i < j := not_lt.mpr (le_of_lt hgt)
        simp [hne1, hgt, hne2, hlt2])
  left_inv A := by
    ext i j
    simp only [val_mk, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [ne_of_lt hlt, hlt]
    · simp
    · simp [ne_of_gt hgt, not_lt.mpr (le_of_lt hgt), A.isHermitian.apply i j]
  right_inv x := by
    refine Prod.ext ?_ ?_
    · ext i; simp [val_mk]
    · ext p
      have hlt : p.val.fst < p.val.snd := p.property
      simp [val_mk, ne_of_lt hlt, hlt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instModuleFinite {R n K : Type*} [Field R] [StarRing R] [TrivialStar R] [Finite n]
    [AddCommGroup K] [StarAddMonoid K] [Module R K] [StarModule R K] [Module.Finite R K] :
    Module.Finite R (HermitianMatrix n K) :=
  Module.Finite.of_injective (toMatrixLinearMap R) (toMatrixLinearMap_injective R)

/-- General dimension formula for `HermitianMatrix (Fin m) K` over a field `R` with trivial star. -/
theorem finrank_eq (R : Type*) [Field R] [StarRing R] [TrivialStar R]
    (m : ℕ) (K : Type*) [AddCommGroup K] [StarAddMonoid K]
    [Module R K] [StarModule R K] [Module.Finite R K] :
    Module.finrank R (HermitianMatrix (Fin m) K) =
      m * Module.finrank R (selfAdjoint K) + Module.finrank R K * (m * (m - 1) / 2) := by
  have : Module.Finite R (selfAdjoint K) :=
    Module.Finite.of_injective (selfAdjoint.submodule R K).subtype Subtype.coe_injective
  have hcard : Fintype.card {p : Fin m × Fin m // p.fst < p.snd} = m * (m - 1) / 2 := by
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
      Nat.choose_two_right]
  rw [(coordsEquiv R (n := Fin m) (K := K)).finrank_eq, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin,
    hcard, mul_comm (m * (m - 1) / 2)]

/-- When the self-adjoint part of `K` is `1`-dimensional over `R`, the dimension of
`HermitianMatrix (Fin m) K` is `m + Module.finrank R K * m * (m - 1) / 2`. -/
theorem finrank_eq_of_finrank_selfAdjoint_eq_one (R : Type*) [Field R] [StarRing R]
    [TrivialStar R] (m : ℕ) (K : Type*) [AddCommGroup K] [StarAddMonoid K]
    [Module R K] [StarModule R K] [Module.Finite R K]
    (h1 : Module.finrank R (selfAdjoint K) = 1) :
    Module.finrank R (HermitianMatrix (Fin m) K) =
      m + Module.finrank R K * m * (m - 1) / 2 := by
  rw [finrank_eq, h1, mul_one, mul_assoc (Module.finrank R K),
    Nat.mul_div_assoc _ (Nat.even_mul_pred_self m).two_dvd]

/-- The self-adjoint elements of an `RCLike` field form a `1`-dimensional real vector space. -/
theorem finrank_selfAdjoint_rclike (K : Type*) [RCLike K] :
    Module.finrank ℝ (selfAdjoint K) = 1 := by
  let e : selfAdjoint K ≃ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ RCLike.re x.val
      invFun := fun r ↦ ⟨(r : K), by rw [selfAdjoint.mem_iff, RCLike.star_def, RCLike.conj_ofReal]⟩
      left_inv := fun x ↦ Subtype.ext (RCLike.conj_eq_iff_re.mp x.property)
      right_inv := fun r ↦ RCLike.ofReal_re r
      map_add' := fun x y ↦ map_add RCLike.re x.val y.val
      map_smul' := fun r x ↦ by simp [RCLike.smul_re] }
  rw [e.finrank_eq, Module.finrank_self]

/-- The self-adjoint quaternions form a `1`-dimensional real vector space. -/
theorem finrank_selfAdjoint_quaternion :
    Module.finrank ℝ (selfAdjoint (Quaternion ℝ)) = 1 := by
  let e : selfAdjoint (Quaternion ℝ) ≃ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.val.re
      invFun := fun r ↦ ⟨(r : Quaternion ℝ), by simp [selfAdjoint.mem_iff]⟩
      left_inv := fun x ↦ Subtype.ext (QuaternionAlgebra.star_eq_self.mp x.property).symm
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- Real dimension of `Herm_m(K)` for any `RCLike` field `K` (`ℝ` or `ℂ`). -/
theorem finrank_rclike (m : ℕ) (K : Type*) [RCLike K] :
    Module.finrank ℝ (HermitianMatrix (Fin m) K) =
      m + Module.finrank ℝ K * m * (m - 1) / 2 :=
  finrank_eq_of_finrank_selfAdjoint_eq_one ℝ m K (finrank_selfAdjoint_rclike K)

/-- Real dimension of `Herm_m(Quaternion ℝ)`. -/
theorem finrank_quaternion (m : ℕ) :
    Module.finrank ℝ (HermitianMatrix (Fin m) (Quaternion ℝ)) =
      m + Module.finrank ℝ (Quaternion ℝ) * m * (m - 1) / 2 :=
  finrank_eq_of_finrank_selfAdjoint_eq_one ℝ m (Quaternion ℝ) finrank_selfAdjoint_quaternion

end CoordinatesAndDimension

section Examples

-- Roadmap §0.2 check: in `Herm_2(ℝ)` with `E = diag(1, 0)` and `X = !![0, 1; 1, 0]`,
-- `E * X = (1 / 2) • X` and `X * X = 1`.
example :
    let E : HermitianMatrix (Fin 2) ℝ := mk (Matrix.diagonal ![1, 0]) (by simp)
    let X : HermitianMatrix (Fin 2) ℝ := mk !![0, 1; 1, 0] (by
      rw [Matrix.IsHermitian]
      ext i j; fin_cases i <;> fin_cases j <;> simp)
    E * X = (1 / 2 : ℝ) • X ∧ X * X = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [val_mul, val_mk, val_smul, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [val_mul, val_mk, val_one, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

-- Verify that `Herm_m(ℝ)`, `Herm_m(ℂ)`, and `Herm_m(ℍ)` carry the full EJA carrier structure.
example (m : ℕ) :
    IsCommJordan (HermitianMatrix (Fin m) ℝ) ∧
    Module.Finite ℝ (HermitianMatrix (Fin m) ℝ) ∧
    IsFormallyReal (HermitianMatrix (Fin m) ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

example (m : ℕ) :
    IsCommJordan (HermitianMatrix (Fin m) ℂ) ∧
    Module.Finite ℝ (HermitianMatrix (Fin m) ℂ) ∧
    IsFormallyReal (HermitianMatrix (Fin m) ℂ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

example (m : ℕ) :
    IsCommJordan (HermitianMatrix (Fin m) (Quaternion ℝ)) ∧
    Module.Finite ℝ (HermitianMatrix (Fin m) (Quaternion ℝ)) ∧
    IsFormallyReal (HermitianMatrix (Fin m) (Quaternion ℝ)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end Examples

end HermitianMatrix

end TauCeti.Jordan
