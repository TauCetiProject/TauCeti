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
public import TauCeti.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.NormNum

/-!
# Jordan algebras of Hermitian matrices

This file defines the Jordan algebra `TauCeti.Jordan.HermitianMatrix n K` of `n × n` Hermitian
matrices over a star ring `K` with `Invertible (2 : K)`, equipped with the symmetrized Jordan
product `A * B = ⅟2 * (A * B + B * A)` transported from Mathlib's `SymAlg`.

## Main definitions

* `TauCeti.Jordan.HermitianMatrix n K`: the type of `n × n` Hermitian matrices over `K`, carrying
  the Jordan product.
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

/-- The Jordan algebra of `n × n` Hermitian matrices over a star type `K`. -/
structure HermitianMatrix (n K : Type*) [Star K] where
  /-- The underlying matrix of a Hermitian matrix. -/
  val : Matrix n n K
  /-- The underlying matrix is Hermitian. -/
  isHermitian : val.IsHermitian

namespace HermitianMatrix

/-- Two Hermitian matrices are equal if and only if their underlying matrices are equal. -/
@[ext]
theorem ext {n K : Type*} [Star K] {A B : HermitianMatrix n K} (h : A.val = B.val) : A = B := by
  cases A
  cases B
  simpa using h

theorem val_injective {n K : Type*} [Star K] :
    Function.Injective (HermitianMatrix.val (n := n) (K := K)) :=
  fun _ _ h ↦ ext h

/-- Diagonal entries of a Hermitian matrix are self-adjoint. -/
theorem isSelfAdjoint_apply_self {n K : Type*} [Star K] (A : HermitianMatrix n K) (i : n) :
    IsSelfAdjoint (A.val i i) :=
  A.isHermitian.apply i i

section Additive

variable {n K : Type*} [AddCommGroup K] [StarAddMonoid K]

instance instZero : Zero (HermitianMatrix n K) where
  zero := ⟨0, isHermitian_zero⟩

instance instInhabited : Inhabited (HermitianMatrix n K) := ⟨0⟩

instance instAdd : Add (HermitianMatrix n K) where
  add A B := ⟨A.val + B.val, A.isHermitian.add B.isHermitian⟩

instance instNeg : Neg (HermitianMatrix n K) where
  neg A := ⟨-A.val, A.isHermitian.neg⟩

instance instSub : Sub (HermitianMatrix n K) where
  sub A B := ⟨A.val - B.val, A.isHermitian.sub B.isHermitian⟩

instance instNSMul : SMul ℕ (HermitianMatrix n K) where
  smul k A := ⟨k • A.val, by
    rw [Matrix.IsHermitian, conjTranspose_nsmul, A.isHermitian.eq]⟩

instance instZSMul : SMul ℤ (HermitianMatrix n K) where
  smul k A := ⟨k • A.val, by
    rw [Matrix.IsHermitian, conjTranspose_zsmul, A.isHermitian.eq]⟩

@[simp] theorem val_zero : (0 : HermitianMatrix n K).val = 0 := rfl
@[simp] theorem val_add (A B : HermitianMatrix n K) : (A + B).val = A.val + B.val := rfl
@[simp] theorem val_neg (A : HermitianMatrix n K) : (-A).val = -A.val := rfl
@[simp] theorem val_sub (A B : HermitianMatrix n K) : (A - B).val = A.val - B.val := rfl
@[simp] theorem val_nsmul (k : ℕ) (A : HermitianMatrix n K) : (k • A).val = k • A.val := rfl
@[simp] theorem val_zsmul (k : ℤ) (A : HermitianMatrix n K) : (k • A).val = k • A.val := rfl

instance instAddCommGroup : AddCommGroup (HermitianMatrix n K) :=
  val_injective.addCommGroup HermitianMatrix.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

section Module

variable {R : Type*} [Semiring R] [Star R] [TrivialStar R] [Module R K] [StarModule R K]

instance instSMul : SMul R (HermitianMatrix n K) where
  smul r A := ⟨r • A.val, by
    rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, A.isHermitian.eq]⟩

@[simp]
theorem val_smul (r : R) (A : HermitianMatrix n K) : (r • A).val = r • A.val := rfl

instance instModule : Module R (HermitianMatrix n K) :=
  val_injective.module R
    { toFun := HermitianMatrix.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- The inclusion of `HermitianMatrix n K` into `Matrix n n K` as an `R`-linear map. -/
def toMatrixLinearMap (R : Type*) [Semiring R] [Star R] [TrivialStar R]
    [Module R K] [StarModule R K] : HermitianMatrix n K →ₗ[R] Matrix n n K where
  toFun := HermitianMatrix.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toMatrixLinearMap_apply (R : Type*) [Semiring R] [Star R] [TrivialStar R]
    [Module R K] [StarModule R K] (A : HermitianMatrix n K) :
    toMatrixLinearMap R A = A.val := (rfl)

theorem toMatrixLinearMap_injective (R : Type*) [Semiring R] [Star R] [TrivialStar R]
    [Module R K] [StarModule R K] :
    Function.Injective (toMatrixLinearMap (n := n) (K := K) R) :=
  val_injective

end Module

end Additive

section Jordan

private theorem commute_invOf_two {K : Type*} [Semiring K] [Invertible (2 : K)] (x : K) :
    Commute (⅟(2 : K)) x := by
  have h2 : Commute (2 : K) x := by
    rw [← one_add_one_eq_two]
    exact (Commute.one_left x).add_left (Commute.one_left x)
  exact h2.invOf_left

private theorem star_invOf_two {K : Type*} [Semiring K] [StarRing K] [Invertible (2 : K)] :
    star (⅟(2 : K)) = ⅟(2 : K) := by
  have h2 : IsSelfAdjoint (2 : K) := by
    rw [isSelfAdjoint_iff, ← one_add_one_eq_two, star_add, star_one]
  exact (IsSelfAdjoint.invOf_iff (2 : K)).mpr h2

private theorem two_eq_diagonal_two (n K : Type*) [DecidableEq n] [Semiring K] :
    (2 : Matrix n n K) = Matrix.diagonal fun _ : n ↦ (2 : K) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [← one_add_one_eq_two]
  · simp [h, ← one_add_one_eq_two]

/-- The explicit inverse `diagonal (fun _ ↦ ⅟2)` of `2` in `Matrix n n K`. -/
@[instance_reducible]
def invertibleTwoMatrix (n K : Type*) [Fintype n] [DecidableEq n] [Semiring K]
    [Invertible (2 : K)] : Invertible (2 : Matrix n n K) where
  invOf := Matrix.diagonal fun _ : n ↦ ⅟(2 : K)
  invOf_mul_self := by
    rw [two_eq_diagonal_two, diagonal_mul_diagonal]
    simp [diagonal_one]
  mul_invOf_self := by
    rw [two_eq_diagonal_two, diagonal_mul_diagonal]
    simp [diagonal_one]

private theorem diagonal_invOf_two_mul_comm {n K : Type*} [Fintype n] [DecidableEq n] [Semiring K]
    [Invertible (2 : K)] (M : Matrix n n K) :
    Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * M =
      M * Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) := by
  ext i j
  simp only [diagonal_mul, mul_diagonal]
  exact (commute_invOf_two (M i j)).eq

/-- The symmetrized product `⅟2 * (A * B + B * A)` of two Hermitian matrices is Hermitian. -/
theorem isHermitian_symMul {n K : Type*} [Fintype n] [DecidableEq n] [Ring K] [StarRing K]
    [Invertible (2 : K)] {A B : Matrix n n K} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A * B + B * A)).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, hA.eq, hB.eq, diagonal_conjTranspose]
  have hdiag : Matrix.diagonal (star fun _ : n ↦ ⅟(2 : K)) =
      Matrix.diagonal fun _ : n ↦ ⅟(2 : K) := by
    congr 1; ext _; exact star_invOf_two
  rw [hdiag, add_comm (B * A) (A * B), ← diagonal_invOf_two_mul_comm]

section ToSymAlg

/-- Embedding `HermitianMatrix n K` into the symmetrized matrix algebra `(Matrix n n K)ˢʸᵐ`. -/
def toSymAlg {n K : Type*} [Star K] (A : HermitianMatrix n K) : (Matrix n n K)ˢʸᵐ :=
  SymAlg.sym A.val

theorem toSymAlg_injective {n K : Type*} [Star K] :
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
  one := ⟨1, isHermitian_one⟩

instance instNatCast : NatCast (HermitianMatrix n K) where
  natCast k := ⟨(k : Matrix n n K), by
    rw [Matrix.IsHermitian, ← diagonal_natCast, diagonal_conjTranspose]
    simp⟩

instance instIntCast : IntCast (HermitianMatrix n K) where
  intCast k := ⟨(k : Matrix n n K), by
    rw [Matrix.IsHermitian, ← diagonal_intCast, diagonal_conjTranspose]
    simp⟩

@[simp] theorem val_one : (1 : HermitianMatrix n K).val = 1 := rfl

@[simp]
theorem toSymAlg_one : toSymAlg (1 : HermitianMatrix n K) = 1 :=
  SymAlg.sym_one

end OneAndCast

section RingStructure

variable {n K : Type*} [Fintype n] [DecidableEq n] [Ring K] [StarRing K] [Invertible (2 : K)]

instance instMul : Mul (HermitianMatrix n K) where
  mul A B :=
    ⟨Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A.val * B.val + B.val * A.val),
      isHermitian_symMul A.isHermitian B.isHermitian⟩

@[simp]
theorem val_mul (A B : HermitianMatrix n K) :
    (A * B).val = Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A.val * B.val + B.val * A.val) := rfl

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
  natCast_zero := ext Nat.cast_zero
  natCast_succ k := ext (Nat.cast_succ k)
  intCast_ofNat k := ext (Int.cast_natCast k)
  intCast_negSucc k := ext (Int.cast_negSucc k)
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
    change r • (Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A.val * B.val + B.val * A.val)) i j =
      (Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) *
        (A.val * (r • B.val) + (r • B.val) * A.val)) i j
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, diagonal_mul, diagonal_mul,
      Matrix.smul_apply, mul_smul_comm]

instance instIsScalarTower {R : Type*} [CommSemiring R] [Star R] [TrivialStar R]
    [Module R K] [StarModule R K] [IsScalarTower R K K] [SMulCommClass R K K] :
    IsScalarTower R (HermitianMatrix n K) (HermitianMatrix n K) where
  smul_assoc r A B := by
    ext i j
    change (Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) *
        ((r • A.val) * B.val + B.val * (r • A.val))) i j =
      r • (Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A.val * B.val + B.val * A.val)) i j
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, diagonal_mul, diagonal_mul,
      Matrix.smul_apply, mul_smul_comm]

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
      map_zero' := by change RCLike.re (Matrix.trace (0 : Matrix n n K)) = 0; simp
      map_add' := fun A B ↦ by
        change RCLike.re (Matrix.trace (A.val + B.val)) =
          RCLike.re (Matrix.trace A.val) + RCLike.re (Matrix.trace B.val)
        rw [Matrix.trace_add, map_add] }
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

/-- The scalar action of a trivial-star monoid on a quaternion algebra commutes with conjugation. -/
instance instStarModuleQuaternion {R S : Type*} [CommRing R] [Monoid S] [Star S]
    [TrivialStar S] [DistribMulAction S R] [SMulCommClass S R R] {c₁ c₂ c₃ : R} :
    StarModule S (QuaternionAlgebra R c₁ c₂ c₃) where
  star_smul s a := by rw [QuaternionAlgebra.star_smul, star_trivial s]

/-- `2` is invertible in a quaternion algebra whenever `2` is invertible in the base ring. -/
instance instInvertibleTwoQuaternion {R : Type*} [CommRing R] [Invertible (2 : R)]
    {c₁ c₂ c₃ : R} : Invertible (2 : QuaternionAlgebra R c₁ c₂ c₃) where
  invOf := ((⅟(2 : R) : R) : QuaternionAlgebra R c₁ c₂ c₃)
  invOf_mul_self := by
    have h2 : (2 : QuaternionAlgebra R c₁ c₂ c₃) = ((2 : R) : QuaternionAlgebra R c₁ c₂ c₃) := by
      simp [← one_add_one_eq_two]
    rw [h2, ← QuaternionAlgebra.coe_mul, invOf_mul_self, QuaternionAlgebra.coe_one]
  mul_invOf_self := by
    have h2 : (2 : QuaternionAlgebra R c₁ c₂ c₃) = ((2 : R) : QuaternionAlgebra R c₁ c₂ c₃) := by
      simp [← one_add_one_eq_two]
    rw [h2, ← QuaternionAlgebra.coe_mul, mul_invOf_self, QuaternionAlgebra.coe_one]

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
      map_zero' := by change (Matrix.trace (0 : Matrix n n (Quaternion ℝ))).re = 0; simp
      map_add' := fun A B ↦ by
        change (Matrix.trace (A.val + B.val)).re =
          (Matrix.trace A.val).re + (Matrix.trace B.val).re
        rw [Matrix.trace_add, QuaternionAlgebra.re_add] }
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
    ⟨Matrix.of fun i j ↦
      if h : i = j then (x.fst i).val
      else if hlt : i < j then x.snd ⟨(i, j), hlt⟩
      else star (x.snd ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩), by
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
        simp [hne1, hgt, hne2, hlt2]⟩
  left_inv A := by
    ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [ne_of_lt hlt, hlt]
    · simp
    · simp [ne_of_gt hgt, not_lt.mpr (le_of_lt hgt), A.isHermitian.apply i j]
  right_inv x := by
    refine Prod.ext ?_ ?_
    · ext i; simp
    · ext p
      have hlt : p.val.fst < p.val.snd := p.property
      simp [ne_of_lt hlt, hlt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instModuleFinite {R n K : Type*} [Field R] [StarRing R] [TrivialStar R] [Finite n]
    [AddCommGroup K] [StarAddMonoid K] [Module R K] [StarModule R K] [Module.Finite R K] :
    Module.Finite R (HermitianMatrix n K) := by
  have : Fintype n := Fintype.ofFinite n
  have : Module.Finite R (Matrix n n K) :=
    Module.Finite.equiv (LinearEquiv.refl R (n → n → K))
  exact Module.Finite.of_injective (toMatrixLinearMap R) (toMatrixLinearMap_injective R)

private theorem card_strictUpper (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.fst < p.snd} = m * (m - 1) / 2 := by
  classical
  let f : Fin m → Finset (Fin m × Fin m) := fun j ↦
    (Finset.Iio j).image fun i ↦ (i, j)
  have hfilt : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.fst < p.snd) =
      Finset.univ.biUnion f := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_Iio, f]
    constructor
    · intro h; exact ⟨j, i, h, rfl⟩
    · rintro ⟨j', i', hlt, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hlt
  have hcard : Fintype.card {p : Fin m × Fin m // p.fst < p.snd} =
      ∑ j : Fin m, (j : ℕ) := by
    rw [Fintype.card_subtype, hfilt, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).left), Fin.card_Iio]
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image, f] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).right.symm
  rw [hcard, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id]

/-- General dimension formula for `HermitianMatrix (Fin m) K` over a field `R` with trivial star. -/
theorem finrank_eq (R : Type*) [Field R] [StarRing R] [TrivialStar R]
    (m : ℕ) (K : Type*) [AddCommGroup K] [StarAddMonoid K]
    [Module R K] [StarModule R K] [Module.Finite R K] :
    Module.finrank R (HermitianMatrix (Fin m) K) =
      m * Module.finrank R (selfAdjoint K) + Module.finrank R K * (m * (m - 1) / 2) := by
  have : Module.Finite R (selfAdjoint K) :=
    Module.Finite.of_injective
      ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        selfAdjoint K →ₗ[R] K)
      Subtype.coe_injective
  rw [(coordsEquiv R (n := Fin m) (K := K)).finrank_eq, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin,
    card_strictUpper, mul_comm (m * (m - 1) / 2)]

/-- When the self-adjoint part of `K` is `1`-dimensional over `R`, the dimension of
`HermitianMatrix (Fin m) K` is `m + Module.finrank R K * m * (m - 1) / 2`. -/
theorem finrank_eq_of_finrank_selfAdjoint_eq_one (R : Type*) [Field R] [StarRing R]
    [TrivialStar R] (m : ℕ) (K : Type*) [AddCommGroup K] [StarAddMonoid K]
    [Module R K] [StarModule R K] [Module.Finite R K]
    (h1 : Module.finrank R (selfAdjoint K) = 1) :
    Module.finrank R (HermitianMatrix (Fin m) K) =
      m + Module.finrank R K * m * (m - 1) / 2 := by
  rw [finrank_eq, h1, mul_one]
  have hdvd : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      simp only [Nat.add_sub_cancel]
      ring
  rw [mul_assoc (Module.finrank R K), Nat.mul_div_assoc _ hdvd]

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
      m + Module.finrank ℝ K * m * (m - 1) / 2 := by
  have : Module.Finite ℝ K := by
    have htop : Submodule.span ℝ ({(1 : K), RCLike.I} : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z = (RCLike.re z) • (1 : K) + (RCLike.im z) • RCLike.I := by
        simp [RCLike.real_smul_eq_coe_mul]
      rw [hz]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    exact Module.finite_def.mpr ⟨({(1 : K), RCLike.I} : Finset K), by simpa using htop⟩
  exact finrank_eq_of_finrank_selfAdjoint_eq_one ℝ m K (finrank_selfAdjoint_rclike K)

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
    let E : HermitianMatrix (Fin 2) ℝ := ⟨Matrix.diagonal ![1, 0], by simp⟩
    let X : HermitianMatrix (Fin 2) ℝ := ⟨!![0, 1; 1, 0], by
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    E * X = (1 / 2 : ℝ) • X ∧ X * X = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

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
