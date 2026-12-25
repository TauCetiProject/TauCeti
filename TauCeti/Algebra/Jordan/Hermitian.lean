/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
public import TauCeti.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.FiniteDimensional.SelfAdjoint
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Coordinates
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Jordan algebras of Hermitian matrices

This file defines the Jordan algebra `TauCeti.Jordan.HermitianMatrix n K` of `n × n` Hermitian
matrices over a star ring `K` with `Invertible (2 : K)` as a type synonym of
`selfAdjoint (Matrix n n K)`, equipped with the symmetrized Jordan product
`(A * B).val = ⅟2 * (A.val * B.val + B.val * A.val)`, with matrix multiplication on the right,
transported from Mathlib's `SymAlg`.

## Main definitions

* `TauCeti.Jordan.HermitianMatrix n K`: type synonym of `selfAdjoint (Matrix n n K)` carrying the
  Jordan product.
* `Matrix.invertibleTwo`: the inverse `diagonal (fun _ ↦ ⅟2)` of `2` in `Matrix n n K` when `2`
  is invertible in `K`, characterized by `Matrix.invOf_two_eq_diagonal`.
* `TauCeti.Jordan.HermitianMatrix.coordsEquiv`: the `R`-linear equivalence separating diagonal
  self-adjoint entries from strict upper-triangular entries for any linearly ordered index type `n`.

## Main results

* `TauCeti.Jordan.HermitianMatrix.instNonAssocCommRing`,
  `TauCeti.Jordan.HermitianMatrix.instIsCommJordan`,
  `TauCeti.Jordan.HermitianMatrix.instSMulCommClass`,
  `TauCeti.Jordan.HermitianMatrix.instIsScalarTower`: `HermitianMatrix n K` is a unital
  commutative Jordan algebra over any commutative (semi)ring `R` with trivial star whose action on
  `K` is compatible with `star` and with multiplication.
* `TauCeti.Jordan.HermitianMatrix.isFormallyReal_of_pos_mul_star`: formal reality from any
  additive map `φ : K →+ M` strictly positive on `a * star a` for `a ≠ 0`, yielding
  `IsFormallyReal (HermitianMatrix n K)` for `RCLike K` and `Quaternion R` over ordered rings.
* `TauCeti.Jordan.HermitianMatrix.finrank_eq`,
  `TauCeti.Jordan.HermitianMatrix.finrank_eq_of_finrank_selfAdjoint_eq_one`,
  `TauCeti.Jordan.HermitianMatrix.finrank_rclike`, and
  `TauCeti.Jordan.HermitianMatrix.finrank_quaternion`: the dimension formula
  `dim Herm_n(K) = |n| + (dim K) * |n| * (|n| - 1) / 2` for any finite index type `n`.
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

@[simp]
theorem mk_val (A : HermitianMatrix n K) (h : A.val.IsHermitian) : mk A.val h = A := by rfl

/-- The underlying matrix is Hermitian. -/
theorem isHermitian (A : HermitianMatrix n K) : A.val.IsHermitian :=
  selfAdjoint.mem_iff.mp A.property

/-- Two Hermitian matrices are equal if their underlying matrices are equal. -/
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
def _root_.Matrix.invertibleTwo (n K : Type*) [Fintype n] [DecidableEq n] [Semiring K]
    [Invertible (2 : K)] : Invertible (2 : Matrix n n K) :=
  (Invertible.map (Matrix.scalar n) (2 : K)).copy' 2 (Matrix.diagonal fun _ : n ↦ ⅟(2 : K))
    (map_ofNat (Matrix.scalar n) 2).symm rfl

/-- The inverse of `2` in `Matrix n n K` is `diagonal (fun _ ↦ ⅟2)`. -/
theorem _root_.Matrix.invOf_two_eq_diagonal {n K : Type*} [Fintype n] [DecidableEq n]
    [Semiring K] [Invertible (2 : K)] [Invertible (2 : Matrix n n K)] :
    ⅟(2 : Matrix n n K) = Matrix.diagonal fun _ : n ↦ ⅟(2 : K) := by
  apply invOf_eq_right_inv
  rw [← Matrix.diagonal_ofNat, Matrix.diagonal_mul_diagonal]
  simp

/-- The symmetrized product `⅟2 * (A * B + B * A)` of two Hermitian matrices is Hermitian. -/
theorem _root_.Matrix.IsHermitian.diagonal_invOf_two_mul_mul_add_mul {n K : Type*} [Fintype n]
    [DecidableEq n] [Ring K] [StarRing K] [Invertible (2 : K)] {A B : Matrix n n K}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A * B + B * A)).IsHermitian := by
  have hdiag : (Matrix.diagonal fun _ : n ↦ ⅟(2 : K)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _
      (funext fun _ ↦ ((IsSelfAdjoint.invOf_iff (2 : K)).2 (IsSelfAdjoint.ofNat 2)).star_eq)
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, hA.eq, hB.eq, hdiag.eq, add_comm (B * A) (A * B)]
  exact (Matrix.scalar_commute (⅟(2 : K)) (fun r ↦ (Commute.ofNat_left 2 r).invOf_left)
    (A * B + B * A)).eq.symm

section ToSymAlg

/-- Embedding `HermitianMatrix n K` into the symmetrized matrix algebra `(Matrix n n K)ˢʸᵐ`. -/
def toSymAlg {n K : Type*} [AddGroup K] [StarAddMonoid K] (A : HermitianMatrix n K) :
    (Matrix n n K)ˢʸᵐ :=
  SymAlg.sym A.val

@[simp]
theorem unsym_toSymAlg {n K : Type*} [AddGroup K] [StarAddMonoid K] (A : HermitianMatrix n K) :
    SymAlg.unsym (toSymAlg A) = A.val := by
  rfl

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

@[simp]
theorem toSymAlg_nsmul {n K : Type*} [AddCommGroup K] [StarAddMonoid K]
    (k : ℕ) (A : HermitianMatrix n K) :
    toSymAlg (k • A) = k • toSymAlg A := by
  rfl

@[simp]
theorem toSymAlg_zsmul {n K : Type*} [AddCommGroup K] [StarAddMonoid K]
    (k : ℤ) (A : HermitianMatrix n K) :
    toSymAlg (k • A) = k • toSymAlg A := by
  rfl

@[simp]
theorem toSymAlg_smul {R n K : Type*} [Semiring R] [Star R] [TrivialStar R] [AddCommGroup K]
    [StarAddMonoid K] [Module R K] [StarModule R K] (r : R) (A : HermitianMatrix n K) :
    toSymAlg (r • A) = r • toSymAlg A := by
  rfl

end ToSymAlg

section OneAndCast

variable {n K : Type*} [DecidableEq n] [Ring K] [StarRing K]

instance instOne : One (HermitianMatrix n K) where
  one := mk 1 isHermitian_one

instance instNatCast : NatCast (HermitianMatrix n K) where
  natCast k := mk (k : Matrix n n K) (isHermitian_natCast k)

instance instIntCast : IntCast (HermitianMatrix n K) where
  intCast k := mk (k : Matrix n n K) (isHermitian_intCast k)

@[simp] theorem val_one : (1 : HermitianMatrix n K).val = 1 := by rfl
@[simp] theorem val_natCast (k : ℕ) : (k : HermitianMatrix n K).val = (k : Matrix n n K) := by rfl
@[simp] theorem val_intCast (k : ℤ) : (k : HermitianMatrix n K).val = (k : Matrix n n K) := by rfl
@[simp] theorem val_ofNat (k : ℕ) [k.AtLeastTwo] :
    (ofNat(k) : HermitianMatrix n K).val = ofNat(k) := by rfl

@[simp]
theorem toSymAlg_one : toSymAlg (1 : HermitianMatrix n K) = 1 :=
  SymAlg.sym_one

end OneAndCast

section RingStructure

variable {n K : Type*} [Fintype n] [DecidableEq n] [Ring K] [StarRing K] [Invertible (2 : K)]

instance instMul : Mul (HermitianMatrix n K) where
  mul A B :=
    mk (Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A.val * B.val + B.val * A.val))
      (A.isHermitian.diagonal_invOf_two_mul_mul_add_mul B.isHermitian)

@[simp]
theorem val_mul (A B : HermitianMatrix n K) :
    (A * B).val = Matrix.diagonal (fun _ : n ↦ ⅟(2 : K)) * (A.val * B.val + B.val * A.val) := by
  rfl

@[simp]
theorem toSymAlg_mul (A B : HermitianMatrix n K) :
    letI : Invertible (2 : Matrix n n K) := Matrix.invertibleTwo n K
    toSymAlg (A * B) = toSymAlg A * toSymAlg B := by
  -- Under `Matrix.invertibleTwo n K`, `⅟(2 : Matrix n n K)` is definitionally
  -- `Matrix.diagonal (fun _ ↦ ⅟2)`, matching `instMul` and `SymAlg.sym_mul_sym`.
  let _ : Invertible (2 : Matrix n n K) := Matrix.invertibleTwo n K
  exact (SymAlg.sym_mul_sym A.val B.val).symm

@[simp high]
theorem val_mul_self (A : HermitianMatrix n K) : (A * A).val = A.val * A.val := by
  let _ : Invertible (2 : Matrix n n K) := Matrix.invertibleTwo n K
  rw [← unsym_toSymAlg, toSymAlg_mul A A, SymAlg.unsym_mul_self, unsym_toSymAlg]

theorem val_mul_eq_smul {R : Type*} [CommSemiring R] [Invertible (2 : R)] [Module R K]
    [IsScalarTower R K K] [SMulCommClass R K K] (A B : HermitianMatrix n K) :
    (A * B).val = ⅟(2 : R) • (A.val * B.val + B.val * A.val) := by
  ext i j
  simp only [val_mul, diagonal_mul, Matrix.smul_apply]
  have hinv : ⅟(2 : K) = ⅟(2 : R) • (1 : K) := by
    apply invOf_eq_right_inv
    have h2 : (2 : K) = (2 : R) • (1 : K) := by
      rw [← one_add_one_eq_two, ← one_add_one_eq_two, add_smul, one_smul]
    rw [h2, smul_mul_smul_comm, mul_invOf_self, one_mul, one_smul]
  rw [hinv, smul_mul_assoc, one_mul]

instance instNonAssocCommRing : NonAssocCommRing (HermitianMatrix n K) :=
  letI : Invertible (2 : Matrix n n K) := Matrix.invertibleTwo n K
  let r := toSymAlg_injective.nonUnitalNonAssocRing toSymAlg toSymAlg_zero toSymAlg_add
    toSymAlg_mul toSymAlg_neg toSymAlg_sub toSymAlg_nsmul toSymAlg_zsmul
  let m := toSymAlg_injective.mulOneClass toSymAlg toSymAlg_one toSymAlg_mul
  let c := toSymAlg_injective.commMagma toSymAlg toSymAlg_mul
  { __ := instAddCommGroup
    one := 1
    mul := (· * ·)
    zero_mul := r.zero_mul
    mul_zero := r.mul_zero
    left_distrib := r.left_distrib
    right_distrib := r.right_distrib
    one_mul := m.one_mul
    mul_one := m.mul_one
    mul_comm := c.mul_comm
    natCast := Nat.cast
    intCast := Int.cast
    natCast_zero := ext (by simp)
    natCast_succ k := ext (by simp)
    intCast_ofNat k := ext (by simp)
    intCast_negSucc k := ext (by simp [Int.cast_negSucc]) }

instance instIsCommJordan : IsCommJordan (HermitianMatrix n K) where
  lmul_comm_rmul_rmul A B := by
    let _ : Invertible (2 : Matrix n n K) := Matrix.invertibleTwo n K
    have hmul (X Y : HermitianMatrix n K) : toSymAlg (X * Y) = toSymAlg X * toSymAlg Y :=
      toSymAlg_mul X Y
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

/-- If a star ring `K` with invertible `2` admits an additive map `φ` into an ordered additive
commutative monoid with `0 < φ (a * star a)` for every `a ≠ 0`, then `HermitianMatrix n K` is
formally real. -/
theorem isFormallyReal_of_pos_mul_star {n K M : Type*} [Fintype n] [DecidableEq n]
    [Ring K] [StarRing K] [Invertible (2 : K)]
    [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    (φ : K →+ M) (hφ : ∀ a : K, a ≠ 0 → 0 < φ (a * star a)) :
    IsFormallyReal (HermitianMatrix n K) := by
  let f : HermitianMatrix n K →+ M :=
    { toFun := fun A ↦ φ (Matrix.trace A.val)
      map_zero' := by simp
      map_add' := fun A B ↦ by simp [Matrix.trace_add] }
  have hf (A : HermitianMatrix n K) : f A = φ (Matrix.trace A.val) := rfl
  refine IsFormallyReal.of_map_mul_self_pos f fun A hA ↦ ?_
  rw [hf, val_mul_self, Matrix.trace, map_sum]
  have hterm (i j : n) : 0 ≤ φ (A.val i j * star (A.val i j)) := by
    rcases eq_or_ne (A.val i j) 0 with h | h
    · simp [h]
    · exact (hφ _ h).le
  have hsum :
      ∑ i : n, φ ((A.val * A.val).diag i) =
        ∑ i : n, ∑ j : n, φ (A.val i j * star (A.val i j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A.val j i = star (A.val i j) := by
      simpa [star_star] using congrArg star (A.isHermitian.apply i j)
    rw [hij]
  rw [hsum]
  have hne : ∃ i j : n, A.val i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (ext (Matrix.ext h))
  obtain ⟨i₀, j₀, hij₀⟩ := hne
  have hrow : 0 < ∑ j : n, φ (A.val i₀ j * star (A.val i₀ j)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    exact Left.add_pos_of_pos_of_nonneg (hφ _ hij₀)
      (Finset.sum_nonneg fun j _ ↦ hterm i₀ j)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  exact Left.add_pos_of_pos_of_nonneg hrow
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm i j)

section RCLike

variable {n K : Type*} [RCLike K]

/-- Diagonal entries of a Hermitian matrix over an `RCLike` field have zero imaginary part. -/
@[simp]
theorem im_apply_self (A : HermitianMatrix n K) (i : n) : RCLike.im (A.val i i) = 0 :=
  RCLike.conj_eq_iff_im.mp (A.isHermitian.apply i i)

/-- Diagonal entries of a Hermitian matrix over an `RCLike` field equal their real parts. -/
@[simp]
theorem ofReal_re_apply_self (A : HermitianMatrix n K) (i : n) :
    ((RCLike.re (A.val i i) : ℝ) : K) = A.val i i :=
  RCLike.re_eq_self_of_im_eq_zero (im_apply_self A i)

/-- For a Hermitian matrix over an `RCLike` field, `re (trace (A * A))` equals the sum of squared
norms of its entries. -/
theorem re_trace_mul_self [Fintype n] [DecidableEq n] (A : HermitianMatrix n K) :
    RCLike.re (Matrix.trace (A * A).val) = ∑ i, ∑ j, ‖A.val i j‖ ^ 2 := by
  have h := Matrix.re_trace_mul_conjTranspose_self A.val
  rwa [A.isHermitian.eq, ← val_mul_self] at h

instance instIsFormallyRealRCLike [Fintype n] [DecidableEq n] :
    IsFormallyReal (HermitianMatrix n K) :=
  isFormallyReal_of_pos_mul_star (RCLike.re (K := K)) fun _ ha ↦
    RCLike.re_mul_star_pos ha

end RCLike

section Quaternion

variable {n R : Type*} [CommRing R]

/-- Diagonal entries of a quaternionic Hermitian matrix are scalar quaternions. -/
@[simp]
theorem coe_re_apply_self [NoZeroDivisors R] [CharZero R]
    (A : HermitianMatrix n (Quaternion R)) (i : n) :
    ((A.val i i).re : Quaternion R) = A.val i i :=
  (QuaternionAlgebra.star_eq_self.mp (A.isHermitian.apply i i)).symm

/-- Diagonal entries of a quaternionic Hermitian matrix have zero `i`-component. -/
@[simp]
theorem imI_apply_self [NoZeroDivisors R] [CharZero R]
    (A : HermitianMatrix n (Quaternion R)) (i : n) :
    (A.val i i).imI = 0 := by
  rw [← coe_re_apply_self A i, QuaternionAlgebra.imI_coe]

/-- Diagonal entries of a quaternionic Hermitian matrix have zero `j`-component. -/
@[simp]
theorem imJ_apply_self [NoZeroDivisors R] [CharZero R]
    (A : HermitianMatrix n (Quaternion R)) (i : n) :
    (A.val i i).imJ = 0 := by
  rw [← coe_re_apply_self A i, QuaternionAlgebra.imJ_coe]

/-- Diagonal entries of a quaternionic Hermitian matrix have zero `k`-component. -/
@[simp]
theorem imK_apply_self [NoZeroDivisors R] [CharZero R]
    (A : HermitianMatrix n (Quaternion R)) (i : n) :
    (A.val i i).imK = 0 := by
  rw [← coe_re_apply_self A i, QuaternionAlgebra.imK_coe]

/-- For a quaternionic Hermitian matrix, `(trace (A * A)).re` equals the sum of squared quaternion
norms of its entries. -/
theorem re_trace_mul_self_quaternion [Invertible (2 : R)] [Fintype n] [DecidableEq n]
    (A : HermitianMatrix n (Quaternion R)) :
    (Matrix.trace (A * A).val).re = ∑ i, ∑ j, Quaternion.normSq (A.val i j) := by
  rw [val_mul_self, Matrix.trace, ← QuaternionAlgebra.reₗ_apply (-1 : R) 0 (-1 : R), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A.val j i = star (A.val i j) := by
    simpa [star_star] using congrArg star (A.isHermitian.apply i j)
  rw [hij, QuaternionAlgebra.reₗ_apply]
  exact (Quaternion.normSq_def (a := A.val i j)).symm

instance instIsFormallyRealQuaternion [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)]
    [Fintype n] [DecidableEq n] :
    IsFormallyReal (HermitianMatrix n (Quaternion R)) :=
  isFormallyReal_of_pos_mul_star (QuaternionAlgebra.reₗ (-1 : R) 0 (-1 : R)).toAddMonoidHom
    fun _ ha ↦ Quaternion.re_mul_star_pos ha

end Quaternion

end RealDiagonalAndTrace

section CoordinatesAndDimension

/-- Linear equivalence decomposing a Hermitian matrix over a linearly ordered index type into its
self-adjoint diagonal entries and its strict upper-triangular entries. -/
def coordsEquiv (R : Type*) [Semiring R] [StarMul R] [TrivialStar R]
    {n K : Type*} [LinearOrder n] [AddCommGroup K] [StarAddMonoid K]
    [Module R K] [StarModule R K] :
    HermitianMatrix n K ≃ₗ[R] (n → selfAdjoint K) × ({p : n × n // p.1 < p.2} → K) :=
  Matrix.selfAdjointCoordinatesEquiv R

section CoordsSimp

variable {R n K : Type*} [Semiring R] [StarMul R] [TrivialStar R]
  [LinearOrder n] [AddCommGroup K] [StarAddMonoid K] [Module R K] [StarModule R K]

@[simp]
theorem coordsEquiv_apply_fst (A : HermitianMatrix n K) (i : n) :
    ((coordsEquiv R A).1 i : K) = A.val i i :=
  Matrix.selfAdjointCoordinatesEquiv_apply_fst A i

@[simp]
theorem coordsEquiv_apply_snd (A : HermitianMatrix n K) (p : {p : n × n // p.1 < p.2}) :
    (coordsEquiv R A).2 p = A.val p.val.1 p.val.2 :=
  Matrix.selfAdjointCoordinatesEquiv_apply_snd A p

@[simp]
theorem val_coordsEquiv_symm_apply_diag
    (x : (n → selfAdjoint K) × ({p : n × n // p.1 < p.2} → K)) (i : n) :
    ((coordsEquiv R).symm x).val i i = (x.1 i : K) :=
  Matrix.coe_selfAdjointCoordinatesEquiv_symm_apply_diag x i

@[simp]
theorem val_coordsEquiv_symm_apply_of_lt
    (x : (n → selfAdjoint K) × ({p : n × n // p.1 < p.2} → K)) {i j : n} (h : i < j) :
    ((coordsEquiv R).symm x).val i j = x.2 ⟨(i, j), h⟩ :=
  Matrix.coe_selfAdjointCoordinatesEquiv_symm_apply_of_lt x h

@[simp]
theorem val_coordsEquiv_symm_apply_of_gt
    (x : (n → selfAdjoint K) × ({p : n × n // p.1 < p.2} → K)) {i j : n} (h : j < i) :
    ((coordsEquiv R).symm x).val i j = star (x.2 ⟨(j, i), h⟩) :=
  Matrix.coe_selfAdjointCoordinatesEquiv_symm_apply_of_gt x h

end CoordsSimp

instance instModuleFinite {R n K : Type*} [Ring R] [IsNoetherianRing R] [StarMul R] [TrivialStar R]
    [Finite n] [AddCommGroup K] [StarAddMonoid K] [Module R K] [StarModule R K]
    [Module.Finite R K] : Module.Finite R (HermitianMatrix n K) :=
  inferInstanceAs (Module.Finite R (selfAdjoint (Matrix n n K)))

/-- General dimension formula for `HermitianMatrix n K` over a field `R` with trivial star. -/
theorem finrank_eq (R : Type*) [Field R] [StarRing R] [TrivialStar R]
    {n : Type*} [Fintype n] (K : Type*) [AddCommGroup K] [StarAddMonoid K]
    [Module R K] [StarModule R K] [Module.Finite R K] :
    Module.finrank R (HermitianMatrix n K) =
      Fintype.card n * Module.finrank R (selfAdjoint K) +
        Module.finrank R K * (Fintype.card n * (Fintype.card n - 1) / 2) := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let _ : LinearOrder n := LinearOrder.lift' e e.injective
  have hcard : Fintype.card {p : n × n // p.1 < p.2} =
      Fintype.card n * (Fintype.card n - 1) / 2 := by
    have heq : {p : n × n // p.1 < p.2} ≃ FinStrictUpper (Fintype.card n) :=
      Equiv.subtypeEquiv (e.prodCongr e) fun _ ↦ Iff.rfl
    rw [Fintype.card_congr heq, card_finStrictUpper, Nat.choose_two_right]
  rw [(coordsEquiv R (n := n) (K := K)).finrank_eq, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard,
    mul_comm (Fintype.card n * (Fintype.card n - 1) / 2)]

/-- When the self-adjoint part of `K` is `1`-dimensional over `R`, the dimension of
`HermitianMatrix n K` is `|n| + Module.finrank R K * |n| * (|n| - 1) / 2`. -/
theorem finrank_eq_of_finrank_selfAdjoint_eq_one (R : Type*) [Field R] [StarRing R]
    [TrivialStar R] {n : Type*} [Fintype n] (K : Type*) [AddCommGroup K] [StarAddMonoid K]
    [Module R K] [StarModule R K] [Module.Finite R K]
    (h1 : Module.finrank R (selfAdjoint K) = 1) :
    Module.finrank R (HermitianMatrix n K) =
      Fintype.card n + Module.finrank R K * Fintype.card n * (Fintype.card n - 1) / 2 := by
  rw [finrank_eq, h1, mul_one, mul_assoc (Module.finrank R K),
    Nat.mul_div_assoc _ (Nat.even_mul_pred_self (Fintype.card n)).two_dvd]

/-- Real dimension of `Herm_n(K)` for any `RCLike` field `K` (`ℝ` or `ℂ`). -/
theorem finrank_rclike {n : Type*} [Fintype n] (K : Type*) [RCLike K] :
    Module.finrank ℝ (HermitianMatrix n K) =
      Fintype.card n + Module.finrank ℝ K * Fintype.card n * (Fintype.card n - 1) / 2 :=
  finrank_eq_of_finrank_selfAdjoint_eq_one ℝ K (RCLike.finrank_selfAdjoint K)

/-- Dimension of `Herm_n(Quaternion K)` over any field `K` of characteristic zero with trivial
star (in particular `K = ℝ`). -/
theorem finrank_quaternion {n : Type*} [Fintype n] (K : Type*) [Field K] [CharZero K]
    [StarRing K] [TrivialStar K] :
    Module.finrank K (HermitianMatrix n (Quaternion K)) =
      Fintype.card n +
        Module.finrank K (Quaternion K) * Fintype.card n * (Fintype.card n - 1) / 2 :=
  finrank_eq_of_finrank_selfAdjoint_eq_one K (Quaternion K) (Quaternion.finrank_selfAdjoint K)

end CoordinatesAndDimension

section Examples

-- In `Herm_2(ℝ)`, with `E = diag(1, 0)` and `X = !![0, 1; 1, 0]`,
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
      simp [val_mk, val_one, Matrix.mul_apply, Fin.sum_univ_two]

-- `Herm_m(K)` for `K = ℝ, ℂ, ℍ` is a finite-dimensional, formally real commutative Jordan algebra.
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
