/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Imported publicly: `LinearMap.det` and `Algebra.norm` occur in exported statements, the reduced
-- characteristic polynomial occurs in `TauCeti.Algebra.coeff_zero_reducedCharpoly`, and the
-- reduced-trace module supplies `TauCeti.Algebra.deg`, `TauCeti.Algebra.reducedTrace` (used in the
-- degree-two relation) and the instances making `L ⊗[K] A` and `Aᵐᵒᵖ` central simple.
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Algebra.CentralSimple.ReducedCharpoly
public import TauCeti.Algebra.CentralSimple.ReducedTrace
-- Used only in proofs: the coefficients of the characteristic polynomial, the determinant of a
-- base-changed map and of left multiplication on matrices, and Dedekind-finiteness of Artinian
-- rings.
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Artinian.Module
import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight
-- Used only by the worked examples: the real numbers and the centrality of the real quaternions.
import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Central.Quaternion

/-!
# The reduced norm of a central simple algebra

Let `A` be a finite-dimensional central simple algebra over a field `K`. This file defines its
**reduced norm** `TauCeti.Algebra.reducedNorm K A : A →*₀ K`: after extending scalars to any field
`L` over which `A` splits, `L ⊗[K] A ≃ₐ[L] Matrix m m L`, the reduced norm of `a` is the
determinant of the image of `1 ⊗ a`. The units of reduced norm one form the norm-one group
`SL₁(A)`. Left multiplication by `a` on `A`, a `K`-vector space of dimension `deg K A ^ 2`, has
determinant `Nrd(a) ^ deg K A` (`TauCeti.Algebra.det_mulLeft_eq_reducedNorm_pow`), so the left
regular representation sends `SL₁(A)` into the special linear group of `A`.

## The construction

Up to the sign `(-1) ^ deg K A`, the reduced norm is the constant coefficient of the reduced
characteristic polynomial `TauCeti.Algebra.reducedCharpoly`, whose construction carries out the
descent from a splitting field to `K`. The characterization
`TauCeti.Algebra.algebraMap_reducedNorm` follows from `TauCeti.Algebra.map_reducedCharpoly`, and
the other properties are derived from it or from those of the reduced characteristic polynomial.

## Main results

* `TauCeti.Algebra.reducedNorm`: the reduced norm, a homomorphism `A →*₀ K` of monoids with zero.
* `TauCeti.Algebra.algebraMap_reducedNorm`: for every field extension `L / K` and every splitting
  `e : L ⊗[K] A ≃ₐ[L] Matrix m m L`, the reduced norm of `a` is the determinant of `e (1 ⊗ a)`.
* `TauCeti.Algebra.coeff_zero_reducedCharpoly`: the constant coefficient of the reduced
  characteristic polynomial of `a` is `(-1) ^ deg K A` times the reduced norm; conversely
  `TauCeti.Algebra.reducedNorm_eq_sign_mul_coeff_zero`.
* `TauCeti.Algebra.reducedNorm_eq_det`, `TauCeti.Algebra.reducedNorm_matrix`: on a matrix algebra
  over `K` the reduced norm is the determinant.
* `TauCeti.Algebra.reducedNorm_algebraMap`: the reduced norm of a scalar `c` is `c ^ deg K A`.
* `TauCeti.Algebra.reducedNorm_algEquiv`, `TauCeti.Algebra.reducedNorm_op`,
  `TauCeti.Algebra.reducedNorm_star`: invariance under algebra isomorphisms, passage to the
  opposite algebra, and invariance under a `K`-linear involution.
* `TauCeti.Algebra.reducedNorm_tmul`: compatibility with base change to a field extension.
* `TauCeti.Algebra.det_mulLeft_eq_reducedNorm_pow`, `TauCeti.Algebra.norm_eq_reducedNorm_pow`:
  the determinant of left multiplication by `a`, which is the algebra norm of `a`, is
  `reducedNorm K A a ^ deg K A`.
* `TauCeti.Algebra.isUnit_iff_reducedNorm_ne_zero`: an element is invertible exactly when its
  reduced norm is nonzero. On a central division algebra the reduced norm therefore vanishes only at
  zero, which is Mathlib's `map_eq_zero`.
* `TauCeti.Algebra.algebraMap_reducedNorm_eq_reducedTrace_smul_sub_mul_self`: in degree two every
  element is a root of its reduced characteristic polynomial `X² - Trd(a) X + Nrd(a)`.
* `TauCeti.Algebra.reducedNorm_quaternionAlgebra`: on a central simple quaternion algebra the
  reduced norm is the quaternion norm form.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics 101, Section 2.6 (reduced norms and traces).
* I. Reiner, *Maximal Orders*, London Mathematical Society Monographs 5, Section 9 (reduced norms
  and traces).
* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory*, Section 1.4.1.
-/

public section

namespace TauCeti

open scoped TensorProduct

namespace Algebra

section Def

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

variable {K A} in
private theorem algebraMap_sign_mul_coeff_zero_reducedCharpoly {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] [DecidableEq m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (a : A) :
    algebraMap K L ((-1) ^ deg K A * (reducedCharpoly K A a).coeff 0) = (e (1 ⊗ₜ a)).det := by
  have hdeg : deg K A = Fintype.card m := by
    rw [← natDegree_reducedCharpoly a, ← Polynomial.natDegree_map (algebraMap K L),
      map_reducedCharpoly e, Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.det_eq_sign_charpoly_coeff, ← map_reducedCharpoly e, Polynomial.coeff_map, hdeg]
  simp

/-- **The reduced norm** `Nrd : A → K` of a finite-dimensional central simple algebra `A` over a
field `K`: up to the sign `(-1) ^ deg K A`, the constant coefficient of the reduced characteristic
polynomial, which is the determinant under any splitting of `A` over a field extension of `K`
(`TauCeti.Algebra.algebraMap_reducedNorm`). -/
noncomputable def reducedNorm : A →*₀ K where
  toFun a := (-1) ^ deg K A * (reducedCharpoly K A a).coeff 0
  map_zero' := (algebraMap K (SeparableClosure K)).injective <| by
    have : Nonempty (Fin (deg K A)) := ⟨0, deg_pos K A⟩
    rw [algebraMap_sign_mul_coeff_zero_reducedCharpoly (sepClosureSplitting K A),
      TensorProduct.tmul_zero, map_zero, map_zero, Matrix.det_zero]
  map_one' := (algebraMap K (SeparableClosure K)).injective <| by
    rw [algebraMap_sign_mul_coeff_zero_reducedCharpoly (sepClosureSplitting K A),
      ← Algebra.TensorProduct.one_def, map_one, map_one, Matrix.det_one]
  map_mul' a b := (algebraMap K (SeparableClosure K)).injective <| by
    simp only [map_mul (algebraMap K (SeparableClosure K)) (_ * _) (_ * _),
      algebraMap_sign_mul_coeff_zero_reducedCharpoly (sepClosureSplitting K A), ← Matrix.det_mul,
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

variable {K A}

/-- **The reduced norm is the determinant of any splitting.** For every field extension `L / K`
and every `L`-algebra isomorphism `e : L ⊗[K] A ≃ₐ[L] Matrix m m L`, the determinant of
`e (1 ⊗ a)` is the reduced norm of `a`, viewed in `L`. -/
theorem algebraMap_reducedNorm {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] [DecidableEq m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (a : A) :
    algebraMap K L (reducedNorm K A a) = (e (1 ⊗ₜ a)).det :=
  algebraMap_sign_mul_coeff_zero_reducedCharpoly e a

/-- The reduced norm is `(-1) ^ deg K A` times the constant coefficient of the reduced
characteristic polynomial. -/
theorem reducedNorm_eq_sign_mul_coeff_zero (a : A) :
    reducedNorm K A a = (-1) ^ deg K A * (reducedCharpoly K A a).coeff 0 :=
  (rfl)

/-- The constant coefficient of the reduced characteristic polynomial is
`(-1) ^ deg K A * Nrd a`. -/
@[simp]
theorem coeff_zero_reducedCharpoly (a : A) :
    (reducedCharpoly K A a).coeff 0 = (-1) ^ deg K A * reducedNorm K A a := by
  rw [reducedNorm_eq_sign_mul_coeff_zero, ← mul_assoc, ← mul_pow]
  simp

/-- Over the base field itself: if `f : A ≃ₐ[K] Matrix m m K` presents `A` as a matrix algebra, the
reduced norm is the determinant. -/
theorem reducedNorm_eq_det {m : Type*} [Fintype m] [DecidableEq m]
    (f : A ≃ₐ[K] Matrix m m K) (a : A) : reducedNorm K A a = (f a).det := by
  simpa using algebraMap_reducedNorm ((Algebra.TensorProduct.lid K A).trans f) a

/-- The reduced norm of a scalar `c` is `c ^ deg K A`. -/
@[simp]
theorem reducedNorm_algebraMap (c : K) :
    reducedNorm K A (algebraMap K A c) = c ^ deg K A := by
  apply (algebraMap K (SeparableClosure K)).injective
  rw [algebraMap_reducedNorm (sepClosureSplitting K A), splitting_one_tmul_algebraMap,
    Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal]
  simp

/-- The reduced norm of the base field over itself is the identity. -/
@[simp]
theorem reducedNorm_self (c : K) : reducedNorm K K c = c := by
  simpa using reducedNorm_algebraMap (A := K) c

/-- The reduced norm is invariant under `K`-algebra isomorphisms. -/
@[simp]
theorem reducedNorm_algEquiv {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B) (a : A) :
    reducedNorm K B (f a) = reducedNorm K A a := by
  rw [reducedNorm_eq_sign_mul_coeff_zero, ← natDegree_reducedCharpoly (f a),
    reducedCharpoly_algEquiv, natDegree_reducedCharpoly, reducedNorm_eq_sign_mul_coeff_zero]

/-- The reduced norm of the opposite algebra is the reduced norm: `Nrd (op a) = Nrd a`. -/
@[simp]
theorem reducedNorm_op (a : A) :
    reducedNorm K Aᵐᵒᵖ (MulOpposite.op a) = reducedNorm K A a := by
  rw [reducedNorm_eq_sign_mul_coeff_zero, ← natDegree_reducedCharpoly (MulOpposite.op a),
    reducedCharpoly_op, natDegree_reducedCharpoly, reducedNorm_eq_sign_mul_coeff_zero]

/-- **A `K`-linear involution preserves the reduced norm**: `Nrd (star a) = Nrd a`. -/
@[simp]
theorem reducedNorm_star [StarRing K] [TrivialStar K] [StarRing A] [StarModule K A] (a : A) :
    reducedNorm K A (star a) = reducedNorm K A a := by
  rw [reducedNorm_eq_sign_mul_coeff_zero, reducedCharpoly_star, reducedNorm_eq_sign_mul_coeff_zero]

/-- **The reduced norm is compatible with base change**: on `L ⊗[K] A`, central simple over `L`,
the reduced norm of `l ⊗ a` is `l ^ deg K A` times the reduced norm of `a`. -/
@[simp]
theorem reducedNorm_tmul (L : Type*) [Field L] [Algebra K L] (l : L) (a : A) :
    reducedNorm L (L ⊗[K] A) (l ⊗ₜ a) = l ^ deg K A * algebraMap K L (reducedNorm K A a) := by
  have h : l ⊗ₜ[K] a = algebraMap L (L ⊗[K] A) l * (1 ⊗ₜ a) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Algebra.algebraMap_self, RingHom.id_apply, one_mul]
  rw [h, map_mul, reducedNorm_algebraMap, deg_baseChange, reducedNorm_eq_sign_mul_coeff_zero,
    reducedNorm_eq_sign_mul_coeff_zero, deg_baseChange, reducedCharpoly_one_tmul,
    Polynomial.coeff_map]
  simp only [map_mul, map_pow, map_neg, map_one]

/-- **The regular norm is a power of the reduced norm**: the determinant of left multiplication by
`a` on `A` is `reducedNorm K A a ^ deg K A`. -/
theorem det_mulLeft_eq_reducedNorm_pow (a : A) :
    LinearMap.det (LinearMap.mulLeft K a) = reducedNorm K A a ^ deg K A := by
  let e := sepClosureSplitting K A
  apply (algebraMap K (SeparableClosure K)).injective
  -- Left multiplication by `M` on `n × n` matrices is two-sided multiplication by `M` and `1`.
  have hdet := Matrix.det_mulLeft_comp_mulRight (e (1 ⊗ₜ a)) 1
  rw [LinearMap.mulRight_one, LinearMap.comp_id, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin] at hdet
  -- `LinearEquiv.conj` is the conjugation in `LinearMap.det_conj` by definition.
  rw [map_pow, algebraMap_reducedNorm e, ← LinearMap.det_baseChange,
    ← LinearMap.det_conj _ e.toLinearEquiv, ← hdet, ← splitting_conj_baseChange_mulLeft e]
  rfl

/-- **The algebra norm is a power of the reduced norm**: `Algebra.norm K a = Nrd a ^ deg K A`. -/
theorem norm_eq_reducedNorm_pow (a : A) :
    Algebra.norm K a = reducedNorm K A a ^ deg K A := by
  -- `Algebra.lmul K A a` is `LinearMap.mulLeft K a` by definition.
  rw [Algebra.norm_apply, ← det_mulLeft_eq_reducedNorm_pow]
  rfl

/-- **An element is invertible exactly when its reduced norm is nonzero.** -/
theorem isUnit_iff_reducedNorm_ne_zero {a : A} : IsUnit a ↔ reducedNorm K A a ≠ 0 := by
  refine ⟨fun h ↦ (h.map (reducedNorm K A)).ne_zero, fun h ↦ ?_⟩
  -- Left multiplication by `a` has nonzero determinant, so it is onto and `a` has a right
  -- inverse; a finite-dimensional algebra is Artinian, hence Dedekind-finite.
  have hdet : IsUnit (LinearMap.det (LinearMap.mulLeft K a)) := by
    rw [det_mulLeft_eq_reducedNorm_pow]
    exact (pow_ne_zero _ h).isUnit
  rw [← LinearMap.isUnit_iff_isUnit_det] at hdet
  obtain ⟨b, hb⟩ := (Module.End.isUnit_iff _).1 hdet |>.2 1
  have : IsArtinianRing A := .of_finite K A
  exact ⟨⟨a, b, hb, mul_eq_one_symm hb⟩, rfl⟩

end Def

/-- The reduced norm of a full matrix algebra is the determinant. -/
@[simp]
theorem reducedNorm_matrix (K : Type*) [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (M : Matrix n n K) : reducedNorm K (Matrix n n K) M = M.det :=
  reducedNorm_eq_det AlgEquiv.refl M

section DegreeTwo

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- **The reduced characteristic polynomial in degree two.** In a central simple algebra of
degree two every element `a` is a root of `X² - Trd(a) X + Nrd(a)`. -/
theorem algebraMap_reducedNorm_eq_reducedTrace_smul_sub_mul_self (h : deg K A = 2) (a : A) :
    algebraMap K A (reducedNorm K A a) = reducedTrace K A a • a - a * a := by
  have hdeg : (reducedCharpoly K A a).natDegree = 2 := (natDegree_reducedCharpoly a).trans h
  have h₁ : (reducedCharpoly K A a).coeff 1 = -reducedTrace K A a := by
    rw [← nextCoeff_reducedCharpoly, Polynomial.nextCoeff_of_natDegree_pos (by lia), hdeg]
  have h₂ : (reducedCharpoly K A a).coeff 2 = 1 := hdeg ▸ monic_reducedCharpoly a
  -- The reduced Cayley–Hamilton theorem reads `Nrd(a) - Trd(a) a + a² = 0`.
  have hCH := aeval_self_reducedCharpoly (K := K) a
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, coeff_zero_reducedCharpoly, h, h₁, h₂,
    neg_one_sq, one_mul] at hCH
  rw [Algebra.algebraMap_eq_smul_one, ← sub_eq_zero, ← hCH]
  simp only [pow_zero, pow_one, one_smul, neg_smul, sq]
  abel

end DegreeTwo

section Quaternion

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

variable {K : Type*} [Field K] {c₁ c₂ c₃ : K}
  [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]] [IsSimpleRing ℍ[K,c₁,c₂,c₃]]

/-- On a central simple quaternion algebra the reduced norm is the quaternion norm form,
`x * star x = Nrd x`. -/
theorem reducedNorm_quaternionAlgebra (x : ℍ[K,c₁,c₂,c₃]) :
    reducedNorm K ℍ[K,c₁,c₂,c₃] x = QuaternionAlgebra.normForm c₁ c₂ c₃ x := by
  rw [reducedNorm_eq_sign_mul_coeff_zero, reducedCharpoly_quaternionAlgebra, deg_quaternionAlgebra,
    neg_one_sq, one_mul, QuaternionAlgebra.coeff_zero_reducedCharpoly]

end Quaternion

/-! ### Worked examples -/

section Examples

open scoped _root_.Quaternion

/-- On `M₂(ℚ)` the reduced norm is the determinant: `Nrd (diag (2, 3)) = 6`, while the scalar `2`
has reduced norm `2 ^ 2 = 4`. -/
example : reducedNorm ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![2, 0; 0, 3] = 6 ∧
    reducedNorm ℚ (Matrix (Fin 2) (Fin 2) ℚ) (algebraMap ℚ _ 2) = 4 := by
  rw [reducedNorm_matrix, Matrix.det_fin_two_of, reducedNorm_algebraMap, deg_matrix, deg_self]
  norm_num

/-- On the real quaternions `Nrd (1 + i) = 2`, while left multiplication by `1 + i` on the
four-dimensional real space `ℍ` has determinant `4 = Nrd (1 + i) ^ 2`. -/
example : reducedNorm ℝ ℍ[ℝ] (1 + ⟨0, 1, 0, 0⟩) = 2 ∧
    LinearMap.det (LinearMap.mulLeft ℝ (1 + ⟨0, 1, 0, 0⟩ : ℍ[ℝ])) = 4 := by
  have h : reducedNorm ℝ ℍ[ℝ] (1 + ⟨0, 1, 0, 0⟩) = 2 := by
    rw [reducedNorm_quaternionAlgebra, QuaternionAlgebra.normForm_apply_coordinates]
    simp
    norm_num
  refine ⟨h, ?_⟩
  rw [det_mulLeft_eq_reducedNorm_pow, h, deg_quaternionAlgebra]
  norm_num

end Examples

end Algebra

end TauCeti
