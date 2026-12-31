/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Imported publicly: `Matrix.trace` and `LinearMap.trace` occur in exported statements, the matrix
-- simplicity instance is needed to state `TauCeti.Algebra.reducedTrace_matrix`, and the base-change
-- module supplies `TauCeti.Algebra.deg` together with the instances making `L ⊗[K] A` central
-- simple over `L` (used in the statement of `TauCeti.Algebra.reducedTrace_tmul`). The reduced
-- characteristic polynomial occurs in `TauCeti.Algebra.nextCoeff_reducedCharpoly`.
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.SimpleRing.Matrix
public import TauCeti.Algebra.CentralSimple.BaseChange
public import TauCeti.Algebra.CentralSimple.ReducedCharpoly
-- The quaternion reduced trace occurs in the statement of
-- `TauCeti.Algebra.reducedTrace_quaternionAlgebra`.
public import TauCeti.Algebra.Quaternion.ReducedTrace
-- Used only in proofs: the coefficients of the characteristic polynomial, the trace of left
-- multiplication on matrices, the conjugation of left multiplication by a splitting, and the
-- identifications `S ⊗ Mₙ(A) ≃ Mₙ(S ⊗ A)` and `Mₙ(M_d(S)) ≃ M_{n × d}(S)`.
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.Matrix.BaseChange
import Mathlib.Data.Matrix.Composition
import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap
import TauCeti.RingTheory.TensorProduct.MulRight
-- Used only by the worked examples: the real numbers and the real quaternions, with their
-- centrality.
import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Central.Quaternion

/-!
# The reduced trace of a central simple algebra

Let `A` be a finite-dimensional central simple algebra over a field `K`. This file defines its
**reduced trace** `TauCeti.Algebra.reducedTrace K A : A →ₗ[K] K`: after extending scalars to any
field `L` over which `A` splits, `L ⊗[K] A ≃ₐ[L] Matrix m m L`, the reduced trace of `a` is the
matrix trace of the image of `1 ⊗ a`. It is the trace form of a central simple algebra: for a
semisimple algebra over `ℚ` the reduced trace is assembled from those of its simple factors over
their centres, and it is the form whose positivity on `x * star x` defines a positive involution
and whose Gram determinants are the discriminants of orders.

The regular trace of left multiplication is `deg K A` times the reduced trace
(`TauCeti.Algebra.trace_mulLeft_eq_deg_mul_reducedTrace`), so in characteristic zero either
determines the other; in characteristic dividing the degree the regular trace vanishes
identically, while the reduced trace is still nondegenerate.

## The construction

The reduced trace is the negative of the second coefficient of the reduced characteristic
polynomial `TauCeti.Algebra.reducedCharpoly`, whose construction carries out the descent from a
splitting field to `K`. The characterization `TauCeti.Algebra.algebraMap_reducedTrace` follows from
`TauCeti.Algebra.map_reducedCharpoly`, and the other properties are derived from it or from those of
the reduced characteristic polynomial.

## Main results

* `TauCeti.Algebra.reducedTrace`: the reduced trace, a `K`-linear map `A →ₗ[K] K`.
* `TauCeti.Algebra.algebraMap_reducedTrace`: for every field extension `L / K` and every splitting
  `e : L ⊗[K] A ≃ₐ[L] Matrix m m L`, the reduced trace of `a` is the trace of `e (1 ⊗ a)`.
* `TauCeti.Algebra.nextCoeff_reducedCharpoly`: the second coefficient of the reduced
  characteristic polynomial is the negative of the reduced trace.
* `TauCeti.Algebra.reducedTrace_eq_trace`, `TauCeti.Algebra.reducedTrace_matrix`: on a matrix
  algebra over `K` the reduced trace is the matrix trace.
* `TauCeti.Algebra.reducedTrace_matrix_eq_sum`: on a matrix algebra `Mₙ(A)` over a central simple
  algebra, the reduced trace is the sum of the reduced traces of the diagonal entries.
* `TauCeti.Algebra.reducedTrace_single_mul`: the reduced trace of `d • E_{i j} * Y` on `Mₙ(A)` is
  the reduced trace of `d * Y j i`.
* `TauCeti.Algebra.reducedTrace_one`, `TauCeti.Algebra.reducedTrace_algebraMap`: the reduced
  trace of a scalar `c` is `deg K A * c`.
* `TauCeti.Algebra.reducedTrace_mul_comm`: `Trd (a * b) = Trd (b * a)`.
* `TauCeti.Algebra.eq_zero_of_forall_reducedTrace_mul_eq_zero`: the pairing
  `(a, b) ↦ Trd (a * b)` is nondegenerate.
* `TauCeti.Algebra.reducedTrace_algEquiv`, `TauCeti.Algebra.reducedTrace_op`,
  `TauCeti.Algebra.reducedTrace_star`: invariance under algebra isomorphisms, passage to the
  opposite algebra, and invariance under a `K`-linear involution.
* `TauCeti.Algebra.reducedTrace_tmul`: compatibility with base change to a field extension.
* `TauCeti.Algebra.trace_mulLeft_eq_deg_mul_reducedTrace`: the regular trace of left
  multiplication is `deg K A` times the reduced trace.
* `TauCeti.Algebra.reducedTrace_quaternionAlgebra`: on a central simple quaternion algebra the
  reduced trace is the quaternion reduced trace `x + star x`.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics 101, Section 2.6 (reduced norms and traces).
* I. Reiner, *Maximal Orders*, London Mathematical Society Monographs 5, Section 9 (reduced norms
  and traces).
-/

public section

namespace TauCeti

open scoped TensorProduct

namespace Algebra

section Def

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

variable {K A} in
private theorem algebraMap_neg_nextCoeff_reducedCharpoly {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (a : A) :
    algebraMap K L (-(reducedCharpoly K A a).nextCoeff) = (e (1 ⊗ₜ a)).trace := by
  classical
  rw [map_neg, ← Polynomial.nextCoeff_map (algebraMap K L).injective, map_reducedCharpoly e,
    ← Matrix.trace_eq_neg_charpoly_nextCoeff]

/-- **The reduced trace** `Trd : A → K` of a finite-dimensional central simple algebra `A` over a
field `K`: the negative of the second coefficient of the reduced characteristic polynomial, which
is the matrix trace under any splitting (`TauCeti.Algebra.algebraMap_reducedTrace`). -/
noncomputable def reducedTrace : A →ₗ[K] K where
  toFun a := -(reducedCharpoly K A a).nextCoeff
  map_add' a b := (algebraMap K (SeparableClosure K)).injective <| by
    simp only [map_add, algebraMap_neg_nextCoeff_reducedCharpoly (sepClosureSplitting K A),
      TensorProduct.tmul_add, Matrix.trace_add]
  map_smul' c a := (algebraMap K (SeparableClosure K)).injective <| by
    rw [RingHom.id_apply, smul_eq_mul, map_mul,
      algebraMap_neg_nextCoeff_reducedCharpoly (sepClosureSplitting K A),
      algebraMap_neg_nextCoeff_reducedCharpoly (sepClosureSplitting K A), TensorProduct.tmul_smul,
      ← algebraMap_smul (SeparableClosure K) c, map_smul, Matrix.trace_smul, smul_eq_mul]

variable {K A}

/-- **The reduced trace is the trace of any splitting.** For every field extension `L / K` and every
`L`-algebra isomorphism `e : L ⊗[K] A ≃ₐ[L] Matrix m m L`, the trace of `e (1 ⊗ a)` is the reduced
trace of `a`, viewed in `L`. -/
theorem algebraMap_reducedTrace {L : Type*} [Field L] [Algebra K L]
    {m : Type*} [Fintype m] (e : L ⊗[K] A ≃ₐ[L] Matrix m m L) (a : A) :
    algebraMap K L (reducedTrace K A a) = (e (1 ⊗ₜ a)).trace :=
  algebraMap_neg_nextCoeff_reducedCharpoly e a

/-- The second coefficient of the reduced characteristic polynomial is the negative of the reduced
trace. -/
@[simp]
theorem nextCoeff_reducedCharpoly (a : A) :
    (reducedCharpoly K A a).nextCoeff = -reducedTrace K A a :=
  (neg_neg _).symm

/-- Over the base field itself: if `f : A ≃ₐ[K] Matrix m m K` presents `A` as a matrix algebra, the
reduced trace is the matrix trace. -/
theorem reducedTrace_eq_trace {m : Type*} [Fintype m]
    (f : A ≃ₐ[K] Matrix m m K) (a : A) : reducedTrace K A a = (f a).trace := by
  classical
  simpa using algebraMap_reducedTrace ((Algebra.TensorProduct.lid K A).trans f) a

/-- The reduced trace of the identity is the degree. -/
@[simp]
theorem reducedTrace_one : reducedTrace K A 1 = deg K A := by
  apply (algebraMap K (SeparableClosure K)).injective
  rw [algebraMap_reducedTrace (sepClosureSplitting K A), ← Algebra.TensorProduct.one_def, map_one,
    Matrix.trace_one, Fintype.card_fin, map_natCast]

/-- The reduced trace of a scalar `c` is `deg K A * c`. -/
@[simp]
theorem reducedTrace_algebraMap (c : K) : reducedTrace K A (algebraMap K A c) = deg K A * c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, reducedTrace_one, smul_eq_mul, mul_comm]

/-- The reduced trace of the base field over itself is the identity. -/
@[simp]
theorem reducedTrace_self (c : K) : reducedTrace K K c = c := by
  simpa using reducedTrace_algebraMap (A := K) c

/-- The reduced trace is a trace: it vanishes on commutators. -/
theorem reducedTrace_mul_comm (a b : A) : reducedTrace K A (a * b) = reducedTrace K A (b * a) := by
  apply (algebraMap K (SeparableClosure K)).injective
  have h (x y : A) : (1 : SeparableClosure K) ⊗ₜ[K] (x * y) = (1 ⊗ₜ x) * (1 ⊗ₜ y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [algebraMap_reducedTrace (sepClosureSplitting K A), algebraMap_reducedTrace
    (sepClosureSplitting K A), h, h, map_mul, map_mul, Matrix.trace_mul_comm]

/-- **The reduced trace pairing is nondegenerate**: an element `a` with `Trd (a * b) = 0` for every
`b` is zero. -/
theorem eq_zero_of_forall_reducedTrace_mul_eq_zero {a : A}
    (h : ∀ b, reducedTrace K A (a * b) = 0) : a = 0 := by
  let e := sepClosureSplitting K A
  -- `X ↦ trace (e (1 ⊗ a) * X)` vanishes on the image of every pure tensor, hence everywhere.
  have hzero (t : SeparableClosure K ⊗[K] A) : (e (1 ⊗ₜ a) * e t).trace = 0 := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [map_add, mul_add, Matrix.trace_add, ht, hu, add_zero]
    | tmul l b =>
      rw [TensorProduct.tmul_eq_smul_one_tmul l b, map_smul, mul_smul_comm, Matrix.trace_smul,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← algebraMap_reducedTrace e, h,
        map_zero, smul_zero]
  have hX : e (1 ⊗ₜ a) = 0 :=
    Matrix.ext_iff_trace_mul_right.2 fun X ↦ by simpa using hzero (e.symm X)
  apply Algebra.TensorProduct.includeRight_injective (A := SeparableClosure K)
    (algebraMap K (SeparableClosure K)).injective
  simpa using hX

/-- The reduced trace is invariant under `K`-algebra isomorphisms. -/
@[simp]
theorem reducedTrace_algEquiv {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B) (a : A) :
    reducedTrace K B (f a) = reducedTrace K A a := by
  rw [← neg_inj, ← nextCoeff_reducedCharpoly, reducedCharpoly_algEquiv, nextCoeff_reducedCharpoly]

/-- The reduced trace of the opposite algebra is the reduced trace: `Trd (op a) = Trd a`. -/
@[simp]
theorem reducedTrace_op (a : A) :
    reducedTrace K Aᵐᵒᵖ (MulOpposite.op a) = reducedTrace K A a := by
  rw [← neg_inj, ← nextCoeff_reducedCharpoly, reducedCharpoly_op, nextCoeff_reducedCharpoly]

/-- **A `K`-linear involution preserves the reduced trace**: `Trd (star a) = Trd a`. -/
@[simp]
theorem reducedTrace_star [StarRing K] [TrivialStar K] [StarRing A] [StarModule K A] (a : A) :
    reducedTrace K A (star a) = reducedTrace K A a := by
  rw [← neg_inj, ← nextCoeff_reducedCharpoly, reducedCharpoly_star, nextCoeff_reducedCharpoly]

/-- **The reduced trace is compatible with base change**: on `L ⊗[K] A`, central simple over `L`,
the reduced trace of `l ⊗ a` is `l` times the reduced trace of `a`. -/
@[simp]
theorem reducedTrace_tmul (L : Type*) [Field L] [Algebra K L] (l : L) (a : A) :
    reducedTrace L (L ⊗[K] A) (l ⊗ₜ a) = l * algebraMap K L (reducedTrace K A a) := by
  rw [TensorProduct.tmul_eq_smul_one_tmul l a, map_smul, smul_eq_mul]
  congr 1
  rw [← neg_inj, ← nextCoeff_reducedCharpoly, reducedCharpoly_one_tmul,
    Polynomial.nextCoeff_map (algebraMap K L).injective, nextCoeff_reducedCharpoly, map_neg]

/-- **The regular trace is `deg` times the reduced trace**: the trace of left multiplication by
`a` on `A` is `deg K A * Trd a`. -/
theorem trace_mulLeft_eq_deg_mul_reducedTrace (a : A) :
    LinearMap.trace K A (LinearMap.mulLeft K a) = deg K A * reducedTrace K A a := by
  let e := sepClosureSplitting K A
  apply (algebraMap K (SeparableClosure K)).injective
  rw [map_mul, map_natCast, algebraMap_reducedTrace e, ← LinearMap.trace_baseChange,
    ← LinearMap.trace_conj' _ e.toLinearEquiv, e.linearEquivConj_baseChange_mulLeft,
    Matrix.trace_mulLeft, Fintype.card_fin]

end Def

section Matrix

variable (K : Type*) [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The reduced trace of a full matrix algebra is the matrix trace. -/
@[simp]
theorem reducedTrace_matrix [Nonempty n] (M : Matrix n n K) :
    reducedTrace K (Matrix n n K) M = M.trace :=
  reducedTrace_eq_trace AlgEquiv.refl M

variable {K} (A : Type*) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

/-- **The reduced trace of a matrix algebra over a central simple algebra** `A` is the sum of the
reduced traces of the diagonal entries: `Trd (M) = ∑ i, Trd (M i i)` on `Mₙ(A)`. -/
theorem reducedTrace_matrix_eq_sum [Nonempty n] (M : Matrix n n A) :
    reducedTrace K (Matrix n n A) M = ∑ i, reducedTrace K A (M i i) := by
  -- Split `A` over a separably closed field `Ω`; then `Ω ⊗ Mₙ(A) ≃ Mₙ(Ω ⊗ A) ≃ Mₙ(M_d(Ω))`,
  -- which is the matrix algebra of size `n × d` with the splittings of the entries as blocks.
  let Ω := SeparableClosure K
  obtain ⟨e⟩ := (isSplittingField_of_isSepClosed K A Ω).nonempty_algEquiv_matrix_deg
  let f : Ω ⊗[K] Matrix n n A ≃ₐ[Ω] Matrix (n × Fin (deg K A)) (n × Fin (deg K A)) Ω :=
    (matrixCoeffBaseChangeAlgEquiv K Ω n A).trans
      (e.mapMatrix.trans (Matrix.compAlgEquiv n (Fin (deg K A)) Ω Ω))
  apply (algebraMap K Ω).injective
  rw [algebraMap_reducedTrace f, map_sum]
  simp only [f, Matrix.trace, Fintype.sum_prod_type, AlgEquiv.trans_apply, Matrix.diag_apply,
    Matrix.compAlgEquiv_apply, Matrix.comp_apply, AlgEquiv.mapMatrix_apply, Matrix.map_apply,
    matrixCoeffBaseChangeAlgEquiv_tmul_apply, algebraMap_reducedTrace e]

/-- The reduced trace of `d • E_{i j} * Y` in `Mₙ(A)` is the reduced trace of `d * Y j i`. -/
theorem reducedTrace_single_mul [Nonempty n] (i j : n) (d : A) (Y : Matrix n n A) :
    reducedTrace K (Matrix n n A) (Matrix.single i j d * Y) = reducedTrace K A (d * Y j i) := by
  rw [reducedTrace_matrix_eq_sum, Fintype.sum_eq_single i fun k hk ↦ by
    rw [Matrix.single_mul_apply_of_ne (h := hk), map_zero], Matrix.single_mul_apply_same]

end Matrix

section Quaternion

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

variable {K : Type*} [Field K] {c₁ c₂ c₃ : K}
  [Algebra.IsCentral K ℍ[K,c₁,c₂,c₃]] [IsSimpleRing ℍ[K,c₁,c₂,c₃]]

/-- On a central simple quaternion algebra the reduced trace is the quaternion reduced trace
`x + star x = 2 x.re + c₂ x.imI`. -/
theorem reducedTrace_quaternionAlgebra (x : ℍ[K,c₁,c₂,c₃]) :
    reducedTrace K ℍ[K,c₁,c₂,c₃] x = QuaternionAlgebra.reducedTrace c₁ c₂ c₃ x := by
  have hdeg := QuaternionAlgebra.natDegree_reducedCharpoly c₁ c₂ c₃ x
  rw [← neg_inj, ← nextCoeff_reducedCharpoly, reducedCharpoly_quaternionAlgebra,
    Polynomial.nextCoeff_of_natDegree_pos (by lia), hdeg]
  exact QuaternionAlgebra.coeff_one_reducedCharpoly c₁ c₂ c₃ x

end Quaternion

/-! ### Worked examples -/

section Examples

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

/-- On `M₂(ℚ)` the reduced trace is the matrix trace. -/
example : reducedTrace ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![1, 2; 3, 4] = 5 := by
  rw [reducedTrace_matrix, Matrix.trace_fin_two_of]
  norm_num

/-- On `M₂(ℚ)` the regular trace is twice the reduced trace, so the two traces differ already for
a split algebra. -/
example (x : Matrix (Fin 2) (Fin 2) ℚ) :
    LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ x) = 2 * reducedTrace ℚ _ x := by
  rw [trace_mulLeft_eq_deg_mul_reducedTrace, deg_matrix, deg_self]
  norm_num

/-- The real quaternions do not split over `ℝ`, yet their reduced trace is the familiar `2 re`. -/
example (x : ℍ[ℝ]) : reducedTrace ℝ ℍ[ℝ] x = 2 * x.re := by
  rw [reducedTrace_quaternionAlgebra, QuaternionAlgebra.reducedTrace_apply]
  simp

end Examples

end Algebra

end TauCeti
