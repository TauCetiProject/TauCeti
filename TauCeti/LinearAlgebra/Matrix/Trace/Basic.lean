/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Star.Module
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Ring.List

/-!
# Trace identities for matrices

Fix a matrix `S`. This file expands the quadratic map `M ↦ trace (M * S * M * S)` at a sum, so
that polarization recovers the symmetric bilinear map `(M, N) ↦ trace (M * S * N * S)` from it.
It also computes the trace of `2 P - 1`, which vanishes for a trace-one `2 × 2` matrix `P` such as
the orthogonal projector onto a line of `ℂ²`, records that reindexing rows and columns along
one equivalence preserves the trace, writes the trace of a matrix indexed by a sum of two
singletons as the sum of its two diagonal entries, shows that scaling a matrix over a linearly
ordered ring by the sign of its trace turns the trace into its absolute value, and relates double
sums of `2 × 2` minor terms to products of traces and traces of products. Two square matrices
intertwined by a matrix whose determinant is a non-zero-divisor have the same trace; over a domain
this applies to every intertwiner of nonzero determinant, such as the inclusion matrix of a
full-rank sublattice. The trace of a product of two skew-Hermitian matrices is fixed by `star` (in
particular, it is real over `ℂ`). If `Y` maps the columns of `v` into the span of the columns of
`w` with matrix `N`, and `Z` is a left inverse of `w`, then `trace (v.submatrix id t * Z * Y)` is
the sum of the entries `N a (t a)`.

## Main results

* `Matrix.trace_mul_mul_of_mul_eq_one`: if `A * B = 1`, then `B * X * A` has the same trace as `X`.
* `Matrix.trace_commutator_mul_of_commutator_eq_smul`: if `H * X - X * H = c • X`, then
  `trace ((X * Y - Y * X) * H) = c * trace (X * Y)`.
* `Matrix.trace_mul_diagonal`: right multiplication by a diagonal matrix weights the trace.
* `Matrix.trace_mul_mul_mul`: four-fold entry sum expansion of `trace (M₁ * M₂ * M₃ * M₄)`.
* `Matrix.trace_add_mul_add_mul`: the expansion of `trace ((M + N) * S * (M + N) * S)` into the
  two pure terms and twice the mixed term.
* `Matrix.trace_two_mul_sub_one`: `trace (2 P - 1) = 2 trace P - n` for an `n × n` matrix `P`.
* `Matrix.trace_reindex_self`: reindexing rows and columns along one equivalence preserves the
  trace.
* `Matrix.sub_single_trace_eq_sum_sum`: a matrix minus the matrix with its trace as only entry, at a
  diagonal position, as a sum of off-diagonal matrix units and differences of diagonal ones.
* `Matrix.trace_sum_unique`: the trace of a matrix indexed by `m ⊕ n` with `m`, `n` singletons
  is the sum of its two diagonal entries.
* `Matrix.sum_symmMinor_eq_two_mul_trace_sub`: double-sum identity for symmetrized `2 × 2` minors.
* `Matrix.trace_sign_trace_smul`: scaling a square matrix by the sign of its trace makes the
  trace nonnegative.
* `Matrix.trace_eq_of_mul_eq_mul`: if `A * P = P * B` and `det P` is a non-zero-divisor, then
  `trace A = trace B`.
* `Matrix.trace_list_prod_map_mapMatrix`: mapping a list of square matrices along a ring
  homomorphism commutes with taking the trace of its product.
* `RingHom.map_trace_pow`: mapping a square matrix along a ring homomorphism commutes with taking
  the traces of its powers.
* `Matrix.trace_smul_map_algebraMap_pow`: the traces of the powers of `a • B` for a matrix `B` over
  `R` mapped into an `R`-algebra are `tr (Bᵏ) • aᵏ`.
* `Matrix.trace_map_mul_scalar`: `trace (M.map f * scalar n e) = f (trace M) * e` for a ring
  homomorphism `f`.
* `Matrix.trace_conjTranspose_map_mul_map`: along a star-compatible algebra map, the trace of the
  Gram matrix `ξᴴ ξ` maps to the trace of the Gram matrix of the image.
* `Matrix.sum_trace_prod_update_lie`: the trace of an ordered product is invariant under
  simultaneous infinitesimal conjugation.
* `Matrix.trace_commutator_mul`: invariance of the trace pairing,
  `tr ([Z, A] * B) = tr (Z * [A, B])`.
* `Matrix.trace_mul_mul_one_sub_mul_eq_zero`: if `P` is idempotent and commutes with `D`, then
  `trace (P * X * (1 - P) * D) = 0`.
* `Matrix.trace_conjTranspose_mul_conjTranspose`: `trace (Aᴴ * Bᴴ) = star (trace (A * B))` for
  rectangular matrices, and
  `Matrix.trace_conjTranspose_mul_mul_conjTranspose_mul_conjTranspose`: the same identity
  `trace (Aᴴ * (M * Bᴴ * Mᴴ)) = star (trace (A * (M * B * Mᴴ)))` with `B` conjugated by `M`.
* `Matrix.star_trace_mul_of_conjTranspose_eq_neg`: the trace of a product of two skew-Hermitian
  matrices is fixed by `star`.
* `Matrix.sum_map_mul_comm`: the trace property for rectangular matrices over a possibly
  noncommutative ring, through an additive map `f` with `f (a * b) = f (b * a)`.
* `Matrix.map_trace_mul_comm`: `f (trace (u * v)) = f (trace (v * u))` for such an `f`.
* `Matrix.trace_submatrix_mul_mul_eq_sum`: if `Z * w = 1` and `Y * v = w * N`, then
  `trace (v.submatrix id t * Z * Y) = ∑ a, N a (t a)`.
* `Matrix.nontrivial_ker_traceLinearMap_iff`: there is a nonzero trace-zero `n × n` matrix exactly
  when `n` has two distinct elements.

## Attribution

`Matrix.trace_conjTranspose_map_mul_map` is a step of
`integral_gaussian_fourierCoeff_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0), which descends from
https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
-/

public section

namespace Matrix

/-- If `A` is a left inverse of `B`, then `X ↦ B * X * A` preserves the trace. -/
theorem trace_mul_mul_of_mul_eq_one {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m R} {B : Matrix m n R} (h : A * B = 1) (X : Matrix n n R) :
    (B * X * A).trace = X.trace := by
  rw [trace_mul_cycle, h, Matrix.one_mul]

/-- The trace of a matrix weighted by a diagonal matrix on the right:
`tr (A * diagonal d) = ∑ i, A i i * d i`. -/
theorem trace_mul_diagonal {R n : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (d : n → R) :
    (A * diagonal d).trace = ∑ i, A i i * d i := by
  simp only [trace, diag, mul_diagonal]

/-- **Invariance of the trace pairing**: `tr ([Z, A] * B) = tr (Z * [A, B])`. -/
theorem trace_commutator_mul {R n : Type*} [NonUnitalCommRing R] [Fintype n]
    (Z A B : Matrix n n R) :
    ((Z * A - A * Z) * B).trace = (Z * (A * B - B * A)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    trace_mul_comm A, Matrix.mul_assoc]

/-- A matrix minus the matrix with its trace as only entry, at the diagonal position `(r, r)`, is
the sum of its matrix units, with the matrix unit at `(r, r)` with the same entry subtracted from
each diagonal one. For `i ≠ j` the summand is an off-diagonal matrix unit, and for `i = j` it is a
difference of two diagonal ones. -/
theorem sub_single_trace_eq_sum_sum {R n : Type*} [AddCommGroup R] [Fintype n] [DecidableEq n]
    (r : n) (A : Matrix n n R) :
    A - single r r A.trace =
      ∑ i, ∑ j, (single i j (A i j) - if i = j then single r r (A i j) else 0) := by
  have h : single r r A.trace = ∑ i, single r r (A i i) := by
    simpa only [trace, diag_apply, singleAddMonoidHom_apply] using
      map_sum (singleAddMonoidHom (α := R) r r) (fun i ↦ A i i) Finset.univ
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, h]
  rw [← matrix_eq_sum_single A]

/-- Four-fold entry sum expansion of `tr (M₁ * M₂ * M₃ * M₄)`. The matrices may be rectangular. -/
theorem trace_mul_mul_mul {R m n p q : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (M₁ : Matrix m n R) (M₂ : Matrix n p R) (M₃ : Matrix p q R) (M₄ : Matrix q m R) :
    (M₁ * M₂ * M₃ * M₄).trace =
      ∑ i, ∑ j, ∑ k, ∑ l, M₁ i j * M₂ j k * M₃ k l * M₄ l i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  trans ∑ k, ∑ j, ∑ l, M₁ i j * M₂ j k * M₃ k l * M₄ l i
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]

/-- The quadratic map `M ↦ trace (M * S * M * S)` expands at a sum into the two pure terms plus
twice the mixed term. The matrices may be rectangular. -/
theorem trace_add_mul_add_mul (M N : Matrix m n R) (S : Matrix n m R) :
    ((M + N) * S * (M + N) * S).trace =
      (M * S * M * S).trace + 2 * (M * S * N * S).trace + (N * S * N * S).trace := by
  have hcross : (N * S * M * S).trace = (M * S * N * S).trace := by
    simpa only [Matrix.mul_assoc] using trace_mul_comm (N * S) (M * S)
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, hcross]
  ring

/-- The trace of `2 P - 1` is `2 trace P - n` for an `n × n` matrix `P`. -/
theorem trace_two_mul_sub_one {R : Type*} [Ring R] [DecidableEq n] (P : Matrix n n R) :
    (2 * P - 1).trace = 2 * P.trace - Fintype.card n := by
  rw [two_mul, two_mul, trace_sub, trace_add, trace_one]

/-- Reindexing the rows and columns of a square matrix along the same equivalence preserves its
trace. -/
theorem trace_reindex_self {R : Type*} [AddCommMonoid R] (e : m ≃ n) (A : Matrix m m R) :
    (reindex e e A).trace = A.trace := by
  simpa [trace] using e.symm.sum_comp (fun i ↦ A i i)

/-- The trace of a matrix indexed by `m ⊕ n`, for singleton types `m` and `n`, is the sum of its
two diagonal entries. -/
theorem trace_sum_unique {R : Type*} [AddCommMonoid R] [Unique m] [Unique n]
    (A : Matrix (m ⊕ n) (m ⊕ n) R) :
    A.trace = A (Sum.inl default) (Sum.inl default) + A (Sum.inr default) (Sum.inr default) := by
  simp [trace, Fintype.sum_sum_type]

/-- Scaling a square matrix `A` by the sign `σ` of its trace makes the trace nonnegative:
`σ A` has trace `|trace A|`. -/
theorem trace_sign_trace_smul {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix n n R) : ((SignType.sign A.trace : R) • A).trace = |A.trace| := by
  rw [trace_smul, smul_eq_mul, sign_mul_self]

/-- The double sum of symmetrized `2 × 2` minor terms equals
`2 * (A.trace * C.trace - (A * C).trace)`. -/
theorem sum_symmMinor_eq_two_mul_trace_sub {R : Type*} [CommRing R] (A C : Matrix m m R) :
    ∑ i, ∑ j, (A i i * C j j - A j i * C i j + C i i * A j j - C j i * A i j) =
      2 * (A.trace * C.trace - (A * C).trace) := by
  have hdiag (X Y : Matrix m m R) : ∑ i, ∑ j, X i i * Y j j = X.trace * Y.trace :=
    (Fintype.sum_mul_sum (fun i ↦ X i i) (fun j ↦ Y j j)).symm
  have hcross (X Y : Matrix m m R) : ∑ i, ∑ j, X j i * Y i j = (X * Y).trace := by
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] using
      Matrix.trace_transpose_mul X Y
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag, hcross, trace_mul_comm C A]
  ring

/-- **Intertwined matrices have equal traces.** If `A * P = P * B` and the determinant of `P` is a
non-zero-divisor, then `trace A = trace B`. The matrix `P` need not be invertible; over `ℤ`, for
instance, it may be the inclusion matrix of a sublattice of finite index. -/
theorem trace_eq_of_mul_eq_mul {R : Type*} [CommRing R] [DecidableEq n] {A B P : Matrix n n R}
    (hP : P.det ∈ nonZeroDivisors R) (h : A * P = P * B) : A.trace = B.trace := by
  -- multiply both traces by `det P` and move `P` across with its adjugate
  refine (mul_cancel_left_mem_nonZeroDivisors hP).1 ?_
  calc P.det * A.trace = (A * (P * P.adjugate)).trace := by
        rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
    _ = (P.adjugate * (P * B)).trace := by
        rw [← Matrix.mul_assoc, h, trace_mul_comm]
    _ = P.det * B.trace := by
        rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul,
          smul_eq_mul]

/-- Mapping a list of square matrices along a ring homomorphism commutes with taking the trace of
its product. -/
theorem trace_list_prod_map_mapMatrix {R S : Type*} [DecidableEq n] [Semiring R] [Semiring S]
    (f : R →+* S) (l : List (Matrix n n R)) :
    trace (l.map f.mapMatrix).prod = f (trace l.prod) := by
  rw [← map_list_prod, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace]

/-- Mapping a square matrix along a ring homomorphism commutes with taking the traces of its
powers. -/
theorem _root_.RingHom.map_trace_pow {R S : Type*} [DecidableEq n] [Semiring R] [Semiring S]
    (f : R →+* S) (M : Matrix n n R) (k : ℕ) : f (M ^ k).trace = (M.map f ^ k).trace := by
  rw [AddMonoidHom.map_trace, Matrix.map_pow]

/-- The traces of the powers of `a • B`, for a matrix `B` over `R` mapped into an `R`-algebra `S`
and `a ∈ S`, are `tr (Bᵏ) • aᵏ`. -/
theorem trace_smul_map_algebraMap_pow {R S : Type*} [DecidableEq n] [CommSemiring R]
    [CommSemiring S] [Algebra R S] (a : S) (B : Matrix n n R) (k : ℕ) :
    ((a • B.map (algebraMap R S)) ^ k).trace = (B ^ k).trace • a ^ k := by
  rw [_root_.smul_pow, trace_smul, ← RingHom.map_trace_pow, smul_eq_mul, Algebra.smul_def,
    mul_comm]

/-- Mapping a square matrix along a ring homomorphism `f` and multiplying on the right by the
scalar matrix of `e` multiplies the mapped trace by `e`: `trace (M.map f * scalar n e) =
f (trace M) * e`. -/
theorem trace_map_mul_scalar {R E : Type*} [DecidableEq n] [Semiring R] [Semiring E]
    (f : R →+* E) (M : Matrix n n R) (e : E) :
    trace (M.map f * scalar n e) = f (trace M) * e := by
  -- Multiplying on the right by a scalar matrix multiplies every entry by `e`.
  have h : M.map f * scalar n e = M.map ((AddMonoidHom.mulRight e).comp f.toAddMonoidHom) := by
    ext
    simp [scalar_apply, mul_diagonal]
  rw [h]
  exact (AddMonoidHom.map_trace ((AddMonoidHom.mulRight e).comp f.toAddMonoidHom) M).symm

/-- Along an algebra map compatible with the stars, the trace of the Gram matrix `ξᴴ ξ` maps to
the trace of the Gram matrix of the image of `ξ`. -/
theorem trace_conjTranspose_map_mul_map {l p S A : Type*} [Fintype l] [Fintype p]
    [CommSemiring S] [StarRing S] [Semiring A] [StarMul A] [Algebra S A] [StarModule S A]
    (ξ : Matrix l p S) :
    ((ξ.map (algebraMap S A))ᴴ * ξ.map (algebraMap S A)).trace =
      algebraMap S A (ξᴴ * ξ).trace := by
  rw [← conjTranspose_map _ algebraMap_star_comm, ← Matrix.map_mul]
  exact (AddMonoidHom.map_trace (algebraMap S A) (ξᴴ * ξ)).symm

/-- The trace of an ordered product is invariant under the simultaneous infinitesimal
conjugation action on all its arguments. -/
theorem sum_trace_prod_update_lie {A : Type*} [CommRing A] [DecidableEq n] {k : ℕ}
    (Y : Matrix n n A) (v : Fin k → Matrix n n A) :
    ∑ i, trace (List.ofFn (Function.update v i ⁅Y, v i⁆)).prod = 0 := by
  have h := TauCeti.map_prod_ofFn_of_leibniz (fun X : Matrix n n A ↦ ⁅Y, X⁆)
    (fun X Z ↦ by simp only [Ring.lie_def]; noncomm_ring) v
  calc
    (∑ i, trace (List.ofFn (Function.update v i ⁅Y, v i⁆)).prod) =
        (traceAddMonoidHom n A)
          (∑ i, (List.ofFn (Function.update v i ⁅Y, v i⁆)).prod) := by rw [map_sum]; rfl
    _ = trace ⁅Y, (List.ofFn v).prod⁆ := congrArg trace h.symm
    _ = 0 := by rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self]

/-- The trace of the product of the conjugate transposes of two rectangular matrices is the `star`
of the trace of the product of the matrices, in the same order. -/
theorem trace_conjTranspose_mul_conjTranspose {R : Type*} [NonUnitalNonAssocCommSemiring R]
    [StarRing R] (A : Matrix m n R) (B : Matrix n m R) :
    (Aᴴ * Bᴴ).trace = star (A * B).trace := by
  rw [← conjTranspose_mul, trace_conjTranspose, trace_mul_comm]

/-- Replacing `A` and `B` by their conjugate transposes replaces the trace of `A * (M * B * Mᴴ)` by
its `star`. -/
theorem trace_conjTranspose_mul_mul_conjTranspose_mul_conjTranspose {R : Type*}
    [NonUnitalCommSemiring R] [StarRing R] (A : Matrix m m R) (M : Matrix m n R)
    (B : Matrix n n R) :
    (Aᴴ * (M * Bᴴ * Mᴴ)).trace = star (A * (M * B * Mᴴ)).trace := by
  rw [← trace_conjTranspose_mul_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The trace of a product of two skew-Hermitian matrices is fixed by `star`. -/
theorem star_trace_mul_of_conjTranspose_eq_neg {R : Type*} [NonUnitalNonAssocCommRing R]
    [StarRing R] {X Y : Matrix n n R} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    star (X * Y).trace = (X * Y).trace := by
  rw [← trace_conjTranspose_mul_conjTranspose, hX, hY, neg_mul_neg]

/-- **Trace property for rectangular matrices.** If an additive map `f` satisfies
`f (a * b) = f (b * a)`, then for `u : Matrix m n R` and `v : Matrix n m R` the sums of `f` over the
diagonals of `u * v` and `v * u` agree. For commutative `R` and `f = id` this is
`Matrix.trace_mul_comm`. -/
theorem sum_map_mul_comm {R M F : Type*} [AddCommMonoid R] [Mul R] [AddCommMonoid M]
    [FunLike F R M] [AddMonoidHomClass F R M] (f : F) (hf : ∀ a b, f (a * b) = f (b * a))
    (u : Matrix m n R) (v : Matrix n m R) :
    ∑ i, f ((u * v) i i) = ∑ k, f ((v * u) k k) := by
  simp only [Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hf _ _

/-- If `X` is an eigenvector of the commutator with `H`, of eigenvalue `c`, then the trace form of
`H` and the commutator of `X` with any `Y` is `c * trace (X * Y)`. -/
theorem trace_commutator_mul_of_commutator_eq_smul {R : Type*} [NonUnitalCommRing R]
    {H X : Matrix n n R} {c : R} (h : H * X - X * H = c • X) (Y : Matrix n n R) :
    ((X * Y - Y * X) * H).trace = c * (X * Y).trace := by
  -- `Matrix.smul_mul` asks for a monoid of scalars.
  have hc : (c • X) * Y = c • (X * Y) := Matrix.ext fun _ _ ↦ smul_dotProduct c _ _
  rw [← smul_eq_mul c, ← trace_smul, ← hc, ← h, Matrix.sub_mul, Matrix.sub_mul,
    trace_sub, trace_sub, trace_mul_cycle X Y H, trace_mul_cycle X H Y]

/-- **Trace property through a cyclic map.** If an additive map `f` satisfies
`f (a * b) = f (b * a)`, then `f (trace (u * v)) = f (trace (v * u))` for `u : Matrix m n R` and
`v : Matrix n m R`. -/
theorem map_trace_mul_comm {R M F : Type*} [AddCommMonoid R] [Mul R] [AddCommMonoid M]
    [FunLike F R M] [AddMonoidHomClass F R M] (f : F) (hf : ∀ a b, f (a * b) = f (b * a))
    (u : Matrix m n R) (v : Matrix n m R) : f (trace (u * v)) = f (trace (v * u)) := by
  simpa only [trace, diag, map_sum] using sum_map_mul_comm f hf u v

/-- If `Z` is a left inverse of `w` and `Y` maps the columns of `v` into the span of the columns
of `w` with matrix `N`, then `tr (v_t Z Y) = ∑ N_{a, t a}` for the columns
`v_t = (v_{t a})_a` of `v`.

Adapted from the step `h_trace_μ₁_mul` of
`New.DiscreteSeries.IsPosition.trace_mul_eq_trace_add_sum_of_inducesOn` in
`src/New/Appendix/DiscreteSeries/Positions.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem trace_submatrix_mul_mul_eq_sum {k : Type*} [DecidableEq m] {v : Matrix n k R}
    {w : Matrix n m R} {Z : Matrix m n R} {Y : Matrix n n R} {N : Matrix m k R} {t : m → k}
    (hZ : Z * w = 1) (hN : Y * v = w * N) :
    (v.submatrix id t * Z * Y).trace = ∑ a, N a (t a) := by
  have h_cols : Y * v.submatrix id t = w * N.submatrix id t := by
    simpa only [submatrix_mul _ _ id id t Function.bijective_id, submatrix_id_id] using
      congrArg (·.submatrix id t) hN
  calc (v.submatrix id t * Z * Y).trace
        = (w * N.submatrix id t * Z).trace := by
        rw [trace_mul_comm, ← Matrix.mul_assoc, h_cols]
    _ = (N.submatrix id t).trace := by rw [trace_mul_cycle, hZ, Matrix.one_mul]
    _ = ∑ a, N a (t a) := by simp [Matrix.trace]

/-- If `P` is idempotent and commutes with `D`, the off-diagonal block `P * X * (1 - P)`
has zero trace against `D`. -/
theorem trace_mul_mul_one_sub_mul_eq_zero {R : Type*} [CommRing R] [DecidableEq n]
    {P D : Matrix n n R} (X : Matrix n n R) (hP : IsIdempotentElem P) (hD : Commute P D) :
    (P * X * (1 - P) * D).trace = 0 := by
  have hzero : (1 - P) * D * P = 0 := by
    rw [Matrix.mul_assoc, ← hD.eq, ← Matrix.mul_assoc, hP.one_sub_mul_self, Matrix.zero_mul]
  rw [Matrix.mul_assoc (P * X), trace_mul_cycle]
  simp only [hzero, Matrix.zero_mul, trace_zero]

/-- **Nonzero trace-zero matrices.** Over a nontrivial semiring there is a nonzero trace-zero
`n × n` matrix exactly when `n` has two distinct elements. -/
theorem nontrivial_ker_traceLinearMap_iff {R : Type*} [Semiring R] [Nontrivial R] :
    Nontrivial (LinearMap.ker (traceLinearMap n R R)) ↔ Nontrivial n := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Z, hZ⟩ := exists_ne (0 : LinearMap.ker (traceLinearMap n R R))
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine hZ (Subtype.ext (ext fun i j ↦ ?_))
    have hZ0 : trace Z.val = 0 := by
      simpa only [LinearMap.mem_ker, traceLinearMap_apply] using Z.property
    rw [Subsingleton.elim j i]
    simpa [trace, Fintype.sum_subsingleton _ i] using hZ0
  · obtain ⟨i, j, hij⟩ := h.exists_pair_ne
    exact ⟨⟨single i j 1, by simp [hij]⟩, 0, fun h ↦ by
      simpa [hij] using congrFun₂ (congrArg Subtype.val h) i j⟩

end Matrix
