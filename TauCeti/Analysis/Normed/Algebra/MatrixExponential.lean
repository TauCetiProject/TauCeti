/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Order.Interval.Set.OrdConnected
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Data.Matrix.Mul
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Exponential.UpperTriangular
import TauCeti.LinearAlgebra.Matrix.Intertwining

/-!
# The matrix exponential

For a square matrix `A` over `ℝ` or `ℂ` (any `RCLike` field),

`det (exp A) = exp (trace A)`.

This is listed as a TODO in Mathlib's `Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean`.
No diagonalization is involved, so the identity holds for every matrix, including the real
matrices that are not diagonalizable over `ℂ` either.

The file also records the exponential identities that are specific to matrices: the reciprocal
laws `exp A * exp (-A) = 1` and `exp (-A) * exp A = 1`, together with their forms against an
arbitrary factor, for an arbitrary matrix over any complete normed entry ring; the invariance of
the trace under conjugation by the two exponential weights in either order, which needs
commutative entries, as does passing conjugation by an invertible matrix inside a product of
exponentials; the entrywise effect of conjugating by the exponential line of a real
diagonal matrix; the half-split identity `exp A = exp (A / 2) * exp (A / 2)`; and, for a
Hermitian matrix `K`, the positivity of `Tr (exp K)` and of `x ↦ Tr (exp K * x)`, and the
criterion `det (exp K) = 1 ↔ trace K = 0`.

For a matrix `X` with entries in a complete normed algebra over a nontrivially normed field of
characteristic zero, the derivative of the exponential line `t ↦ exp (t • X)` at `t` is given
entrywise by `exp (t • X) * X` whenever `t • X` lies in the convergence ball. At zero, a positive
convergence radius suffices, and the derivatives are the entries of `X`.

## The argument

The function `f t = det (exp (t • A))` is a homomorphism from the additive group of the field to
its multiplicative monoid, because the exponentials of the commuting matrices `s • A` and `t • A`
multiply. Its derivative at `0` is `trace A`: the curve `t ↦ exp (t • A)` leaves the identity with
velocity `A`, and the derivative of the determinant at the identity is the trace
(`Matrix.hasFDerivAt_det_one`). The homomorphism property transports this to every point, so
`f' = trace A • f`, and then `t ↦ f t * exp (-t • trace A)` has vanishing derivative and is the
constant `1`. Evaluating at `t = 1` gives the identity.

The rational exponential series converges entrywise over any complete normed rational-algebra
coefficient ring. In particular, two matrices have the same indicated entry in their
exponentials whenever all their powers agree at those entries. A rectangular intertwiner also
intertwines the exponentials, a row or column vector killed by a matrix is fixed by its
exponential, and over commutative entries the exponential acts on an eigenvector by the
exponential of its eigenvalue.

## Main results

* `Matrix.exp_series_hasSum_exp_apply`: the rational exponential series at a matrix entry.
* `Matrix.exp_map`: applying a continuous ring homomorphism entrywise commutes with the
  exponential; `Matrix.exp_smul_map`: applying a continuous `𝕜`-algebra homomorphism entrywise
  commutes with `M ↦ exp (c • M)` for `c : 𝕜`.
* `Matrix.map_exp_two_pi_I_smul_eq_one`: if a ring homomorphism maps the entries of `M` to those
  of an idempotent matrix, then it maps those of `exp (2πi M)` to those of `1`.
* `Matrix.IsUpperTriangular.exp_submatrix`: restriction to order-connected index sets.
* `Matrix.exp_apply_eq_of_forall_pow_apply_eq`: comparison of exponential entries through powers.
* `Matrix.exp_mul_eq_mul_exp_of_mul_eq_mul`: a rectangular intertwiner also intertwines the
  exponentials.
* `Matrix.mul_eq_mul_iff_eventuallyEq_exp_smul_mul`: an intertwining identity near zero
  characterizes intertwining of the generators.
* `Matrix.mul_eq_mul_iff_forall_exp_smul_mul_eq_mul_exp_smul` characterizes generator intertwining
  by intertwining the exponential lines at every time over a field with continuous rational
  scalar multiplication.
* `Matrix.vecMul_exp_eq_self_of_vecMul_eq_zero`: a row vector killed by a matrix is fixed by its
  exponential.
* `Matrix.vecMul_eq_zero_iff_forall_vecMul_exp_smul`: generator stationarity is equivalent to
  being fixed by all nonnegative-time exponentials.
* `Matrix.exp_mulVec_eq_self_of_mulVec_eq_zero`: a column vector killed by a matrix is fixed by its
  exponential.
* `Matrix.exp_mulVec_of_mulVec_eq_smul`: the exponential of a matrix acts on an eigenvector by
  the exponential of its eigenvalue.
* `Matrix.IsUpperTriangular.exp_apply_diag`: diagonal entries of a triangular exponential.
* `Matrix.IsUpperTriangular.exp_apply_diag_pos`: real diagonal entries exponentiate to positive
  real diagonal entries.
* `Matrix.StrictBlockTriangular.isUpperUnitriangular_normedSpace_exp`: the exponential of a
  strictly upper-triangular matrix is upper unitriangular.
* `Matrix.StrictBlockTriangular.normedSpace_exp_apply_of_le` and
  `Matrix.StrictBlockTriangular.det_normedSpace_exp_eq_one`: the exponential of a strictly
  block-triangular matrix agrees with the identity wherever `b j ≤ b i` and has determinant one.
* `Matrix.det_exp`: `det (exp A) = exp (trace A)`.
* `Matrix.hasDerivAt_exp_smul_apply_of_mem_ball` gives the entrywise derivative at `t` when
  `t • X` lies in the convergence ball.
* `Matrix.hasDerivAt_exp_smul_apply_zero` gives the entry of `X` as the derivative at zero
  when the convergence radius is positive.
* `Matrix.hasDerivAt_exp_smul_apply` gives the entrywise derivative at any `t` over a field
  with continuous rational scalar multiplication.
* `Matrix.apply_eq_zero_of_forall_exp_smul_apply_eq_zero`: an entry of `X` vanishes if that entry
  of `exp (t • X)` vanishes for every scalar `t`.
* `Matrix.exp_mul_exp_neg`, `Matrix.exp_neg_mul_exp`, `Matrix.exp_mul_exp_neg_mul`,
  `Matrix.exp_neg_mul_exp_mul`: the reciprocal laws for the exponential of an arbitrary matrix,
  in both orientations.
* `Matrix.exp_mem_unitary_of_mem_skewAdjoint`: the exponential of a skew-adjoint matrix is
  unitary.
* `Matrix.trace_exp_neg_mul_mul_exp`, `Matrix.trace_exp_mul_mul_exp_neg`: conjugating by the two
  exponential weights preserves the trace, in both orientations.
* `Matrix.list_prod_map_exp_conj`: conjugation by an invertible matrix passes inside a product of
  matrix exponentials, `∏ exp (U A U⁻¹) = U (∏ exp A) U⁻¹`, extending Mathlib's `Matrix.exp_conj`
  to lists.
* `Matrix.exp_neg_smul_diagonal_mul_mul_exp_smul_diagonal_apply`: conjugating by the exponential
  line of a real diagonal matrix `diagonal d` multiplies entry `(i, j)` by `e^{t (d j - d i)}`.
* `Matrix.exp_eq_mul_exp_half`: the exponential of a matrix is the square of its half.
* `Matrix.IsHermitian.trace_exp_mul_nonneg` and `Matrix.IsHermitian.trace_exp_pos`: positivity of
  the trace of the exponential of a Hermitian matrix and of the functional `x ↦ Tr (exp K * x)`.
* `Matrix.IsHermitian.det_exp_eq_one_iff`: the exponential of a Hermitian matrix has determinant
  one exactly when the matrix is trace-free.

## References

* Axiom Math's [CycleCutoff](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/Lumping.lean#L33-L70)
  (Apache 2.0): the rectangular intertwining proof adapts its exponential-series argument
  for pullback intertwiners.
* Bratteli--Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, second edition,
  Section 5.3.1, for the exponential of a Hamiltonian as an unnormalised Gibbs weight.
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Chapter 2, where the identity is proved by triangularizing `A`; the differential argument used
  here avoids any normal form.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC):
  `Matrix.StrictBlockTriangular.normedSpace_exp_apply_of_le` and
  `Matrix.StrictBlockTriangular.det_normedSpace_exp_eq_one` are adapted from
  `New.DiscreteSeries.exp_apply_eq_one_apply_of_le` and
  `New.DiscreteSeries.isBorelMatrix_exp_neg_lowerMask` in
  `src/New/Appendix/DiscreteSeries/OneMinor.lean`.
-/

public section

open Filter NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.Operator MatrixOrder Topology

namespace Matrix

section IntertwiningSeries

variable {m n 𝕜 R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Field 𝕜] [Ring R] [Algebra 𝕜 R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

private theorem exp_mul_eq_mul_exp_of_hasSum
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} (h : A * X = X * B)
    (ha : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : 𝕜) • A ^ k) (exp A))
    (hb : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : 𝕜) • B ^ k) (exp B)) :
    exp A * X = X * exp B := by
  have ha' := ha.map (mulRightLinearMap m 𝕜 X).toAddMonoidHom
    (continuous_id.matrix_mul continuous_const)
  have hb' := hb.map (mulLeftLinearMap n 𝕜 X).toAddMonoidHom
    (continuous_const.matrix_mul continuous_id)
  refine ha'.unique (hb'.congr_fun fun k ↦ ?_)
  simpa only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, mulRightLinearMap_apply,
    mulLeftLinearMap_apply, Matrix.smul_mul, Matrix.mul_smul] using
    congrArg ((k.factorial⁻¹ : 𝕜) • ·) (pow_mul_eq_mul_pow_of_mul_eq_mul h k)

end IntertwiningSeries

section EntrySeries

variable {R : Type*} [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]

/-- The rational exponential series converges to each entry of the matrix exponential. -/
theorem exp_series_hasSum_exp_apply {l : Type*} [Fintype l] [DecidableEq l]
    (M : Matrix l l R) (i j : l) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M^k) i j) (exp M i j) := by
  let e := Matrix.entryLinearMap ℚ R i j
  have he : Continuous e := continuous_id.matrix_elem i j
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) M).map e.toAddMonoidHom he
  refine h.congr (fun k ↦ ?_)
  simp [e]

/-- Applying a continuous ring homomorphism to the entries of a matrix commutes with the matrix
exponential. -/
theorem exp_map {S F l : Type*} [Ring S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
    [FunLike F R S] [RingHomClass F R S] [Fintype l] [DecidableEq l] (f : F) (hf : Continuous f)
    (M : Matrix l l R) : exp (M.map f) = (exp M).map f := by
  -- `S` is a rational algebra because it receives a ring homomorphism from one.
  let _ : Module ℚ S := .compHom S ((f : R →+* S).comp (algebraMap ℚ R))
  let _ : Algebra ℚ S := .ofModule smul_mul_assoc mul_smul_comm
  have h := (exp_series_hasSum_exp' (𝕂 := ℚ) M).map (f : R →+* S).mapMatrix
    (continuous_id.matrix_map hf)
  rw [exp_eq_tsum ℚ]
  refine (h.congr_fun fun k ↦ ?_).tsum_eq
  rw [Function.comp_apply, map_inv_natCast_smul _ ℚ ℚ, map_pow, RingHom.mapMatrix_apply,
    RingHom.coe_coe]

/-- Equal entries in every power give equal entries in the matrix exponentials. -/
theorem exp_apply_eq_of_forall_pow_apply_eq {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (M : Matrix p p R) (N : Matrix q q R) (i j : p) (u v : q)
    (hp : ∀ k : ℕ, (M ^ k) i j = (N ^ k) u v) : exp M i j = exp N u v := by
  have h := exp_series_hasSum_exp_apply M i j
  simp only [hp] at h
  exact h.unique (exp_series_hasSum_exp_apply N u v)

/-- A rectangular intertwiner between two matrices also intertwines their exponentials. -/
theorem exp_mul_eq_mul_exp_of_mul_eq_mul {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} (h : A * X = X * B) :
    exp A * X = X * exp B :=
  exp_mul_eq_mul_exp_of_hasSum h (exp_series_hasSum_exp' (𝕂 := ℚ) A)
    (exp_series_hasSum_exp' (𝕂 := ℚ) B)

/-- A column vector killed by a matrix is fixed by its exponential. -/
theorem exp_mulVec_eq_self_of_mulVec_eq_zero {l : Type*} [Fintype l] [DecidableEq l]
    {M : Matrix l l R} {v : l → R} (hM : M *ᵥ v = 0) : exp M *ᵥ v = v := by
  have h : M * replicateCol (Fin 1) v =
      replicateCol (Fin 1) v * (0 : Matrix (Fin 1) (Fin 1) R) := by
    rw [Matrix.mul_zero, ← replicateCol_mulVec, hM, replicateCol_zero]
  simpa only [exp_zero, Matrix.mul_one, ← replicateCol_mulVec, replicateCol_inj] using
    exp_mul_eq_mul_exp_of_mul_eq_mul h

/-- The exponential of a matrix acts on an eigenvector by the exponential of its eigenvalue: if
`M *ᵥ v = μ • v`, then `exp M *ᵥ v = exp μ • v`. The statement also covers `v = 0`. -/
theorem exp_mulVec_of_mulVec_eq_smul {𝔸 l : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] [Fintype l] [DecidableEq l] {M : Matrix l l 𝔸} {v : l → 𝔸} {μ : 𝔸}
    (hM : M *ᵥ v = μ • v) : exp M *ᵥ v = exp μ • v := by
  have h : M * replicateCol (Fin 1) v = replicateCol (Fin 1) v * diagonal fun _ ↦ μ := by
    rw [← replicateCol_mulVec, hM]
    ext i j
    simp [mul_diagonal, mul_comm]
  have he := exp_mul_eq_mul_exp_of_mul_eq_mul h
  rw [exp_diagonal, ← replicateCol_mulVec] at he
  ext i
  simpa [mul_diagonal, Pi.coe_exp, mul_comm] using congr_fun₂ he i 0

/-- A row vector killed by a matrix on its right is fixed by its exponential on the right. -/
theorem vecMul_exp_eq_self_of_vecMul_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n R} {π : n → R} (h : π ᵥ* Q = 0) : π ᵥ* exp Q = π := by
  have he : (0 : Matrix (Fin 1) (Fin 1) R) * replicateRow (Fin 1) π =
      replicateRow (Fin 1) π * Q := by
    rw [Matrix.zero_mul, ← replicateRow_vecMul, h, replicateRow_zero]
  simpa only [exp_zero, Matrix.one_mul, ← replicateRow_vecMul, replicateRow_inj] using
    (exp_mul_eq_mul_exp_of_mul_eq_mul he).symm

/-- Intertwining two matrices intertwines their exponential lines at every time. -/
theorem exp_smul_mul_eq_mul_exp_smul_of_mul_eq_mul {m n S : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [DistribSMul S R] [IsScalarTower S R R] [SMulCommClass S R R]
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} (h : A * X = X * B) (t : S) :
    exp (t • A) * X = X * exp (t • B) := by
  apply exp_mul_eq_mul_exp_of_mul_eq_mul
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum]
  exact congrArg (fun M : Matrix m n R ↦ t • M i j) h

/-- A row vector killed by a matrix on its right is fixed by the exponential line on its right. -/
theorem vecMul_exp_smul_eq_self_of_vecMul_eq_zero {n S : Type*} [Fintype n] [DecidableEq n]
    [DistribSMul S R] [SMulCommClass S R R] {Q : Matrix n n R} {π : n → R}
    (h : π ᵥ* Q = 0) (t : S) : π ᵥ* exp (t • Q) = π := by
  apply vecMul_exp_eq_self_of_vecMul_eq_zero
  rw [vecMul_smul, h, smul_zero]

/-- On the diagonal, exponentiating an upper-triangular matrix exponentiates each entry. -/
@[simp]
theorem IsUpperTriangular.exp_apply_diag {n : Type*} [Fintype n] [LinearOrder n]
    {A : Matrix n n R} (hA : A.IsUpperTriangular) (i : n) : exp A i i = exp (A i i) := by
  have h := exp_apply_eq_of_forall_pow_apply_eq A (diagonal (fun j ↦ A j j)) i i i i
    (fun k ↦ by
      simp only [pow_apply_diag_of_isUpperTriangular hA, diagonal_pow, diagonal_apply_eq,
        Pi.pow_apply])
  simpa only [exp_diagonal, diagonal_apply_eq, Pi.coe_exp] using h

/-- The exponential of an upper-triangular matrix commutes with restriction to an
order-connected set of indices. -/
theorem IsUpperTriangular.exp_submatrix {ι κ : Type*} [LinearOrder ι]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι R} (hA : A.IsUpperTriangular)
    (e : κ ↪ ι) (he : Set.OrdConnected (Set.range e)) :
    (NormedSpace.exp A).submatrix e e = NormedSpace.exp (A.submatrix e e) := by
  ext i j
  exact Matrix.exp_apply_eq_of_forall_pow_apply_eq A (A.submatrix e e) (e i) (e j) i j
    (fun n ↦ congrArg (fun M : Matrix κ κ R ↦ M i j) (hA.submatrix_pow e he n))

/-- Taking the leading principal block of an upper-triangular matrix commutes
with exponentiation. -/
theorem IsUpperTriangular.exp_submatrix_castSucc {n : ℕ}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hX : X.IsUpperTriangular) :
    (exp X).submatrix Fin.castSucc Fin.castSucc =
      exp (X.submatrix Fin.castSucc Fin.castSucc) := by
  have he : Set.OrdConnected (Set.range (Fin.castSuccEmb : Fin n → Fin (n + 1))) := by
    rw [Fin.coe_castSuccEmb, Fin.range_castSucc]
    -- The range of `castSucc` is the initial segment below the final index.
    exact Set.ordConnected_Iio (a := Fin.last n)
  simpa only [Fin.coe_castSuccEmb] using hX.exp_submatrix Fin.castSuccEmb he

/-- Matrix exponentiation commutes with simultaneous row and column reindexing. -/
theorem exp_reindex {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (e : p ≃ q) (M : Matrix p p R) :
    exp (M.reindex e e) = (exp M).reindex e e :=
  (NormedSpace.map_exp (Matrix.reindexRingEquiv R e) (continuous_id.matrix_reindex e e) M).symm

end EntrySeries

/-- Applying a continuous `𝕜`-algebra homomorphism to the entries of a matrix commutes with
`M ↦ exp (c • M)`, for every scalar `c : 𝕜`. -/
theorem exp_smul_map {𝕜 R S F l : Type*} [NormedField 𝕜] [NormedAlgebra ℚ 𝕜] [NormedRing R]
    [NormedAlgebra 𝕜 R] [CompleteSpace R] [Ring S] [TopologicalSpace S] [IsTopologicalRing S]
    [T2Space S] [Algebra 𝕜 S] [FunLike F R S] [AlgHomClass F 𝕜 R S] [Fintype l] [DecidableEq l]
    (f : F) (hf : Continuous f) (c : 𝕜) (M : Matrix l l R) :
    exp (c • M.map f) = (exp (c • M)).map f := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ 𝕜 R
  rw [← Matrix.map_smul _ _ fun a ↦ map_smul f c a, exp_map f hf]

/-- If a ring homomorphism `f`, continuous or not, maps the entries of a matrix `M` to those of an
idempotent matrix, then it maps the entries of `exp (2πi M)` to those of the identity matrix. -/
theorem map_exp_two_pi_I_smul_eq_one {R S F l : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [Semiring S] [FunLike F R S] [RingHomClass F R S] [Fintype l]
    [DecidableEq l] {f : F} {M : Matrix l l R} (hM : IsIdempotentElem (M.map f)) :
    (exp ((2 * Real.pi * Complex.I) • M)).map f = 1 := by
  open scoped Matrix.Norms.Operator in
  have h := IsIdempotentElem.map_exp_two_pi_I_smul (f := (f : R →+* S).mapMatrix) (x := M)
    (by simpa only [RingHom.mapMatrix_apply, RingHom.coe_coe] using hM)
  rw [RingHom.mapMatrix_apply, RingHom.coe_coe] at h
  -- The topology of the operator norm in `h` is by definition the product topology of the goal.
  exact h

section StrictBlockTriangular

variable {n R α : Type*} [Fintype n] [DecidableEq n] [LinearOrder α] {b : n → α}

/-- If `M` is strictly block triangular for a ranking `b : n → α` (not necessarily injective),
then `exp M` agrees with the identity matrix wherever `b j ≤ b i`, for any ring topology on the
matrices. In particular, `exp M` is block triangular for `b` with identity diagonal blocks. -/
theorem StrictBlockTriangular.normedSpace_exp_apply_of_le [Ring R] [Algebra ℚ R]
    [TopologicalSpace (Matrix n n R)] [IsTopologicalRing (Matrix n n R)] {M : Matrix n n R}
    (hM : M.StrictBlockTriangular b) {i j : n} (hij : b j ≤ b i) :
    NormedSpace.exp M i j = (1 : Matrix n n R) i j := by
  rw [(isNilpotent_of_apply_eq_zero_of_le (M := M) fun _ _ h ↦ hM h).normedSpace_exp_eq_exp,
    hM.exp_apply_of_le hij]

/-- The exponential of a strictly upper-triangular matrix is upper unitriangular, for any ring
topology on the matrices. -/
theorem StrictBlockTriangular.isUpperUnitriangular_normedSpace_exp [Ring R] [Algebra ℚ R]
    [TopologicalSpace (Matrix n n R)] [IsTopologicalRing (Matrix n n R)] [LinearOrder n]
    {M : Matrix n n R} (hM : M.StrictBlockTriangular id) :
    (NormedSpace.exp M).IsUpperUnitriangular := by
  rw [(isNilpotent_of_apply_eq_zero_of_le (M := M) fun _ _ h ↦ hM h).normedSpace_exp_eq_exp]
  -- the finite statement uses the decidable equality of the linear order
  obtain rfl : ‹DecidableEq n› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  exact IsUpperTriangular.isUpperUnitriangular_exp hM.blockTriangular fun _ ↦ hM le_rfl

/-- The exponential of a strictly block-triangular matrix over a commutative `ℚ`-algebra has
determinant one, for any ring topology on the matrices. -/
theorem StrictBlockTriangular.det_normedSpace_exp_eq_one [CommRing R] [Algebra ℚ R]
    [TopologicalSpace (Matrix n n R)] [IsTopologicalRing (Matrix n n R)] {M : Matrix n n R}
    (hM : M.StrictBlockTriangular b) : (NormedSpace.exp M).det = 1 := by
  rw [(isNilpotent_of_apply_eq_zero_of_le (M := M) fun _ _ h ↦ hM h).normedSpace_exp_eq_exp,
    hM.det_exp_eq_one]

end StrictBlockTriangular

section PositiveDiagonal

open scoped ComplexOrder

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- A real diagonal entry of an upper-triangular matrix exponentiates to a positive real entry. -/
theorem IsUpperTriangular.exp_apply_diag_pos {ι 𝕜 : Type*} [Fintype ι] [LinearOrder ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.IsUpperTriangular) (i : ι)
    (hreal : RCLike.im (A i i) = 0) : 0 < exp A i i := by
  have hdiag := RCLike.re_eq_self_of_im_eq_zero hreal
  -- The generic diagonal lemma uses the rational normed-algebra instance; the RCLike
  -- operator-norm instance reaches the same exponential through a different instance path.
  have hexp : exp A i i = exp (A i i) := by
    simpa using! hA.exp_apply_diag i
  rw [hexp, ← hdiag, RCLike.exp_ofReal]
  exact RCLike.pos_iff.mpr ⟨by simpa using Real.exp_pos (RCLike.re (A i i)), by simp⟩

end PositiveDiagonal

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕂 : Type*} [RCLike 𝕂]

/-- **The determinant of the exponential of a matrix is the exponential of its trace.** -/
theorem det_exp (A : Matrix n n 𝕂) : det (exp A) = exp (trace A) := by
  set f : 𝕂 → 𝕂 := fun t => det (exp (t • A)) with hf_def
  have hmul (s t : 𝕂) : f (s + t) = f s * f t := by
    have h : exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
      rw [add_smul]
      exact exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)
    simp only [hf_def, h, det_mul]
  have hf0 : HasDerivAt f (trace A) 0 := by
    have hexp := hasDerivAt_exp_smul_const (𝕂 := 𝕂) A 0
    simp only [zero_smul, exp_zero, one_mul] at hexp
    exact (hasFDerivAt_det_one.comp_hasDerivAt_of_eq (0 : 𝕂) hexp (by simp)).congr_deriv
      (traceCLM_apply 𝕂 A)
  have hf (t : 𝕂) : HasDerivAt f (f t * trace A) t := by
    have hshift : f = fun s => f t * f (s - t) := by
      funext s
      rw [← hmul, add_sub_cancel]
    have hcomp := (hf0.comp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)).const_mul (f t)
    simp only [Function.comp_def, id, mul_one] at hcomp
    rwa [← hshift] at hcomp
  set g : 𝕂 → 𝕂 := fun t => f t * exp (t • -trace A) with hg_def
  have hg (t : 𝕂) : HasDerivAt g 0 t := by
    have h := (hf t).mul (hasDerivAt_exp_smul_const (𝕂 := 𝕂) (-trace A) t)
    convert h using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 1 0
  simp only [hg_def, hf_def, one_smul, zero_smul, exp_zero, det_one, mul_one] at hconst
  calc det (exp A) = det (exp A) * (exp (-trace A) * exp (trace A)) := by
        rw [← NormedSpace.exp_add_of_commute ((Commute.refl _).neg_left), neg_add_cancel,
          exp_zero, mul_one]
    _ = exp (trace A) := by rw [← mul_assoc, hconst, one_mul]

section EntryDerivative

variable {m 𝕂 A : Type*} [Fintype m] [DecidableEq m] [NontriviallyNormedField 𝕂] [CharZero 𝕂]
  [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]

/-- Inside the convergence ball, the derivative of an entry of the matrix exponential line
is the corresponding entry of the product of the exponential and the matrix. -/
theorem hasDerivAt_exp_smul_apply_of_mem_ball (X : Matrix m m A) (i j : m) (t : 𝕂)
    (ht : t • X ∈ Metric.eball (0 : Matrix m m A) (expSeries 𝕂 (Matrix m m A)).radius) :
    HasDerivAt (fun u : 𝕂 ↦ exp (u • X) i j) ((exp (t • X) * X) i j) t := by
  -- Entry evaluation is continuous because the operator topology is the entrywise topology.
  let e : Matrix m m A →L[𝕂] A := ⟨entryLinearMap 𝕂 A i j, continuous_id.matrix_elem i j⟩
  have he (M : Matrix m m A) : e M = M i j :=
    (congrFun (ContinuousLinearMap.coe_mk' _ _) M).trans (entryLinearMap_apply 𝕂 A i j M)
  have h := e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const_of_mem_ball X t ht)
  exact (h.congr_deriv (he _)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (he (exp (u • X))).symm)

/-- At zero the derivative of each entry of the exponential line is the corresponding entry of
the matrix, provided the series has positive convergence radius. -/
theorem hasDerivAt_exp_smul_apply_zero (X : Matrix m m A) (i j : m)
    (hr : 0 < (expSeries 𝕂 (Matrix m m A)).radius) :
    HasDerivAt (fun u : 𝕂 ↦ exp (u • X) i j) (X i j) 0 := by
  simpa only [zero_smul, exp_zero, Matrix.one_mul] using
    hasDerivAt_exp_smul_apply_of_mem_ball X i j (0 : 𝕂)
      (by simpa only [zero_smul, Metric.mem_eball, edist_self] using hr)

/-- Over a field with continuous rational scalar multiplication, the exponential series has
infinite convergence radius. At any time, the derivative of an entry of the matrix exponential
line is the corresponding entry of the product of the exponential and the matrix. -/
theorem hasDerivAt_exp_smul_apply [ContinuousSMul ℚ 𝕂]
    (X : Matrix m m A) (i j : m) (t : 𝕂) :
    HasDerivAt (fun u : 𝕂 ↦ exp (u • X) i j) ((exp (t • X) * X) i j) t :=
  hasDerivAt_exp_smul_apply_of_mem_ball X i j t
    ((expSeries_radius_eq_top 𝕂 (Matrix m m A)).symm ▸ edist_lt_top _ _)

/-- An entry of `X` vanishes if that entry of `exp (t • X)` vanishes for every `t : 𝕂`. -/
theorem apply_eq_zero_of_forall_exp_smul_apply_eq_zero [ContinuousSMul ℚ 𝕂]
    {X : Matrix m m A} {i j : m} (h : ∀ t : 𝕂, exp (t • X) i j = 0) : X i j = 0 := by
  have hX := hasDerivAt_exp_smul_apply_zero X i j (expSeries_radius_pos 𝕂 (Matrix m m A))
  simp only [h] at hX
  exact hX.unique (hasDerivAt_const 0 0)

end EntryDerivative

section IntertwiningDerivative

variable {m n 𝕜 R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]

omit [Fintype n] [DecidableEq n] in
/-- The derivative at zero of an entry of the exponential line multiplied on the right by
a rectangular matrix. -/
theorem hasDerivAt_exp_smul_mul_apply_zero
    (A : Matrix m m R) (X : Matrix m n R) (i : m) (j : n)
    (hr : 0 < (expSeries 𝕜 (Matrix m m R)).radius) :
    HasDerivAt (fun t : 𝕜 ↦ (exp (t • A) * X) i j) ((A * X) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_smul_apply_zero A i k hr).mul_const (X k j)

omit [Fintype m] [DecidableEq m] in
/-- The derivative at zero of an entry of the exponential line multiplied on the left by
a rectangular matrix. -/
theorem hasDerivAt_mul_exp_smul_apply_zero
    (X : Matrix m n R) (B : Matrix n n R) (i : m) (j : n)
    (hr : 0 < (expSeries 𝕜 (Matrix n n R)).radius) :
    HasDerivAt (fun t : 𝕜 ↦ (X * exp (t • B)) i j) ((X * B) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_smul_apply_zero B k j hr).const_mul (X i k)

/-- An intertwining identity on a germ of the two exponential lines determines the
intertwiner of the generators when both exponential series have positive radius. -/
theorem mul_eq_mul_of_eventuallyEq_exp_smul_mul
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} {s : Set 𝕜}
    (hrA : 0 < (expSeries 𝕜 (Matrix m m R)).radius)
    (hrB : 0 < (expSeries 𝕜 (Matrix n n R)).radius) (hs : UniqueDiffWithinAt 𝕜 s 0)
    (h : (fun t : 𝕜 ↦ exp (t • A) * X) =ᶠ[𝓝[s] 0] fun t ↦ X * exp (t • B)) :
    A * X = X * B := by
  ext i j
  have hL := (hasDerivAt_exp_smul_mul_apply_zero A X i j hrA).hasDerivWithinAt (s := s)
  have hR := (hasDerivAt_mul_exp_smul_apply_zero X B i j hrB).hasDerivWithinAt (s := s)
  have he : (fun t : 𝕜 ↦ (exp (t • A) * X) i j) =ᶠ[𝓝[s] 0]
      fun t ↦ (X * exp (t • B)) i j :=
    h.mono fun _ ht ↦ congrArg (fun M : Matrix m n R ↦ M i j) ht
  have hR' := hR.congr_of_eventuallyEq he (by
    simp only [zero_smul, exp_zero, Matrix.one_mul, Matrix.mul_one])
  exact (hL.derivWithin hs).symm.trans (hR'.derivWithin hs)

omit [Fintype n] [DecidableEq n] [CharZero 𝕜] [CompleteSpace R] in
private theorem eventually_smul_mem_expSeries_eball (C : Matrix m m R) {s : Set 𝕜}
    (hr : 0 < (expSeries 𝕜 (Matrix m m R)).radius) :
    ∀ᶠ t : 𝕜 in 𝓝[s] 0, t • C ∈ Metric.eball 0 (expSeries 𝕜 (Matrix m m R)).radius := by
  apply nhdsWithin_le_nhds
  have hc : Continuous (fun t : 𝕜 ↦ t • C) := continuous_id.smul continuous_const
  have h₀ : Tendsto (fun t : 𝕜 ↦ t • C) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hc.tendsto (0 : 𝕜)
  exact h₀.eventually (Metric.eball_mem_nhds _ hr)

/-- Generator intertwining is equivalent to intertwining the exponential lines
on any germ along which differentiation at zero is unique, when both exponential
series have positive convergence radius. -/
theorem mul_eq_mul_iff_eventuallyEq_exp_smul_mul
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} {s : Set 𝕜}
    (hrA : 0 < (expSeries 𝕜 (Matrix m m R)).radius)
    (hrB : 0 < (expSeries 𝕜 (Matrix n n R)).radius) (hs : UniqueDiffWithinAt 𝕜 s 0) :
    A * X = X * B ↔
      (fun t : 𝕜 ↦ exp (t • A) * X) =ᶠ[𝓝[s] 0] fun t ↦ X * exp (t • B) := by
  refine ⟨fun h ↦ ?_, mul_eq_mul_of_eventuallyEq_exp_smul_mul hrA hrB hs⟩
  have hA := eventually_smul_mem_expSeries_eball (s := s) A hrA
  have hB := eventually_smul_mem_expSeries_eball (s := s) B hrB
  filter_upwards [hA, hB] with t htA htB
  have ha := expSeries_hasSum_exp_of_mem_ball' (𝕂 := 𝕜) (t • A) htA
  have hb := expSeries_hasSum_exp_of_mem_ball' (𝕂 := 𝕜) (t • B) htB
  exact exp_mul_eq_mul_exp_of_hasSum (by rw [Matrix.smul_mul, Matrix.mul_smul, h]) ha hb

/-- Over a field with continuous rational scalar multiplication, generator intertwining is
equivalent to intertwining the exponential lines at every time. -/
theorem mul_eq_mul_iff_forall_exp_smul_mul_eq_mul_exp_smul [ContinuousSMul ℚ 𝕜]
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} :
    A * X = X * B ↔ ∀ t : 𝕜, exp (t • A) * X = X * exp (t • B) := by
  refine ⟨fun h t ↦ exp_mul_eq_mul_exp_of_hasSum (by rw [Matrix.smul_mul, Matrix.mul_smul, h])
    (exp_series_hasSum_exp' (𝕂 := 𝕜) (t • A)) (exp_series_hasSum_exp' (𝕂 := 𝕜) (t • B)), ?_⟩
  exact fun h ↦ mul_eq_mul_of_eventuallyEq_exp_smul_mul
    (expSeries_radius_pos 𝕜 _) (expSeries_radius_pos 𝕜 _)
    (uniqueDiffWithinAt_univ (𝕜 := 𝕜)) (Eventually.of_forall h)

end IntertwiningDerivative

section Stationarity

variable {n 𝕜 R : Type*} [Fintype n] [DecidableEq n]

section

variable [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
  [CompleteSpace R]

/-- Stationarity for the generator is equivalent to being fixed by the transition
operators along any germ with unique derivative at zero when the exponential series has
positive radius. -/
theorem vecMul_eq_zero_iff_eventuallyEq_vecMul_exp_smul
    {Q : Matrix n n R} {π : n → R} {s : Set 𝕜}
    (hr : 0 < (expSeries 𝕜 (Matrix n n R)).radius) (hs : UniqueDiffWithinAt 𝕜 s 0) :
    π ᵥ* Q = 0 ↔ (fun t : 𝕜 ↦ π ᵥ* exp (t • Q)) =ᶠ[𝓝[s] 0] fun _ ↦ π := by
  -- Replicate over the same index to use `hr` for both matrices.
  -- Row replication is injective when the index is nonempty.
  obtain _ | _ := isEmpty_or_nonempty n
  · exact ⟨fun _ ↦ Eventually.of_forall fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩
  have he := mul_eq_mul_iff_eventuallyEq_exp_smul_mul
    (A := (0 : Matrix n n R)) (B := Q) (X := replicateRow n π) hr hr hs
  rw [Matrix.zero_mul, ← replicateRow_vecMul] at he
  constructor
  · intro h
    have hzero : (0 : Matrix n n R) = replicateRow n (π ᵥ* Q) := by
      rw [h, replicateRow_zero]
    filter_upwards [he.mp hzero] with t ht
    rw [smul_zero, exp_zero, Matrix.one_mul, ← replicateRow_vecMul, replicateRow_inj] at ht
    exact ht.symm
  · intro h
    have hzero := he.mpr (by
      filter_upwards [h] with t ht
      rw [smul_zero, exp_zero, Matrix.one_mul, ← replicateRow_vecMul, ht])
    exact (replicateRow_eq_zero _).mp hzero.symm

end

/-- A real row vector is stationary for the generator exactly when it is fixed by all
nonnegative-time transition operators. -/
theorem vecMul_eq_zero_iff_forall_vecMul_exp_smul (Q : Matrix n n ℝ) (π : n → ℝ) :
    π ᵥ* Q = 0 ↔ ∀ t : ℝ, 0 ≤ t → π ᵥ* exp (t • Q) = π := by
  refine ⟨fun h t _ ↦ vecMul_exp_smul_eq_self_of_vecMul_eq_zero h t, fun h ↦ ?_⟩
  have hr : 0 < (expSeries ℝ (Matrix n n ℝ)).radius := expSeries_radius_pos ℝ _
  exact (vecMul_eq_zero_iff_eventuallyEq_vecMul_exp_smul (Q := Q) (π := π)
    hr (uniqueDiffWithinAt_Ioi (0 : ℝ))).mpr
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ h t ht.le)

end Stationarity

end Matrix

/-! ### Exponential identities for matrices

These are the matrix restatements used by the Gibbs-state development. The reciprocal laws hold
for an arbitrary matrix over a normed entry ring, not only for scalar multiples, and the trace
identities likewise over a commutative entry ring. Each law is stated in both orientations, so the
`@[simp]` set cancels the two exponential weights wherever `simp`'s normal form puts them. The half
split and the Hermitian results need an `RCLike` field, and the positivity statements use the order
on the entries.
-/

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Exponentiating a complex scalar matrix gives the scalar exponential times the identity. -/
theorem exp_smul_one (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix m m ℂ)) = (Complex.exp c) • 1 := by
  calc
    NormedSpace.exp (c • (1 : Matrix m m ℂ)) =
        NormedSpace.exp (algebraMap ℂ (Matrix m m ℂ) c) := by
      rw [Algebra.algebraMap_eq_smul_one]
    _ = algebraMap ℂ (Matrix m m ℂ) (NormedSpace.exp c) :=
      (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix m m ℂ) c).symm
    _ = algebraMap ℂ (Matrix m m ℂ) (Complex.exp c) := by
      rw [Complex.exp_eq_exp_ℂ]
    _ = (Complex.exp c) • 1 := by
      rw [Algebra.algebraMap_eq_smul_one]

/-- An integral scalar turn has trivial complex matrix exponential. -/
theorem exp_int_two_pi_I_smul_one (n : ℤ) :
    NormedSpace.exp
        (((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) • (1 : Matrix m m ℂ)) = 1 := by
  rw [exp_smul_one, Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- The exponential of a matrix is the square of the exponential of its half,
`exp A = exp (A / 2) * exp (A / 2)`. -/
theorem exp_eq_mul_exp_half {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m m 𝕜) :
    NormedSpace.exp A =
      NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • A) := by
  conv_lhs => rw [← one_smul ℝ A, ← add_halves (1 : ℝ), add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)

section Ring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- The exponential weights of an arbitrary matrix are mutually inverse. -/
@[simp]
theorem exp_mul_exp_neg (A : Matrix m m 𝔸) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  simpa using (Matrix.exp_add_of_commute (A := A) (B := -A) (Commute.refl A).neg_right).symm

/-- The exponential weights of an arbitrary matrix are mutually inverse. -/
@[simp]
theorem exp_neg_mul_exp (A : Matrix m m 𝔸) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  simpa using (Matrix.exp_add_of_commute (A := -A) (B := A) (Commute.refl A).neg_left).symm

/-- The exponential of a negative matrix cancels against an arbitrary factor. -/
@[simp]
theorem exp_mul_exp_neg_mul (A x : Matrix m m 𝔸) :
    NormedSpace.exp A * (NormedSpace.exp (-A) * x) = x := by
  rw [← Matrix.mul_assoc, exp_mul_exp_neg, Matrix.one_mul]

/-- The exponential of a matrix cancels against an arbitrary factor on the other side. -/
@[simp]
theorem exp_neg_mul_exp_mul (A x : Matrix m m 𝔸) :
    NormedSpace.exp (-A) * (NormedSpace.exp A * x) = x := by
  rw [← Matrix.mul_assoc, exp_neg_mul_exp, Matrix.one_mul]

/-- The exponential of a skew-adjoint matrix is unitary. This is
`NormedSpace.exp_mem_unitary_of_mem_skewAdjoint` for matrices, which need no choice of norm. -/
theorem exp_mem_unitary_of_mem_skewAdjoint [StarRing 𝔸] [ContinuousStar 𝔸] {A : Matrix m m 𝔸}
    (hA : A ∈ skewAdjoint (Matrix m m 𝔸)) : NormedSpace.exp A ∈ unitary (Matrix m m 𝔸) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, ← exp_conjTranspose, ← star_eq_conjTranspose,
    skewAdjoint.mem_iff.mp hA]
  exact ⟨exp_neg_mul_exp A, exp_mul_exp_neg A⟩

end Ring

section CommutativeEntries

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- Conjugating by the two exponential weights preserves the trace. -/
@[simp]
theorem trace_exp_neg_mul_mul_exp (A x : Matrix m m 𝔸) :
    (NormedSpace.exp (-A) * x * NormedSpace.exp A).trace = x.trace := by
  rw [Matrix.trace_mul_comm (NormedSpace.exp (-A) * x) (NormedSpace.exp A),
    exp_mul_exp_neg_mul]

/-- Conjugating by the two exponential weights, in the other order, preserves the trace. -/
@[simp]
theorem trace_exp_mul_mul_exp_neg (A x : Matrix m m 𝔸) :
    (NormedSpace.exp A * x * NormedSpace.exp (-A)).trace = x.trace := by
  rw [Matrix.trace_mul_comm (NormedSpace.exp A * x) (NormedSpace.exp (-A)), exp_neg_mul_exp_mul]

/-- Conjugation by an invertible matrix passes inside a product of matrix exponentials. -/
theorem list_prod_map_exp_conj {U : Matrix m m 𝔸} (hU : IsUnit U) (L : List (Matrix m m 𝔸)) :
    ((L.map fun A ↦ U * A * U⁻¹).map NormedSpace.exp).prod =
      U * (L.map NormedSpace.exp).prod * U⁻¹ := by
  have hdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  have hUU : U⁻¹ * U = 1 := nonsing_inv_mul U hdet
  have h := list_prod_map_mul_eq_mul_list_prod_map L U
    (fun A ↦ NormedSpace.exp (U * A * U⁻¹)) NormedSpace.exp
    fun A _ ↦ by rw [exp_conj U A hU, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [List.map_map, Function.comp_def, ← h, Matrix.mul_assoc, mul_nonsing_inv U hdet,
    Matrix.mul_one]

end CommutativeEntries

/-- Conjugating by the exponential line of a real diagonal matrix rescales each entry: entry
`(i, j)` of `exp (-t • diagonal d) * B * exp (t • diagonal d)` is `e^{t (d j - d i)} * B i j`. -/
theorem exp_neg_smul_diagonal_mul_mul_exp_smul_diagonal_apply (d : m → ℝ) (B : Matrix m m ℝ)
    (t : ℝ) (i j : m) :
    (exp ((-t) • diagonal d) * B * exp (t • diagonal d)) i j =
      Real.exp (t * (d j - d i)) * B i j := by
  simp only [← diagonal_smul, exp_diagonal, diagonal_mul, mul_diagonal, Pi.coe_exp,
    Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ]
  rw [mul_comm, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

namespace IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {K : Matrix m m 𝕜}

/-- For a Hermitian matrix `K`, the functional `x ↦ Tr (exp K * x)` is positive. -/
theorem trace_exp_mul_nonneg (hK : K.IsHermitian) {x : Matrix m m 𝕜}
    (hx : 0 ≤ x) : 0 ≤ (NormedSpace.exp K * x).trace := by
  have hP : (NormedSpace.exp ((1 / 2 : ℝ) • K)).IsHermitian :=
    (hK.smul (IsSelfAdjoint.all (1 / 2 : ℝ))).exp
  have hF : star (NormedSpace.exp ((1 / 2 : ℝ) • K)) = NormedSpace.exp ((1 / 2 : ℝ) • K) :=
    hP.eq
  rw [exp_eq_mul_exp_half K, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  refine Matrix.PosSemidef.trace_nonneg (Matrix.nonneg_iff_posSemidef.mp ?_)
  simpa only [hF, Matrix.mul_assoc] using
    star_left_conjugate_nonneg hx (NormedSpace.exp ((1 / 2 : ℝ) • K))

/-- The exponential of a Hermitian matrix `K` has determinant one exactly when `K` is trace-free:
`det (exp K) = exp (trace K)` and the trace of `K` is real. -/
theorem det_exp_eq_one_iff (hK : K.IsHermitian) :
    (NormedSpace.exp K).det = 1 ↔ K.trace = 0 := by
  have hre : ((RCLike.re K.trace : ℝ) : 𝕜) = K.trace :=
    RCLike.conj_eq_iff_re.1 (by rw [← RCLike.star_def, ← trace_conjTranspose, hK.eq])
  rw [det_exp, ← hre, ← RCLike.algebraMap_eq_ofReal, ← NormedSpace.algebraMap_exp_comm,
    ← Real.exp_eq_exp_ℝ, RCLike.algebraMap_eq_ofReal]
  norm_cast
  exact Real.exp_eq_one_iff _

variable [Nonempty m]

/-- For a Hermitian matrix `K` the exponential `exp K` has positive trace. -/
theorem trace_exp_pos (hK : K.IsHermitian) :
    0 < (NormedSpace.exp K).trace := by
  have h := Matrix.PosDef.conjTranspose_mul_self (NormedSpace.exp ((1 / 2 : ℝ) • K))
    (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp _))
  rw [(hK.smul (IsSelfAdjoint.all (1 / 2 : ℝ))).exp.eq, ← exp_eq_mul_exp_half K] at h
  exact h.trace_pos

end IsHermitian

end Matrix
