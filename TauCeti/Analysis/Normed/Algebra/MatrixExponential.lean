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
import Mathlib.Order.Interval.Set.OrdConnected
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.RCLike.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Triangular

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
commutative entries; the entrywise effect of conjugating by the exponential line of a real
diagonal matrix; the half-split identity `exp A = exp (A / 2) * exp (A / 2)`; and, for a
Hermitian matrix `K`, the positivity of `Tr (exp K)` and of `x ↦ Tr (exp K * x)`, and the
criterion `det (exp K) = 1 ↔ trace K = 0`. For a matrix `X` over a Banach algebra over `ℝ` or `ℂ`,
the entries of the exponential line `t ↦ exp (t • X)` have derivative the entries of
`exp (t • X) * X`; differentiating at `t = 0`, they determine those of `X`.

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
exponentials whenever all their powers agree at those entries, and a column vector killed by a
matrix is fixed by its exponential.

## Main results

* `Matrix.exp_series_hasSum_exp_apply`: the rational exponential series at a matrix entry.
* `Matrix.IsUpperTriangular.exp_submatrix`: restriction to order-connected index sets.
* `Matrix.exp_apply_eq_of_forall_pow_apply_eq`: comparison of exponential entries through powers.
* `Matrix.exp_mulVec_eq_self_of_mulVec_eq_zero`: a column vector killed by a matrix is fixed by its
  exponential.
* `Matrix.IsUpperTriangular.exp_apply_diag`: diagonal entries of a triangular exponential.
* `Matrix.IsUpperTriangular.exp_apply_diag_pos`: real diagonal entries exponentiate to positive
  real diagonal entries.
* `Matrix.det_exp`: `det (exp A) = exp (trace A)`.
* `Matrix.hasDerivAt_exp_smul_apply`: the derivative of an entry of the exponential line
  `u ↦ exp (u • X)` at `t` is that entry of `exp (t • X) * X`; at `t = 0` it is the entry of `X`.
* `Matrix.apply_eq_zero_of_forall_exp_smul_apply_eq_zero`: an entry of `X` vanishes if that entry
  of `exp (t • X)` vanishes for every scalar `t`.
* `Matrix.exp_mul_exp_neg`, `Matrix.exp_neg_mul_exp`, `Matrix.exp_mul_exp_neg_mul`,
  `Matrix.exp_neg_mul_exp_mul`: the reciprocal laws for the exponential of an arbitrary matrix,
  in both orientations.
* `Matrix.trace_exp_neg_mul_mul_exp`, `Matrix.trace_exp_mul_mul_exp_neg`: conjugating by the two
  exponential weights preserves the trace, in both orientations.
* `Matrix.exp_neg_smul_diagonal_mul_mul_exp_smul_diagonal_apply`: conjugating by the exponential
  line of a real diagonal matrix `diagonal d` multiplies entry `(i, j)` by `e^{t (d j - d i)}`.
* `Matrix.exp_eq_mul_exp_half`: the exponential of a matrix is the square of its half.
* `Matrix.IsHermitian.trace_exp_mul_nonneg` and `Matrix.IsHermitian.trace_exp_pos`: positivity of
  the trace of the exponential of a Hermitian matrix and of the functional `x ↦ Tr (exp K * x)`.
* `Matrix.IsHermitian.det_exp_eq_one_iff`: the exponential of a Hermitian matrix has determinant
  one exactly when the matrix is trace-free.
* `Matrix.exp_apply_eq_one_apply_of_apply_eq_zero_of_le` and
  `Matrix.det_exp_of_apply_eq_zero_of_le`: the exponential of a strictly block-triangular matrix
  (vanishing wherever `b j ≤ b i`) agrees with the identity wherever `b j ≤ b i` and has
  determinant one.

## References

* Bratteli--Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, second edition,
  Section 5.3.1, for the exponential of a Hamiltonian as an unnormalised Gibbs weight.
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Chapter 2, where the identity is proved by triangularizing `A`; the differential argument used
  here avoids any normal form.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `exp_apply_eq_one_apply_of_apply_eq_zero_of_le`
  and `det_exp_of_apply_eq_zero_of_le` are adapted from
  `New.DiscreteSeries.exp_apply_eq_one_apply_of_le` and
  `New.DiscreteSeries.isBorelMatrix_exp_neg_lowerMask` in
  `src/New/Appendix/DiscreteSeries/OneMinor.lean`.
-/

public section

open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.Operator MatrixOrder

namespace Matrix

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

/-- Equal entries in every power give equal entries in the matrix exponentials. -/
theorem exp_apply_eq_of_forall_pow_apply_eq {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (M : Matrix p p R) (N : Matrix q q R) (i j : p) (u v : q)
    (hp : ∀ k : ℕ, (M ^ k) i j = (N ^ k) u v) : exp M i j = exp N u v := by
  have h := exp_series_hasSum_exp_apply M i j
  simp only [hp] at h
  exact h.unique (exp_series_hasSum_exp_apply N u v)

/-- A column vector killed by a matrix is fixed by its exponential. -/
theorem exp_mulVec_eq_self_of_mulVec_eq_zero {l : Type*} [Fintype l] [DecidableEq l]
    {M : Matrix l l R} {v : l → R} (hM : M *ᵥ v = 0) : exp M *ᵥ v = v := by
  ext i
  have h := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
    (exp_series_hasSum_exp_apply M i j).mul_right (v j)
  simp only [smul_mul_assoc, ← Finset.smul_sum] at h
  simp only [mulVec, dotProduct]
  refine h.unique ((hasSum_ite_eq 0 (v i)).congr_fun fun k ↦ ?_)
  cases k with
  | zero => simpa [mulVec, dotProduct] using congrFun (one_mulVec v) i
  | succ k =>
    have hk : (M ^ (k + 1) *ᵥ v) i = 0 := by
      rw [pow_succ, ← mulVec_mulVec, hM, mulVec_zero, Pi.zero_apply]
    simp only [mulVec, dotProduct] at hk
    simp [hk]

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
    exact hasFDerivAt_det_one.comp_hasDerivAt_of_eq (0 : 𝕂) hexp (by simp)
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

variable {m 𝕂 A : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [CompleteSpace A]

/-- **Entries of the exponential line.** At every `t : 𝕂`, the `(i, j)` entry of the exponential
line `u ↦ exp (u • X)` of a matrix over a Banach `𝕂`-algebra has derivative the `(i, j)` entry of
`exp (t • X) * X`. -/
theorem hasDerivAt_exp_smul_apply (X : Matrix m m A) (i j : m) (t : 𝕂) :
    HasDerivAt (fun u : 𝕂 ↦ exp (u • X) i j) ((exp (t • X) * X) i j) t := by
  -- Entry evaluation is a continuous linear map, since the operator topology on matrices is the
  -- entrywise topology.
  let e : Matrix m m A →L[𝕂] A := ⟨entryLinearMap 𝕂 A i j, continuous_id.matrix_elem i j⟩
  have he (M : Matrix m m A) : e M = M i j :=
    (congrFun (ContinuousLinearMap.coe_mk' _ _) M).trans (entryLinearMap_apply 𝕂 A i j M)
  have h := e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const X t)
  exact (h.congr_deriv (he _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ (he (exp (u • X))).symm)

/-- An entry of `X` vanishes if that entry of `exp (t • X)` vanishes for every `t : 𝕂`. -/
theorem apply_eq_zero_of_forall_exp_smul_apply_eq_zero {X : Matrix m m A} {i j : m}
    (h : ∀ t : 𝕂, exp (t • X) i j = 0) : X i j = 0 := by
  have hX := hasDerivAt_exp_smul_apply X i j (0 : 𝕂)
  simp only [h, zero_smul, exp_zero, one_mul] at hX
  exact hX.unique (hasDerivAt_const 0 0)

end EntryDerivative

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

namespace Matrix

/-- If `M` is strictly block triangular for a ranking `b : n → α` (vanishing whenever `b j ≤ b i`),
then `exp M` agrees with the identity matrix wherever `b j ≤ b i`. In particular, `exp M` is
block triangular for `b` and has diagonal entries equal to `1`. -/
theorem exp_apply_eq_one_apply_of_apply_eq_zero_of_le {n R α : Type*}
    [Fintype n] [DecidableEq n] [LinearOrder α]
    [Ring R] [Algebra ℚ R] [TopologicalSpace (Matrix n n R)]
    [IsTopologicalRing (Matrix n n R)]
    {b : n → α} {M : Matrix n n R} (hM : ∀ i j, b j ≤ b i → M i j = 0)
    {i j : n} (hij : b j ≤ b i) :
    NormedSpace.exp M i j = (1 : Matrix n n R) i j := by
  have hnil : M ^ Fintype.card n = 0 := pow_card_eq_zero_of_apply_eq_zero_of_le hM
  -- Every positive power of `M` still vanishes wherever `b j ≤ b i`.
  have hpow (m : ℕ) : ∀ a c : n, b c ≤ b a → (M ^ (m + 1)) a c = 0 := by
    induction m with
    | zero => simpa only [zero_add, pow_one] using hM
    | succ m ih =>
      intro a c hac
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rcases le_total (b l) (b a) with hla | hal
      · rw [ih a l hla, zero_mul]
      · rw [hM l c (hac.trans hal), mul_zero]
  have hexp : NormedSpace.exp M =
      ∑ k ∈ Finset.range (Fintype.card n), (k.factorial⁻¹ : ℚ) • M ^ k := by
    rw [NormedSpace.exp_eq_tsum_rat]
    refine tsum_eq_sum fun k hk ↦ ?_
    have hle : Fintype.card n ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    rw [← Nat.add_sub_of_le hle, pow_add, hnil, Matrix.zero_mul, smul_zero]
  rw [hexp, Matrix.sum_apply]
  have h0 : 0 ∈ Finset.range (Fintype.card n) :=
    Finset.mem_range.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  · intro k _ hk0
    rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨m, rfl⟩
    simp only [Matrix.smul_apply, hpow m i j hij, smul_zero]
  · exact fun h ↦ absurd h0 h

/-- The exponential of a strictly block-triangular matrix over a commutative `ℚ`-algebra has
determinant one: it is block triangular with identity diagonal blocks. -/
theorem det_exp_of_apply_eq_zero_of_le {n R α : Type*}
    [Fintype n] [DecidableEq n] [LinearOrder α]
    [CommRing R] [Algebra ℚ R] [TopologicalSpace (Matrix n n R)]
    [IsTopologicalRing (Matrix n n R)]
    {b : n → α} {M : Matrix n n R} (hM : ∀ i j, b j ≤ b i → M i j = 0) :
    (NormedSpace.exp M).det = 1 := by
  have hbt : (NormedSpace.exp M).BlockTriangular b := fun i j hij ↦ by
    rw [exp_apply_eq_one_apply_of_apply_eq_zero_of_le hM hij.le,
      Matrix.one_apply_ne (fun h ↦ hij.ne (congrArg b h).symm)]
  rw [hbt.det]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  have hdiag : (NormedSpace.exp M).toSquareBlock b a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simpa only [toSquareBlock_def, toBlock_apply, Matrix.one_apply, Subtype.mk.injEq] using
      exp_apply_eq_one_apply_of_apply_eq_zero_of_le hM (le_of_eq (hj.trans hi.symm))
  rw [hdiag, det_one]

end Matrix
