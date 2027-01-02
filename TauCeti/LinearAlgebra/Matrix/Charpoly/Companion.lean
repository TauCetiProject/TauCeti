/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Algebra.leftMulMatrix`, `Matrix.charpoly` and `charpoly_leftMulMatrix`.
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
-- `Module.End.hasEigenvalue_iff_isRoot_charpoly` and `Matrix.charpoly_mulVecLin`.
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
-- `spectrum` of a matrix and `Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly`.
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
-- `Matrix.rank` of the displacement between two companion matrices.
public import Mathlib.LinearAlgebra.Matrix.Rank
-- `AdjoinRoot.powerBasis'` occurs in the statements below.
public import Mathlib.RingTheory.AdjoinRoot
-- `Matrix.companion`: the companion matrix with a given last column.
public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
-- `Polynomial.reflect_sum`: reflection of a polynomial commutes with finite sums.
import TauCeti.Algebra.Polynomial.Reverse
-- `Matrix.charpolyRev_eq_reflect`: `det (1 - X M)` is the reflected characteristic polynomial.
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
-- `Matrix.rank_sub_le_one_of_col_eq`: the companion matrices agree outside the last column.
import TauCeti.LinearAlgebra.Matrix.Rank
-- `AdjoinRoot.minpoly_root_of_monic`: a monic `p` is the minimal polynomial of its root.
import TauCeti.RingTheory.AdjoinRoot.Minpoly
-- `TauCeti.Polynomial.monicOfCoeff`: the monic polynomial with prescribed lower coefficients.
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic

/-!
# The companion matrix of a polynomial

For a polynomial `p` of natural degree `d` over a ring `R`, the companion matrix
`Polynomial.companion p` is the `d × d` matrix, indexed by `Fin p.natDegree`, with `1` on the
subdiagonal, `-p.coeff i` in row `i` of the last column, and `0` elsewhere:

```
⎛ 0  0  ⋯  0  -c₀   ⎞
⎜ 1  0  ⋯  0  -c₁   ⎟
⎜ 0  1  ⋯  0  -c₂   ⎟
⎜ ⋮  ⋮  ⋱  ⋮   ⋮    ⎟
⎝ 0  0  ⋯  1  -cₙ₋₁ ⎠
```

with `cᵢ = p.coeff i` and `n = d`.

For monic `p` it is the matrix of multiplication by `X` on `R[X] ⧸ (p)` in the basis
`1, X, …, X ^ (d - 1)`, that is, of multiplication by the root of `AdjoinRoot p` in the power basis
`AdjoinRoot.powerBasis'` (`Polynomial.leftMulMatrix_root_eq_companion`). This identification gives
the characteristic polynomial, the determinant, the minimal polynomial and the spectrum of the
companion matrix of a monic polynomial, over any commutative ring and without extending scalars,
and its eigenvalues over a domain.
The companion matrix of `1` is the empty matrix.

The orientation is the one of `TauCeti.companionFinTwo` in size two: ones below the diagonal and
the coefficients in the last column. The transpose, with the coefficients in the last row, is the
state-transition matrix of the linear recurrence with characteristic polynomial `p`.

Companion matrices are the normal form of cyclic endomorphisms, and in a suitable basis the local
monodromies `h_∞` and `h_0⁻¹` of a hypergeometric differential equation are companion matrices
(Levelt's theorem; Beukers–Heckman, Theorem 3.5).

## Main definitions

* `Polynomial.companion`: the companion matrix of a polynomial.
* `Matrix.charpolyCompanion`: the companion matrix of the characteristic polynomial of an `n × n`
  matrix, as an `n × n` matrix.

## Main results

* `Polynomial.leftMulMatrix_root_eq_companion`: for monic `p`, the matrix of multiplication by the
  root of `AdjoinRoot p` in the power basis `1, root p, …` is the companion matrix.
* `Polynomial.charpoly_companion`: for monic `p` over any commutative ring, the characteristic
  polynomial of the companion matrix is `p`.
* `Matrix.charpoly_companion_eq_sub_sum`: the characteristic polynomial of the companion matrix
  with last column `a` is `X ^ n - ∑ᵢ aᵢ X ^ i`.
* `Matrix.charpolyRev_companion_eq_sub_sum`: its reversed characteristic polynomial is
  `1 - ∑ᵢ aᵢ X ^ (n - i)`; in particular it is `1 - r X ^ (m + 1)` for the companion matrix of
  `X ^ (m + 1) - r` (`Matrix.charpolyRev_companion_single`).
* `Polynomial.det_companion`: its determinant is `(-1) ^ d * p.coeff 0`.
* `Polynomial.minpoly_companion`: its minimal polynomial is `p`, so a companion matrix is
  non-derogatory.
* `Polynomial.mem_spectrum_companion_iff`, `Polynomial.hasEigenvalue_toLin'_companion_iff`: its
  spectrum consists of the `μ` at which `p` takes a non-unit value; over a domain its eigenvalues
  are the roots of `p` in the coefficient ring.
* `Polynomial.rank_reindex_companion_sub_companion_eq_one`: the difference of the companion
  matrices of distinct monic polynomials of equal degree has rank one over a domain.
* `Polynomial.rank_reindex_companion_mul_inv_companion_sub_one_eq_one`: the ratio of the companion
  matrices of distinct monic polynomials of equal degree, minus the identity, has rank one when
  the denominator companion matrix is invertible over a domain.
* `Matrix.vecMul_charpolyCompanion_of_isRoot`: the powers of a characteristic root of `Z` form a
  left eigenvector of `Z.charpolyCompanion`.
* `LinearMap.toMatrix_eq_companion_of_basis_shift`: an endomorphism that shifts each basis vector
  to the next has the companion matrix of its characteristic polynomial in that basis.
* `Module.Basis.exists_charpoly_eq_and_apply_basis_eq`: conversely, for every ordered basis and
  every monic polynomial of the right degree there is an endomorphism that shifts the basis vectors
  and has this characteristic polynomial.
* `Matrix.exists_mul_mul_inv_eq_reindex_companion`: over a field, a matrix with a cyclic vector is
  conjugate to the companion matrix of its characteristic polynomial.

## References

* J. Hefferon, *Linear Algebra*, fourth edition, Topic: Linear Recurrences.
* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function `ₙFₙ₋₁`*, Invent. Math. 95
  (1989), 325–354, §3, for companion matrices in Levelt's theorem.
-/

public section

open Matrix

namespace Polynomial

section Ring

variable {R : Type*} [Ring R]

/-- **The companion matrix** of a polynomial `p` of natural degree `d`: the `d × d` matrix with `1`
on the subdiagonal, `-p.coeff i` in row `i` of the last column, and `0` elsewhere. For monic `p`
it is the matrix of multiplication by `X` on `R[X] ⧸ (p)` in the basis `1, X, …, X ^ (d - 1)`
(`Polynomial.leftMulMatrix_root_eq_companion`). The definition does not need `p` to be monic, but
the results about it do. -/
def companion (p : R[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) R :=
  Matrix.companion fun i ↦ -p.coeff i

/-- The companion matrix of `p` is the companion matrix whose last column consists of the negatives
of the coefficients of `p`. -/
theorem companion_def (p : R[X]) : p.companion = Matrix.companion fun i ↦ -p.coeff i :=
  (rfl)

/-- The entries of the companion matrix: `1` on the subdiagonal, `-p.coeff i` in the last column,
`0` elsewhere. The comparisons are between natural numbers, so no index wraps around. -/
@[simp]
theorem companion_apply (p : R[X]) (i j : Fin p.natDegree) :
    p.companion i j =
      if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = p.natDegree then -p.coeff i else 0 :=
  Matrix.companion_apply _ i j

/-- Mapping the entries of the companion matrix of a monic polynomial `p` along a ring
homomorphism gives the companion matrix of the image of `p`, reindexed along the equality of
degrees. -/
theorem map_companion {S : Type*} [Ring S] [Nontrivial S] {p : R[X]} (hp : p.Monic)
    (φ : R →+* S) :
    p.companion.map φ = Matrix.reindex (finCongr (hp.natDegree_map φ))
      (finCongr (hp.natDegree_map φ)) (p.map φ).companion := by
  ext i j
  simp [hp.natDegree_map, apply_ite φ]

/-- Equal polynomials have equal companion matrices after reindexing to a common size. -/
theorem reindex_companion_eq {p q : R[X]} {d : ℕ}
    (hp : p.natDegree = d) (hq : q.natDegree = d) (h : p = q) :
    Matrix.reindex (finCongr hp) (finCongr hp) p.companion =
      Matrix.reindex (finCongr hq) (finCongr hq) q.companion := by
  subst q
  rfl

/-- At a column `j` other than the last, companion matrices reindexed to the same size
have equal columns, regardless of the coefficients. -/
theorem col_reindex_companion_eq_of_ne {p q : R[X]} {d : ℕ}
    (hp : p.natDegree = d) (hq : q.natDegree = d) {j : Fin d}
    (hj : (j : ℕ) + 1 ≠ d) :
    (Matrix.reindex (finCongr hp) (finCongr hp) p.companion).col j =
      (Matrix.reindex (finCongr hq) (finCongr hq) q.companion).col j := by
  funext i
  simp [Matrix.col_apply, companion_apply, hp, hq, hj]

/-- After reindexing to a common size and mapping coefficients, the difference of two
companion matrices has rank at most one. -/
theorem rank_reindex_companion_map_sub_le_one {S : Type*} [CommRing S]
    {p q : R[X]} {d : ℕ}
    (hp : p.natDegree = d) (hq : q.natDegree = d) (f : R → S) :
    (((Matrix.reindex (finCongr hp) (finCongr hp) p.companion).map f) -
      ((Matrix.reindex (finCongr hq) (finCongr hq) q.companion).map f)).rank ≤ 1 := by
  nontriviality S
  cases d with
  | zero => exact (Matrix.rank_le_card_width _).trans (by simp)
  | succ n =>
    apply Matrix.rank_sub_le_one_of_col_eq _ _ (Fin.last n)
    intro j hj
    have hj' : (j : ℕ) + 1 ≠ n + 1 := fun he ↦ hj (Fin.ext (by
      simp only [Fin.val_last]
      omega))
    funext i
    simpa only [Matrix.col_apply, Matrix.map_apply] using
      congrArg f (congrFun (col_reindex_companion_eq_of_ne hp hq hj') i)

end Ring

section CommRing

variable {R : Type*} [CommRing R] {p : R[X]}

/-- At a root of a monic polynomial, its row of successive powers is a left eigenvector of
the companion matrix. -/
theorem vecMul_companion_of_isRoot (hp : p.Monic) {x : R} (hx : p.IsRoot x) :
    (fun i : Fin p.natDegree ↦ x ^ (i : ℕ)) ᵥ* p.companion =
      x • (fun i : Fin p.natDegree ↦ x ^ (i : ℕ)) := by
  ext j
  by_cases hj : j.val + 1 = p.natDegree
  · have hlast (i : Fin p.natDegree) : i.val ≠ p.natDegree := i.isLt.ne
    have heval := hx.eq_zero
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at heval
    simp only [vecMul, dotProduct, companion_apply, hj, hlast, ↓reduceIte,
      mul_neg, Finset.sum_neg_distrib, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ x ^ i * p.coeff i)]
    rw [← pow_succ', hj]
    simp_rw [mul_comm (x ^ _) (p.coeff _)]
    linear_combination -heval
  · have hlt : j.val + 1 < p.natDegree := by omega
    let k : Fin p.natDegree := ⟨j.val + 1, hlt⟩
    rw [vecMul, dotProduct, Finset.sum_eq_single k]
    · simp [k, pow_succ']
    · intro i _ hi
      have hne : i.val ≠ j.val + 1 := fun he ↦ hi (Fin.ext he)
      simp [hne, hj]
    · simp

/-- For a monic polynomial `p`, the matrix of multiplication by the root of `AdjoinRoot p` in the
power basis `1, root p, …, root p ^ (d - 1)` is the companion matrix of `p`. -/
theorem leftMulMatrix_root_eq_companion (hp : p.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hp).basis (AdjoinRoot.root p) = p.companion := by
  have h := (AdjoinRoot.powerBasis' hp).leftMulMatrix
  rw [PowerBasis.minpolyGen_eq, AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root_of_monic hp]
    at h
  rw [h]
  -- The index types `Fin (powerBasis' hp).dim` and `Fin p.natDegree` agree only after unfolding
  -- `powerBasis'`, so the entries are compared through the natural values of the indices.
  refine Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ (?_ : _ = _).trans (companion_apply p _ _).symm
  have hd : (AdjoinRoot.powerBasis' hp).dim = p.natDegree := AdjoinRoot.powerBasis'_dim hp
  dsimp only [of_apply]
  split_ifs <;> first | rfl | omega

/-- **The characteristic polynomial of the companion matrix** of a monic polynomial `p`, over any
commutative ring, is `p`. -/
@[simp]
theorem charpoly_companion (hp : p.Monic) : p.companion.charpoly = p := by
  rw [← leftMulMatrix_root_eq_companion hp]
  exact (charpoly_leftMulMatrix (AdjoinRoot.powerBasis' hp)).trans
    (AdjoinRoot.minpoly_root_of_monic hp)

/-- **The characteristic polynomial of the companion matrix** with last column `a` is
`X ^ n - ∑ᵢ aᵢ X ^ i`. -/
theorem _root_.Matrix.charpoly_companion_eq_sub_sum {n : ℕ} (a : Fin n → R) :
    (Matrix.companion a).charpoly = X ^ n - ∑ i : Fin n, C (a i) * X ^ (i : ℕ) := by
  nontriviality R
  have hp : X ^ n - ∑ i : Fin n, C (a i) * X ^ (i : ℕ) =
      TauCeti.Polynomial.monicOfCoeff fun i ↦ -a i := by
    simp [TauCeti.Polynomial.monicOfCoeff_eq_X_pow_add, coe_degreeLTEquiv_symm_apply,
      C_mul_X_pow_eq_monomial, sub_eq_add_neg]
  have hd := TauCeti.Polynomial.natDegree_monicOfCoeff fun i ↦ -a i
  have hc : Matrix.companion a = Matrix.reindex (finCongr hd) (finCongr hd)
      (TauCeti.Polynomial.monicOfCoeff fun i ↦ -a i).companion := by
    ext i j
    simp [Matrix.companion_apply]
  rw [hp, hc, Matrix.charpoly_reindex,
    Polynomial.charpoly_companion (TauCeti.Polynomial.monic_monicOfCoeff _)]

/-- The reversed characteristic polynomial `det (1 - X M)` of the companion matrix `M` with last
column `a` is `1 - ∑ᵢ aᵢ X ^ (n - i)`. -/
theorem _root_.Matrix.charpolyRev_companion_eq_sub_sum {n : ℕ} (a : Fin n → R) :
    (Matrix.companion a).charpolyRev = 1 - ∑ i : Fin n, C (a i) * X ^ (n - i : ℕ) := by
  rw [Matrix.charpolyRev_eq_reflect, Matrix.charpoly_companion_eq_sub_sum, Fintype.card_fin,
    reflect_sub, reflect_sum, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  simp only [reflect_C_mul_X_pow, revAt_le (Fin.is_le' ..)]

/-- The companion matrix of `X ^ (m + 1) - r` has reversed characteristic polynomial
`1 - r X ^ (m + 1)`. -/
@[simp]
theorem _root_.Matrix.charpolyRev_companion_single (m : ℕ) (r : R) :
    (Matrix.companion (Pi.single (0 : Fin (m + 1)) r)).charpolyRev = 1 - C r * X ^ (m + 1) := by
  rw [Matrix.charpolyRev_companion_eq_sub_sum, Finset.sum_eq_single 0] <;> simp +contextual

/-- The determinant of the companion matrix of a monic polynomial `p` of natural degree `d` is
`(-1) ^ d * p.coeff 0`. -/
@[simp]
theorem det_companion (hp : p.Monic) : p.companion.det = (-1) ^ p.natDegree * p.coeff 0 := by
  rw [det_eq_sign_charpoly_coeff, charpoly_companion hp, Fintype.card_fin]

/-- **The minimal polynomial of the companion matrix** of a monic polynomial `p`, over any
commutative ring, is `p`: it equals the characteristic polynomial, so a companion matrix is
non-derogatory. -/
@[simp]
theorem minpoly_companion (hp : p.Monic) : minpoly R p.companion = p := by
  rw [← leftMulMatrix_root_eq_companion hp]
  exact (minpoly.algHom_eq _ (Algebra.leftMulMatrix_injective _) _).trans
    (AdjoinRoot.minpoly_root_of_monic hp)

/-- The spectrum of the companion matrix of a monic polynomial `p` consists of the `μ` at which
`p` takes a non-unit value. -/
theorem mem_spectrum_companion_iff (hp : p.Monic) {μ : R} :
    μ ∈ spectrum R p.companion ↔ ¬IsUnit (p.eval μ) := by
  rw [mem_spectrum_iff_not_isUnit_eval_charpoly, charpoly_companion hp]

/-- Over a domain, the eigenvalues of the companion matrix of a monic polynomial `p` are the roots
of `p` in the coefficient ring: no extension of scalars is needed. -/
theorem hasEigenvalue_toLin'_companion_iff [IsDomain R] (hp : p.Monic) {μ : R} :
    Module.End.HasEigenvalue (toLin' p.companion) μ ↔ p.IsRoot μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin,
    charpoly_companion hp]

/-- The difference of equal-degree companion matrices has rank at most one, since only
the last column can differ. -/
theorem rank_reindex_companion_sub_companion_le_one {q : R[X]}
    (hdegree : q.natDegree = p.natDegree) :
    (Matrix.reindex (finCongr hdegree) (finCongr hdegree) q.companion - p.companion).rank ≤ 1 := by
  simpa only [Matrix.map_id, finCongr_refl, Matrix.reindex_refl_refl] using
    rank_reindex_companion_map_sub_le_one hdegree rfl (id : R → R)

/-- The companion matrices of distinct monic polynomials `p` and `q` of equal degree differ
by a rank-one matrix over a domain: after reindexing they differ only in the last column. -/
theorem rank_reindex_companion_sub_companion_eq_one [IsDomain R] {q : R[X]}
    (hp : p.Monic) (hq : q.Monic) (hdegree : q.natDegree = p.natDegree) (hne : p ≠ q) :
    (Matrix.reindex (finCongr hdegree) (finCongr hdegree) q.companion - p.companion).rank = 1 := by
  let e := finCongr hdegree
  let Q := Matrix.reindex e e q.companion
  obtain ⟨i, j, hij⟩ : ∃ i j, (Q - p.companion) i j ≠ 0 := by
    by_contra! h
    have he : Q = p.companion := sub_eq_zero.mp (Matrix.ext fun i j ↦ h i j)
    have hc : Q.charpoly = p := (congrArg Matrix.charpoly he).trans (charpoly_companion hp)
    exact hne (hc.symm.trans ((charpoly_reindex e _).trans (charpoly_companion hq)))
  refine le_antisymm (rank_reindex_companion_sub_companion_le_one hdegree) ?_
  let B : Matrix (Fin 1) (Fin 1) R := (Q - p.companion).submatrix (fun _ ↦ i) (fun _ ↦ j)
  have hB : B.det ≠ 0 := (det_fin_one B).trans_ne hij
  have hrank : B.rank = 1 := by rw [rank_of_det_ne_zero hB, Fintype.card_fin]
  exact hrank ▸
    rank_submatrix_le_of_finite_width (Q - p.companion) (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ j)

/-- Multiplying the reindexed companion of `q` by the inverse of the companion of `p`
gives the identity outside the first column, provided the latter companion is invertible. -/
theorem reindex_companion_mul_inv_companion_sub_one_apply_eq_zero_of_ne_zero
    {q : R[X]} (hdegree : q.natDegree = p.natDegree) (hdet : IsUnit p.companion.det)
    (i : Fin p.natDegree) {j : Fin p.natDegree} (hj : (j : ℕ) ≠ 0) :
    (Matrix.reindex (finCongr hdegree) (finCongr hdegree) q.companion * p.companion⁻¹ - 1)
      i j = 0 := by
  let Q := Matrix.reindex (finCongr hdegree) (finCongr hdegree) q.companion
  let D := Q * p.companion⁻¹ - 1
  let k : Fin p.natDegree := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
  have hkj : (k : ℕ) + 1 = j := by dsimp only [k]; omega
  have hk : (k : ℕ) + 1 ≠ p.natDegree := hkj ▸ j.isLt.ne
  have hcol : Q.col k = p.companion.col k := by
    simpa [Q] using col_reindex_companion_eq_of_ne hdegree rfl hk
  have hmul : D * p.companion = Q - p.companion := by
    dsimp only [D]
    rw [sub_mul, one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hdet, mul_one]
  have hentry : (D * p.companion) i k = D i j := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single j]
    · simp [companion_apply, hkj]
    · intro l hl
      have hl' : (l : ℕ) ≠ j := fun h ↦ hl (Fin.ext h)
      simp [companion_apply, hkj, hl', j.isLt.ne]
  calc
    D i j = (D * p.companion) i k := hentry.symm
    _ = 0 := by
      rw [hmul, Matrix.sub_apply, sub_eq_zero]
      simpa only [Matrix.col_apply] using congrFun hcol i

/-- For distinct monic polynomials `p` and `q` of equal degree over a domain, if `p` has unit
constant coefficient, the product of the companion of `q` with the inverse companion of `p`,
minus the identity, has rank one. The companion of `q` is reindexed using `hdegree`.
This is the rank-one calculation used in Levelt's theorem (Beukers–Heckman, Theorem 3.5). -/
theorem rank_reindex_companion_mul_inv_companion_sub_one_eq_one [IsDomain R] {q : R[X]}
    (hp : p.Monic) (hq : q.Monic)
    (hdegree : q.natDegree = p.natDegree) (hne : p ≠ q) (hunit : IsUnit (p.coeff 0)) :
    (Matrix.reindex (finCongr hdegree) (finCongr hdegree) q.companion * p.companion⁻¹ - 1).rank =
      1 := by
  have hdet : IsUnit p.companion.det := by
    rw [det_companion hp]
    exact ((isUnit_one.neg).pow _).mul hunit
  have hmul (Q : Matrix (Fin p.natDegree) (Fin p.natDegree) R) :
      Q * p.companion⁻¹ - 1 = (Q - p.companion) * p.companion⁻¹ := by
    rw [sub_mul, mul_nonsing_inv _ hdet]
  rw [hmul, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_nonsing_inv_det _ hdet),
    rank_reindex_companion_sub_companion_eq_one hp hq hdegree hne]

end CommRing

end Polynomial

namespace LinearMap

open Module Polynomial

variable {R V : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- If an endomorphism sends each vector of an ordered basis to its successor, up to the
last vector, its matrix in that basis is the companion matrix of its characteristic
polynomial. -/
theorem toMatrix_eq_companion_of_basis_shift (A : Module.End R V) {d : ℕ}
    (b : Basis (Fin d) R V) (hd : A.charpoly.natDegree = d)
    (hshift : ∀ j : Fin d, ∀ hj : (j : ℕ) + 1 < d, A (b j) = b ⟨(j : ℕ) + 1, hj⟩) :
    toMatrix b b A =
      Matrix.reindex (finCongr hd) (finCongr hd) A.charpoly.companion := by
  ext i j
  simp only [toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, companion_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
  by_cases hj : (j : ℕ) + 1 < d
  · rw [hshift j hj, Basis.repr_self, Finsupp.single_apply]
    have hj_ne : d ≠ (j : ℕ) + 1 := by omega
    simp [Fin.ext_iff, eq_comm, hd, hj_ne]
  -- Cayley–Hamilton determines the last column from the preceding shifts.
  have hlast : (j : ℕ) + 1 = d := by omega
  let v := b ⟨0, by omega⟩
  have horbit (k : ℕ) (hk : k < d) : (A ^ k) v = b ⟨k, hk⟩ := by
    induction k with
    | zero => simp [v]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih (by omega), hshift]
  have hc := DFunLike.congr_fun (A.aeval_self_charpoly) v
  rw [aeval_eq_sum_range, hd, Finset.sum_range_succ] at hc
  have hlead : A.charpoly.coeff d = 1 := hd ▸ A.charpoly_monic.coeff_natDegree
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hlead, one_smul,
    LinearMap.zero_apply, ← Fin.sum_univ_eq_sum_range] at hc
  have horbit_fin (k : Fin d) : (A ^ (k : ℕ)) v = b k := horbit k k.isLt
  have hcol : A (b j) = -∑ k : Fin d, A.charpoly.coeff k • b k := by
    rw [← horbit j j.isLt, ← mul_apply_eq_comp, ← pow_succ', hlast]
    simpa only [horbit_fin] using eq_neg_of_add_eq_zero_right hc
  simp [hcol, hlast, hd, i.isLt.ne, Finsupp.single_apply]

end LinearMap

namespace Module.Basis

open Polynomial

variable {R V : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- For every ordered basis `b` of length `d` and every monic polynomial `p` of degree `d` there is
an endomorphism with characteristic polynomial `p` that sends each basis vector, up to the last
one, to its successor. -/
theorem exists_charpoly_eq_and_apply_basis_eq {d : ℕ} (b : Basis (Fin d) R V) {p : R[X]}
    (hp : p.Monic) (hd : p.natDegree = d) :
    ∃ A : Module.End R V, A.charpoly = p ∧
      ∀ j : Fin d, ∀ hj : (j : ℕ) + 1 < d, A (b j) = b ⟨(j : ℕ) + 1, hj⟩ := by
  subst hd
  refine ⟨Matrix.toLin b b p.companion, ?_, fun j hj ↦ ?_⟩
  · rw [Matrix.charpoly_toLin, charpoly_companion hp]
  · rw [Matrix.toLin_self, Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
    · simp
    · intro i _ hi
      simp [Fin.ext_iff.not.1 hi, hj.ne]
    · simp

end Module.Basis

namespace Matrix

open Module Polynomial

section CharpolyCompanion

variable {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}

/-- The companion matrix of the characteristic polynomial of an `n × n` matrix `Z`, reindexed from
`Fin Z.charpoly.natDegree` to `Fin n`. -/
noncomputable def charpolyCompanion (Z : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Z.charpoly.companion.reindex (finCongr (by simp [charpoly_natDegree_eq_dim]))
    (finCongr (by simp [charpoly_natDegree_eq_dim]))

/-- The defining formula of `Matrix.charpolyCompanion`, for any proof `h` that the characteristic
polynomial has degree `n`. -/
theorem charpolyCompanion_def (Z : Matrix (Fin n) (Fin n) R) (h : Z.charpoly.natDegree = n) :
    Z.charpolyCompanion = Z.charpoly.companion.reindex (finCongr h) (finCongr h) :=
  (rfl)

/-- The entries of the companion matrix, in terms of the characteristic polynomial. -/
@[simp]
theorem charpolyCompanion_apply (Z : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    Z.charpolyCompanion i j =
      if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = n then -Z.charpoly.coeff i else 0 := by
  simp [charpolyCompanion, charpoly_natDegree_eq_dim]

/-- `Matrix.charpolyCompanion` depends only on the characteristic polynomial. -/
theorem charpolyCompanion_congr {Z W : Matrix (Fin n) (Fin n) R} (h : Z.charpoly = W.charpoly) :
    Z.charpolyCompanion = W.charpolyCompanion :=
  reindex_companion_eq (by simp [charpoly_natDegree_eq_dim])
    (by simp [charpoly_natDegree_eq_dim]) h

/-- `Matrix.charpolyCompanion` has the characteristic polynomial of the original matrix. -/
@[simp]
theorem charpoly_charpolyCompanion (Z : Matrix (Fin n) (Fin n) R) :
    Z.charpolyCompanion.charpoly = Z.charpoly :=
  (charpoly_reindex _ _).trans (charpoly_companion Z.charpoly_monic)

/-- The powers of a characteristic root of `Z` form a left eigenvector of
`Matrix.charpolyCompanion Z`. -/
theorem vecMul_charpolyCompanion_of_isRoot {Z : Matrix (Fin n) (Fin n) R} {z : R}
    (hz : Z.charpoly.IsRoot z) :
    (fun i : Fin n ↦ z ^ (i : ℕ)) ᵥ* Z.charpolyCompanion = z • fun i : Fin n ↦ z ^ (i : ℕ) := by
  have hn : Z.charpoly.natDegree = n := by simp [charpoly_natDegree_eq_dim]
  have h := congrArg (· ∘ (finCongr hn).symm) (vecMul_companion_of_isRoot Z.charpoly_monic hz)
  simpa only [charpolyCompanion_def Z hn, reindex_apply, submatrix_vecMul_equiv, Function.comp_def,
    Equiv.symm_symm, finCongr_symm, finCongr_apply, Fin.val_cast, Pi.smul_def] using h

end CharpolyCompanion

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **A matrix with a cyclic vector is conjugate to its companion matrix.** If for some vector `v`
the vectors `v, Z v, …, Z ^ (d - 1) v` are linearly independent, where `d = Fintype.card n` is the
degree of the characteristic polynomial, then `Z` is conjugate by an element of `GL n K` to the
companion matrix of its characteristic polynomial, reindexed along any bijection `e` from `Fin d`
to the index type. -/
theorem exists_mul_mul_inv_eq_reindex_companion (Z : Matrix n n K) {v : n → K}
    (e : Fin Z.charpoly.natDegree ≃ n)
    (hv : LinearIndependent K fun k : Fin Z.charpoly.natDegree ↦ (Z ^ (k : ℕ)) *ᵥ v) :
    ∃ g : GL n K, (g : Matrix n n K) * Z * (g⁻¹ : GL n K) =
      Matrix.reindex e e Z.charpoly.companion := by
  have hcard : Fintype.card (Fin Z.charpoly.natDegree) = finrank K (n → K) := by simp
  let b := Basis.mk hv (hv.span_eq_top_of_card_eq_finrank' hcard).ge
  have hd : Z.mulVecLin.charpoly.natDegree = Z.charpoly.natDegree := by rw [charpoly_mulVecLin]
  have hb := LinearMap.toMatrix_eq_companion_of_basis_shift Z.mulVecLin b hd fun j hj ↦ by
    simp [b, pow_succ', mulVec_mulVec]
  rw [reindex_companion_eq hd rfl (charpoly_mulVecLin Z), finCongr_refl, reindex_refl_refl] at hb
  let b' := b.reindex e
  let standard := Pi.basisFun K n
  let := b'.invertibleToMatrix standard
  let g : GL n K := unitOfInvertible (b'.toMatrix standard)
  have hg' : (↑g⁻¹ : Matrix n n K) = standard.toMatrix b' := by
    apply left_inv_eq_right_inv (Units.inv_mul g)
    simp [g]
  have hZ : LinearMap.toMatrix standard standard Z.mulVecLin = Z := by simp [standard]
  refine ⟨g, ?_⟩
  calc (g : Matrix n n K) * Z * (g⁻¹ : GL n K)
      = b'.toMatrix standard * LinearMap.toMatrix standard standard Z.mulVecLin *
          standard.toMatrix b' := by rw [hZ, hg', val_unitOfInvertible]
    _ = LinearMap.toMatrix b' b' Z.mulVecLin :=
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _
    _ = Matrix.reindex e e (LinearMap.toMatrix b b Z.mulVecLin) := by
      ext i j
      simp [b', LinearMap.toMatrix_apply]
    _ = _ := by rw [hb]

end Matrix
