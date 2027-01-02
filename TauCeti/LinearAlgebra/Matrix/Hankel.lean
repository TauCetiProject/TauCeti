/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.LinearRecurrence.Basic

/-!
# Hankel matrices and Hankel determinants

The `n × n` Hankel matrix of a sequence `m : ℕ → R` over a commutative ring is the matrix
`(m (i + j))_{i,j<n}`, and its determinant is the Hankel determinant `Δ_n(m)`, with `Δ₀ = 1`.
When `m k = L (X ^ k)` are the moments of a linear functional `L` on `R[X]`, the Hankel matrix is
the Gram matrix of the bilinear form `(p, q) ↦ L (p * q)` on the monomials `1, X, …, X ^ (n - 1)`.
Replacing these monomials, in the rows and in the columns, by polynomials `p i` and `q j` of degree
at most `i` and `j` multiplies the Gram determinant by the product of their coefficients in those
degrees. In particular the Gram determinant of monic polynomials of degrees `0, 1, …, n - 1` is
the Hankel determinant. This is the step behind the determinant formulas for orthogonal
polynomials, where the Gram matrix of the monic orthogonal polynomials is diagonal, and behind the
Hankel determinant estimates in Dimitrov's proof of the Schinzel–Zassenhaus conjecture.

The shifted determinant `D_n(a) = det (a (i + j + 1))_{i,j<n}` of a sequence `a`, in which the
coefficient `a 0` does not appear, is `hankelDet (fun k => a (k + 1)) n`.

## Main definitions

* `TauCeti.hankelMatrix m n`: the Hankel matrix `(m (i + j))_{i,j<n}`.
* `TauCeti.hankelDet m n`: its determinant.
* `TauCeti.rieszFunctional m`: the Riesz functional `L_m : R[X] →ₗ[R] R` of a sequence `m`, the
  linear functional with `L_m (X ^ k) = m k`.

## Main results

* `TauCeti.hankelDet_zero`, `TauCeti.hankelDet_one`, `TauCeti.hankelDet_two`: the Hankel
  determinants of size at most two.
* `RingHom.map_hankelDet`, `Int.cast_hankelDet`: Hankel determinants commute with ring
  homomorphisms, in particular with the cast from `ℤ`.
* `TauCeti.one_le_norm_hankelDet_intCast`: a nonzero integer Hankel determinant has norm at least
  `1` in `ℝ` or `ℂ`.
* `TauCeti.trajectoryHankel_eq_rectVandermonde_mul_diagonal_mul`: a rectangular section of
  exponential samples factors through two rectangular Vandermonde matrices and the diagonal
  matrix of weights.
* `TauCeti.rank_trajectoryHankel`: over an integral domain, a section on `M` distinct nodes has
  rank `M` if each dimension is at least `M` and all shifted weights are nonzero.
* `TauCeti.of_apply_mul_eq_mul_hankelMatrix_mul`: the Gram matrix of `(p, q) ↦ L (p * q)` on two
  families of polynomials factors through the Hankel matrix of the moments of `L`.
* `TauCeti.det_apply_mul_eq_prod_coeff_mul_hankelDet`,
  `TauCeti.det_apply_mul_eq_hankelDet_of_monic`: the invariance of the Hankel determinant under a
  triangular, respectively monic, change of basis.
* `TauCeti.rieszFunctional_moments`: every linear functional on `R[X]` is the Riesz functional of
  its moments.
* `TauCeti.dotProduct_hankelMatrix_mulVec`: the Hankel form `ξ ⬝ᵥ (hankelMatrix m n *ᵥ η)` is the
  value `L_m (p_ξ * p_η)` of the Riesz functional, for the polynomials `p_ξ = ∑_{i<n} ξᵢ Xⁱ`.
* `TauCeti.rieszFunctional_mul_X_pow`: multiplying by `X ^ i` shifts the sequence,
  `L_m (p * X ^ i) = L_{m (· + i)} p`.
* `TauCeti.rieszFunctional_rieszFunctional_mul_X_pow`: the Riesz functional of the localized
  sequence `k ↦ L_m (q * X ^ k)` is `p ↦ L_m (q * p)`.
* `TauCeti.rieszFunctional_mul_eq_zero_of_forall_X_pow`: a Riesz functional vanishing on every
  `q * X ^ i` vanishes on all multiples of `q`.
* `TauCeti.hankelDet_eq_zero_of_recurrence`: if `m` satisfies a linear recurrence of order `r`,
  the Hankel determinants of size greater than `r` vanish.
* `TauCeti.rieszFunctional_charPoly_mul_X_pow`: `L_m (E.charPoly * X ^ j)` is the defect
  `m (j + r) - ∑_{i<r} cᵢ m (j + i)` of the recurrence `E` at `j`.
* `TauCeti.rieszFunctional_charPoly_mul_eq_zero`: the Riesz functional of a solution of a linear
  recurrence vanishes on the multiples of its characteristic polynomial.
* `TauCeti.exists_recurrence_of_rank_hankelMatrix_eq`: a Hankel section of size `k + 1` with the
  same rank as its leading section of size `k` satisfies `m (a + k) = ∑_{i<k} φᵢ m (a + i)` for
  `a ≤ k`, a recurrence of order `k` valid up to index `2 k`.
* `TauCeti.isSolution_iff_rieszFunctional_charPoly_mul_eq_zero`: a sequence solves a linear
  recurrence exactly when its Riesz functional vanishes on the multiples of the characteristic
  polynomial.
* `TauCeti.exists_linearRecurrence_of_rank_hankelMatrix_le`: a sequence over a field whose Hankel
  sections all have rank at most `ρ` solves a linear recurrence of order at most `ρ`.
* `TauCeti.hankelDet_eq_zero_iff_exists_rieszFunctional_mul_X_pow_eq_zero`: over an integral
  domain, the Hankel determinant of size `n` vanishes if and only if the Riesz functional vanishes
  on `q * X ^ i` for all `i < n`, for some nonzero polynomial `q` of degree less than `n`.
* `TauCeti.exists_linearRecurrence_of_hankelDet_ne_zero_of_forall_gt`: over a field, if the Hankel
  determinant of size `r` is nonzero and all larger ones vanish, the sequence solves a linear
  recurrence of order exactly `r`.
* `TauCeti.exists_linearRecurrence_of_forall_hankelDet_eq_zero`: **Kronecker's criterion** in
  recurrence form: over a field, if all Hankel determinants of size greater than `N` vanish, the
  sequence solves a linear recurrence of order at most `N`.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  §3.
* V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*, §4, proof of
  Theorem 4.
* R. E. Curto and L. A. Fialkow, *Recursiveness, positivity, and truncated moment problems*,
  Houston J. Math. 17 (1991), 603–635, Theorem 2.4, for
  `TauCeti.exists_recurrence_of_rank_hankelMatrix_eq`.
* A. Zalar, *The strong truncated Hamburger moment problem with and without gaps*,
  arXiv:2101.00486, Proposition 2.1, for `TauCeti.exists_recurrence_of_rank_hankelMatrix_eq`.
* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, second
  edition, Springer, 1998, Proposition 6.6.1 (p. 290) and Remark 6.5.12 (p. 288), for
  `TauCeti.exists_linearRecurrence_of_rank_hankelMatrix_le`, whose proof follows the decreasing
  chain of kernels of truncated Hankel sections.
* L. Kronecker, *Zur Theorie der Elimination einer Variabeln aus zwei algebraischen Gleichungen*,
  Monatsber. Königl. Preuss. Akad. Wiss. Berlin (1881), 535–600, for
  `TauCeti.exists_linearRecurrence_of_forall_hankelDet_eq_zero`.
* A. Iribar López, *The Carlson–Pólya theorem on rational functions*, §2, Theorem 1 and proof
  (pp. 2–3), for `TauCeti.exists_linearRecurrence_of_forall_hankelDet_eq_zero`, whose proof
  follows its argument of taking the largest `r` with a nonzero Hankel determinant and deriving a
  contradiction at the first failure of the resulting recurrence.
-/

public section

open Polynomial Matrix

namespace TauCeti

variable {R : Type*}

section HankelMatrix

/-- The `n × n` Hankel matrix `(m (i + j))_{i,j<n}` of a sequence `m`. -/
def hankelMatrix (m : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => m (i + j)

@[simp]
theorem hankelMatrix_apply (m : ℕ → R) (n : ℕ) (i j : Fin n) :
    hankelMatrix m n i j = m (i + j) :=
  (rfl)

@[simp]
theorem hankelMatrix_transpose (m : ℕ → R) (n : ℕ) : (hankelMatrix m n)ᵀ = hankelMatrix m n := by
  ext i j
  simp [add_comm]

theorem isSymm_hankelMatrix (m : ℕ → R) (n : ℕ) : (hankelMatrix m n).IsSymm :=
  IsSymm.ext fun i j => by simp [add_comm]

/-- Over a ring with trivial star, a Hankel section is Hermitian. -/
theorem isHermitian_hankelMatrix [Star R] [TrivialStar R] (m : ℕ → R) (n : ℕ) :
    (hankelMatrix m n).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_hankelMatrix m n)

/-- The section of size `n` of the infinite Hankel matrix `(m (i + j))_{i,j ∈ ℕ}` is
`hankelMatrix m n`. -/
@[simp]
theorem submatrix_hankel_eq_hankelMatrix (m : ℕ → R) (n : ℕ) :
    (Matrix.of fun i j : ℕ => m (i + j)).submatrix (fun i : Fin n => (i : ℕ))
      (fun i : Fin n => (i : ℕ)) = hankelMatrix m n :=
  (rfl)

@[simp]
theorem hankelMatrix_map {S : Type*} (m : ℕ → R) (n : ℕ) (f : R → S) :
    (hankelMatrix m n).map f = hankelMatrix (fun k => f (m k)) n := by
  ext i j
  simp

variable [CommRing R]

/-- The Hankel determinant `Δ_n(m) = det (m (i + j))_{i,j<n}` of a sequence `m`; `Δ₀ = 1`. -/
def hankelDet (m : ℕ → R) (n : ℕ) : R :=
  (hankelMatrix m n).det

@[simp]
theorem det_hankelMatrix (m : ℕ → R) (n : ℕ) : (hankelMatrix m n).det = hankelDet m n :=
  (rfl)

@[simp]
theorem hankelDet_zero (m : ℕ → R) : hankelDet m 0 = 1 := by
  simp [← det_hankelMatrix]

@[simp]
theorem hankelDet_one (m : ℕ → R) : hankelDet m 1 = m 0 := by
  simp [← det_hankelMatrix]

theorem hankelDet_two (m : ℕ → R) : hankelDet m 2 = m 0 * m 2 - m 1 ^ 2 := by
  simp [← det_hankelMatrix, det_fin_two, sq]

end HankelMatrix

/-- Hankel determinants commute with ring homomorphisms. -/
theorem _root_.RingHom.map_hankelDet [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)
    (m : ℕ → R) (n : ℕ) : f (hankelDet m n) = hankelDet (fun k => f (m k)) n := by
  rw [← det_hankelMatrix, f.map_det, RingHom.mapMatrix_apply, hankelMatrix_map, det_hankelMatrix]

/-- The Hankel determinants of an integer sequence, computed in any commutative ring, are the casts
of its integer Hankel determinants. -/
@[simp, norm_cast]
theorem _root_.Int.cast_hankelDet [CommRing R] (m : ℕ → ℤ) (n : ℕ) :
    ((hankelDet m n : ℤ) : R) = hankelDet (fun k => (m k : R)) n :=
  (Int.castRingHom R).map_hankelDet m n

/-- A nonzero Hankel determinant of an integer sequence has norm at least `1` in `ℝ` or `ℂ`. -/
theorem one_le_norm_hankelDet_intCast {K : Type*} [RCLike K] {m : ℕ → ℤ} {n : ℕ}
    (h : hankelDet m n ≠ 0) : 1 ≤ ‖hankelDet (fun k => (m k : K)) n‖ := by
  rw [← Int.cast_hankelDet, ← RCLike.ofReal_intCast, RCLike.norm_ofReal, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

section ExponentialSums

/-- The rectangular Hankel matrix of an exponential sum factors through the node space.
The two Vandermonde matrices evaluate monomials of degrees below `L` and `K` at the nodes. -/
theorem trajectoryHankel_eq_rectVandermonde_mul_diagonal_mul [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (z c : ι → R) (L K : ℕ) :
    (Matrix.of fun (i : Fin L) (k : Fin K) ↦ ∑ j, c j * z j ^ (i.val + k.val)) =
      (rectVandermonde z 1 L)ᵀ * diagonal c * rectVandermonde z 1 K := by
  ext i k
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal, rectVandermonde_apply, pow_add, mul_assoc, mul_comm]

/-- A square Hankel section with one row per term of the exponential sum factors through
the ordinary Vandermonde matrix of the nodes. -/
theorem hankelMatrix_sum_mul_pow [CommRing R] {M : ℕ} (z c : Fin M → R) :
    hankelMatrix (fun n ↦ ∑ j, c j * z j ^ n) M =
      (vandermonde z)ᵀ * diagonal c * vandermonde z := by
  calc _ = Matrix.of (fun i k : Fin M ↦ ∑ j, c j * z j ^ (i.val + k.val)) := by
          ext i k
          simp only [hankelMatrix_apply, Matrix.of_apply]
    _ = _ := by
          simpa only [vandermonde_eq_projVandermonde, projVandermonde]
            using trajectoryHankel_eq_rectVandermonde_mul_diagonal_mul z c M M

/-- For distinct nodes and nonzero weights in an integral domain, the Hankel determinant of
the exponential sum at the number of terms is nonzero. -/
theorem hankelDet_sum_mul_pow_ne_zero [CommRing R] [IsDomain R] {M : ℕ}
    (z c : Fin M → R) (hz : Function.Injective z) (hc : ∀ j, c j ≠ 0) :
    hankelDet (fun n ↦ ∑ j, c j * z j ^ n) M ≠ 0 := by
  have hV := det_vandermonde_ne_zero_iff.mpr hz
  rw [← det_hankelMatrix, hankelMatrix_sum_mul_pow, det_mul, det_mul, det_diagonal, det_transpose]
  exact mul_ne_zero (mul_ne_zero hV (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hc j)) hV

/-- A rectangular Hankel matrix of samples of an exponential sum on `M` distinct nodes has rank
`M` over an integral domain when both dimensions are at least `M` and every shifted weight
`c j * z j ^ s` is nonzero. At shift zero a node may itself vanish.

See Plonka, Potts, Steidl and Tasche, *Numerical Fourier Analysis*, §10.2, Lemma 10.6. -/
theorem rank_trajectoryHankel [CommRing R] [IsDomain R] {M L K : ℕ}
    {z : Fin M → R} (c : Fin M → R) (s : ℕ) (hz : Function.Injective z)
    (hc : ∀ j, c j * z j ^ s ≠ 0) (hL : M ≤ L) (hK : M ≤ K) :
    (Matrix.of fun (i : Fin L) (k : Fin K) ↦ ∑ j, c j * z j ^ (s + i.val + k.val)).rank = M := by
  let d (j : Fin M) := c j * z j ^ s
  let h (n : ℕ) := ∑ j, d j * z j ^ n
  let H := Matrix.of fun (i : Fin L) (k : Fin K) ↦ h (i.val + k.val)
  have shift (i k : ℕ) : ∑ j, c j * z j ^ (s + i + k) = h (i + k) := by
    simp only [h, d, Nat.add_assoc, pow_add, mul_assoc]
  have hshift : (Matrix.of fun (i : Fin L) (k : Fin K) ↦
      ∑ j, c j * z j ^ (s + i.val + k.val)) = H := by
    ext i k
    simp only [H, Matrix.of_apply, shift]
  rw [hshift]
  refine le_antisymm ?_ ?_
  · -- The rectangular Vandermonde factorization goes through the node space.
    let V := (rectVandermonde z 1 L)ᵀ * diagonal d
    have hfactor : H = V * rectVandermonde z 1 K :=
      trajectoryHankel_eq_rectVandermonde_mul_diagonal_mul z d L K
    rw [hfactor]
    exact (rank_mul_le_left ..).trans V.rank_le_width
  · -- The leading square section has the shifted weights on its diagonal factor.
    have hdet : (hankelMatrix h M).det ≠ 0 := by
      rw [det_hankelMatrix]
      exact hankelDet_sum_mul_pow_ne_zero z d hz hc
    have hminor : H.submatrix (Fin.castLE hL) (Fin.castLE hK) = hankelMatrix h M := by
      ext i k
      simp only [submatrix_apply, H, Matrix.of_apply, Fin.val_castLE, hankelMatrix_apply]
    have hsub := rank_submatrix_le_of_finite_width H (Fin.castLE hL) (Fin.castLE hK)
    simpa only [hminor, rank_of_det_ne_zero hdet, Fintype.card_fin] using hsub

end ExponentialSums

section ChangeOfBasis

variable [CommRing R] {n : ℕ} {L : R[X] →ₗ[R] R}

/-- The Gram matrix `(L (p i * q j))_{i,j<n}` of two families of polynomials of degree less than
`n` is `P * H * Qᵀ`, where `H` is the Hankel matrix of the moments `L (X ^ k)` and the rows of `P`
and `Q` are the coefficients of the `p i` and the `q j`. -/
theorem of_apply_mul_eq_mul_hankelMatrix_mul {p q : Fin n → R[X]}
    (hp : ∀ i, (p i).natDegree < n) (hq : ∀ j, (q j).natDegree < n) :
    (Matrix.of fun i j => L (p i * q j)) =
      Matrix.of (fun i k : Fin n => (p i).coeff k) * hankelMatrix (fun k => L (X ^ k)) n *
        (Matrix.of fun j l : Fin n => (q j).coeff l)ᵀ := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, of_apply, transpose_apply, hankelMatrix_apply, Finset.sum_mul]
  -- expand `p i` and `q j` in the monomials `X ^ k`, `k < n`, and use the linearity of `L`
  conv_lhs => rw [(p i).as_sum_range_C_mul_X_pow' (hp i), (q j).as_sum_range_C_mul_X_pow' (hq j)]
  simp_rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [show C ((p i).coeff k) * X ^ (k : ℕ) * (C ((q j).coeff l) * X ^ (l : ℕ)) =
      ((p i).coeff k * (q j).coeff l) • X ^ ((k : ℕ) + l) by
        rw [smul_eq_C_mul, C_mul, pow_add]; ring,
    map_smul, smul_eq_mul]
  ring

/-- **Invariance of the Hankel determinant under a triangular change of basis.** If `p i` and
`q i` have degree at most `i`, then the Gram determinant `det (L (p i * q j))_{i,j<n}` is the
Hankel determinant of the moments `L (X ^ k)` times the coefficients of the `p i` and the `q i` in
degree `i`. -/
theorem det_apply_mul_eq_prod_coeff_mul_hankelDet {p q : Fin n → R[X]}
    (hp : ∀ i, (p i).natDegree ≤ i) (hq : ∀ j, (q j).natDegree ≤ j) :
    (Matrix.of fun i j => L (p i * q j)).det =
      (∏ i, (p i).coeff i) * (∏ j, (q j).coeff j) * hankelDet (fun k => L (X ^ k)) n := by
  -- the coefficient matrix of such a family is lower triangular
  have hdet {r : Fin n → R[X]} (hr : ∀ i, (r i).natDegree ≤ i) :
      (Matrix.of fun i k : Fin n => (r i).coeff k).det = ∏ i, (r i).coeff i :=
    det_of_isLowerTriangular _ fun i k hik => coeff_eq_zero_of_natDegree_lt ((hr i).trans_lt hik)
  rw [of_apply_mul_eq_mul_hankelMatrix_mul (fun i => (hp i).trans_lt i.isLt)
      (fun j => (hq j).trans_lt j.isLt), det_mul, det_mul, det_transpose, hdet hp, hdet hq,
    det_hankelMatrix]
  ring

/-- **Invariance of the Hankel determinant under a monic change of basis.** Replacing the powers
`X ^ i` in the rows and the columns of the moment matrix `(L (X ^ i * X ^ j))_{i,j<n}` by monic
polynomials of degree `i` leaves its determinant, the Hankel determinant of the moments
`L (X ^ k)`, unchanged. -/
theorem det_apply_mul_eq_hankelDet_of_monic {p q : Fin n → R[X]} (hp : ∀ i, (p i).Monic)
    (hpd : ∀ i, (p i).natDegree = i) (hq : ∀ j, (q j).Monic) (hqd : ∀ j, (q j).natDegree = j) :
    (Matrix.of fun i j => L (p i * q j)).det = hankelDet (fun k => L (X ^ k)) n := by
  rw [det_apply_mul_eq_prod_coeff_mul_hankelDet (fun i => (hpd i).le) (fun j => (hqd j).le)]
  have hp1 (i : Fin n) : (p i).coeff i = 1 := by rw [← hpd i]; exact (hp i).coeff_natDegree
  have hq1 (j : Fin n) : (q j).coeff j = 1 := by rw [← hqd j]; exact (hq j).coeff_natDegree
  simp [hp1, hq1]

end ChangeOfBasis

section Riesz

variable [CommSemiring R]

/-- The Riesz functional `L_m` of a sequence `m`: the linear functional on `R[X]` sending `X ^ k`
to `m k`, that is `L_m (∑ₖ aₖ Xᵏ) = ∑ₖ aₖ m k`. -/
noncomputable def rieszFunctional (m : ℕ → R) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun k => LinearMap.mulRight R (m k)

theorem rieszFunctional_apply (m : ℕ → R) (p : R[X]) :
    rieszFunctional m p = p.sum fun k a => a * m k := by
  simp [rieszFunctional]

@[simp]
theorem rieszFunctional_monomial (m : ℕ → R) (k : ℕ) (a : R) :
    rieszFunctional m (monomial k a) = a * m k := by
  rw [rieszFunctional_apply, sum_monomial_index a (fun k a => a * m k) (zero_mul _)]

@[simp]
theorem rieszFunctional_C (m : ℕ → R) (a : R) : rieszFunctional m (C a) = a * m 0 := by
  rw [← monomial_zero_left, rieszFunctional_monomial]

@[simp]
theorem rieszFunctional_X_pow (m : ℕ → R) (k : ℕ) : rieszFunctional m (X ^ k) = m k := by
  rw [← monomial_one_right_eq_X_pow, rieszFunctional_monomial, one_mul]

@[simp]
theorem rieszFunctional_one (m : ℕ → R) : rieszFunctional m 1 = m 0 := by
  simpa using rieszFunctional_X_pow m 0

@[simp]
theorem rieszFunctional_X (m : ℕ → R) : rieszFunctional m X = m 1 := by
  simpa using rieszFunctional_X_pow m 1

/-- Every linear functional on `R[X]` is the Riesz functional of its moments `L (X ^ k)`. -/
@[simp]
theorem rieszFunctional_moments (L : R[X] →ₗ[R] R) :
    rieszFunctional (fun k => L (X ^ k)) = L := by
  ext k
  simp [monomial_one_right_eq_X_pow]

/-- The Hankel form of the section of size `n` is a value of the Riesz functional:
`ξ ⬝ᵥ (hankelMatrix m n *ᵥ η) = L_m (p_ξ * p_η)` with `p_ξ = ∑_{i<n} ξᵢ Xⁱ`. -/
theorem dotProduct_hankelMatrix_mulVec (m : ℕ → R) {n : ℕ} (ξ η : Fin n → R) :
    ξ ⬝ᵥ (hankelMatrix m n *ᵥ η) =
      rieszFunctional m ((∑ i : Fin n, monomial i (ξ i)) * ∑ j : Fin n, monomial j (η j)) := by
  rw [Finset.sum_mul_sum]
  simp only [dotProduct, mulVec, hankelMatrix_apply, Finset.mul_sum, map_sum,
    monomial_mul_monomial, rieszFunctional_monomial]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Hankel form on the coefficient vectors of two polynomials of degree less than `n` is the
value `L_m (p * q)` of the Riesz functional. -/
theorem dotProduct_hankelMatrix_mulVec_degreeLTEquiv (m : ℕ → R) {n : ℕ}
    (p q : degreeLT R n) :
    degreeLTEquiv R n p ⬝ᵥ (hankelMatrix m n *ᵥ degreeLTEquiv R n q) =
      rieszFunctional m (p * q) := by
  -- the inverse of `degreeLTEquiv R n` is `ξ ↦ ∑ i, monomial i (ξ i)` by definition
  have h (r : degreeLT R n) : (r : R[X]) = ∑ i : Fin n, monomial i (degreeLTEquiv R n r i) :=
    congrArg Subtype.val ((degreeLTEquiv R n).symm_apply_apply r).symm
  rw [dotProduct_hankelMatrix_mulVec, ← h, ← h]

/-- Multiplying by `X ^ i` shifts the sequence: `L_m (p * X ^ i) = L_{m (· + i)} p`. -/
theorem rieszFunctional_mul_X_pow (m : ℕ → R) (p : R[X]) (i : ℕ) :
    rieszFunctional m (p * X ^ i) = rieszFunctional (fun k => m (k + i)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq]
  | monomial k a =>
    rw [← monomial_one_right_eq_X_pow, monomial_mul_monomial, mul_one, rieszFunctional_monomial,
      rieszFunctional_monomial]

/-- The Riesz functional of the localized sequence `k ↦ L_m (q * X ^ k)` is `p ↦ L_m (q * p)`. -/
@[simp]
theorem rieszFunctional_rieszFunctional_mul_X_pow (m : ℕ → R) (q p : R[X]) :
    rieszFunctional (fun k => rieszFunctional m (q * X ^ k)) p = rieszFunctional m (q * p) :=
  LinearMap.congr_fun (rieszFunctional_moments ((rieszFunctional m).comp (LinearMap.mulLeft R q))) p

/-- If the Riesz functional of `m` vanishes on `q * X ^ i` for every `i`, then it vanishes on
every multiple of `q`. -/
theorem rieszFunctional_mul_eq_zero_of_forall_X_pow {m : ℕ → R} {q : R[X]}
    (h : ∀ i, rieszFunctional m (q * X ^ i) = 0) (r : R[X]) : rieszFunctional m (q * r) = 0 := by
  induction r using Polynomial.induction_on' with
  | add r r' hr hr' => rw [mul_add, map_add, hr, hr', add_zero]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul, h i, smul_zero]

end Riesz

section Recurrence

variable [CommRing R]

/-- If `m (i + r) = ∑_{l < r} c l * m (i + l)` for every `i < n`, and `r < n`, then the Hankel
determinant `hankelDet m n` vanishes. -/
theorem hankelDet_eq_zero_of_recurrence {m : ℕ → R} {r n : ℕ} (hrn : r < n) (c : ℕ → R)
    (h : ∀ i < n, m (i + r) = ∑ l ∈ Finset.range r, c l * m (i + l)) :
    hankelDet m n = 0 := by
  -- the coefficients of the dependence between the first `r + 1` columns
  let w : ℕ → R := fun j => if j < r then c j else if j = r then -1 else 0
  have hw_lt (j : ℕ) (hj : j < r) : w j = c j := ite_eq_left hj
  have hw_eq : w r = -1 := by simp [w]
  have hw_gt (j : ℕ) (hj : r < j) : w j = 0 := by simp [w, hj.not_gt, hj.ne']
  have hv : hankelMatrix m n *ᵥ (fun j => w j) = 0 := by
    ext i
    simp only [mulVec, dotProduct, hankelMatrix_apply, Pi.zero_apply]
    have hIco : ∑ j ∈ Finset.Ico (r + 1) n, m (i + j) * w j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hw_gt j (Finset.mem_Ico.mp hj).1, mul_zero]
    have hrange : ∑ j ∈ Finset.range r, m (i + j) * w j = ∑ j ∈ Finset.range r, c j * m (i + j) :=
      Finset.sum_congr rfl fun j hj => by rw [hw_lt j (Finset.mem_range.mp hj), mul_comm]
    rw [Fin.sum_univ_eq_sum_range (fun j => m (i + j) * w j) n,
      ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hrn), hIco, Finset.sum_range_succ,
      hrange, hw_eq, ← h i i.isLt]
    ring
  rw [← det_hankelMatrix]
  exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv (i := ⟨r, hrn⟩)
    (by simpa [hw_eq] using isUnit_one.neg.mem_nonZeroDivisors)

/-- The Riesz functional of `m` on `E.charPoly * X ^ j` is the defect
`m (j + r) - ∑_{i<r} cᵢ m (j + i)` of the recurrence `E` at `j`. -/
theorem rieszFunctional_charPoly_mul_X_pow (E : LinearRecurrence R) (m : ℕ → R) (j : ℕ) :
    rieszFunctional m (E.charPoly * X ^ j) =
      m (j + E.order) - ∑ i : Fin E.order, E.coeffs i * m (j + i) := by
  simp only [rieszFunctional_mul_X_pow, LinearRecurrence.charPoly, map_sub, map_sum,
    rieszFunctional_monomial, one_mul, add_comm _ j]

/-- The Riesz functional `L_m` of a solution `m` of a linear recurrence `E` vanishes on the
multiples of the characteristic polynomial `X ^ r - ∑_{i<r} cᵢ Xⁱ` of `E`: the recurrence
`m (j + r) = ∑_{i<r} cᵢ m (j + i)` says exactly that `L_m (E.charPoly * X ^ j) = 0`. -/
theorem rieszFunctional_charPoly_mul_eq_zero {E : LinearRecurrence R} {m : ℕ → R}
    (hE : E.IsSolution m) (q : R[X]) : rieszFunctional m (E.charPoly * q) = 0 := by
  refine rieszFunctional_mul_eq_zero_of_forall_X_pow (fun j => ?_) q
  rw [rieszFunctional_charPoly_mul_X_pow, hE j, sub_self]

/-- **Flat Hankel sections are recursively generated.** If the Hankel section of size `k + 1` has
the same rank as its leading section of size `k`, then its last column is a combination of the
others: there is `φ` with `m (a + k) = ∑_{i<k} φᵢ m (a + i)` for every `a ≤ k`. -/
theorem exists_recurrence_of_rank_hankelMatrix_eq {K : Type*} [Field K] {m : ℕ → K} {k : ℕ}
    (h : (hankelMatrix m (k + 1)).rank = (hankelMatrix m k).rank) :
    ∃ φ : Fin k → K, ∀ a ≤ k, m (a + k) = ∑ i, φ i * m (a + i) := by
  set H := hankelMatrix m (k + 1)
  set A := hankelMatrix m k
  have hHv (v : Fin (k + 1) → K) (a : Fin (k + 1)) :
      (H *ᵥ v) a = ∑ i : Fin k, m (a + i) * v i.castSucc + m (a + k) * v (Fin.last k) := by
    simp [H, mulVec, dotProduct, hankelMatrix_apply, Fin.sum_univ_castSucc]
  -- a kernel vector of `H` with nonzero last coordinate
  obtain ⟨v, hv, hlast⟩ : ∃ v, H *ᵥ v = 0 ∧ v (Fin.last k) ≠ 0 := by
    by_contra! hcon
    -- otherwise, dropping the last coordinate embeds the kernel of `H` into that of `A`
    let f : LinearMap.ker H.mulVecLin →ₗ[K] LinearMap.ker A.mulVecLin :=
      ((LinearMap.funLeft K K Fin.castSucc).comp (LinearMap.ker H.mulVecLin).subtype).codRestrict
        _ fun v => by
          have hv : H *ᵥ v = 0 := v.property
          ext a
          have := congrFun hv a.castSucc
          rw [hHv, hcon v hv, mul_zero, add_zero] at this
          simpa [A, mulVec, dotProduct, hankelMatrix_apply, mul_comm] using this
    have hf : Function.Injective f := by
      refine (injective_iff_map_eq_zero f).mpr fun v hv0 => Subtype.ext (funext fun a => ?_)
      induction a using Fin.lastCases with
      | last => exact hcon v v.property
      | cast i => exact congrFun (congrArg Subtype.val hv0) i
    have h₀ := LinearMap.finrank_le_finrank_of_injective hf
    have h₁ := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    have h₂ := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [finrank_range_mulVecLin, Module.finrank_fin_fun] at h₁ h₂
    omega
  refine ⟨fun i => -(v (Fin.last k))⁻¹ * v i.castSucc, fun a ha => ?_⟩
  have := congrFun hv ⟨a, by omega⟩
  rw [hHv, Pi.zero_apply, Fin.val_mk] at this
  rw [show ∑ i : Fin k, -(v (Fin.last k))⁻¹ * v i.castSucc * m (a + i) =
      -(v (Fin.last k))⁻¹ * ∑ i : Fin k, m (a + i) * v i.castSucc by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring]
  field_simp
  linear_combination this

/-- A sequence solves a linear recurrence `E` exactly when its Riesz functional vanishes on the
multiples of the characteristic polynomial of `E`. -/
theorem isSolution_iff_rieszFunctional_charPoly_mul_eq_zero {E : LinearRecurrence R}
    {m : ℕ → R} : E.IsSolution m ↔ ∀ q, rieszFunctional m (E.charPoly * q) = 0 := by
  refine ⟨rieszFunctional_charPoly_mul_eq_zero, fun h n => ?_⟩
  rw [← sub_eq_zero, ← rieszFunctional_charPoly_mul_X_pow, h]

/-- If the Hankel sections of a sequence `m` all have rank at most `ρ`, then some nonzero
`β : Fin (ρ + 1) → K` satisfies `∑ j : Fin (ρ + 1), m (i + j) * β j = 0` for every `i`. -/
private theorem exists_ne_zero_forall_sum_mul_eq_zero_of_rank_hankelMatrix_le {K : Type*}
    [Field K] {m : ℕ → K} {ρ : ℕ} (h : ∀ N, (hankelMatrix m N).rank ≤ ρ) :
    ∃ β : Fin (ρ + 1) → K, β ≠ 0 ∧ ∀ i, ∑ j : Fin (ρ + 1), m (i + j) * β j = 0 := by
  -- `Z L` is the space of `β` annihilated by the first `L` rows `(m (i + j))_{j ≤ ρ}`
  let T (L : ℕ) : Matrix (Fin L) (Fin (ρ + 1)) K := of fun i j => m (i + j)
  let Z (L : ℕ) : Submodule K (Fin (ρ + 1) → K) := LinearMap.ker (T L).mulVecLin
  have hmem (L : ℕ) (β : Fin (ρ + 1) → K) :
      β ∈ Z L ↔ ∀ i : Fin L, ∑ j : Fin (ρ + 1), m (i + j) * β j = 0 := by
    simp [Z, T, funext_iff, mulVec, dotProduct]
  -- each `Z L` is nonzero, as `T L` is a section of a Hankel matrix of rank at most `ρ`
  have hne (L : ℕ) : Z L ≠ ⊥ := by
    intro hZ
    have hrk : (T L).rank ≤ ρ := by
      have hsub : T L = (hankelMatrix m (L + (ρ + 1))).submatrix (Fin.castLE (by omega))
          (Fin.castLE (by omega)) := by
        ext i j
        simp [T, hankelMatrix_apply]
      rw [hsub]
      exact (rank_submatrix_le_of_finite_width _ _ _).trans (h _)
    -- rank-nullity for `T L`, whose kernel is `Z L` by definition
    have := LinearMap.finrank_range_add_finrank_ker (T L).mulVecLin
    rw [finrank_range_mulVecLin, Module.finrank_fin_fun, show LinearMap.ker _ = Z L from rfl, hZ,
      finrank_bot] at this
    omega
  -- the chain `Z 0 ≥ Z 1 ≥ ⋯` stabilizes at some `Z n`
  have hanti : Antitone Z := fun L L' hL β hβ => (hmem L β).mpr fun i =>
    (hmem L' β).mp hβ (Fin.castLE hL i)
  obtain ⟨n, hn'⟩ := WellFoundedLT.antitone_chain_condition hanti
  obtain ⟨β, hβ, hβ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  refine ⟨β, hβ0, fun i => ?_⟩
  have hβ' : β ∈ Z (max n (i + 1)) := by
    rwa [← hn' _ (le_max_left _ _)]
  exact (hmem _ β).mp hβ' ⟨i, by omega⟩

/-- **Bounded Hankel rank gives a linear recurrence.** If every Hankel section of a sequence `m`
over a field has rank at most `ρ`, then `m` solves a linear recurrence of order at most `ρ`. -/
theorem exists_linearRecurrence_of_rank_hankelMatrix_le {K : Type*} [Field K] {m : ℕ → K}
    {ρ : ℕ} (h : ∀ N, (hankelMatrix m N).rank ≤ ρ) :
    ∃ E : LinearRecurrence K, E.order ≤ ρ ∧ E.IsSolution m := by
  obtain ⟨β, hβ0, hβ⟩ := exists_ne_zero_forall_sum_mul_eq_zero_of_rank_hankelMatrix_le h
  classical
  -- the polynomial `q = ∑ j, β j X ^ j` of degree at most `ρ` annihilates `m`
  set q : K[X] := ofFn (ρ + 1) β
  have hq0 : q ≠ 0 := (map_ne_zero_iff _ (injective_ofFn _)).mpr hβ0
  have hqdeg : q.natDegree ≤ ρ := Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) β)
  have hq : ∀ r, rieszFunctional m (q * r) = 0 := rieszFunctional_mul_eq_zero_of_forall_X_pow
    fun i => by
      simp only [q, rieszFunctional_mul_X_pow, ofFn_eq_sum_monomial, map_sum,
        rieszFunctional_monomial, add_comm _ i, mul_comm (β _) (m _), hβ i]
  -- normalize `q` to a monic polynomial, the characteristic polynomial of the recurrence
  obtain ⟨E, hEo, hE⟩ :=
    LinearRecurrence.exists_charPoly_eq_of_monic (monic_mul_leadingCoeff_inv hq0)
  refine ⟨E, ?_, isSolution_iff_rieszFunctional_charPoly_mul_eq_zero.mpr fun r => ?_⟩
  · rwa [hEo, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hq0))]
  rw [hE, mul_assoc, hq]

end Recurrence

/-! ### Checks for the shifted determinant `D_n(a) = hankelDet (fun k => a (k + 1)) n` -/

/-- For `a j = 2 ^ j`, `D_1(a) = 2` and `D_2(a) = 0`. -/
example : hankelDet (fun k => (2 : ℤ) ^ (k + 1)) 1 = 2 ∧
    hankelDet (fun k => (2 : ℤ) ^ (k + 1)) 2 = 0 := by
  norm_num [hankelDet_two]

/-- For `a 1 = 2`, `a 2 = 3`, `a 3 = 5`, `D_2(a) = 1`, whatever `a 0` is. -/
example (a : ℕ → ℤ) (h₁ : a 1 = 2) (h₂ : a 2 = 3) (h₃ : a 3 = 5) :
    hankelDet (fun k => a (k + 1)) 2 = 1 := by
  norm_num [hankelDet_two, h₁, h₂, h₃]

/-- One vanishing determinant does not force the next one to vanish: for `a 1 = 0`, `a 2 = 1`,
`a 3 = 0`, `D_1(a) = 0` but `D_2(a) = -1`. -/
example : hankelDet (fun k => if k + 1 = 2 then (1 : ℤ) else 0) 1 = 0 ∧
    hankelDet (fun k => if k + 1 = 2 then (1 : ℤ) else 0) 2 = -1 := by
  norm_num [hankelDet_two]

section Kronecker

/-- If the moments `m k` vanish for `k < n`, then on polynomials of degree at most `n` the Riesz
functional of `m` only reads the coefficient of `X ^ n`. -/
theorem rieszFunctional_eq_coeff_mul_of_forall_lt [CommSemiring R] {m : ℕ → R} {n : ℕ}
    (h : ∀ k < n, m k = 0) {u : R[X]} (hu : u.natDegree ≤ n) :
    rieszFunctional m u = u.coeff n * m n := by
  rw [rieszFunctional_apply,
    sum_over_range' (f := fun k a ↦ a * m k) u (fun _ ↦ zero_mul _) (n + 1) (Nat.lt_succ_of_le hu),
    Finset.sum_range_succ,
    Finset.sum_eq_zero fun k hk ↦ by rw [h k (Finset.mem_range.1 hk), mul_zero], zero_add]

/-- If the Riesz functional of `m` vanishes on `q * X ^ i` for every `i < n`, then it vanishes on
`q * p` for every polynomial `p` of degree less than `n`. -/
theorem rieszFunctional_mul_eq_zero_of_degree_lt [CommSemiring R] {m : ℕ → R} {q p : R[X]}
    {n : ℕ} (h : ∀ i < n, rieszFunctional m (q * X ^ i) = 0) (hp : p.degree < n) :
    rieszFunctional m (q * p) = 0 := by
  rw [← rieszFunctional_rieszFunctional_mul_X_pow, rieszFunctional_apply, Polynomial.sum_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' : k < n := by
    exact_mod_cast (le_degree_of_ne_zero (mem_support_iff.1 hk)).trans_lt hp
  simp [h k hk']

/-- Over a domain, the Hankel determinant `hankelDet m n` vanishes if and only if the Riesz
functional of `m` vanishes on `q * X ^ i` for all `i < n`, for some nonzero polynomial `q` of
degree less than `n`: the coefficients of `q` form a kernel vector of the Hankel matrix. -/
theorem hankelDet_eq_zero_iff_exists_rieszFunctional_mul_X_pow_eq_zero [CommRing R] [IsDomain R]
    {m : ℕ → R} {n : ℕ} :
    hankelDet m n = 0 ↔
      ∃ q : R[X], q ≠ 0 ∧ q.degree < n ∧ ∀ i < n, rieszFunctional m (q * X ^ i) = 0 := by
  classical
  have key (p : degreeLT R n) (i : Fin n) :
      (hankelMatrix m n *ᵥ degreeLTEquiv R n p) i =
        rieszFunctional m ((p : R[X]) * X ^ (i : ℕ)) := by
    have hx : (X ^ (i : ℕ) : R[X]) ∈ degreeLT R n := by
      simpa only [X_pow_eq_monomial] using monomial_coe_mem_degreeLT i (1 : R)
    -- `degreeLTEquiv R n` reads coefficients, so `X ^ i` has coefficient vector `Pi.single i 1`.
    have hi : (Pi.single i 1 : Fin n → R) = degreeLTEquiv R n ⟨X ^ (i : ℕ), hx⟩ := by
      ext j
      simp [degreeLTEquiv, coeff_X_pow, Pi.single_apply, Fin.ext_iff]
    have h := dotProduct_hankelMatrix_mulVec_degreeLTEquiv m ⟨X ^ (i : ℕ), hx⟩ p
    rw [← hi, single_dotProduct, one_mul] at h
    rw [h, mul_comm]
  rw [← det_hankelMatrix, ← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hHv⟩
    obtain ⟨p, rfl⟩ := (degreeLTEquiv R n).surjective v
    refine ⟨p, ?_, mem_degreeLT.1 p.property, fun i hi ↦ ?_⟩
    · intro hp
      exact hv ((LinearEquiv.map_eq_zero_iff _).2 (Subtype.ext hp : p = 0))
    · simpa only [key, Pi.zero_apply] using congrFun hHv ⟨i, hi⟩
  · rintro ⟨q, hq0, hqn, hq⟩
    refine ⟨degreeLTEquiv R n ⟨q, mem_degreeLT.2 hqn⟩,
      (degreeLTEquiv_eq_zero_iff_eq_zero (mem_degreeLT.2 hqn)).not.2 hq0, funext fun i ↦ ?_⟩
    rw [key, Pi.zero_apply]
    exact hq i i.isLt

/-- If the Hankel determinant of `a` of size `r` is nonzero and every Hankel determinant of larger
size vanishes, then `a` satisfies a linear recurrence of order exactly `r`. -/
theorem exists_linearRecurrence_of_hankelDet_ne_zero_of_forall_gt {K : Type*} [Field K]
    {a : ℕ → K} {r : ℕ} (hr : hankelDet a r ≠ 0) (h : ∀ n, r < n → hankelDet a n = 0) :
    ∃ E : LinearRecurrence K, E.order = r ∧ E.IsSolution a := by
  classical
  have hH : IsUnit (hankelMatrix a r).det := by rwa [det_hankelMatrix, isUnit_iff_ne_zero]
  obtain ⟨c, hc⟩ : ∃ c : Fin r → K, hankelMatrix a r *ᵥ c = fun i : Fin r ↦ a (i + r) :=
    ⟨(hankelMatrix a r)⁻¹ *ᵥ fun i : Fin r ↦ a (i + r), by
      rw [mulVec_mulVec, mul_nonsing_inv _ hH, one_mulVec]⟩
  let E : LinearRecurrence K := ⟨r, c⟩
  have hg : E.charPoly.Monic := E.charPoly_monic
  have hgdeg : E.charPoly.natDegree = r :=
    natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
  let e : ℕ → K := fun j ↦ rieszFunctional a (E.charPoly * X ^ j)
  have he (j : ℕ) : e j = a (j + r) - ∑ i : Fin r, c i * a (j + i) :=
    rieszFunctional_charPoly_mul_X_pow E a j
  refine ⟨E, rfl, fun n ↦ ?_⟩
  suffices hall : ∀ j, e j = 0 by exact sub_eq_zero.1 ((he n).symm.trans (hall n))
  by_contra! hex
  let j₀ := Nat.find hex
  have hj₀ : e j₀ ≠ 0 := Nat.find_spec hex
  have hlt (k : ℕ) (hk : k < j₀) : e k = 0 := not_not.1 (Nat.find_min hex hk)
  -- The system `hc` makes the recurrence hold below `r`, so the first failure has `r ≤ j₀`.
  have hrj : r ≤ j₀ := by
    by_contra! hjr
    have := congrFun hc (⟨j₀, hjr⟩ : Fin r)
    simp only [mulVec, dotProduct, hankelMatrix_apply] at this
    exact hj₀ ((he j₀).trans (sub_eq_zero.2
      (this.symm.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _))))
  obtain ⟨q, hq0, hqdeg, hq⟩ :=
    hankelDet_eq_zero_iff_exists_rieszFunctional_mul_X_pow_eq_zero.1 (h (j₀ + 1) (by omega))
  have hqn : q.natDegree ≤ j₀ := Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hq0).2 hqdeg)
  rcases lt_or_ge q.natDegree r with hqr | hqr
  · exact hr (hankelDet_eq_zero_iff_exists_rieszFunctional_mul_X_pow_eq_zero.2
      ⟨q, hq0, (natDegree_lt_iff_degree_lt hq0).1 hqr, fun i hi ↦ hq i (by omega)⟩)
  -- test `q` against `E.charPoly * X ^ (j₀ - deg q)`, of degree at most `j₀`
  have hp : (E.charPoly * X ^ (j₀ - q.natDegree)).degree < ↑(j₀ + 1) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [hg.natDegree_mul (monic_X_pow _), natDegree_X_pow, hgdeg]
    exact_mod_cast (by omega : r + (j₀ - q.natDegree) < j₀ + 1)
  have h0 := rieszFunctional_mul_eq_zero_of_degree_lt hq hp
  have hco : (q * X ^ (j₀ - q.natDegree)).coeff j₀ = q.leadingCoeff := by
    simp [coeff_mul_X_pow', Nat.sub_sub_self hqn]
  -- Through the shifted functional `rieszFunctional e`, this reads `lc q * e j₀ = 0`.
  rw [mul_left_comm q, ← rieszFunctional_rieszFunctional_mul_X_pow,
    rieszFunctional_eq_coeff_mul_of_forall_lt (m := e) hlt
      (natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)),
    hco] at h0
  exact mul_ne_zero (leadingCoeff_ne_zero.2 hq0) hj₀ h0

/-- **Kronecker's criterion**, recurrence form. If every Hankel determinant of `a` of size larger
than `N` vanishes, then `a` satisfies a linear recurrence of order at most `N`. -/
theorem exists_linearRecurrence_of_forall_hankelDet_eq_zero {K : Type*} [Field K] {a : ℕ → K}
    {N : ℕ} (h : ∀ n, N < n → hankelDet a n = 0) :
    ∃ E : LinearRecurrence K, E.order ≤ N ∧ E.IsSolution a := by
  classical
  obtain ⟨r, hrN, hr, h⟩ : ∃ r ≤ N, hankelDet a r ≠ 0 ∧ ∀ n, r < n → hankelDet a n = 0 :=
    ⟨Nat.findGreatest (fun r ↦ hankelDet a r ≠ 0) N, Nat.findGreatest_le N,
      Nat.findGreatest_spec (P := fun r ↦ hankelDet a r ≠ 0) (m := 0) (Nat.zero_le N)
        (by simp), fun n hn ↦ (le_or_gt n N).elim
        (fun hnN ↦ not_not.1 (Nat.findGreatest_is_greatest hn hnN)) fun hnN ↦ h n hnN⟩
  obtain ⟨E, hE, hEa⟩ := exists_linearRecurrence_of_hankelDet_ne_zero_of_forall_gt hr h
  exact ⟨E, hE.trans_le hrN, hEa⟩

end Kronecker

end TauCeti
