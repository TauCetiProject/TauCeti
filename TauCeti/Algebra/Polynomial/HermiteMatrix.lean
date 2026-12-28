/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.Matrix.Hankel
public import TauCeti.RingTheory.Polynomial.Resultant.Bezout.Basic
public import TauCeti.RingTheory.Trace.MultiplicationTable
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Algebra.Polynomial.DivX
import TauCeti.LinearAlgebra.Matrix.Determinant.Antitriangular
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.RingTheory.AdjoinRoot.Trace

/-!
# Hermite's matrix and the Horner matrix

Let `f` be a polynomial of degree `n` over a field `K`. *Hermite's matrix* `Her(f, g)` of `f` and
a second polynomial `g` is the `n × n` matrix whose `(j, k)` entry is the trace over `K` of
multiplication by `g Xʲ⁺ᵏ` on `K[X]/(f)`. It is the Hankel matrix of the traces
`Tr(g Xᵐ)`, `m < 2n - 1`. In an algebraically closed extension `L` of `K`, or in any domain over
`K` in which `f` splits, its `(j, k)` entry is the power sum `∑ g(α) αʲ⁺ᵏ` over the roots `α` of
`f` in `L`, counted with multiplicity. So over a field `L` in which `f` splits, `Her(f, g)` is
`Vᵀ D V` with `V = (αʲ)` the Vandermonde matrix of the distinct roots `α` of `f` and `D` the
diagonal matrix of the `μ(α) g(α)`, `μ(α)` the multiplicity, and its rank is the number of
distinct roots `α` with `μ(α) g(α) ≠ 0` in `L` (Hermite's theorem). Over a real closed field its
indices of inertia also count roots of `f`.

The *Horner matrix* of a polynomial `f = ∑ fᵢ Xⁱ` of degree `n` over a commutative ring is the
shifted Hankel matrix `(f_{i + a + 1})_{i, a < n}`. Its column `a` holds the coefficients of the
Horner polynomial `Hor_{n-1-a}(f) = divX^[a + 1] f`. It vanishes below its antidiagonal, which
carries the leading coefficient of `f`, so its determinant is `(-1)^(n(n-1)/2) lc(f)ⁿ`. It is the
change of basis by which Hermite's matrix is congruent to a Bézout matrix.

## Main definitions

* `Polynomial.hermiteMatrix f g`: Hermite's matrix `Her(f, g)`.
* `Polynomial.hornerMatrix f`: the Horner matrix `(f_{i + a + 1})_{i, a < deg f}`.

## Main results

* `Polynomial.hermiteMatrix_eq_toMatrix_traceForm_compl₂_lmul`: for `f ≠ 0`, `Her(f, g)` is the
  Gram matrix of the trace form of `K[X]/(f)` twisted by `g` in the basis of powers of the root.
* `Polynomial.hermiteMatrix_eq_weightedHermiteMatrix`: for `f ≠ 0`, `Her(f, g)` is the weighted
  Hermite matrix of the class of `g` in the basis of powers of the root.
* `Polynomial.algebraMap_hermiteMatrix_apply`: the entries of `Her(f, g)` are the power sums
  `∑ g(α) αʲ⁺ᵏ` over the roots of `f`, with multiplicity, in a domain in which `f` splits.
* `Polynomial.det_hornerMatrix`: the determinant of the Horner matrix is
  `(-1)^(n(n-1)/2) lc(f)ⁿ`.
* `Polynomial.rank_hermiteMatrix`: **Hermite's theorem, rank.** If `char K = 0` or
  `deg f < char K`, the rank of `Her(f, g)` is the number of distinct roots `α` of `f` with
  `g(α) ≠ 0` in a field in which `f` splits.
* `Polynomial.rank_hermiteMatrix_eq_card_filter`: in every characteristic, the rank of
  `Her(f, g)` is the number of distinct roots `α` with `μ(α) g(α) ≠ 0`.
* `Polynomial.bezout_derivative_mul_mod_eq`: the Bézout matrix of `f` and `f′ g % f` at size
  `deg f` is `H Her(f, g) H`, with `H` the Horner matrix of `f`; hence
  `Polynomial.rank_bezout_derivative_mul_mod`: the two matrices have the same rank.

## Implementation notes

The entry formula is read off the trace formula
`AdjoinRoot.algebraMap_trace_mk_eq_sum_aroots_of_splits`, the spectral mapping theorem for the
multiplication by the root of `f`. Basu–Pollack–Roy instead split `K[X]/(f)` by the Chinese
remainder theorem.

For the rank, the factorization `Vᵀ D V` is the Vandermonde factorization of a Hankel matrix of
exponential sums, `TauCeti.trajectoryHankel_eq_rectVandermonde_mul_diagonal_mul`. The `r`
distinct roots number at most `n = deg f`, so the `r × n` Vandermonde matrix `V` has full row
rank `r` (`Matrix.rank_rectVandermonde_one`), and multiplying `D` by `Vᵀ` on the left and by `V`
on the right does not change its rank. The rank of `Her(f, g)` over `K` is that of its image over
`L` (`Matrix.rank_map`).

For the Bézout matrix, column `j` of `bezout f r (deg f)` holds the coefficients of
`divX^[j + 1] f * r % f` (`Polynomial.bezout_apply_eq_coeff_mul_mod`), and column `b` of
`H Her(f, g)` those of `f′ g Xᵇ % f` (`AdjoinRoot.coeff_derivative_mul_mod_eq_sum_trace`). Column
`j` of `H` holds the coefficients of `divX^[j + 1] f`, and the remainder modulo `f` is linear.
Basu–Pollack–Roy instead expand `r / f` at infinity and use the Horner polynomials as a basis.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), §4.3.2, Propositions 4.53–4.55 and Theorem 4.57 (pp. 127–130), §9.2.1 (p. 334), and
  Proposition 9.20 and Remark 9.21 (pp. 337–338).
-/

public section

open Polynomial

namespace Polynomial

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- The *Horner matrix* of `f`, the Hankel matrix `(f_{i + a + 1})_{i, a < n}`, `n = natDegree f`,
whose column `a` holds the coefficients of the Horner polynomial `Hor_{n-1-a}(f)`
(Basu–Pollack–Roy, §9.2.1, p. 334); see `Polynomial.hornerMatrix_apply_eq_coeff_iterate_divX`.
The constant coefficient of `f` does not enter. -/
def hornerMatrix (f : R[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  TauCeti.hankelMatrix (fun m ↦ f.coeff (m + 1)) f.natDegree

/-- The Horner matrix is the Hankel matrix of the coefficients of `f` shifted by one. -/
theorem hornerMatrix_eq_hankelMatrix (f : R[X]) :
    hornerMatrix f = TauCeti.hankelMatrix (fun m ↦ f.coeff (m + 1)) f.natDegree :=
  (rfl)

@[simp]
theorem hornerMatrix_apply (f : R[X]) (i a : Fin f.natDegree) :
    hornerMatrix f i a = f.coeff (i + a + 1) := by
  rw [hornerMatrix_eq_hankelMatrix, TauCeti.hankelMatrix_apply]

/-- Column `a` of the Horner matrix holds the coefficients of `divX^[a + 1] f`, the Horner
polynomial `Hor_{n-1-a}(f)`. -/
theorem hornerMatrix_apply_eq_coeff_iterate_divX (f : R[X]) (i a : Fin f.natDegree) :
    hornerMatrix f i a = (divX^[a + 1] f).coeff i := by
  rw [hornerMatrix_apply, coeff_iterate_divX, add_assoc]

theorem isSymm_hornerMatrix (f : R[X]) : (hornerMatrix f).IsSymm := by
  rw [hornerMatrix_eq_hankelMatrix]
  exact TauCeti.isSymm_hankelMatrix _ _

end Semiring

section CommRing

variable [CommRing R]

/-- The Horner matrix vanishes below its antidiagonal, which carries the leading coefficient, so
its determinant is `(-1)^(n(n-1)/2) lc(f)ⁿ`, `n = natDegree f`. -/
theorem det_hornerMatrix (f : R[X]) :
    (hornerMatrix f).det =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff ^ f.natDegree := by
  -- The antidiagonal entries are all `lc(f)`.
  have hdiag (i : Fin f.natDegree) : hornerMatrix f i i.rev = f.leadingCoeff := by
    rw [hornerMatrix_apply, Fin.val_rev, ← coeff_natDegree]
    congr 1
    omega
  rw [Matrix.det_of_antitriangular fun i a h ↦ by
      rw [hornerMatrix_apply]; exact coeff_eq_zero_of_natDegree_lt (by omega),
    Finset.prod_congr rfl fun i _ ↦ hdiag i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.choose_two_right]

/-- Over a domain the determinant `(-1)^(n(n-1)/2) lc(f)ⁿ` of the Horner matrix is nonzero
(so the matrix is invertible over the fraction field), including for `f = 0`, whose Horner matrix
is empty. -/
theorem det_hornerMatrix_ne_zero [IsDomain R] (f : R[X]) : (hornerMatrix f).det ≠ 0 := by
  rw [det_hornerMatrix]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact pow_ne_zero _ (leadingCoeff_ne_zero.2 hf)

end CommRing

section Field

variable {K : Type*} [Field K]

/-- *Hermite's matrix* `Her(f, g)`: the `n × n` matrix, `n = natDegree f`, whose `(j, k)` entry is
the trace over `K` of multiplication by `g Xʲ⁺ᵏ` on `K[X]/(f)` (Basu–Pollack–Roy, §4.3.2, p. 127,
and Proposition 4.53, p. 128). It is the Hankel matrix of the traces `Tr(g Xᵐ)`. -/
noncomputable def hermiteMatrix (f g : K[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  TauCeti.hankelMatrix
    (fun m ↦ Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f (g * X ^ m))) f.natDegree

/-- Hermite's matrix is the Hankel matrix of the traces `Tr(g Xᵐ)` on `K[X]/(f)`. -/
theorem hermiteMatrix_eq_hankelMatrix (f g : K[X]) :
    hermiteMatrix f g = TauCeti.hankelMatrix
      (fun m ↦ Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f (g * X ^ m))) f.natDegree :=
  (rfl)

@[simp]
theorem hermiteMatrix_apply (f g : K[X]) (j k : Fin f.natDegree) :
    hermiteMatrix f g j k =
      Algebra.trace K (AdjoinRoot f) (AdjoinRoot.mk f (g * X ^ (j + k : ℕ))) := by
  rw [hermiteMatrix_eq_hankelMatrix, TauCeti.hankelMatrix_apply]

theorem isSymm_hermiteMatrix (f g : K[X]) : (hermiteMatrix f g).IsSymm := by
  rw [hermiteMatrix_eq_hankelMatrix]
  exact TauCeti.isSymm_hankelMatrix _ _

/-- **Hermite's matrix as a Gram matrix.** For `f ≠ 0`, `Her(f, g)` is the Gram matrix, in the
basis `1, x, …, xⁿ⁻¹` of `K[X]/(f)`, of the trace form twisted by `g`, the bilinear form
`(a, b) ↦ Tr(a g b)`. So the quadratic form of `Her(f, g)` is the form `a ↦ Tr(a² g)` on
`K[X]/(f)`, written in coordinates. -/
theorem hermiteMatrix_eq_toMatrix_traceForm_compl₂_lmul {f : K[X]} (hf : f ≠ 0) (g : K[X]) :
    hermiteMatrix f g = LinearMap.BilinForm.toMatrix (AdjoinRoot.powerBasis hf).basis
      ((Algebra.traceForm K (AdjoinRoot f)).compl₂
        (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f g))) := by
  -- The power basis is indexed by `Fin (powerBasis hf).dim`, which is `Fin f.natDegree` by
  -- definition; `hpow` states its values with the index type of `hermiteMatrix`, and the entries
  -- of the Gram matrix are read by unification, `toMatrix_apply` not rewriting across the two.
  have hpow (i : Fin f.natDegree) :
      (AdjoinRoot.powerBasis hf).basis i = AdjoinRoot.mk f (X ^ (i : ℕ)) := by
    rw [(AdjoinRoot.powerBasis hf).basis_eq_pow i, AdjoinRoot.powerBasis_gen, map_pow,
      AdjoinRoot.mk_X]
  ext j k
  refine (hermiteMatrix_apply f g j k).trans
    (Eq.trans ?_ (LinearMap.BilinForm.toMatrix_apply (AdjoinRoot.powerBasis hf).basis _ j k).symm)
  rw [hpow, hpow, LinearMap.compl₂_apply, Algebra.traceForm_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', ← map_mul, ← map_mul]
  congr 2
  ring

/-- **Hermite's matrix as a weighted Hermite matrix.** For `f ≠ 0`, Hermite's matrix `Her(f, g)`
is the weighted Hermite matrix of the class of `g` in the power basis `1, x, …, xⁿ⁻¹` of
`AdjoinRoot f`. -/
theorem hermiteMatrix_eq_weightedHermiteMatrix {f : K[X]} (hf : f ≠ 0) (g : K[X]) :
    hermiteMatrix f g =
      TauCeti.weightedHermiteMatrix (AdjoinRoot.powerBasis hf).basis (AdjoinRoot.mk f g) := by
  -- The power basis is indexed by `Fin (powerBasis hf).dim`, which is `Fin f.natDegree` by
  -- definition, so the Gram matrix identity is applied by unification rather than by rewriting.
  rw [TauCeti.weightedHermiteMatrix_eq_toMatrix]
  exact hermiteMatrix_eq_toMatrix_traceForm_compl₂_lmul hf g

/-- **Entries of Hermite's matrix as power sums.** In a domain `L` over `K` in which `f` splits,
for instance an algebraically closed extension of `K`, the image of the `(j, k)` entry of
`Her(f, g)` is `∑ g(α) αʲ⁺ᵏ`, the sum over the roots `α` of `f` in `L` counted with multiplicity
(Basu–Pollack–Roy, Propositions 4.53–4.55, pp. 128–130, for monic `f` over a subfield of a real
closed field). -/
theorem algebraMap_hermiteMatrix_apply {L : Type*} [CommRing L] [IsDomain L] [Algebra K L]
    {f : K[X]} (hf : (f.map (algebraMap K L)).Splits) (g : K[X]) (j k : Fin f.natDegree) :
    algebraMap K L (hermiteMatrix f g j k) =
      ((f.map (algebraMap K L)).roots.map fun α ↦ aeval α g * α ^ (j + k : ℕ)).sum := by
  rw [hermiteMatrix_apply, AdjoinRoot.algebraMap_trace_mk_eq_sum_aroots_of_splits hf,
    aroots_def]
  simp

section Rank

open scoped Matrix

variable {L : Type*} [Field L] [Algebra K L] [DecidableEq L]

/-- **Hermite's matrix as a weighted Gram matrix.** Over a field `L` in which `f` splits, the image
of `Her(f, g)` is `Vᵀ D V`, with `V = (αʲ)` the rectangular Vandermonde matrix of the distinct
roots `α` of `f` in `L`, `j < deg f`, and `D` the diagonal matrix of the `μ(α) g(α)`, `μ(α)` the
multiplicity of the root `α`. -/
theorem map_hermiteMatrix_eq_transpose_mul_diagonal_mul {f : K[X]}
    (hf : (f.map (algebraMap K L)).Splits) (g : K[X]) :
    (hermiteMatrix f g).map (algebraMap K L) =
      (Matrix.rectVandermonde (fun α : (f.map (algebraMap K L)).roots.toFinset ↦ (α : L)) 1
          f.natDegree)ᵀ *
        Matrix.diagonal (fun α : (f.map (algebraMap K L)).roots.toFinset ↦
          (rootMultiplicity (α : L) (f.map (algebraMap K L)) : L) * aeval (α : L) g) *
        Matrix.rectVandermonde (fun α : (f.map (algebraMap K L)).roots.toFinset ↦ (α : L)) 1
          f.natDegree := by
  rw [← TauCeti.trajectoryHankel_eq_rectVandermonde_mul_diagonal_mul]
  ext j k
  rw [Matrix.map_apply, algebraMap_hermiteMatrix_apply hf, Finset.sum_multiset_map_count,
    Matrix.of_apply, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [count_roots, nsmul_eq_mul, mul_assoc]

/-- **Hermite's theorem, rank, in every characteristic.** Over a field `L` in which `f` splits,
the rank of `Her(f, g)` is the number of distinct roots `α` of `f` in `L` with `μ(α) g(α) ≠ 0`
in `L`, `μ(α)` the multiplicity of `α`. -/
theorem rank_hermiteMatrix_eq_card_filter {f : K[X]} (hf : (f.map (algebraMap K L)).Splits)
    (g : K[X]) :
    (hermiteMatrix f g).rank =
      ((f.map (algebraMap K L)).roots.toFinset.filter fun α ↦
        (rootMultiplicity α (f.map (algebraMap K L)) : L) * aeval α g ≠ 0).card := by
  set s := (f.map (algebraMap K L)).roots.toFinset
  -- The `r ≤ deg f` distinct roots give a rectangular Vandermonde matrix of full row rank `r`.
  have hV : (Matrix.rectVandermonde (fun α : s ↦ (α : L)) 1 f.natDegree).rank =
      Fintype.card s := by
    have hs : Fintype.card s ≤ f.natDegree := by
      rw [Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
    exact Matrix.rank_rectVandermonde_one_of_card_le Subtype.val_injective hs
  rw [← Matrix.rank_map _ (algebraMap K L), map_hermiteMatrix_eq_transpose_mul_diagonal_mul hf,
    Matrix.mul_assoc,
    Matrix.rank_mul_eq_right_of_rank_eq_card _ _ (by rwa [Matrix.rank_transpose]),
    Matrix.rank_mul_eq_left_of_rank_eq_card _ _ hV, Matrix.rank_diagonal]
  simp only [Fintype.card_subtype, Finset.univ_eq_attach, Finset.filter_attach',
    Finset.card_map, Finset.card_attach]
  congr 1
  ext α
  simp [s, and_assoc, and_left_comm]

/-- **Hermite's theorem, rank** (Basu–Pollack–Roy, Theorem 4.57, p. 130, over a real closed
field). If `char K = 0` or `deg f < char K`, then over a field `L` in which `f` splits, for
instance an algebraically closed extension of `K`, the rank of `Her(f, g)` is the number of
distinct roots `α` of `f` in `L` with `g(α) ≠ 0`. -/
theorem rank_hermiteMatrix {f : K[X]} (hK : ringChar K = 0 ∨ f.natDegree < ringChar K)
    (hf : (f.map (algebraMap K L)).Splits) (g : K[X]) :
    (hermiteMatrix f g).rank =
      ((f.map (algebraMap K L)).roots.toFinset.filter fun α ↦ aeval α g ≠ 0).card := by
  rw [rank_hermiteMatrix_eq_card_filter hf]
  refine congrArg Finset.card (Finset.filter_congr fun α hα ↦ ?_)
  rw [Multiset.mem_toFinset] at hα
  -- The multiplicity `μ` of a root satisfies `0 < μ ≤ deg f`, so it is nonzero in `L`.
  set μ := rootMultiplicity α (f.map (algebraMap K L)) with hμdef
  have hpos : 0 < μ := (rootMultiplicity_pos (ne_zero_of_mem_roots hα)).2 (isRoot_of_mem_roots hα)
  have hle : μ ≤ f.natDegree := by
    rw [hμdef, ← count_roots]
    exact (Multiset.count_le_card _ _).trans ((card_roots' _).trans natDegree_map_le)
  have hμ : (μ : L) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff L (ringChar L), ← Algebra.ringChar_eq K L]
    rcases hK with hK | hK
    · rw [hK, zero_dvd_iff]
      exact hpos.ne'
    · exact fun h ↦ (Nat.le_of_dvd hpos h).not_gt (hle.trans_lt hK)
  rw [ne_eq, mul_eq_zero, not_or, and_iff_right hμ]

/-- **Sylvester–Hermite, rank.** If `char K = 0` or `deg f < char K`, the rank of `Her(f, 1)` is
the number of distinct roots of `f` in a field `L` in which `f` splits. -/
theorem rank_hermiteMatrix_one {f : K[X]} (hK : ringChar K = 0 ∨ f.natDegree < ringChar K)
    (hf : (f.map (algebraMap K L)).Splits) :
    (hermiteMatrix f 1).rank = (f.map (algebraMap K L)).roots.toFinset.card := by
  simp [rank_hermiteMatrix hK hf]

end Rank

section Bezout

/-- Column `b` of `H Her(f, g)`, `H` the Horner matrix of `f`, holds the coefficients of the
remainder of `f′ g Xᵇ` modulo `f`. -/
theorem hornerMatrix_mul_hermiteMatrix_apply (f g : K[X]) (i b : Fin f.natDegree) :
    (hornerMatrix f * hermiteMatrix f g) i b =
      (derivative f * (g * X ^ (b : ℕ)) % f).coeff i := by
  rw [AdjoinRoot.coeff_derivative_mul_mod_eq_sum_trace, Matrix.mul_apply,
    ← Fin.sum_univ_eq_sum_range]
  simp only [hornerMatrix_apply, hermiteMatrix_apply, mul_assoc, ← pow_add, add_comm (b : ℕ)]

/-- **Hermite's matrix and the Bézout matrix** (Basu–Pollack–Roy, Proposition 9.20, p. 337, and
Remark 9.21, p. 338). The Bézout matrix of `f` and the remainder of `f′ g` modulo `f`, at size
`deg f`, is `H Her(f, g) H`, with `H` the Horner matrix of `f`. As `H` is symmetric and
invertible (`Polynomial.det_hornerMatrix_ne_zero`), the two matrices are congruent. -/
theorem bezout_derivative_mul_mod_eq (f g : K[X]) :
    bezout f (derivative f * g % f) f.natDegree =
      hornerMatrix f * hermiteMatrix f g * hornerMatrix f := by
  ext i j
  have hf : f ≠ 0 := by
    rintro rfl
    simpa using i.isLt
  set q := divX^[j + 1] f
  have hq : q.natDegree < f.natDegree := (natDegree_iterate_divX_le _ f).trans_lt (by omega)
  -- Column `j` of the Bézout matrix holds the coefficients of `q (f′ g % f) % f = q f′ g % f`.
  have hdvd : f ∣ q * (derivative f * g % f) - q * (derivative f * g) :=
    ⟨-(q * (derivative f * g / f)), by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩
  rw [bezout_apply_eq_coeff_mul_mod (natDegree_le_natDegree (degree_mod_lt _ hf).le),
    mod_eq_of_dvd_sub hdvd]
  -- Expand `q = ∑_{b < deg f} q_b Xᵇ`; the remainder modulo `f` is linear.
  have hsum : q * (derivative f * g) =
      ∑ b : Fin f.natDegree, q.coeff b • (derivative f * (g * X ^ (b : ℕ))) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hq,
      ← Fin.sum_univ_eq_sum_range fun b ↦ C (q.coeff b) * X ^ b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_eq_C_mul]; ring
  rw [hsum, mod_def, ← modByMonicHom_apply, map_sum, finsetSum_coeff, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, smul_eq_C_mul, coeff_C_mul, modByMonicHom_apply, ← mod_def,
    hornerMatrix_mul_hermiteMatrix_apply, hornerMatrix_apply_eq_coeff_iterate_divX, mul_comm]

/-- The Bézout matrix of `f` and the remainder of `f′ g` modulo `f`, at size `deg f`, has the rank
of Hermite's matrix `Her(f, g)`. -/
theorem rank_bezout_derivative_mul_mod (f g : K[X]) :
    (bezout f (derivative f * g % f) f.natDegree).rank = (hermiteMatrix f g).rank := by
  have hH : IsUnit (hornerMatrix f).det := (det_hornerMatrix_ne_zero f).isUnit
  rw [bezout_derivative_mul_mod_eq, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hH,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hH]

end Bezout

end Field

end Polynomial
