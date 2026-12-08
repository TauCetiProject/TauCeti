/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import TauCeti.RingTheory.PowerSeries.MomentSeries
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The linear recurrence satisfied by the traces of the powers of a matrix

Let `A` be a `d × d` matrix over a commutative ring, write `c_k` for the coefficients of
`det (1 - X A) = Matrix.charpolyRev A` and `S_n = tr (A ^ n)` for the traces of its powers,
including the zeroth power sum `S_0 = d`. Newton's identities and the recurrence of the power sums
are the two ranges of the single identity

`S_m + c_1 S_(m-1) + ⋯ + c_m S_0 = (d - m) c_m`,

valid in every degree `m`: for `1 ≤ m ≤ d` it is Newton's identity
`S_m + c_1 S_(m-1) + ⋯ + c_(m-1) S_1 + m c_m = 0`, and from `m = d` on it says that the sequence
`S` satisfies the linear recurrence of order `d` whose coefficients are those of `det (1 - X A)`.
The matrices themselves satisfy the same recurrence: from `m = d` on,
`A ^ m + c_1 A ^ (m-1) + ⋯ + c_d A ^ (m-d) = 0`, a reversed form of the Cayley–Hamilton theorem.

For a graded family of endomorphisms `fᵢ` of finite free modules `Vᵢ` and weights `wᵢ`, such as the
signs `(-1) ^ i` of a Lefschetz number, the weighted sums `N_m = ∑ᵢ wᵢ tr (fᵢ ^ m)` satisfy the
linear recurrence whose coefficients are those of the product `∏ᵢ det (1 - X fᵢ)`, from the total
rank `∑ᵢ rank Vᵢ` on. Here `N_0 = ∑ᵢ wᵢ rank Vᵢ`, which for the signs `(-1) ^ i` is the Euler
characteristic. This is how the alternating product of the characteristic factors of Frobenius
annihilates a point-count sequence. Cancellations between the factors may lower the minimal order
of the recurrence, but never raise it.

Applied to diagonal matrices, the same statements hold for an arbitrary finite family of roots
`β`, with repeated and zero roots allowed: the denominator `∏ᵢ (1 - βᵢ X)` of the weighted moment
series (`TauCeti.momentDenominator`) gives the recurrence of every weighted moment sequence
`∑ᵢ cᵢ βᵢ ^ n`, the zeroth moment included.

## Main results

* `Matrix.sum_coeff_charpolyRev_smul_pow_eq_zero`: `∑_{k ≤ m} c_k A ^ (m - k) = 0` for `d ≤ m`.
* `Matrix.sum_coeff_charpolyRev_mul_trace_pow`: `∑_{k ≤ m} c_k S_(m-k) = (d - m) c_m` for every `m`.
* `Matrix.sum_coeff_charpolyRev_mul_trace_pow_eq_zero`: the recurrence `∑_{k ≤ m} c_k S_(m-k) = 0`
  for `d ≤ m`.
* `LinearMap.sum_coeff_reverse_charpoly_mul_trace_pow`,
  `LinearMap.sum_coeff_reverse_charpoly_mul_trace_pow_eq_zero`: the same for an endomorphism of a
  finite free module.
* `LinearMap.sum_coeff_prod_reverse_charpoly_mul_sum_trace_pow_eq_zero`: the product
  `∏ᵢ det (1 - X fᵢ)` annihilates the weighted trace sums `∑ᵢ wᵢ tr (fᵢ ^ m)` from the total rank
  on.
* `TauCeti.sum_coeff_momentDenominator_mul_sum_pow`,
  `TauCeti.sum_coeff_momentDenominator_mul_sum_mul_pow_eq_zero`: the identities for a finite family
  of roots, the second for every weighted moment sequence.

## References

* J. S. Milne, *Lectures on étale cohomology*, Lemma 27.5 and Theorem 27.6, pp. 155–156.
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), equation (1.5.3).
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford (1995), Ch. I,
  §2 (Newton's formulas).
-/

public section

open Polynomial Finset
open scoped PowerSeries

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **The reversed Cayley–Hamilton theorem.** If `c k` are the coefficients of `det (1 - X A)`,
then `∑ k ∈ range (m + 1), c k • A ^ (m - k) = 0` for every `m` at least the size of `A`. -/
theorem sum_coeff_charpolyRev_smul_pow_eq_zero (A : Matrix n n R) {m : ℕ}
    (hm : Fintype.card n ≤ m) :
    ∑ k ∈ range (m + 1), A.charpolyRev.coeff k • A ^ (m - k) = 0 := by
  nontriviality R
  set d := Fintype.card n
  -- Only the coefficients up to the dimension `d` survive.
  rw [← sum_subset (range_subset_range.mpr (by omega : d + 1 ≤ m + 1)) fun k _ hk ↦ by
    rw [coeff_charpolyRev_eq_zero A (by rw [mem_range] at hk; omega), zero_smul]]
  -- Reindex by `k ↦ d - k` and factor out `A ^ (m - d)`: what remains is `aeval A A.charpoly`.
  rw [← sum_range_reflect, ← mul_zero (A ^ (m - d)), ← aeval_self_charpoly A,
    aeval_eq_sum_range' (n := d + 1) (by rw [charpoly_natDegree_eq_dim]; omega), mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ d := by rw [mem_range] at hj; omega
  rw [show d + 1 - 1 - j = d - j by omega, coeff_charpolyRev_card_sub A hj, mul_smul_comm,
    ← pow_add, show m - d + j = m - (d - j) by omega]

/-- **Newton's identities with the zeroth power sum.** If `c k` are the coefficients of
`det (1 - X A)` for a `d × d` matrix `A`, then in every degree `m`,
`∑ k ∈ range (m + 1), c k * tr (A ^ (m - k)) = (d - m) * c m`, where `tr (A ^ 0) = d`. For
`1 ≤ m ≤ d` this is Newton's identity `Matrix.mul_coeff_charpolyRev_eq_neg_sum`; from `m = d` on
both sides vanish (`Matrix.sum_coeff_charpolyRev_mul_trace_pow_eq_zero`). -/
theorem sum_coeff_charpolyRev_mul_trace_pow (A : Matrix n n R) (m : ℕ) :
    ∑ k ∈ range (m + 1), A.charpolyRev.coeff k * (A ^ (m - k)).trace =
      ((Fintype.card n : R) - m) * A.charpolyRev.coeff m := by
  have h := A.mul_coeff_charpolyRev_eq_neg_sum m
  have hrefl : ∑ k ∈ range m, A.charpolyRev.coeff k * (A ^ (m - k)).trace =
      ∑ j ∈ range m, A.charpolyRev.coeff (m - (j + 1)) * (A ^ (j + 1)).trace := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [show m - 1 - j = m - (j + 1) by omega, show m - (m - (j + 1)) = j + 1 by omega]
  rw [sum_range_succ, hrefl, Nat.sub_self, pow_zero, trace_one]
  linear_combination h

/-- **The linear recurrence of the traces of the powers.** If `c k` are the coefficients of
`det (1 - X A)` for a `d × d` matrix `A`, then the traces `S j = tr (A ^ j)`, with `S 0 = d`,
satisfy `∑ k ∈ range (m + 1), c k * S (m - k) = 0` for every `m ≥ d`. -/
theorem sum_coeff_charpolyRev_mul_trace_pow_eq_zero (A : Matrix n n R) {m : ℕ}
    (hm : Fintype.card n ≤ m) :
    ∑ k ∈ range (m + 1), A.charpolyRev.coeff k * (A ^ (m - k)).trace = 0 := by
  rw [sum_coeff_charpolyRev_mul_trace_pow]
  rcases hm.eq_or_lt with rfl | hm
  · rw [sub_self, zero_mul]
  · rw [coeff_charpolyRev_eq_zero A hm, mul_zero]

end Matrix

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- **Newton's identities with the zeroth power sum** for an endomorphism `f` of a finite free
module of rank `d`: if `c k` are the coefficients of `det (1 - X f)`, the reverse of the
characteristic polynomial, then
`∑ k ∈ Finset.range (m + 1), c k * tr (f ^ (m - k)) = (d - m) * c m` in every degree `m`. -/
theorem sum_coeff_reverse_charpoly_mul_trace_pow (f : Module.End R M) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), f.charpoly.reverse.coeff k * trace R M (f ^ (m - k)) =
      ((Module.finrank R M : R) - m) * f.charpoly.reverse.coeff m := by
  nontriviality R
  rw [charpoly_def, Matrix.reverse_charpoly, Module.finrank_eq_card_chooseBasisIndex]
  simp only [trace_eq_matrix_trace R (Module.Free.chooseBasis R M), ← LinearMap.toMatrix_pow]
  exact Matrix.sum_coeff_charpolyRev_mul_trace_pow _ m

/-- **The linear recurrence of the traces of the powers** of an endomorphism `f` of a finite free
module of rank `d`: if `c k` are the coefficients of `det (1 - X f)`, then
`∑ k ∈ Finset.range (m + 1), c k * tr (f ^ (m - k)) = 0` for every `m ≥ d`. -/
theorem sum_coeff_reverse_charpoly_mul_trace_pow_eq_zero (f : Module.End R M) {m : ℕ}
    (hm : Module.finrank R M ≤ m) :
    ∑ k ∈ Finset.range (m + 1), f.charpoly.reverse.coeff k * trace R M (f ^ (m - k)) = 0 := by
  nontriviality R
  rw [Module.finrank_eq_card_chooseBasisIndex] at hm
  rw [charpoly_def, Matrix.reverse_charpoly]
  simp only [trace_eq_matrix_trace R (Module.Free.chooseBasis R M), ← LinearMap.toMatrix_pow]
  exact Matrix.sum_coeff_charpolyRev_mul_trace_pow_eq_zero _ hm

/-- **The product of the characteristic factors annihilates the weighted trace sums.** Let `fᵢ` be
endomorphisms of finite free modules `Vᵢ`, for `i` in a finite set `s`, and `wᵢ` weights, such as
the signs `(-1) ^ i` of a Lefschetz number. If `c k` are the coefficients of `∏ᵢ det (1 - X fᵢ)`,
then the sums `N j = ∑ᵢ wᵢ tr (fᵢ ^ j)`, with `N 0 = ∑ᵢ wᵢ rank Vᵢ`, satisfy
`∑ k ∈ Finset.range (m + 1), c k * N (m - k) = 0` for every `m` at least the total rank. -/
theorem sum_coeff_prod_reverse_charpoly_mul_sum_trace_pow_eq_zero {ι : Type*} (s : Finset ι)
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, Module.Free R (V i)]
    [∀ i, Module.Finite R (V i)] (f : ∀ i, Module.End R (V i)) (w : ι → R) {m : ℕ}
    (hm : ∑ i ∈ s, Module.finrank R (V i) ≤ m) :
    ∑ k ∈ Finset.range (m + 1), (∏ i ∈ s, (f i).charpoly.reverse).coeff k *
      ∑ i ∈ s, w i * trace R (V i) (f i ^ (m - k)) = 0 := by
  classical
  nontriviality R
  simp_rw [mul_sum, mul_left_comm _ (w _)]
  rw [sum_comm]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [← mul_sum, ← mul_prod_erase s _ hi]
  -- In power series, the sum is the `m`-th coefficient of `(P * mk N) * Q`, where `P` is the
  -- factor of `fᵢ`, whose recurrence kills the coefficients of `P * mk N` from `rank Vᵢ` on, and
  -- `Q` is the product of the other factors, of degree at most the rank of the other `Vⱼ`.
  set u : ℕ → R := fun j ↦ trace R (V i) (f i ^ j)
  have hcoeff (p : R[X]) (j : ℕ) : PowerSeries.coeff j ((p : R⟦X⟧) * PowerSeries.mk u) =
      ∑ k ∈ Finset.range (j + 1), p.coeff k * u (j - k) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a (p : R⟦X⟧) * PowerSeries.coeff b (PowerSeries.mk u))]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  have hQ : (∏ j ∈ s.erase i, (f j).charpoly.reverse).natDegree ≤
      ∑ j ∈ s.erase i, Module.finrank R (V j) :=
    (natDegree_prod_le _ _).trans <| sum_le_sum fun j _ ↦
      (reverse_natDegree_le _).trans (charpoly_natDegree (f j)).le
  rw [← hcoeff, Polynomial.coe_mul, mul_right_comm, PowerSeries.coeff_mul_coe_eq_zero
    (fun j hj ↦ by rw [hcoeff]; exact sum_coeff_reverse_charpoly_mul_trace_pow_eq_zero (f i) hj)
    hQ ((add_sum_erase s (fun j ↦ Module.finrank R (V j)) hi).trans_le hm), mul_zero]

end LinearMap

namespace TauCeti

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- **Newton's identities with the zeroth power sum** for a finite family of roots `β`, repeated
and zero roots allowed: if `c k` are the coefficients of `momentDenominator β = ∏ᵢ (1 - βᵢ X)`, then
in every degree `m`, `∑ k ∈ range (m + 1), c k * ∑ᵢ βᵢ ^ (m - k) = (Fintype.card ι - m) * c m`. -/
theorem sum_coeff_momentDenominator_mul_sum_pow (β : ι → R) (m : ℕ) :
    ∑ k ∈ range (m + 1), (momentDenominator β).coeff k * ∑ i, β i ^ (m - k) =
      ((Fintype.card ι : R) - m) * (momentDenominator β).coeff m := by
  classical
  simpa only [Matrix.charpolyRev_diagonal, ← momentDenominator_def, Matrix.diagonal_pow,
    Matrix.trace_diagonal, Pi.pow_apply] using
    (Matrix.diagonal β).sum_coeff_charpolyRev_mul_trace_pow m

/-- **The linear recurrence of the weighted moments.** For a finite family of roots `β`, repeated
and zero roots allowed, and arbitrary weights `c`, the moments `∑ᵢ cᵢ βᵢ ^ j`, the zeroth moment
`∑ᵢ cᵢ` included, satisfy the linear recurrence whose coefficients are those of
`momentDenominator β = ∏ᵢ (1 - βᵢ X)`, from `m = Fintype.card ι` on. -/
theorem sum_coeff_momentDenominator_mul_sum_mul_pow_eq_zero (β c : ι → R) {m : ℕ}
    (hm : Fintype.card ι ≤ m) :
    ∑ k ∈ range (m + 1), (momentDenominator β).coeff k * ∑ i, c i * β i ^ (m - k) = 0 := by
  classical
  -- Read off the diagonal entries of the reversed Cayley–Hamilton theorem for `diagonal β`.
  have h (i : ι) : ∑ k ∈ range (m + 1), (momentDenominator β).coeff k * β i ^ (m - k) = 0 := by
    simpa [Matrix.charpolyRev_diagonal, ← momentDenominator_def, Matrix.diagonal_pow,
      Matrix.sum_apply] using
      congrFun (congrFun ((Matrix.diagonal β).sum_coeff_charpolyRev_smul_pow_eq_zero hm) i) i
  simp_rw [mul_sum, mul_left_comm _ (c _)]
  rw [sum_comm]
  exact sum_eq_zero fun i _ ↦ by rw [← mul_sum, h, mul_zero]

end TauCeti
