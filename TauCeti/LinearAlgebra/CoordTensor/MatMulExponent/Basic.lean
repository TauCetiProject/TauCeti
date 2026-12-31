/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.LinearAlgebra.CoordTensor.MatrixMultiplication
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-!
# The exponent of matrix multiplication

The square matrix multiplication tensor `mmTensor F n` is `⟨n, n, n⟩`, the tensor of multiplying
two `n × n` matrices, with three parties of dimension `n * n`. The exponent of matrix
multiplication `ω = matMulExponent F` is the infimum of the real numbers `τ` such that
`R(⟨n, n, n⟩) ≤ C * n ^ τ` for some constant `C` and every `n ≥ 1`, where `R` is the tensor
rank: the exponent of the bilinear complexity of matrix multiplication over `F`.

The usual algorithm gives `τ = 3`. Over a nontrivial commutative semiring, the output flattening
gives `n ^ 2 ≤ R(⟨n, n, n⟩)`, so every such `τ` is at least `2`; hence `2 ≤ ω ≤ 3`. (Over a
trivial semiring every tensor has rank `0`, every `τ` works, and `ω` is the junk value `0`:
`TauCeti.CoordTensor.matMulExponent_of_subsingleton`.)
Since `⟨n ^ k, n ^ k, n ^ k⟩` is equivalent to a Kronecker power of `⟨n, n, n⟩` and
`⟨n, n, n⟩` is a restriction of `⟨n', n', n'⟩` for `n ≤ n'`, a single bound
`R(⟨n, n, n⟩) ≤ q` with `n ≥ 2` gives `ω ≤ log_n q`; over a nontrivial commutative semiring
this says `n ^ ω ≤ R(⟨n, n, n⟩)` for every `n`. Over a commutative ring, Strassen's seven
products give `R(⟨2, 2, 2⟩) ≤ 7`, hence `ω ≤ log₂ 7`.

## Main definitions

* `TauCeti.CoordTensor.mmTensor`: the square matrix multiplication tensor `⟨n, n, n⟩`.
* `TauCeti.CoordTensor.matMulExponent`: the exponent `ω` of matrix multiplication.

## Main results

* `TauCeti.CoordTensor.antisymmRel_restrictLE_mmTensor_mul`,
  `TauCeti.CoordTensor.mmTensor_restrictLE_mmTensor`: `⟨n, n, n⟩ ⊗ ⟨m, m, m⟩` is equivalent to
  `⟨n m, n m, n m⟩`, and `⟨n, n, n⟩` is a restriction of `⟨n', n', n'⟩` for `n ≤ n'`.
* `TauCeti.CoordTensor.tensorRank_mmTensor_pow_le`, `TauCeti.CoordTensor.tensorRank_mmTensor_mono`:
  the tensor rank of `⟨n, n, n⟩` is submultiplicative along powers of `n` and monotone in `n`.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_npowRec_mmTensor`,
  `TauCeti.CoordTensor.tensorRank_npowRec_mmTensor`: the `k`-th Kronecker power of `⟨n, n, n⟩` is
  equivalent to `⟨nᵏ, nᵏ, nᵏ⟩`, so the two tensors have the same rank.
* `TauCeti.CoordTensor.one_restrictLE_mmTensor`: `⟨n, n, n⟩` contains the unit tensor if `n ≠ 0`.
* `TauCeti.CoordTensor.mmTensor_one`: `⟨1, 1, 1⟩` is the unit tensor `⟨1⟩`.
* `TauCeti.CoordTensor.sq_le_tensorRank_mmTensor`: `n ^ 2 ≤ R(⟨n, n, n⟩)`.
* `TauCeti.CoordTensor.tensorRank_mmTensor_two_le`: Strassen's bound `R(⟨2, 2, 2⟩) ≤ 7`.
* `TauCeti.CoordTensor.matMulExponent_le_of_tensorRank_mmTensor_le`: a bound
  `R(⟨n, n, n⟩) ≤ C * n ^ τ` for all `n ≥ 1` gives `ω ≤ τ`.
* `TauCeti.CoordTensor.exists_tensorRank_mmTensor_le_of_matMulExponent_lt`: conversely, every
  `τ > ω` gives such a bound.
* `TauCeti.CoordTensor.two_le_matMulExponent`, `TauCeti.CoordTensor.matMulExponent_le_three`:
  `2 ≤ ω` over a nontrivial commutative semiring, and `ω ≤ 3`.
* `TauCeti.CoordTensor.matMulExponent_le_logb_tensorRank_mmTensor`,
  `TauCeti.CoordTensor.rpow_matMulExponent_le_tensorRank_mmTensor`: `ω ≤ log_n R(⟨n, n, n⟩)` for
  `n ≥ 2`, and `n ^ ω ≤ R(⟨n, n, n⟩)` for every `n`.
* `TauCeti.CoordTensor.matMulExponent_le_logb_two_seven`: `ω ≤ log₂ 7`.

## References

* V. Strassen, *Gaussian elimination is not optimal*, Numer. Math. 13 (1969), 354–356.
* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5 (2013),
  §5, Theorem 5.9, p. 24.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Example 2.21.
-/

public section

open Filter

namespace TauCeti

namespace CoordTensor

variable (F : Type*)

section Defs

variable [Zero F] [One F]

/-- The square matrix multiplication tensor `⟨n, n, n⟩`: three parties of dimension `n * n`, an
index `x` standing for the pair `(x.divNat, x.modNat)`, and coordinate `1` exactly at the index
triples `((i, j), (j, k), (k, i))`. It is the tensor of the product of two `n × n` matrices.
The body is exposed, as that of `mmRect` is: statements about the coordinates read an index at
each party as an element of `Fin (n * n)`. -/
@[expose]
def mmTensor (n : ℕ) : CoordTensor F (Fin 3) :=
  mmRect F n n n

/-- `⟨n, n, n⟩` is the rectangular matrix multiplication tensor with the three sizes `n`. -/
theorem mmTensor_eq_mmRect (n : ℕ) : mmTensor F n = mmRect F n n n :=
  rfl

/-- Each party of `⟨n, n, n⟩` has dimension `n * n`. -/
@[simp]
theorem dim_mmTensor (n : ℕ) (p : Fin 3) : (mmTensor F n).dim p = n * n := by
  fin_cases p <;> rfl

/-- The coordinate of `⟨n, n, n⟩` at `(x, y, z)` is `1` when `x`, `y`, `z` read as pairs are
`(i, j)`, `(j, k)`, `(k, i)`, and `0` otherwise. -/
@[simp]
theorem coeff_mmTensor (n : ℕ) (x : ∀ p, Fin ((mmTensor F n).dim p)) :
    (mmTensor F n).coeff x =
      if (x 0).modNat = (x 1).divNat ∧ (x 1).modNat = (x 2).divNat ∧
          (x 2).modNat = (x 0).divNat then 1 else 0 :=
  coeff_mmRect F n n n x

/-- `⟨1, 1, 1⟩` is the unit tensor `⟨1⟩`: every party has dimension `1`, with coordinate `1`. -/
@[simp]
theorem mmTensor_one : mmTensor F 1 = 1 :=
  (mmTensor_eq_mmRect F 1).trans (mmRect_one_one_one F)

end Defs

section CommSemiring

variable [CommSemiring F]

/-- The Kronecker product `⟨n, n, n⟩ ⊗ ⟨m, m, m⟩` and `⟨n m, n m, n m⟩` are restrictions of each
other. -/
theorem antisymmRel_restrictLE_mmTensor_mul (n m : ℕ) :
    AntisymmRel restrictLE (mmTensor F n * mmTensor F m) (mmTensor F (n * m)) :=
  antisymmRel_restrictLE_mmRect_mul F n n n m m m

/-- For `n ≤ n'`, `⟨n, n, n⟩` is a restriction of `⟨n', n', n'⟩`. -/
theorem mmTensor_restrictLE_mmTensor {n n' : ℕ} (h : n ≤ n') :
    (mmTensor F n).restrictLE (mmTensor F n') :=
  mmRect_restrictLE_mmRect F n n n h h h

/-- The tensor rank of `⟨n ^ k, n ^ k, n ^ k⟩` is at most the `k`-th power of that of
`⟨n, n, n⟩`, as `⟨n ^ k, n ^ k, n ^ k⟩` is equivalent to the `k`-th Kronecker power of
`⟨n, n, n⟩`. -/
theorem tensorRank_mmTensor_pow_le (n k : ℕ) :
    (mmTensor F (n ^ k)).tensorRank ≤ (mmTensor F n).tensorRank ^ k :=
  tensorRank_mmRect_pow_le_pow F n n n k

/-- The tensor rank of `⟨n, n, n⟩` is monotone in `n`. -/
theorem tensorRank_mmTensor_mono : Monotone fun n => (mmTensor F n).tensorRank :=
  fun _ _ h => tensorRank_le_of_restrictLE (mmTensor_restrictLE_mmTensor F h)

/-- Over a commutative semiring F, for any natural numbers n and k, the k-th Kronecker power of the
matrix multiplication tensor ⟨n, n, n⟩ and the tensor ⟨nᵏ, nᵏ, nᵏ⟩ are restrictions of each other.
This transfers the growth of tensor ranks along Kronecker powers to matrix multiplication tensors
with growing dimension. -/
theorem antisymmRel_restrictLE_npowRec_mmTensor (n k : ℕ) :
    AntisymmRel restrictLE (npowRec k (mmTensor F n)) (mmTensor F (n ^ k)) := by
  simpa [mmTensor_eq_mmRect] using antisymmRel_restrictLE_npowRec_mmRect F n n n k

/-- Over a commutative semiring F, for any natural numbers n and k, the tensor rank of the k-th
Kronecker power of ⟨n, n, n⟩ equals the tensor rank of ⟨nᵏ, nᵏ, nᵏ⟩. This computes the ranks
occurring in the definition of the asymptotic rank of ⟨n, n, n⟩. -/
theorem tensorRank_npowRec_mmTensor (n k : ℕ) :
    (npowRec k (mmTensor F n)).tensorRank = (mmTensor F (n ^ k)).tensorRank :=
  tensorRank_eq_of_antisymmRel (antisymmRel_restrictLE_npowRec_mmTensor F n k)

/-- Over a commutative semiring F, if n ≠ 0, the unit tensor is a restriction of ⟨n, n, n⟩. The
assumption n ≠ 0 is necessary for the tensor to be nonzero over a nontrivial semiring; the lemma
allows the asymptotic rank of ⟨n, n, n⟩ to be attained on the asymptotic spectrum. -/
theorem one_restrictLE_mmTensor {n : ℕ} (hn : n ≠ 0) :
    (1 : CoordTensor F (Fin 3)).restrictLE (mmTensor F n) :=
  one_restrictLE_mmRect F hn hn hn

/-- The exponent `ω` of matrix multiplication over `F`: the infimum of the `τ` such that
`R(⟨n, n, n⟩) ≤ C * n ^ τ` for some constant `C` and every `n ≥ 1`, where `R` is the tensor
rank. Over a nontrivial commutative semiring this set contains `3` and is bounded below by `2`
(`TauCeti.CoordTensor.two_le_matMulExponent`), so the infimum is not a junk value. -/
noncomputable def matMulExponent : ℝ :=
  sInf {τ : ℝ | ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ((mmTensor F n).tensorRank : ℝ) ≤ C * (n : ℝ) ^ τ}

/-- The exponent `ω` is the infimum of the exponents of polynomial bounds on `R(⟨n, n, n⟩)`. -/
theorem matMulExponent_def : matMulExponent F =
    sInf {τ : ℝ | ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ((mmTensor F n).tensorRank : ℝ) ≤ C * (n : ℝ) ^ τ} := by
  rw [matMulExponent]

/-- The usual algorithm: `R(⟨n, n, n⟩) ≤ 1 * n ^ 3` for every `n`. -/
private theorem tensorRank_mmTensor_le_rpow_three (n : ℕ) :
    ((mmTensor F n).tensorRank : ℝ) ≤ 1 * (n : ℝ) ^ (3 : ℝ) := by
  rw [one_mul, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  exact_mod_cast (tensorRank_mmRect_le F n n n).trans_eq (by ring)

/-- Over a trivial semiring every tensor is a sum of no products, so every `τ` gives a polynomial
bound and `ω` is the junk value `0`. -/
theorem matMulExponent_of_subsingleton [Subsingleton F] : matMulExponent F = 0 := by
  have h (τ : ℝ) :
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ((mmTensor F n).tensorRank : ℝ) ≤ C * (n : ℝ) ^ τ := by
    refine ⟨0, fun n _ => ?_⟩
    have h0 : (mmTensor F n).tensorRank = 0 := Nat.le_zero.1 <|
      tensorRank_le_iff.2 (hasDecomposition_iff.2 ⟨fun _ => 0, Subsingleton.elim _ _⟩)
    simp [h0]
  have hs : {τ : ℝ | ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ((mmTensor F n).tensorRank : ℝ) ≤ C * (n : ℝ) ^ τ} = Set.univ :=
    Set.eq_univ_of_forall h
  rw [matMulExponent_def, hs, Real.sInf_univ]

/-- Every `τ > ω` is the exponent of a polynomial bound: `R(⟨n, n, n⟩) ≤ C * n ^ τ` for some
constant `C` and every `n ≥ 1`. -/
theorem exists_tensorRank_mmTensor_le_of_matMulExponent_lt {τ : ℝ} (h : matMulExponent F < τ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ((mmTensor F n).tensorRank : ℝ) ≤ C * (n : ℝ) ^ τ := by
  rw [matMulExponent_def] at h
  obtain ⟨τ', ⟨C, hC⟩, hτ'⟩ :=
    exists_lt_of_csInf_lt (by exact ⟨3, 1, fun n _ => tensorRank_mmTensor_le_rpow_three F n⟩) h
  -- The bound at `n = 1` makes `C` nonnegative, and `n ^ τ' ≤ n ^ τ` for `n ≥ 1`.
  have hC0 : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (hC 1 le_rfl)
  refine ⟨C, fun n hn => (hC n hn).trans ?_⟩
  gcongr
  · exact_mod_cast hn

end CommSemiring

section Nontrivial

variable [CommSemiring F] [Nontrivial F]

/-- Over a nontrivial commutative semiring, `n ^ 2 ≤ R(⟨n, n, n⟩)`: the output flattening of
`⟨n, n, n⟩` contains an identity matrix of size `n ^ 2`. -/
theorem sq_le_tensorRank_mmTensor (n : ℕ) : n ^ 2 ≤ (mmTensor F n).tensorRank := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [sq]
    exact (mul_le_borderRank_mmRect_of_pos_middle F n n n hn).trans (borderRank_le_tensorRank _)

/-- Over a nontrivial commutative semiring, the exponent of every polynomial bound on
`R(⟨n, n, n⟩)` is at least `2`, as `n ^ 2 ≤ R(⟨n, n, n⟩)`. -/
private theorem two_le_of_tensorRank_mmTensor_le {τ C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → ((mmTensor F n).tensorRank : ℝ) ≤ C * (n : ℝ) ^ τ) : 2 ≤ τ := by
  by_contra! hτ
  -- For large `n`, `n ^ (2 - τ) > C`, so `n ^ 2 > C * n ^ τ`.
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - τ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hnC, hn⟩ := ((ht.eventually_gt_atTop C).and (eventually_ge_atTop 1)).exists
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (n : ℝ) ^ (2 - τ) * (n : ℝ) ^ τ ≤ C * (n : ℝ) ^ τ := by
    rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_two]
    exact le_trans (by exact_mod_cast sq_le_tensorRank_mmTensor F n) (h n hn)
  exact (lt_irrefl _ ((mul_lt_mul_of_pos_right hnC (Real.rpow_pos_of_pos hpos τ)).trans_le hsq))

/-- A polynomial bound `R(⟨n, n, n⟩) ≤ C * n ^ τ` for every `n ≥ 1` bounds the exponent of
matrix multiplication: `ω ≤ τ`. -/
theorem matMulExponent_le_of_tensorRank_mmTensor_le {τ C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → ((mmTensor F n).tensorRank : ℝ) ≤ C * (n : ℝ) ^ τ) :
    matMulExponent F ≤ τ :=
  csInf_le ⟨2, fun _ ⟨_, h'⟩ => two_le_of_tensorRank_mmTensor_le F h'⟩ ⟨C, h⟩

omit [Nontrivial F] in
/-- The exponent of matrix multiplication is at most `3`, by the usual algorithm. -/
theorem matMulExponent_le_three : matMulExponent F ≤ 3 := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [matMulExponent_of_subsingleton]
    norm_num
  · exact matMulExponent_le_of_tensorRank_mmTensor_le F fun n _ =>
      tensorRank_mmTensor_le_rpow_three F n

/-- Over a nontrivial commutative semiring, the exponent of matrix multiplication is at least
`2`, as `n ^ 2 ≤ R(⟨n, n, n⟩)`. -/
theorem two_le_matMulExponent : 2 ≤ matMulExponent F :=
  le_csInf ⟨3, 1, fun n _ => tensorRank_mmTensor_le_rpow_three F n⟩
    fun _ ⟨_, h⟩ => two_le_of_tensorRank_mmTensor_le F h

omit [Nontrivial F] in
/-- If `n ≥ 2`, then `ω ≤ log_n R(⟨n, n, n⟩)`: a single rank bound at size `n` bounds the
exponent of matrix multiplication. -/
theorem matMulExponent_le_logb_tensorRank_mmTensor {n : ℕ} (hn : 2 ≤ n) :
    matMulExponent F ≤ Real.logb n (mmTensor F n).tensorRank := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- Over a trivial semiring `ω = 0`, and the logarithm of a natural number is nonnegative.
    rw [matMulExponent_of_subsingleton, ← Real.log_div_log]
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  set q := (mmTensor F n).tensorRank
  have hq : 1 ≤ q := le_trans (by nlinarith) (sq_le_tensorRank_mmTensor F n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hρ : 0 ≤ Real.logb n q := Real.logb_nonneg hn1 (by exact_mod_cast hq)
  -- With `q = R(⟨n, n, n⟩)`, `⟨N, N, N⟩` is a restriction of `⟨n ^ j, n ^ j, n ^ j⟩` for
  -- `j = ⌈log_n N⌉`, whose rank is at most `q ^ j ≤ q * N ^ (log_n q)`.
  refine matMulExponent_le_of_tensorRank_mmTensor_le F (C := q) fun N hN => ?_
  set j := Nat.clog n N
  -- `N ≤ n ^ j` and `n ^ (j - 1) ≤ N`.
  have hle : N ≤ n ^ j := Nat.le_pow_clog hn N
  have hge : n ^ (j - 1) ≤ N := by
    rcases hN.eq_or_lt with rfl | hN
    · simp [j]
    · exact (Nat.pow_pred_clog_lt_self n hN).le
  have hR : (mmTensor F N).tensorRank ≤ q ^ j :=
    (tensorRank_mmTensor_mono F hle).trans (tensorRank_mmTensor_pow_le F n j)
  -- `q ^ (j - 1) = (n ^ (j - 1)) ^ (log_n q) ≤ N ^ (log_n q)`.
  have hpow : (q : ℝ) ^ (j - 1) ≤ (N : ℝ) ^ Real.logb n q :=
    calc (q : ℝ) ^ (j - 1) = ((n : ℝ) ^ Real.logb n q) ^ (j - 1) := by
          rw [Real.rpow_logb (by positivity) hn1.ne' (by exact_mod_cast hq)]
      _ = ((n : ℝ) ^ (j - 1)) ^ Real.logb n q := Real.rpow_pow_comm (by positivity) _ _
      _ ≤ (N : ℝ) ^ Real.logb n q :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hge) hρ
  calc ((mmTensor F N).tensorRank : ℝ) ≤ (q : ℝ) ^ j := by exact_mod_cast hR
    _ ≤ q * (q : ℝ) ^ (j - 1) := by
      rcases j.eq_zero_or_pos with hj | hj
      · simpa [hj] using hq
      · rw [← pow_succ', Nat.sub_add_cancel hj]
    _ ≤ q * (N : ℝ) ^ Real.logb n q := by gcongr

/-- Over a nontrivial commutative semiring, `n ^ ω ≤ R(⟨n, n, n⟩)` for every `n`. -/
theorem rpow_matMulExponent_le_tensorRank_mmTensor (n : ℕ) :
    (n : ℝ) ^ matMulExponent F ≤ (mmTensor F n).tensorRank := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · rw [Nat.cast_zero, Real.zero_rpow (by linarith [two_le_matMulExponent F])]
      positivity
    · simpa using sq_le_tensorRank_mmTensor F 1
  · have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < (mmTensor F n).tensorRank :=
      (pow_pos (by omega) 2).trans_le (sq_le_tensorRank_mmTensor F n)
    exact (Real.le_logb_iff_rpow_le hn1 (by exact_mod_cast hpos)).1
      (matMulExponent_le_logb_tensorRank_mmTensor F hn)

end Nontrivial

section Strassen

variable [CommRing F]

/-- The factor matrices of Strassen's algorithm at the first party: the coefficient of the entry
`a i j`, at the index `2 * i + j`, in the left factor of each of the seven products. -/
private def strassenLeft : Matrix (Fin 4) (Fin 7) ℤ :=
  !![1, 0, 1, 0, 1, -1, 0;
     0, 0, 0, 0, 1, 0, 1;
     0, 1, 0, 0, 0, 1, 0;
     1, 1, 0, 1, 0, 0, -1]

/-- The factor matrices of Strassen's algorithm at the second party: the coefficient of the entry
`b j k`, at the index `2 * j + k`, in the right factor of each of the seven products. -/
private def strassenRight : Matrix (Fin 4) (Fin 7) ℤ :=
  !![1, 1, 0, -1, 0, 1, 0;
     0, 0, 1, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 1;
     1, 0, -1, 0, 1, 0, 1]

/-- The factor matrices of Strassen's algorithm at the third party: the coefficient of each of
the seven products in the entry `(i, k)` of the product, at the index `2 * k + i`. -/
private def strassenOut : Matrix (Fin 4) (Fin 7) ℤ :=
  !![1, 0, 0, 1, -1, 0, 1;
     0, 1, 0, 1, 0, 0, 0;
     0, 0, 1, 0, 1, 0, 0;
     1, -1, 1, 0, 0, 1, 0]

/-- Strassen's identity over `ℤ`, checked coordinate by coordinate. -/
private theorem mmRectArray_two_eq_sum_strassen (i j k : Fin 4) :
    mmRectArray ℤ 2 2 2 i j k = ∑ l, strassenLeft i l * strassenRight j l * strassenOut k l := by
  -- `mmRectArray` is not exposed, so its value is unfolded before deciding.
  rw [mmRectArray_apply]
  revert i j k
  decide

/-- Strassen's bound: over a commutative ring, `⟨2, 2, 2⟩` is a sum of seven products of vectors,
so `R(⟨2, 2, 2⟩) ≤ 7`. -/
theorem tensorRank_mmTensor_two_le : (mmTensor F 2).tensorRank ≤ 7 := by
  rw [mmTensor_eq_mmRect, mmRect_eq_ofArray3, tensorRank_le_iff, hasDecomposition_ofArray3_iff]
  -- Read the integer identity in `F` through the cast `ℤ → F`.
  refine ⟨Matrix.of fun x l => (strassenLeft x l : F), Matrix.of fun y l => (strassenRight y l : F),
    Matrix.of fun z l => (strassenOut z l : F), fun i j k => ?_⟩
  have h := congrArg (Int.cast : ℤ → F) (mmRectArray_two_eq_sum_strassen i j k)
  push_cast at h
  simp only [Matrix.of_apply]
  rw [← h, mmRectArray_apply, mmRectArray_apply]
  split_ifs <;> simp

/-- Over a commutative ring, `ω ≤ log₂ 7`, by Strassen's bound. -/
theorem matMulExponent_le_logb_two_seven : matMulExponent F ≤ Real.logb 2 7 := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [matMulExponent_of_subsingleton]
    exact Real.logb_nonneg (by norm_num) (by norm_num)
  refine (matMulExponent_le_logb_tensorRank_mmTensor F le_rfl).trans ?_
  have hq : 0 < (mmTensor F 2).tensorRank :=
    lt_of_lt_of_le (by norm_num) (sq_le_tensorRank_mmTensor F 2)
  rw [Nat.cast_ofNat]
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hq)
    (by exact_mod_cast tensorRank_mmTensor_two_le F)

end Strassen

end CoordTensor

end TauCeti
