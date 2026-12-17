/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Hamming
public import TauCeti.Combinatorics.AssociationScheme.PerfectSet
public import TauCeti.InformationTheory.Coding.DistanceDistribution
public import TauCeti.InformationTheory.Coding.Krawtchouk.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Mul
import TauCeti.Data.Matrix.DotProduct
import TauCeti.InformationTheory.Coding.Krawtchouk.Kernel
import TauCeti.InformationTheory.Hamming.Ball

/-!
# Lloyd's theorem for perfect codes in Hamming space

A perfect code of radius `t` in the Hamming scheme `H(n, q)` is a `{0, …, t}`-perfect set of the
Hamming classes `TauCeti.hammingRel` (`TauCeti.isPerfectSet_hammingRel_iff`): every word is within
distance `t` of exactly one codeword. Lloyd's theorem says that the Lloyd polynomial
`Ψ_t(j) = ∑_(i ≤ t) K_i(j)`, a sum of Krawtchouk values, vanishes at every index `j ≥ 1` at which
the Krawtchouk transform `∑_i A_i K_j(i)` of the distance distribution of the code is nonzero, and
that, when `t ≤ n` and `q ≥ 2`, there are at least `t` such indices among `1, …, n`. It is the
classical obstruction to the existence of perfect codes.

The matrix `(K_j(d(x, y)))_(x, y)` of the Krawtchouk kernel is `q ^ n` times the primitive
idempotent `E_j` of the Hamming scheme. We do not use the idempotents themselves, only the
identities they satisfy, proved in `Krawtchouk/Kernel.lean` from the generating function of the
Krawtchouk values:

* the Hamming spheres act on the kernel by scalars,
  `∑_(d(z, y) = i) K_j(d(x, z)) = K_i(j) K_j(d(x, y))`
  (`TauCeti.sum_filter_hammingDist_eq_krawtchouk`), so the Hamming balls act by the Lloyd
  polynomial (`TauCeti.sum_filter_hammingDist_le_eq_krawtchouk`);
* the kernels of positive degree have zero row sums
  (`TauCeti.sum_krawtchouk_hammingDist_eq_zero`), and the kernels of all degrees sum to `q ^ n`
  times the identity (`TauCeti.sum_range_krawtchouk_hammingDist`);
* by positive semidefiniteness, a vanishing transform kills the projection of the characteristic
  vector of the code (`TauCeti.sum_krawtchouk_hammingDist_eq_zero_of_sum_sum_eq_zero`).

For the count, if fewer than `t` indices had a nonzero transform, a monic polynomial of degree
`s < t` in the adjacency matrix of the Hamming graph, vanishing at their eigenvalues `K_1(j)`,
would map the characteristic vector of the code to a constant vector. Counting walks, its value is
positive at a word at distance `s` from a codeword and zero at a word at distance `s + 1`.

## Main results

* `TauCeti.sum_krawtchouk_eq_zero_of_isPerfect`: **Lloyd's theorem**, the Lloyd polynomial of a
  perfect code of radius `t` vanishes at every `j ≥ 1` with nonzero transform.
* `TauCeti.le_card_krawtchouk_transform_ne_zero_of_isPerfect`: for `t ≤ n` and `q ≥ 2`, at least
  `t` indices `1 ≤ j ≤ n` have nonzero transform.
* `TauCeti.card_lloyd_zeros_of_isPerfect`: hence the Lloyd polynomial has at least `t` zeros
  among `1, …, n`.

## References

* S. P. Lloyd, *Binary block coding*, Bell System Tech. J. 36 (1957), 517–535.
* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, §2.5, Corollary 2.5.4 and Proposition 2.5.5,
  p. 56.
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- A set of words is a `{0, …, t}`-perfect set of the Hamming scheme exactly when it is a perfect
code of radius `t`: every word is within Hamming distance `t` of exactly one of its words. -/
theorem isPerfectSet_hammingRel_iff {C : Finset (ι → α)} {t : ℕ} :
    IsPerfectSet hammingRel {i | (i : ℕ) ≤ t} C ↔ ∀ y, ∃! c, c ∈ C ∧ hammingDist y c ≤ t := by
  simp only [isPerfectSet_iff, mem_filter_univ, hammingRel_val, hammingDist_comm]

omit [Fintype α] in
/-- In a perfect code of radius `t`, every word is within distance `t` of exactly one codeword. -/
theorem card_filter_hammingDist_le_eq_one_of_isPerfectSet {C : Finset (ι → α)} {t : ℕ}
    (hC : IsPerfectSet hammingRel {i | (i : ℕ) ≤ t} C) (y : ι → α) :
    #{c ∈ C | hammingDist y c ≤ t} = 1 := by
  rw [card_eq_one_iff_existsUnique]
  simpa only [mem_filter] using isPerfectSet_hammingRel_iff.1 hC y

/-- The Krawtchouk transform of the distance distribution of a code is the sum of the
Krawtchouk kernel over the pairs of codewords. -/
private theorem sum_distanceDistribution_mul_krawtchouk (C : Finset (ι → α)) (k : ℕ) :
    ∑ i ∈ range (Fintype.card ι + 1), (C.distanceDistribution i : ℤ) *
        krawtchouk (Fintype.card α) (Fintype.card ι) k i =
      ∑ x ∈ C, ∑ y ∈ C, krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) := by
  simp_rw [← nsmul_eq_mul]
  exact C.sum_distanceDistribution_nsmul _

/-- **Lloyd's theorem for perfect codes in Hamming space.** Let `C` be a perfect code of radius
`t` in `H(n, q)`, and let `j ≥ 1` be such that the Krawtchouk transform `∑_i A_i K_j(i)` of the
distance distribution of `C` is nonzero. Then the Lloyd polynomial `Ψ_t = ∑_(i ≤ t) K_i`
vanishes at `j`. -/
theorem sum_krawtchouk_eq_zero_of_isPerfect {C : Finset (ι → α)} {t : ℕ}
    (hC : IsPerfectSet hammingRel {i | (i : ℕ) ≤ t} C) {j : ℕ} (hj : 1 ≤ j)
    (htr : ∑ i ∈ range (Fintype.card ι + 1), (C.distanceDistribution i : ℤ) *
      krawtchouk (Fintype.card α) (Fintype.card ι) j i ≠ 0) :
    ∑ i ∈ range (t + 1), krawtchouk (Fintype.card α) (Fintype.card ι) i j = 0 := by
  classical
  set K := krawtchouk (Fintype.card α) (Fintype.card ι)
  rw [sum_distanceDistribution_mul_krawtchouk] at htr
  refine (mul_eq_zero.1 ?_).resolve_right htr
  -- Replace each kernel value by a sum over the ball about the second codeword, and exchange
  -- the sums: every word lies in exactly one ball, and the kernel has zero row sums.
  calc (∑ i ∈ range (t + 1), K i j) * ∑ x ∈ C, ∑ y ∈ C, K j (hammingDist x y)
      = ∑ x ∈ C, ∑ y ∈ C, ∑ z with hammingDist z y ≤ t, K j (hammingDist x z) := by
        simp only [K, mul_sum, sum_filter_hammingDist_le_eq_krawtchouk]
    _ = ∑ x ∈ C, ∑ z, K j (hammingDist x z) * #{c ∈ C | hammingDist z c ≤ t} := by
        refine sum_congr rfl fun x _ ↦ ?_
        simp_rw [sum_filter, card_filter, Nat.cast_sum, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun c _ ↦ ?_
        rw [hammingDist_comm z c]
        split_ifs <;> simp
    _ = 0 := by
        simp only [card_filter_hammingDist_le_eq_one_of_isPerfectSet hC, Nat.cast_one, mul_one]
        exact sum_eq_zero fun x _ ↦ sum_krawtchouk_hammingDist_eq_zero hj x

/-! ### The number of zeros of the Lloyd polynomial -/

section Walks

open Matrix Polynomial

variable [DecidableEq ι]

/-- The integer matrix of the Krawtchouk kernel of degree `k` on the words. -/
private def kernelMat (k : ℕ) : Matrix (ι → α) (ι → α) ℤ :=
  Matrix.of fun x y ↦ krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y)

/-- The adjacency matrix of the Hamming graph: the integer matrix of the words at distance `1`. -/
private def adjOne : Matrix (ι → α) (ι → α) ℤ :=
  Matrix.of fun x y ↦ if hammingDist x y = 1 then 1 else 0

/-- The adjacency matrix of the Hamming graph acts on the Krawtchouk kernel of degree `k` as the
scalar `K_1(k)`. -/
private theorem kernelMat_mul_adjOne (k : ℕ) :
    kernelMat (ι := ι) (α := α) k * adjOne =
      krawtchouk (Fintype.card α) (Fintype.card ι) 1 k • kernelMat k := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, kernelMat, adjOne, Matrix.of_apply, smul_eq_mul,
    ← sum_filter_hammingDist_eq_krawtchouk 1 k x y, sum_filter]
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero]

/-- A polynomial in the adjacency matrix acts on the Krawtchouk kernel of degree `k` as its value
at `K_1(k)`. -/
private theorem kernelMat_mul_aeval_adjOne (k : ℕ) (P : ℤ[X]) :
    kernelMat (ι := ι) (α := α) k * aeval adjOne P =
      P.eval (krawtchouk (Fintype.card α) (Fintype.card ι) 1 k) • kernelMat k := by
  have hpow (m : ℕ) : kernelMat (ι := ι) (α := α) k * adjOne ^ m =
      krawtchouk (Fintype.card α) (Fintype.card ι) 1 k ^ m • kernelMat k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, kernelMat_mul_adjOne, smul_smul,
        pow_succ]
  simp only [aeval_eq_sum_range, eval_eq_sum_range, mul_sum, Matrix.mul_smul, hpow, smul_smul,
    sum_smul]

/-- A power `A ^ m` of the adjacency matrix vanishes on the pairs of words at distance more
than `m`, as no walk of length `m` joins them. -/
private theorem adjOne_pow_apply_eq_zero :
    ∀ (m : ℕ) (x y : ι → α), m < hammingDist x y → (adjOne (α := α) ^ m) x y = 0
  | 0, x, y, h => by
    simp [hammingDist_pos.1 h]
  | m + 1, x, y, h => by
    rw [pow_succ', Matrix.mul_apply]
    refine sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : hammingDist x z = 1
    · have := hammingDist_triangle x z y
      rw [adjOne_pow_apply_eq_zero m z y (by omega), mul_zero]
    · simp [adjOne, hxz]

/-- The powers of the adjacency matrix have nonnegative entries. -/
private theorem adjOne_pow_apply_nonneg (m : ℕ) (x y : ι → α) :
    0 ≤ (adjOne (α := α) ^ m) x y := by
  induction m generalizing x with
  | zero => simp only [pow_zero, Matrix.one_apply]; positivity
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun z _ ↦
      mul_nonneg (by simp only [adjOne, Matrix.of_apply]; positivity) (ih z)

/-- A power `A ^ m` of the adjacency matrix is positive on the pairs of words at distance `m`,
which are joined by a geodesic. -/
private theorem adjOne_pow_apply_pos :
    ∀ (m : ℕ) (x y : ι → α), hammingDist x y = m → 0 < (adjOne (α := α) ^ m) x y
  | 0, x, y, h => by
    simp [hammingDist_eq_zero.1 h]
  | m + 1, x, y, h => by
    have hxy : hammingDist x y ≠ 0 := by omega
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hammingDist_ne_zero.1 hxy)
    have h1 := hammingDist_update_eq_one x i hi
    have h2 := hammingDist_update_add_one hi
    rw [pow_succ', Matrix.mul_apply]
    refine lt_of_lt_of_le ?_ (single_le_sum (fun z _ ↦ mul_nonneg
      (by simp only [adjOne, Matrix.of_apply]; positivity) (adjOne_pow_apply_nonneg m z y))
      (mem_univ (Function.update x i (y i))))
    simp only [adjOne, Matrix.of_apply, h1, ite_true, one_mul]
    exact adjOne_pow_apply_pos m _ y (by omega)

/-- A polynomial of degree `s` in the adjacency matrix vanishes on the pairs of words at distance
more than `s`. -/
private theorem aeval_adjOne_apply_eq_zero {P : ℤ[X]} {x y : ι → α}
    (h : P.natDegree < hammingDist x y) : aeval (adjOne (α := α)) P x y = 0 := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [Matrix.smul_apply, adjOne_pow_apply_eq_zero i x y (by rw [mem_range] at hi; omega), smul_zero]

/-- A monic polynomial of degree `s` in the adjacency matrix is positive on the pairs of words at
distance `s`. -/
private theorem aeval_adjOne_apply_pos {P : ℤ[X]} (hP : P.Monic) {x y : ι → α}
    (h : hammingDist x y = P.natDegree) : 0 < aeval (adjOne (α := α)) P x y := by
  rw [aeval_eq_sum_range, Matrix.sum_apply, sum_range_succ, hP.coeff_natDegree, one_smul,
    sum_eq_zero fun i hi ↦ by
      rw [Matrix.smul_apply, adjOne_pow_apply_eq_zero i x y (by rw [mem_range] at hi; omega),
        smul_zero], zero_add]
  exact adjOne_pow_apply_pos _ x y h

end Walks

open Matrix in
/-- A vector all of whose projections of positive degree vanish is constant: `q ^ n h(x)` is the
sum of the entries of `h`. -/
private theorem pow_mul_eq_sum_of_kernelMat_mulVec_eq_zero [DecidableEq ι] {h : (ι → α) → ℤ}
    (hproj : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → ∀ x, (kernelMat k *ᵥ h) x = 0) (x : ι → α) :
    (Fintype.card α : ℤ) ^ Fintype.card ι * h x = ∑ z, h z := by
  have hsum : ∑ k ∈ range (Fintype.card ι + 1), (kernelMat k *ᵥ h) x =
      (Fintype.card α : ℤ) ^ Fintype.card ι * h x := by
    simp only [kernelMat, mulVec, dotProduct, Matrix.of_apply]
    rw [sum_comm]
    simp_rw [← sum_mul, sum_range_krawtchouk_hammingDist, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true]
  rw [← hsum, sum_range_succ', sum_eq_zero fun k hk ↦
    hproj (k + 1) (Nat.le_add_left 1 k) (by rw [mem_range] at hk; omega) x, zero_add]
  simp [kernelMat, mulVec, dotProduct]

open Polynomial in
/-- For a perfect code `C` of radius `t ≤ n` and a monic polynomial `P` of degree less than `t`,
the vector `x ↦ ∑_(c ∈ C) P(A)_(x, c)` is positive at a word at distance `deg P` from a codeword
and zero at a word at distance `deg P + 1` from it, which are both farther than `t` from every
other codeword. -/
private theorem exists_sum_aeval_adjOne_apply_pos_and_eq_zero [DecidableEq ι] [Nontrivial α]
    {C : Finset (ι → α)} {t : ℕ} (hC : IsPerfectSet hammingRel {i | (i : ℕ) ≤ t} C) {P : ℤ[X]}
    (hPm : P.Monic) (hPt : P.natDegree < t) (ht : t ≤ Fintype.card ι) :
    ∃ x y : ι → α, 0 < ∑ c ∈ C, aeval adjOne P x c ∧ ∑ c ∈ C, aeval adjOne P y c = 0 := by
  obtain ⟨c₀, ⟨hc₀, -⟩, -⟩ := isPerfectSet_hammingRel_iff.1 hC fun _ ↦ Classical.arbitrary α
  have hfar (x : ι → α) (hx : hammingDist x c₀ ≤ t) (c : ι → α) (hc : c ∈ C) (hne : c ≠ c₀) :
      t < hammingDist x c := by
    obtain ⟨c', -, huniq⟩ := isPerfectSet_hammingRel_iff.1 hC x
    by_contra hle
    exact hne ((huniq c ⟨hc, not_lt.1 hle⟩).trans (huniq c₀ ⟨hc₀, hx⟩).symm)
  obtain ⟨x₀, hx₀⟩ := exists_hammingDist_eq c₀ (m := P.natDegree) (by omega)
  obtain ⟨y₀, hy₀⟩ := exists_hammingDist_eq c₀ (m := P.natDegree + 1) (by omega)
  rw [hammingDist_comm] at hx₀ hy₀
  refine ⟨x₀, y₀, ?_, sum_eq_zero fun c hc ↦ aeval_adjOne_apply_eq_zero ?_⟩
  · rw [sum_eq_single c₀ (fun c hc hne ↦ aeval_adjOne_apply_eq_zero (by
      have := hfar x₀ (by omega) c hc hne; omega)) fun h ↦ (h hc₀).elim]
    exact aeval_adjOne_apply_pos hPm hx₀
  · by_cases hne : c = c₀
    · rw [hne, hy₀]
      omega
    · have := hfar y₀ (by omega) c hc hne
      omega

open Matrix Polynomial in
/-- **Many nonzero transforms for a perfect code.** For a perfect code of radius `t ≤ n` in
`H(n, q)`, `q ≥ 2`, at least `t` indices `1 ≤ j ≤ n` have nonzero Krawtchouk transform
`∑_i A_i K_j(i)` of the distance distribution. -/
theorem le_card_krawtchouk_transform_ne_zero_of_isPerfect [Nontrivial α] {C : Finset (ι → α)}
    {t : ℕ} (hC : IsPerfectSet hammingRel {i | (i : ℕ) ≤ t} C) (ht : t ≤ Fintype.card ι) :
    t ≤ #{j ∈ Icc 1 (Fintype.card ι) | ∑ i ∈ range (Fintype.card ι + 1),
        (C.distanceDistribution i : ℤ) * krawtchouk (Fintype.card α) (Fintype.card ι) j i ≠ 0} := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  set J := {j ∈ Icc 1 (Fintype.card ι) | ∑ i ∈ range (Fintype.card ι + 1),
    (C.distanceDistribution i : ℤ) * krawtchouk (Fintype.card α) (Fintype.card ι) j i ≠ 0}
  -- The monic polynomial `P` of degree `|J|` vanishing at the eigenvalues `K_1(j)`, `j ∈ J`, of
  -- the Hamming graph, applied to the characteristic vector `v` of `C`.
  let P : ℤ[X] := ∏ j ∈ J, (X - Polynomial.C (krawtchouk (Fintype.card α) (Fintype.card ι) 1 j))
  have hPm : P.Monic := monic_prod_X_sub_C _ _
  have hPd : P.natDegree = #J := natDegree_finsetProd_X_sub_C_eq_card _ _
  let v : (ι → α) → ℤ := (C : Set (ι → α)).indicator 1
  let h := aeval adjOne P *ᵥ v
  have hh (x : ι → α) : h x = ∑ c ∈ C, aeval (adjOne (α := α)) P x c := by
    simp only [h, v, mulVec, dotProduct_indicator_one]
  -- Every projection of `h` of positive degree vanishes: either the degree is in `J` and `P`
  -- vanishes at its eigenvalue, or the projection of `v` already vanishes. So `h` is constant.
  have hconst := pow_mul_eq_sum_of_kernelMat_mulVec_eq_zero (h := h) fun k hk1 hkn x ↦ by
    simp only [h, mulVec_mulVec, kernelMat_mul_aeval_adjOne, smul_mulVec, Pi.smul_apply,
      smul_eq_mul]
    by_cases hT : ∑ i ∈ range (Fintype.card ι + 1),
        (C.distanceDistribution i : ℤ) * krawtchouk (Fintype.card α) (Fintype.card ι) k i = 0
    · rw [sum_distanceDistribution_mul_krawtchouk] at hT
      have := sum_krawtchouk_hammingDist_eq_zero_of_sum_sum_eq_zero hT x
      simp only [v, kernelMat, mulVec, dotProduct_indicator_one, Matrix.of_apply, this,
        mul_zero]
    · have hkJ : k ∈ J := mem_filter.2 ⟨mem_Icc.2 ⟨hk1, hkn⟩, hT⟩
      simp [P, eval_prod, prod_eq_zero hkJ]
  -- But `h` is positive at some word and zero at another.
  obtain ⟨x₀, y₀, hpos, hzero⟩ :=
    exists_sum_aeval_adjOne_apply_pos_and_eq_zero hC hPm (hPd ▸ hlt) ht
  rw [← hh] at hpos hzero
  have := (hconst x₀).trans (hconst y₀).symm
  rw [hzero, mul_zero] at this
  exact (mul_pos (pow_pos (by exact_mod_cast Fintype.card_pos) _) hpos).ne' this

/-- **The zeros of the Lloyd polynomial.** For a perfect code of radius `t ≤ n` in `H(n, q)`,
`q ≥ 2`, at least `t` indices `1 ≤ j ≤ n` have nonzero Krawtchouk transform of the distance
distribution, and the Lloyd polynomial `Ψ_t = ∑_(i ≤ t) K_i` has at least `t` zeros among
`1, …, n`. -/
theorem card_lloyd_zeros_of_isPerfect [Nontrivial α] {C : Finset (ι → α)} {t : ℕ}
    (hC : IsPerfectSet hammingRel {i | (i : ℕ) ≤ t} C) (ht : t ≤ Fintype.card ι) :
    t ≤ #{j ∈ Icc 1 (Fintype.card ι) | ∑ i ∈ range (Fintype.card ι + 1),
        (C.distanceDistribution i : ℤ) * krawtchouk (Fintype.card α) (Fintype.card ι) j i ≠ 0} ∧
      t ≤ #{j ∈ Icc 1 (Fintype.card ι) | ∑ i ∈ range (t + 1),
        krawtchouk (Fintype.card α) (Fintype.card ι) i j = 0} := by
  have h := le_card_krawtchouk_transform_ne_zero_of_isPerfect hC ht
  refine ⟨h, h.trans (card_le_card (monotone_filter_right _ fun j hj hT ↦ ?_))⟩
  exact sum_krawtchouk_eq_zero_of_isPerfect hC (mem_Icc.1 hj).1 hT

end TauCeti
