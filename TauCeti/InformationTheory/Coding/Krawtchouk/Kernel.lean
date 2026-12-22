/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.InformationTheory.Coding.DistanceDistribution
public import TauCeti.InformationTheory.Coding.Krawtchouk.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented
import TauCeti.Data.Fintype.BigOperators
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi

/-!
# The Krawtchouk kernel on Hamming space

The Krawtchouk kernel of degree `j` on the words `ι → α` is `K_j(d(x, y))`, where `d` is the
Hamming distance. For `q ≥ 2` letters and `j ≤ n`, its matrix is `q ^ n` times the primitive
idempotent `E_j` of the Hamming scheme.

The one-coordinate factor in `TauCeti.krawtchouk_hammingDist_eq_sum` is the Laplacian of the
complete graph on the alphabet. By `SimpleGraph.orientedIncMatrix_mul_transpose` it has an
integral Gram factorization. `Matrix.kroneckerPi_mul` gives a Gram factorization for the
product over each `k`-subset of coordinates. Pulling back along word restriction gives the
summands of the kernel, even for an empty alphabet.

For the projection decomposition see C. Godsil, *Generalized Hamming Schemes*
(arXiv:1011.1044), §4, equation (4.2). For `q ≥ 2`, scaling the one-coordinate projections
`J/q` and `I - J/q` by `q` gives the all-ones matrix and the complete-graph Laplacian.

The same coordinate expansion, together with the generating function
`TauCeti.coeff_krawtchouk_generating`, gives the identities of the idempotents without naming
them: the Hamming spheres act on the kernel by Krawtchouk values, the kernels of positive degree
have zero row sums, and the kernels of all degrees sum to `q ^ n` times the identity.

## Main results

* `TauCeti.posSemidef_krawtchouk_hammingDist`: the Krawtchouk kernel is positive semidefinite in
  every degree.
* `TauCeti.sum_krawtchouk_hammingDist_mul_pow_hammingDist`: summing `K_j(d(x, z)) W ^ d(z, y)`
  over the words `z` gives `(1 + (q - 1) W) ^ (n - j) (1 - W) ^ j K_j(d(x, y))`.
* `TauCeti.sum_filter_hammingDist_eq_krawtchouk`: the Hamming spheres act on the kernel by
  scalars, `∑_(d(z, y) = i) K_j(d(x, z)) = K_i(j) K_j(d(x, y))`.
* `TauCeti.sum_filter_hammingDist_le_eq_krawtchouk`: the Hamming balls act on the kernel by the
  Lloyd polynomial, `∑_(d(z, y) ≤ t) K_j(d(x, z)) = (∑_(i ≤ t) K_i(j)) K_j(d(x, y))`.
* `TauCeti.sum_krawtchouk_hammingDist_eq_zero`: the kernels of positive degree have zero row sums.
* `TauCeti.sum_range_krawtchouk_hammingDist`: the kernels of all degrees sum to `q ^ n` times the
  identity.
* `TauCeti.sum_krawtchouk_hammingDist_eq_zero_of_sum_sum_eq_zero`: if `∑_(x, y ∈ C) K_k(d(x, y))`
  vanishes, then so does `∑_(c ∈ C) K_k(d(x, c))` for every word `x`.
-/

public section

namespace TauCeti

open Finset Matrix

/-- The Krawtchouk kernel on Hamming space is positive semidefinite in every degree
over any star-ordered ring, in particular over the integers. -/
theorem posSemidef_krawtchouk_hammingDist (ι α F : Type*) [Fintype ι] [Fintype α] [DecidableEq α]
    [Ring F] [PartialOrder F] [StarRing F] [StarOrderedRing F] (k : ℕ) :
    Matrix.PosSemidef (Matrix.of fun x y : ι → α ↦
      (krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) : F)) := by
  classical
  let O : DoubledQuiver.Orientation (⊤ : SimpleGraph α) := by
    let : LinearOrder α := (Fintype.equivFin α).linearOrder
    exact DoubledQuiver.Orientation.ofLinearOrder ⊤
  let : Fintype O.carrier := Fintype.ofFinite _
  -- Take the Kronecker product over ℤ before casting, since F need not be commutative.
  let L (s : Finset ι) :=
    (kroneckerPi fun _ : s ↦ (⊤ : SimpleGraph α).lapMatrix ℤ).map ((↑) : ℤ → F)
  have hL (s : Finset ι) : (L s).PosSemidef := by
    let T := kroneckerPi fun _ : s ↦ (⊤ : SimpleGraph α).orientedIncMatrix O ℤ
    have hT : T * Tᵀ = kroneckerPi fun _ : s ↦ (⊤ : SimpleGraph α).lapMatrix ℤ := by
      rw [transpose_kroneckerPi, ← kroneckerPi_mul]
      simp only [SimpleGraph.orientedIncMatrix_mul_transpose]
    unfold L
    rw [← hT, Matrix.map_mul_intCast]
    rw [transpose_map, ← conjTranspose_map_intCast]
    exact posSemidef_self_mul_conjTranspose _
  suffices (Matrix.of fun x y : ι → α ↦
      (krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) : F)) =
      ∑ s ∈ univ.powersetCard k, (L s).submatrix s.restrict s.restrict by
    rw [this]
    exact posSemidef_sum _ fun s _ ↦ (hL s).submatrix (s.restrict (π := fun _ ↦ α))
  ext x y
  rw [Matrix.of_apply, krawtchouk_hammingDist_eq_sum, Int.cast_sum, Matrix.sum_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← s.prod_coe_sort, submatrix_apply]
  simp only [L, Matrix.map_apply, kroneckerPi_apply]
  apply congrArg (Int.cast : ℤ → F)
  refine prod_congr rfl fun i _ ↦ ?_
  rw [SimpleGraph.lapMatrix_top]
  by_cases h : x i = y i <;> simp [Matrix.natCast_apply, h]

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

section Generating

variable [DecidableEq ι]

/-- The factor of `krawtchouk_hammingDist_eq_sum` attached to one coordinate. -/
private theorem sum_ite_mul_ite {R : Type*} [CommRing R] (b e : α) (W : R) :
    ∑ a : α, (if b = a then (Fintype.card α : R) - 1 else -1) * (if a = e then 1 else W) =
      (1 - W) * (if b = e then (Fintype.card α : R) - 1 else -1) := by
  have h' (a : α) : (if b = a then (Fintype.card α : R) - 1 else -1) =
      (if b = a then (Fintype.card α : R) else 0) - 1 := by
    split_ifs <;> ring
  rw [Fintype.sum_mul_ite_eq]
  simp only [h', sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul, mul_one, sub_self, mul_zero, zero_add]

/-- Summing one coordinate factor of `krawtchouk_hammingDist_eq_sum` over the words, against the
power `W ^ d(z, y)`. -/
private theorem sum_prod_mul_pow_hammingDist {R : Type*} [CommRing R] (S : Finset ι)
    (x y : ι → α) (W : R) :
    ∑ z : ι → α, (∏ s ∈ S, if x s = z s then (Fintype.card α : R) - 1 else -1) *
        W ^ hammingDist z y =
      (1 + ((Fintype.card α : R) - 1) * W) ^ (Fintype.card ι - #S) * (1 - W) ^ #S *
        ∏ s ∈ S, if x s = y s then (Fintype.card α : R) - 1 else -1 := by
  classical
  set q : R := (Fintype.card α : R)
  let g : ι → α → R := fun s a ↦
    (if s ∈ S then (if x s = a then q - 1 else -1) else 1) * (if a = y s then 1 else W)
  have hz (z : ι → α) : (∏ s ∈ S, if x s = z s then q - 1 else -1) * W ^ hammingDist z y =
      ∏ s, g s (z s) := by
    have hW : W ^ hammingDist z y = ∏ s, if z s = y s then 1 else W := by
      rw [prod_ite_eq_pow_mul_pow_hammingDist, one_pow, one_mul]
    simp only [hW, g, prod_mul_distrib, prod_ite_mem, univ_inter]
  simp_rw [hz]
  rw [← Fintype.prod_sum]
  have hs (s : ι) : ∑ a, g s a =
      if s ∈ S then (1 - W) * (if x s = y s then q - 1 else -1) else 1 + (q - 1) * W := by
    by_cases hsS : s ∈ S
    · simp only [g, hsS, ite_true]
      exact sum_ite_mul_ite _ _ _
    · simp only [g, hsS, ite_false]
      rw [Fintype.sum_mul_ite_eq]
      simp only [sum_const, card_univ, nsmul_eq_mul, q]
      ring
  have hc : #{s | s ∉ S} = Fintype.card ι - #S := by
    rw [← card_compl, filter_not, filter_mem_eq_inter, univ_inter, compl_eq_univ_sdiff]
  simp_rw [hs]
  rw [prod_ite, prod_mul_distrib, prod_const, prod_const, filter_mem_eq_inter, univ_inter, hc]
  ring

/-- **The Krawtchouk kernel against powers of the distance.** Summing the degree-`j` Krawtchouk
kernel `K_j(d(x, z))` over the words `z` against `W ^ d(z, y)` gives the Krawtchouk generating
function `(1 + (q - 1) W) ^ (n - j) (1 - W) ^ j` times `K_j(d(x, y))`. -/
theorem sum_krawtchouk_hammingDist_mul_pow_hammingDist {R : Type*} [CommRing R] (j : ℕ)
    (x y : ι → α) (W : R) :
    ∑ z : ι → α, (krawtchouk (Fintype.card α) (Fintype.card ι) j (hammingDist x z) : R) *
        W ^ hammingDist z y =
      (1 + ((Fintype.card α : R) - 1) * W) ^ (Fintype.card ι - j) * (1 - W) ^ j *
        krawtchouk (Fintype.card α) (Fintype.card ι) j (hammingDist x y) := by
  simp only [krawtchouk_hammingDist_eq_sum, Int.cast_sum, Int.cast_prod, apply_ite Int.cast,
    Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_neg, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [(mem_powersetCard.1 hS).2.symm]
  exact sum_prod_mul_pow_hammingDist S x y W

/-- **The Hamming spheres act on the Krawtchouk kernel by Krawtchouk values.** Summing
`K_j(d(x, z))` over the words `z` at distance `i` from `y` gives `K_i(j) K_j(d(x, y))`: the
distance-`i` matrix of the Hamming scheme acts on the degree-`j` Krawtchouk kernel as the
scalar `K_i(j)`. -/
theorem sum_filter_hammingDist_eq_krawtchouk (i j : ℕ) (x y : ι → α) :
    ∑ z with hammingDist z y = i,
        krawtchouk (Fintype.card α) (Fintype.card ι) j (hammingDist x z) =
      krawtchouk (Fintype.card α) (Fintype.card ι) i j *
        krawtchouk (Fintype.card α) (Fintype.card ι) j (hammingDist x y) := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff i)
    (sum_krawtchouk_hammingDist_mul_pow_hammingDist j x y (Polynomial.X : Polynomial ℤ))
  simp only [Polynomial.finsetSum_coeff, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_mul_C, Int.cast_id] at h
  rw [sum_filter]
  simp_rw [eq_comm (a := hammingDist _ y)]
  rw [h, coeff_krawtchouk_generating]

/-- **The Hamming balls act on the Krawtchouk kernel by the Lloyd polynomial.** Summing
`K_j(d(x, z))` over the words `z` within distance `t` of `y` gives `Ψ_t(j) K_j(d(x, y))`, where
`Ψ_t(j) = ∑_(i ≤ t) K_i(j)` is the Lloyd polynomial. -/
theorem sum_filter_hammingDist_le_eq_krawtchouk (t j : ℕ) (x y : ι → α) :
    ∑ z with hammingDist z y ≤ t,
        krawtchouk (Fintype.card α) (Fintype.card ι) j (hammingDist x z) =
      (∑ i ∈ range (t + 1), krawtchouk (Fintype.card α) (Fintype.card ι) i j) *
        krawtchouk (Fintype.card α) (Fintype.card ι) j (hammingDist x y) := by
  rw [← sum_fiberwise_of_maps_to (g := fun z ↦ hammingDist z y) (t := range (t + 1))
    fun z hz ↦ mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hz).2), sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [filter_filter, ← sum_filter_hammingDist_eq_krawtchouk]
  refine sum_congr (filter_congr fun z _ ↦ ?_) fun _ _ ↦ rfl
  constructor
  · exact fun h ↦ h.2
  · rintro rfl
    exact ⟨Nat.le_of_lt_succ (mem_range.1 hi), rfl⟩

/-- In every positive degree the Krawtchouk kernel has zero row sums: `∑_z K_j(d(x, z)) = 0`
for `j ≥ 1`. -/
theorem sum_krawtchouk_hammingDist_eq_zero {j : ℕ} (hj : 1 ≤ j) (x : ι → α) :
    ∑ z : ι → α, krawtchouk (Fintype.card α) (Fintype.card ι) j (hammingDist x z) = 0 := by
  simpa [zero_pow (Nat.one_le_iff_ne_zero.1 hj)] using
    sum_krawtchouk_hammingDist_mul_pow_hammingDist j x x (1 : ℤ)

end Generating

/-- **The Krawtchouk kernels sum to a multiple of the identity.** Summing `K_k(d(x, y))` over
the degrees `0 ≤ k ≤ n` gives `q ^ n` if `x = y` and `0` otherwise. -/
theorem sum_range_krawtchouk_hammingDist (x y : ι → α) :
    ∑ k ∈ range (Fintype.card ι + 1),
        krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) =
      if x = y then (Fintype.card α : ℤ) ^ Fintype.card ι else 0 := by
  classical
  have h1 (i : ι) : 1 + (if x i = y i then (Fintype.card α : ℤ) - 1 else -1) =
      if x i = y i then (Fintype.card α : ℤ) else 0 := by
    split_ifs <;> ring
  simp_rw [krawtchouk_hammingDist_eq_sum]
  rw [← card_univ,
    ← sum_disjiUnion (h := (univ : Finset ι).pairwise_disjoint_powersetCard.set_pairwise _),
    ← powerset_card_disjiUnion, ← prod_one_add]
  simp_rw [h1, prod_ite_eq_pow_mul_pow_hammingDist]
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy, zero_pow (hammingDist_ne_zero.2 hxy)]

/-- If the Krawtchouk transform of degree `k` of the distance distribution of a code `C`
vanishes, then so does `∑_(c ∈ C) K_k(d(x, c))` for every word `x`: the projection of the
characteristic vector of `C` onto the `k`-th eigenspace of the Hamming scheme is zero. -/
theorem sum_krawtchouk_hammingDist_eq_zero_of_sum_sum_eq_zero {C : Finset (ι → α)} {k : ℕ}
    (hC : ∑ x ∈ C, ∑ y ∈ C, krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) = 0)
    (x : ι → α) :
    ∑ c ∈ C, krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x c) = 0 := by
  classical
  -- The characteristic vector `v` of `C` satisfies `v ⬝ᵥ K_k v = 0`, so `K_k v = 0`.
  have hK := (posSemidef_krawtchouk_hammingDist ι α ℤ k).dotProduct_mulVec_zero_iff
    (x := (C : Set (ι → α)).indicator 1)
  have h := congrFun (hK.1 ?_) x
  · simpa only [mulVec, dotProduct_indicator_one, of_apply, Int.cast_id, Pi.zero_apply] using h
  · simpa only [star_trivial, indicator_one_dotProduct, mulVec, dotProduct_indicator_one,
      of_apply, Int.cast_id] using hC

/-- The Krawtchouk transform of the distance distribution of a code is the sum of the
Krawtchouk kernel over the pairs of codewords. -/
theorem _root_.Finset.sum_distanceDistribution_mul_krawtchouk (C : Finset (ι → α)) (k : ℕ) :
    ∑ i ∈ range (Fintype.card ι + 1), (C.distanceDistribution i : ℤ) *
        krawtchouk (Fintype.card α) (Fintype.card ι) k i =
      ∑ x ∈ C, ∑ y ∈ C, krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) := by
  simp_rw [← nsmul_eq_mul]
  exact C.sum_distanceDistribution_nsmul _

end TauCeti
