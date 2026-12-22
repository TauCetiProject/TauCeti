/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Geometry.Neuromanifold.Convolution.FilterPolynomial
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.Algebra.Polynomial.RealClosed.Factorization

/-!
# The function space of a linear convolutional network at stride one

A filter `u : Fin k → K` has the filter polynomial `ofFn k u = Σ_j u_j X^j`, which we read as a
binary form of degree `k - 1`. Over an integral domain `K`, the number
`TauCeti.Neuromanifold.projectiveRootCount u` counts the roots of `ofFn k u` in `K`, with
multiplicity, plus the degree deficit `k - 1 - natDegree (ofFn k u)`. When `K` is a field and
`u ≠ 0`, this is the number of roots of the form on the projective line `ℙ¹(K)`, with multiplicity:
the roots in `K` and the point at infinity, counted with the degree deficit. The zero form vanishes
on the whole projective line; for `u = 0` the same formula gives the conventional value `k - 1`
(`TauCeti.Neuromanifold.projectiveRootCount_zero`), which is at least every bound considered below.
The count is at least `k - 1` exactly when the filter polynomial splits
(`TauCeti.Neuromanifold.sub_one_le_projectiveRootCount_iff_splits`).

Let `A` be a linear convolutional network over a real closed field `K` (for instance `ℝ`): bias
free, with identity hidden activations, every stride `1`, positive filter lengths `k_i` and a
nonempty output, and with at least one layer. By `ConvolutionSpec.realizeWeights_eq_convolution`
it realizes convolutions of filter length `k = 1 + Σ_i (k_i - 1)` whose filter polynomial is the
product of the layers' filter polynomials. Factoring forms over `K`
(`Polynomial.exists_natDegree_le_and_prod_eq_iff`) identifies its function space:

* `ConvolutionSpec.realizedFunctions_realizeWeights_of_stride_eq_one`: the network realizes
  exactly the convolutions of filter length `k` whose filter `u` has
  `A.evenFilterCount ≤ projectiveRootCount u`, where `A.evenFilterCount` is the number of
  layers of even filter length: the zero filter, and the nonzero filters with at least that many
  roots on the projective line;
* `ConvolutionSpec.realizedFunctions_realizeWeights_eq_range_iff`: it realizes every convolution of
  filter length `k` (it is *filling*) if and only if at most one filter length is even.

When every filter length is `1` or `2`, the number of layers of even filter length is the degree
bound `k - 1` itself, so the root condition asks for all roots on the projective line:

* `ConvolutionSpec.realizedFunctions_realizeWeights_of_filterLength_le_two`: such a network
  realizes exactly the convolutions whose filter polynomial splits over `K`. Four layers of
  length `2` realize the quartic forms with all roots real (over `ℝ`).
* `ConvolutionSpec.realizedFunctions_realizeWeights_depth_two_of_filterLength_le_two`: over an
  ordered real closed field, two such layers realize exactly the convolutions whose filter
  polynomial `c X² + b X + a` has nonnegative discriminant `b² - 4ca`
  (Kohn–Merkh–Montúfar–Trager, Example 2.4).

## References

* K. Kohn, T. Merkh, G. Montúfar, M. Trager, *Geometry of linear convolutional networks*,
  SIAM J. Appl. Algebra Geom. **6** (2022), arXiv:2108.01538v2: Definition 2.3 and Example 2.4
  (p. 6), Corollary 2.7 (p. 7), Theorem 4.1 and Lemma 4.2 (p. 9, proofs p. 10), stated there
  over `ℝ`.
-/

public section

open Polynomial Finset

namespace TauCeti.Neuromanifold

variable {K : Type*}

section RootCount

variable [CommRing K] [IsDomain K] [DecidableEq K]

/-- The number of roots of the filter polynomial `ofFn k u` of a filter `u : Fin k → K` in `K`,
counted with multiplicity, plus its degree deficit `k - 1 - natDegree (ofFn k u)`. When `K` is a
field and `u ≠ 0`, this is the number of roots on the projective line `ℙ¹(K)`, counted with
multiplicity, of the binary form of degree `k - 1` attached to `u`: the roots in `K`, together
with the point at infinity counted with the degree deficit. Over `ℝ` these are the real roots of
the form. For the zero filter, whose form vanishes everywhere, the value `k - 1` is a
convention. -/
noncomputable def projectiveRootCount {k : ℕ} (u : Fin k → K) : ℕ :=
  (ofFn k u).roots.card + (k - 1 - (ofFn k u).natDegree)

/-- The projective root count of a filter, from its filter polynomial. -/
theorem projectiveRootCount_def {k : ℕ} (u : Fin k → K) :
    projectiveRootCount u = (ofFn k u).roots.card + (k - 1 - (ofFn k u).natDegree) :=
  (rfl)

/-- The zero filter has the conventional projective root count `k - 1`. -/
@[simp]
theorem projectiveRootCount_zero {k : ℕ} : projectiveRootCount (0 : Fin k → K) = k - 1 := by
  simp [projectiveRootCount_def]

/-- The projective root count of the filter given by the first `k` coefficients of a polynomial
of degree less than `k`. -/
theorem projectiveRootCount_toFn {k : ℕ} {P : K[X]} (hP : P.natDegree < k) :
    projectiveRootCount (toFn k P) = P.roots.card + (k - 1 - P.natDegree) := by
  rw [projectiveRootCount_def, ofFn_comp_toFn_eq_id_of_natDegree_lt hP]

/-- A filter of length `k` has projective root count at least `k - 1`, the degree of its binary
form, exactly when its filter polynomial splits over `K`, that is, when it has as many roots in `K`
as its degree. The zero filter is among these filters. -/
theorem sub_one_le_projectiveRootCount_iff_splits {k : ℕ} (u : Fin k → K) :
    k - 1 ≤ projectiveRootCount u ↔ (ofFn k u).Splits := by
  have hdeg : (ofFn k u).natDegree ≤ k - 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [ofFn_zero']
    · exact Nat.le_sub_one_of_lt (ofFn_natDegree_lt hk u)
  have := (ofFn k u).card_roots'
  rw [projectiveRootCount_def, splits_iff_card_roots]
  omega

end RootCount

namespace ConvolutionSpec

variable {L : ℕ}

/-- The number of layers of a convolutional specification whose filter length is even. -/
def evenFilterCount {R : Type*} (A : ConvolutionSpec R L) : ℕ :=
  #{i | Even (A.filterLength i)}

/-- The number of layers of even filter length, as the cardinality of a filter. -/
theorem evenFilterCount_def {R : Type*} (A : ConvolutionSpec R L) :
    A.evenFilterCount = #{i | Even (A.filterLength i)} :=
  (rfl)

/-- The empty network has no layer of even filter length. -/
@[simp]
theorem evenFilterCount_depth_zero {R : Type*} (A : ConvolutionSpec R 0) :
    A.evenFilterCount = 0 := by
  simp [evenFilterCount_def]

/-- Splitting off layer `0`: the layers of even filter length of `A` are layer `0`, if its filter
length is even, and those of `A.tail`. -/
theorem evenFilterCount_succ {R : Type*} (A : ConvolutionSpec R (L + 1)) :
    A.evenFilterCount = (if Even (A.filterLength 0) then 1 else 0) + A.tail.evenFilterCount := by
  simpa only [evenFilterCount_def, tail_filterLength] using
    Fin.card_filter_univ_succ' fun i ↦ Even (A.filterLength i)

/-- With positive filter lengths, the layers of even filter length `k_i` are those whose filter
polynomial has odd degree bound `k_i - 1`. -/
private theorem evenFilterCount_eq_card_filter_odd {R : Type*} (A : ConvolutionSpec R L)
    (hk : ∀ i, 0 < A.filterLength i) :
    A.evenFilterCount = #{i | Odd (A.filterLength i - 1)} := by
  rw [evenFilterCount_def]
  congr 1
  refine filter_congr fun i _ ↦ ?_
  simpa only [odd_one, true_iff] using (Nat.odd_sub' (show 1 ≤ A.filterLength i from hk i)).symm

variable [Field K] [IsRealClosed K]

/-- **The function space of a linear convolutional network at stride one**
(Kohn–Merkh–Montúfar–Trager, Corollary 2.7 and Lemma 4.2). Over a real closed field, a bias-free
convolutional network with at least one layer, identity hidden activations, all strides `1`,
positive filter lengths and a nonempty output realizes exactly the valid convolutions of filter
length `compositeLength A` whose filter `u` has `A.evenFilterCount ≤ projectiveRootCount u`: the
zero filter (whose conventional count `compositeLength A - 1` is at least `A.evenFilterCount`),
and the nonzero filters with at least `A.evenFilterCount` roots on the projective line. -/
theorem realizedFunctions_realizeWeights_of_stride_eq_one [DecidableEq K] (A : ConvolutionSpec K L)
    (hL : 0 < L) (hact : ∀ j, A.activation j = id) (hs : ∀ i, A.stride i = 1)
    (hk : ∀ i, 0 < A.filterLength i) (hm : 0 < A.width (Fin.last L)) :
    realizedFunctions A.realizeWeights =
      {f | ∃ u : Fin A.compositeLength → K,
        f = convolution (A.width_zero_eq_compositeLength hk hm) u ∧
          A.evenFilterCount ≤ projectiveRootCount u} := by
  have hlen : A.compositeLength - 1 = ∑ i, (A.filterLength i - 1) := by
    rw [A.compositeLength_of_stride_eq_one hs, Nat.add_sub_cancel_left]
  have hdeg (w : A.Weights) (i : Fin L) :
      (ofFn (A.filterLength i) (w i)).natDegree ≤ A.filterLength i - 1 :=
    Nat.le_sub_one_of_lt (ofFn_natDegree_lt (hk i) _)
  rw [A.evenFilterCount_eq_card_filter_odd hk]
  ext f
  simp only [mem_realizedFunctions, Set.mem_ofPred_eq, A.realizeWeights_eq_convolution hact hk hm]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨_, rfl, ?_⟩
    rw [projectiveRootCount_toFn (A.natDegree_compositeFilterPoly_lt w), hlen,
      A.compositeFilterPoly_of_stride_eq_one hs]
    exact card_filter_odd_le_card_roots_prod_add_sub fun i _ ↦ hdeg w i
  · rintro ⟨u, rfl, hcount⟩
    have hne : (univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, mem_univ _⟩
    have hPdeg : (ofFn A.compositeLength u).natDegree ≤ ∑ i, (A.filterLength i - 1) := by
      have := ofFn_natDegree_lt A.compositeLength_pos u
      omega
    rw [projectiveRootCount_def, hlen] at hcount
    obtain ⟨p, hpdeg, hprod⟩ := (exists_natDegree_le_and_prod_eq_iff hne _ hPdeg).mpr hcount
    -- Layer `i` takes the coefficients of the factor `p i`.
    refine ⟨fun i ↦ toFn (A.filterLength i) (p i), congrArg _ ?_⟩
    rw [A.compositeFilterPoly_of_stride_eq_one hs,
      prod_congr rfl fun i _ ↦ ofFn_comp_toFn_eq_id_of_natDegree_lt
        (Nat.lt_of_le_sub_one (hk i) (hpdeg i (mem_univ i))),
      hprod, toFn_comp_ofFn_eq_id]

/-- **The filling criterion at stride one** (Kohn–Merkh–Montúfar–Trager, Theorem 4.1). Over a real
closed field, a bias-free convolutional network with at least one layer, identity hidden
activations, all strides `1`, positive filter lengths and a nonempty output realizes every valid
convolution of filter length `compositeLength A` if and only if at most one of its filter lengths
is even. -/
theorem realizedFunctions_realizeWeights_eq_range_iff (A : ConvolutionSpec K L) (hL : 0 < L)
    (hact : ∀ j, A.activation j = id) (hs : ∀ i, A.stride i = 1)
    (hk : ∀ i, 0 < A.filterLength i) (hm : 0 < A.width (Fin.last L)) :
    realizedFunctions A.realizeWeights =
        Set.range (convolution (K := K) (A.width_zero_eq_compositeLength hk hm)) ↔
      A.evenFilterCount ≤ 1 := by
  classical
  rw [A.realizedFunctions_realizeWeights_of_stride_eq_one hL hact hs hk hm]
  -- Since the output is nonempty, a convolution determines its filter.
  have hinj := convolution_injective (K := K) (A.width_zero_eq_compositeLength hk hm) hm
  trans ∀ u : Fin A.compositeLength → K, A.evenFilterCount ≤ projectiveRootCount u
  · constructor
    · intro hS u
      obtain ⟨u', hu', hC⟩ := (Set.ext_iff.mp hS _).mpr (Set.mem_range_self u)
      rwa [hinj hu']
    · intro hC
      ext f
      exact ⟨fun ⟨u, hf, _⟩ ↦ ⟨u, hf.symm⟩, fun ⟨u, hf⟩ ↦ ⟨u, hf.symm, hC u⟩⟩
  -- A filter is the coefficient list of its filter polynomial, of degree below `k`.
  have hlen : A.compositeLength - 1 = ∑ i, (A.filterLength i - 1) := by
    rw [A.compositeLength_of_stride_eq_one hs, Nat.add_sub_cancel_left]
  rw [A.evenFilterCount_eq_card_filter_odd hk, ← forall_card_filter_odd_le_iff (R := K) (s := univ)]
  constructor
  · intro hC P hdeg
    have hlt : P.natDegree < A.compositeLength := by
      have := A.compositeLength_pos
      omega
    have := hC (toFn A.compositeLength P)
    rwa [projectiveRootCount_toFn hlt, hlen] at this
  · intro hC u
    have := hC (ofFn A.compositeLength u)
      (by have := ofFn_natDegree_lt A.compositeLength_pos u; omega)
    rwa [projectiveRootCount_def, hlen]

/-- **Networks with filters of length at most two.** Over a real closed field, a bias-free
convolutional network with at least one layer, identity hidden activations, all strides `1`, every
filter length `1` or `2` and a nonempty output realizes exactly the valid convolutions of filter
length `compositeLength A` whose filter polynomial splits over `K`. With `L` filters of length `2`
these are the binary forms of degree `L` with `L` roots on the projective line, counted with
multiplicity; over `ℝ`, four such layers realize the quartic forms with all roots real. -/
theorem realizedFunctions_realizeWeights_of_filterLength_le_two [DecidableEq K]
    (A : ConvolutionSpec K L) (hL : 0 < L) (hact : ∀ j, A.activation j = id)
    (hs : ∀ i, A.stride i = 1) (hk : ∀ i, 0 < A.filterLength i) (h2 : ∀ i, A.filterLength i ≤ 2)
    (hm : 0 < A.width (Fin.last L)) :
    realizedFunctions A.realizeWeights =
      {f | ∃ u : Fin A.compositeLength → K,
        f = convolution (A.width_zero_eq_compositeLength hk hm) u ∧
          (ofFn A.compositeLength u).Splits} := by
  -- A layer of length `2` is even and raises the degree bound by one; one of length `1` does
  -- neither.
  have hcount : A.evenFilterCount = A.compositeLength - 1 := by
    rw [A.evenFilterCount_eq_card_filter_odd hk, A.compositeLength_of_stride_eq_one hs,
      Nat.add_sub_cancel_left, card_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases (by have := hk i; have := h2 i; omega : A.filterLength i = 1 ∨ A.filterLength i = 2)
      with h | h <;> simp [h]
  rw [A.realizedFunctions_realizeWeights_of_stride_eq_one hL hact hs hk hm, hcount]
  simp_rw [sub_one_le_projectiveRootCount_iff_splits]

/-- **Two layers of filter length at most two** (Kohn–Merkh–Montúfar–Trager, Example 2.4). Over an
ordered real closed field, a bias-free convolutional network with two layers, identity hidden
activation, strides `1`, filter lengths `1` or `2` and a nonempty output realizes exactly the valid
convolutions of filter length `compositeLength A` whose filter polynomial `c X² + b X + a` has
nonnegative discriminant `b² - 4ca`. For two filters of length `2` these are the binary quadratic
forms with a root on the projective line: the quadratics with a root in `K`, and those with
`c = 0`, whose discriminant `b²` is nonnegative. -/
theorem realizedFunctions_realizeWeights_depth_two_of_filterLength_le_two [DecidableEq K]
    [LinearOrder K] [IsStrictOrderedRing K] (A : ConvolutionSpec K 2)
    (hact : ∀ j, A.activation j = id) (hs : ∀ i, A.stride i = 1)
    (hk : ∀ i, 0 < A.filterLength i) (h2 : ∀ i, A.filterLength i ≤ 2)
    (hm : 0 < A.width (Fin.last 2)) :
    realizedFunctions A.realizeWeights =
      {f | ∃ u : Fin A.compositeLength → K,
        f = convolution (A.width_zero_eq_compositeLength hk hm) u ∧
          0 ≤ discrim ((ofFn A.compositeLength u).coeff 2) ((ofFn A.compositeLength u).coeff 1)
            ((ofFn A.compositeLength u).coeff 0)} := by
  rw [A.realizedFunctions_realizeWeights_of_filterLength_le_two two_pos hact hs hk h2 hm]
  have hlen : A.compositeLength ≤ 3 := by
    rw [A.compositeLength_of_stride_eq_one hs, Fin.sum_univ_two]
    have := h2 0
    have := h2 1
    omega
  ext f
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  -- The filter polynomial has degree at most `2`, so it is the quadratic of its coefficients.
  have hdeg : (ofFn A.compositeLength u).degree ≤ 2 := by
    refine (natDegree_le_iff_degree_le (n := 2)).mp ?_
    have := ofFn_natDegree_lt A.compositeLength_pos u
    omega
  conv_lhs => rw [eq_quadratic_of_degree_le_two hdeg]
  rw [splits_quadratic_iff_isSquare, IsRealClosed.nonneg_iff_isSquare]

end ConvolutionSpec

end TauCeti.Neuromanifold
