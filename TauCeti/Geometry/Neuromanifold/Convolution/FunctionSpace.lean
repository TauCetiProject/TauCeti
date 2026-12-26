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
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Polynomial.BudanFourier
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.Algebra.Polynomial.RealClosed.Factorization
import TauCeti.Algebra.Polynomial.Splits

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

Over any commutative semiring, filters whose polynomial splits are always realized: their linear
factors can be distributed among the layers
(`Polynomial.Splits.exists_splits_natDegree_le_and_prod_eq`).
When every filter length is `1` or `2`, each layer contributes a factor of degree at most one, so
over a semifield these are the only realized filters. This gives two examples of
Kohn–Merkh–Montúfar–Trager:

* `ConvolutionSpec.convolution_mem_realizedFunctions_realizeWeights_of_splits`: every convolution
  of filter length `k` whose filter polynomial splits is realized;
* `ConvolutionSpec.realizedFunctions_realizeWeights_of_filterLength_le_two`: over a semifield, with
  filter lengths `1` or `2`, the network realizes exactly these convolutions; for example four
  layers of filter length `2` realize exactly the real quartic forms with only real roots;
* `ConvolutionSpec.realizedFunctions_realizeWeights_depth_two_isSquare_of_filterLength_le_two`: over
  a field of characteristic other than two, two such layers realize exactly the filters
  `a X² + b X + c` whose discriminant `b² - 4 a c` is a square; over `ℝ`, these are the filters
  with nonnegative discriminant
  (`ConvolutionSpec.realizedFunctions_realizeWeights_depth_two_of_filterLength_le_two`).

Over a real closed field the projective root counts of the filters of length `k` are exactly the
`e ≤ k - 1` with `k - 1 - e` even (`TauCeti.Neuromanifold.range_projectiveRootCount`), and
`A.evenFilterCount` is such a number. Hence:

* `ConvolutionSpec.evenFilterCount_eq_iff_forall_convolution_mem_iff`: two such networks whose
  input and output lengths fit the same filter length realize the convolutions with the same
  filters if and only if they have equally many layers of even filter length;
* `convolution_mem_realizedFunctions_realizeWeights_iff_projectiveRootCount_ne_zero`, in the
  namespace `ConvolutionSpec`: a network with exactly two even filter lengths realizes the
  convolution with a filter exactly when its form has a root on the projective line;
* `ConvolutionSpec.convolution_mem_realizedFunctions_realizeWeights_four_two_iff_three_two_two`:
  networks with filter lengths `(4, 2)` and `(3, 2, 2)` realize the convolutions with the same
  filters; when their input and output lengths also agree, this is equality of their function
  spaces.

## References

* K. Kohn, T. Merkh, G. Montúfar, M. Trager, *Geometry of linear convolutional networks*,
  SIAM J. Appl. Algebra Geom. **6** (2022), arXiv:2108.01538v2: Definition 2.3 and Example 2.4
  (p. 6), Corollary 2.7 (p. 7), Theorem 4.1 and Lemma 4.2 (p. 9, proofs p. 10) and Example 4.3
  (p. 10), stated there over `ℝ`.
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

/-- The projective root count of a filter of length `k` is at most `k - 1`. For a nonzero filter
over a field, this bounds its number of roots on the projective line; for the zero filter it is
an equality (`TauCeti.Neuromanifold.projectiveRootCount_zero`). -/
theorem projectiveRootCount_le {k : ℕ} (u : Fin k → K) : projectiveRootCount u ≤ k - 1 := by
  have := natDegree_ofFn_le_sub_one u
  have := card_roots' (ofFn k u)
  rw [projectiveRootCount_def]
  omega

/-- A filter of length `k` has projective root count at least `k - 1`, the degree of its binary
form, exactly when its filter polynomial splits over `K`, that is, when it has as many roots in `K`
as its degree. The zero filter is among these filters. -/
theorem sub_one_le_projectiveRootCount_iff_splits {k : ℕ} (u : Fin k → K) :
    k - 1 ≤ projectiveRootCount u ↔ (ofFn k u).Splits := by
  have := natDegree_ofFn_le_sub_one u
  have := (ofFn k u).card_roots'
  rw [projectiveRootCount_def, splits_iff_card_roots]
  omega

end RootCount

section RealClosed

variable [Field K] [IsRealClosed K] [DecidableEq K]

/-- Over a real closed field, the projective root count of a filter of length `k` has the parity
of `k - 1`. For a nonzero filter, this says that its number of roots on the projective line has
that parity, since the roots outside `K` come in conjugate pairs; for the zero filter the count
is the conventional `k - 1`. -/
theorem even_sub_projectiveRootCount {k : ℕ} (u : Fin k → K) :
    Even (k - 1 - projectiveRootCount u) := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := K)
  have heven := even_natDegree_sub_card_roots (ofFn k u)
  have := natDegree_ofFn_le_sub_one u
  have := card_roots' (ofFn k u)
  rw [projectiveRootCount_def]
  convert heven using 1
  omega

/-- Over a real closed field, the projective root counts of the filters of length `k` are exactly
the `e ≤ k - 1` with `k - 1 - e` even. -/
theorem range_projectiveRootCount {k : ℕ} :
    Set.range (projectiveRootCount (K := K) (k := k)) = {e | e ≤ k - 1 ∧ Even (k - 1 - e)} := by
  ext e
  refine ⟨?_, fun ⟨he, heven⟩ ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨projectiveRootCount_le u, even_sub_projectiveRootCount u⟩
  obtain ⟨P, hPdeg, hProots⟩ := exists_natDegree_eq_and_card_roots_eq (R := K) he heven
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, by simp only [projectiveRootCount_zero]; omega⟩
  · refine ⟨toFn k P, ?_⟩
    rw [projectiveRootCount_toFn (by omega), hPdeg, hProots]
    omega

end RealClosed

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

/-- With positive strides and filter lengths, the number of layers of even filter length is at
most `compositeLength A - 1 = Σ_i (k_i - 1) s_0 ⋯ s_{i-1}`. -/
theorem evenFilterCount_le_compositeLength_sub_one {R : Type*} (A : ConvolutionSpec R L)
    (hs : ∀ i, 0 < A.stride i) (hk : ∀ i, 0 < A.filterLength i) :
    A.evenFilterCount ≤ A.compositeLength - 1 := by
  rw [A.evenFilterCount_eq_card_filter_odd hk, compositeLength_def, Nat.add_sub_cancel_left]
  exact (univ.card_filter_odd_le_sum _).trans
    (sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (prod_pos fun j _ ↦ hs j))

/-- With odd strides and positive filter lengths, the number of layers of even filter length has
the parity of `compositeLength A - 1 = Σ_i (k_i - 1) s_0 ⋯ s_{i-1}`. -/
theorem even_compositeLength_sub_one_sub_evenFilterCount {R : Type*} (A : ConvolutionSpec R L)
    (hs : ∀ i, Odd (A.stride i)) (hk : ∀ i, 0 < A.filterLength i) :
    Even (A.compositeLength - 1 - A.evenFilterCount) := by
  have hle := A.evenFilterCount_le_compositeLength_sub_one (fun i ↦ (hs i).pos) hk
  rw [A.evenFilterCount_eq_card_filter_odd hk, compositeLength_def, Nat.add_sub_cancel_left]
    at hle ⊢
  rw [Nat.even_sub hle, even_sum_iff_even_card_odd]
  -- Multiplying by the odd stride products does not change which summands are odd.
  have hodd (i : Fin L) : Odd (∏ j ∈ Iio i, A.stride j) :=
    prod_induction _ Odd (fun _ _ ↦ Odd.mul) odd_one fun j _ ↦ hs j
  simp only [Nat.odd_mul, hodd, and_true]

section Splits

/-- A factorization of the filter polynomial of `u` into factors `p i` of degrees below the filter
lengths gives weights realizing the convolution with filter `u`: layer `i` takes the coefficients
of `p i`. -/
private theorem convolution_mem_realizedFunctions_realizeWeights_of_prod_eq [CommSemiring K]
    [DecidableEq K] (A : ConvolutionSpec K L) (hact : ∀ j, A.activation j = id)
    (hs : ∀ i, A.stride i = 1) (hk : ∀ i, 0 < A.filterLength i) (hm : 0 < A.width (Fin.last L))
    {u : Fin A.compositeLength → K} {p : Fin L → K[X]}
    (hp : ∀ i, (p i).natDegree ≤ A.filterLength i - 1)
    (hprod : ∏ i, p i = ofFn A.compositeLength u) :
    convolution (A.width_zero_eq_compositeLength hk hm) u ∈ realizedFunctions A.realizeWeights := by
  refine (mem_realizedFunctions _ _).mpr ⟨fun i ↦ toFn (A.filterLength i) (p i), ?_⟩
  rw [A.realizeWeights_eq_convolution hact hk hm, A.compositeFilterPoly_of_stride_eq_one hs,
    prod_congr rfl fun i _ ↦ ofFn_comp_toFn_eq_id_of_natDegree_lt
      (Nat.lt_of_le_sub_one (hk i) (hp i)), hprod, toFn_comp_ofFn_eq_id]

/-- **Split filters are realized at stride one.** Over a commutative semiring, a bias-free
convolutional network with at least one layer, identity hidden activations, all strides `1`,
positive filter lengths and a nonempty output realizes every valid convolution of filter length
`compositeLength A` whose filter polynomial splits: its linear factors can be distributed among the
layers. -/
theorem convolution_mem_realizedFunctions_realizeWeights_of_splits [CommSemiring K]
    [DecidableEq K] (A : ConvolutionSpec K L) (hL : 0 < L) (hact : ∀ j, A.activation j = id)
    (hs : ∀ i, A.stride i = 1) (hk : ∀ i, 0 < A.filterLength i) (hm : 0 < A.width (Fin.last L))
    {u : Fin A.compositeLength → K} (hu : (ofFn A.compositeLength u).Splits) :
    convolution (A.width_zero_eq_compositeLength hk hm) u ∈ realizedFunctions A.realizeWeights := by
  have hdeg : (ofFn A.compositeLength u).natDegree ≤ ∑ i, (A.filterLength i - 1) := by
    have := ofFn_natDegree_lt A.compositeLength_pos u
    have := A.compositeLength_of_stride_eq_one hs
    omega
  obtain ⟨p, hp, hprod⟩ := hu.exists_splits_natDegree_le_and_prod_eq ⟨⟨0, hL⟩, mem_univ _⟩ hdeg
  exact A.convolution_mem_realizedFunctions_realizeWeights_of_prod_eq hact hs hk hm
    (fun i ↦ (hp i (mem_univ i)).2) hprod

/-- **Networks of filter lengths at most two** (Kohn–Merkh–Montúfar–Trager, Examples 2.4 and 4.3).
Over a semifield, a bias-free convolutional network with at least one layer, identity hidden
activations, all strides `1`, filter lengths `1` or `2` and a nonempty output realizes exactly the
valid convolutions of filter length `compositeLength A` whose filter polynomial splits. Over `ℝ`
these are the filters whose binary form has only real roots on the projective line; for instance
four layers of filter length `2` realize exactly the quartic forms whose roots are all real. -/
theorem realizedFunctions_realizeWeights_of_filterLength_le_two [Semifield K] [DecidableEq K]
    (A : ConvolutionSpec K L)
    (hL : 0 < L) (hact : ∀ j, A.activation j = id) (hs : ∀ i, A.stride i = 1)
    (hk : ∀ i, 0 < A.filterLength i) (hk₂ : ∀ i, A.filterLength i ≤ 2)
    (hm : 0 < A.width (Fin.last L)) :
    realizedFunctions A.realizeWeights =
      {f | ∃ u : Fin A.compositeLength → K,
        f = convolution (A.width_zero_eq_compositeLength hk hm) u ∧
          (ofFn A.compositeLength u).Splits} := by
  ext f
  rw [mem_realizedFunctions]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨_, A.realizeWeights_eq_convolution hact hk hm w, ?_⟩
    rw [ofFn_comp_toFn_eq_id_of_natDegree_lt (A.natDegree_compositeFilterPoly_lt w),
      A.compositeFilterPoly_of_stride_eq_one hs]
    -- Every layer contributes a factor of degree at most one.
    exact Splits.prod fun i _ ↦ Splits.of_natDegree_le_one <| Nat.le_of_lt_succ <|
      (ofFn_natDegree_lt (hk i) _).trans_le (hk₂ i)
  · rintro ⟨u, rfl, hu⟩
    exact (mem_realizedFunctions _ _).mp
      (A.convolution_mem_realizedFunctions_realizeWeights_of_splits hL hact hs hk hm hu)

variable [Field K] [DecidableEq K]

/-- **Two layers of filter length at most two** (Kohn–Merkh–Montúfar–Trager, Example 2.4). Over a
field of characteristic other than two, a bias-free convolutional network with two layers, identity
activations, strides `1`, filter lengths `1` or `2` and a nonempty output realizes exactly the
valid convolutions of filter length `compositeLength A` whose filter polynomial `a X² + b X + c`
has a square discriminant `b² - 4 a c`. When both filter lengths are `2`, the filter is a binary
quadratic form; for `a = 0` its discriminant `b²` is always a square, the form then having a root at
infinity. -/
theorem realizedFunctions_realizeWeights_depth_two_isSquare_of_filterLength_le_two [NeZero (2 : K)]
    (A : ConvolutionSpec K 2) (hact : ∀ j, A.activation j = id) (hs : ∀ i, A.stride i = 1)
    (hk : ∀ i, 0 < A.filterLength i) (hk₂ : ∀ i, A.filterLength i ≤ 2)
    (hm : 0 < A.width (Fin.last 2)) :
    realizedFunctions A.realizeWeights =
      {f | ∃ u : Fin A.compositeLength → K,
        f = convolution (A.width_zero_eq_compositeLength hk hm) u ∧
          IsSquare (discrim ((ofFn A.compositeLength u).coeff 2)
            ((ofFn A.compositeLength u).coeff 1) ((ofFn A.compositeLength u).coeff 0))} := by
  rw [A.realizedFunctions_realizeWeights_of_filterLength_le_two two_pos hact hs hk hk₂ hm]
  refine Set.ext fun f ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  have hP : (ofFn A.compositeLength u).natDegree < 3 := by
    have := ofFn_natDegree_lt A.compositeLength_pos u
    have := A.compositeLength_of_stride_eq_one hs
    have := hk₂ 0
    have := hk₂ 1
    rw [Fin.sum_univ_two] at *
    omega
  set P := ofFn A.compositeLength u
  -- A polynomial of degree at most two is the quadratic with its first three coefficients.
  conv_lhs => rw [eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le (Nat.le_of_lt_succ hP))]
  exact splits_quadratic_iff_isSquare

/-- **Two layers of filter length at most two over `ℝ`** (Kohn–Merkh–Montúfar–Trager,
Example 2.4). Over an ordered real closed field such as `ℝ`, the network of
`ConvolutionSpec.realizedFunctions_realizeWeights_depth_two_isSquare_of_filterLength_le_two`
realizes exactly the valid convolutions whose filter polynomial `a X² + b X + c` has a nonnegative
discriminant. -/
theorem realizedFunctions_realizeWeights_depth_two_of_filterLength_le_two [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (A : ConvolutionSpec K 2)
    (hact : ∀ j, A.activation j = id) (hs : ∀ i, A.stride i = 1)
    (hk : ∀ i, 0 < A.filterLength i) (hk₂ : ∀ i, A.filterLength i ≤ 2)
    (hm : 0 < A.width (Fin.last 2)) :
    realizedFunctions A.realizeWeights =
      {f | ∃ u : Fin A.compositeLength → K,
        f = convolution (A.width_zero_eq_compositeLength hk hm) u ∧
          0 ≤ discrim ((ofFn A.compositeLength u).coeff 2)
            ((ofFn A.compositeLength u).coeff 1) ((ofFn A.compositeLength u).coeff 0)} := by
  simp_rw [
    A.realizedFunctions_realizeWeights_depth_two_isSquare_of_filterLength_le_two hact hs hk hk₂ hm,
    IsRealClosed.nonneg_iff_isSquare]

end Splits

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
    have hPdeg : (ofFn A.compositeLength u).natDegree ≤ ∑ i, (A.filterLength i - 1) :=
      (natDegree_ofFn_le_sub_one u).trans_eq hlen
    rw [projectiveRootCount_def, hlen] at hcount
    obtain ⟨p, hpdeg, hprod⟩ := (exists_natDegree_le_and_prod_eq_iff hne _ hPdeg).mpr hcount
    simpa only [mem_realizedFunctions, A.realizeWeights_eq_convolution hact hk hm] using
      A.convolution_mem_realizedFunctions_realizeWeights_of_prod_eq hact hs hk hm
        (fun i ↦ hpdeg i (mem_univ i)) hprod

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

/-- **Membership in the function space at stride one.** Under the hypotheses of
`ConvolutionSpec.realizedFunctions_realizeWeights_of_stride_eq_one`, the convolution with a
filter `u` of length `k` (which the input length forces to be `compositeLength A`) is realized by
the network if and only if `A.evenFilterCount ≤ projectiveRootCount u`. -/
theorem convolution_mem_realizedFunctions_realizeWeights_iff [DecidableEq K]
    (A : ConvolutionSpec K L) (hL : 0 < L) (hact : ∀ j, A.activation j = id)
    (hs : ∀ i, A.stride i = 1) (hk : ∀ i, 0 < A.filterLength i)
    (hm : 0 < A.width (Fin.last L)) {k : ℕ}
    (h : A.width 0 = (∏ i, A.stride i) * (A.width (Fin.last L) - 1) + k) (u : Fin k → K) :
    convolution h u ∈ realizedFunctions A.realizeWeights ↔
      A.evenFilterCount ≤ projectiveRootCount u := by
  obtain rfl : k = A.compositeLength :=
    Nat.add_left_cancel (h.symm.trans (A.width_zero_eq_compositeLength hk hm))
  rw [A.realizedFunctions_realizeWeights_of_stride_eq_one hL hact hs hk hm]
  -- Since the output is nonempty, a convolution determines its filter.
  exact ⟨fun ⟨u', hu', hC⟩ ↦ convolution_injective h hm hu' ▸ hC, fun hC ↦ ⟨u, rfl, hC⟩⟩

/-- **Networks with exactly two even filter lengths.** Under the hypotheses of
`ConvolutionSpec.realizedFunctions_realizeWeights_of_stride_eq_one`, if exactly two filter lengths
are even, the network realizes the convolution with a filter `u` if and only if the form of `u`
has a root on the projective line: the convolutions it misses are those whose (nonzero) filter has
no root on `ℙ¹(K)`. For filter lengths `(4, 2)` and `(3, 2, 2)`, of end-to-end filter length `5`,
this is Kohn–Merkh–Montúfar–Trager, Example 4.3: the network realizes the quartic forms with two
or four real roots, and misses those with none. -/
theorem convolution_mem_realizedFunctions_realizeWeights_iff_projectiveRootCount_ne_zero
    [DecidableEq K] (A : ConvolutionSpec K L) (hact : ∀ j, A.activation j = id)
    (hs : ∀ i, A.stride i = 1) (hk : ∀ i, 0 < A.filterLength i)
    (hm : 0 < A.width (Fin.last L)) (he : A.evenFilterCount = 2) {k : ℕ}
    (h : A.width 0 = (∏ i, A.stride i) * (A.width (Fin.last L) - 1) + k) (u : Fin k → K) :
    convolution h u ∈ realizedFunctions A.realizeWeights ↔ projectiveRootCount u ≠ 0 := by
  -- Two even filter lengths need at least one layer.
  have hL : 0 < L := Nat.pos_of_ne_zero fun hL ↦ by subst hL; simp at he
  rw [A.convolution_mem_realizedFunctions_realizeWeights_iff hL hact hs hk hm h, he]
  obtain rfl : k = A.compositeLength :=
    Nat.add_left_cancel (h.symm.trans (A.width_zero_eq_compositeLength hk hm))
  -- Both `projectiveRootCount u` and `2` have the parity of `compositeLength A - 1`.
  have hA := A.even_compositeLength_sub_one_sub_evenFilterCount (fun i ↦ hs i ▸ odd_one) hk
  have hA' := A.evenFilterCount_le_compositeLength_sub_one (fun i ↦ hs i ▸ one_pos) hk
  have hu := even_sub_projectiveRootCount u
  have hu' := projectiveRootCount_le u
  rw [he] at hA hA'
  rw [Nat.even_iff] at hA hu
  omega

/-- **The realized filters at stride one depend only on the number of even filter lengths.**
Let `A` and `B` be networks satisfying the hypotheses of
`ConvolutionSpec.realizedFunctions_realizeWeights_of_stride_eq_one`, whose input and output
lengths both fit convolutions of filter length `k`. Then `A` and `B` realize the convolutions with
the same filters of length `k` if and only if they have equally many layers of even filter
length. When the two networks also have the same input and output lengths, this is equality of
their function spaces. -/
theorem evenFilterCount_eq_iff_forall_convolution_mem_iff {L' : ℕ}
    (A : ConvolutionSpec K L) (B : ConvolutionSpec K L') (hAL : 0 < L) (hBL : 0 < L')
    (hAact : ∀ j, A.activation j = id) (hBact : ∀ j, B.activation j = id)
    (hAs : ∀ i, A.stride i = 1) (hBs : ∀ i, B.stride i = 1)
    (hAk : ∀ i, 0 < A.filterLength i) (hBk : ∀ i, 0 < B.filterLength i)
    (hAm : 0 < A.width (Fin.last L)) (hBm : 0 < B.width (Fin.last L')) {k : ℕ}
    (hA : A.width 0 = (∏ i, A.stride i) * (A.width (Fin.last L) - 1) + k)
    (hB : B.width 0 = (∏ i, B.stride i) * (B.width (Fin.last L') - 1) + k) :
    A.evenFilterCount = B.evenFilterCount ↔
      ∀ u : Fin k → K, convolution hA u ∈ realizedFunctions A.realizeWeights ↔
        convolution hB u ∈ realizedFunctions B.realizeWeights := by
  classical
  simp only [A.convolution_mem_realizedFunctions_realizeWeights_iff hAL hAact hAs hAk hAm hA,
    B.convolution_mem_realizedFunctions_realizeWeights_iff hBL hBact hBs hBk hBm hB]
  refine ⟨fun he u ↦ he ▸ Iff.rfl, fun h ↦ ?_⟩
  have hAlen : k = A.compositeLength :=
    Nat.add_left_cancel (hA.symm.trans (A.width_zero_eq_compositeLength hAk hAm))
  have hBlen : k = B.compositeLength :=
    Nat.add_left_cancel (hB.symm.trans (B.width_zero_eq_compositeLength hBk hBm))
  -- A filter with exactly `e` projective roots, for `e` the even count of either network,
  -- separates the two sets of realized filters unless the counts agree.
  have key (e : ℕ) (he : e ≤ k - 1) (heven : Even (k - 1 - e)) (e' : ℕ)
      (h : ∀ u : Fin k → K, e ≤ projectiveRootCount u → e' ≤ projectiveRootCount u) : e' ≤ e := by
    obtain ⟨u, hu⟩ := (Set.ext_iff.mp (range_projectiveRootCount (K := K)) e).mpr ⟨he, heven⟩
    exact hu ▸ h u hu.ge
  refine le_antisymm (key _ ?_ ?_ _ fun u ↦ (h u).mpr) (key _ ?_ ?_ _ fun u ↦ (h u).mp)
  · exact hBlen ▸ B.evenFilterCount_le_compositeLength_sub_one (fun i ↦ hBs i ▸ one_pos) hBk
  · exact hBlen ▸ B.even_compositeLength_sub_one_sub_evenFilterCount (fun i ↦ hBs i ▸ odd_one) hBk
  · exact hAlen ▸ A.evenFilterCount_le_compositeLength_sub_one (fun i ↦ hAs i ▸ one_pos) hAk
  · exact hAlen ▸ A.even_compositeLength_sub_one_sub_evenFilterCount (fun i ↦ hAs i ▸ odd_one) hAk

/-- **Filter lengths `(4, 2)` and `(3, 2, 2)` realize the same filters**
(Kohn–Merkh–Montúfar–Trager, Example 4.3). Over a real closed field, two bias-free networks with
identity hidden activations, all strides `1`, nonempty outputs and filter lengths `(4, 2)` and
`(3, 2, 2)`, whose input and output lengths both fit convolutions of filter length `k`, realize the
convolutions with the same filters `u` (so, when their input and output lengths agree, they have
the same function space): by
`convolution_mem_realizedFunctions_realizeWeights_iff_projectiveRootCount_ne_zero`, those whose
quartic form has a root on the projective line. -/
theorem convolution_mem_realizedFunctions_realizeWeights_four_two_iff_three_two_two
    (A : ConvolutionSpec K 2) (B : ConvolutionSpec K 3)
    (hAk : A.filterLength = ![4, 2]) (hBk : B.filterLength = ![3, 2, 2])
    (hAact : ∀ j, A.activation j = id) (hBact : ∀ j, B.activation j = id)
    (hAs : ∀ i, A.stride i = 1) (hBs : ∀ i, B.stride i = 1)
    (hAm : 0 < A.width (Fin.last 2)) (hBm : 0 < B.width (Fin.last 3)) {k : ℕ}
    (hA : A.width 0 = (∏ i, A.stride i) * (A.width (Fin.last 2) - 1) + k)
    (hB : B.width 0 = (∏ i, B.stride i) * (B.width (Fin.last 3) - 1) + k) (u : Fin k → K) :
    convolution hA u ∈ realizedFunctions A.realizeWeights ↔
      convolution hB u ∈ realizedFunctions B.realizeWeights := by
  refine (A.evenFilterCount_eq_iff_forall_convolution_mem_iff B two_pos three_pos hAact hBact
    hAs hBs (fun i ↦ ?_) (fun i ↦ ?_) hAm hBm hA hB).mp ?_ u
  · fin_cases i <;> simp [hAk]
  · fin_cases i <;> simp [hBk]
  · rw [evenFilterCount_def, evenFilterCount_def, hAk, hBk]
    decide

end ConvolutionSpec

end TauCeti.Neuromanifold
