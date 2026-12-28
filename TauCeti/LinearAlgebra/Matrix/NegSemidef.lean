/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Span.Primitive

/-!
# Negative semidefiniteness from a positive null vector

Let `A` be a square matrix over a linearly ordered commutative ring whose off-diagonal entries
are nonnegative, and suppose that `A` kills a vector `m` with strictly positive entries on both
sides (for a symmetric matrix, `A m = 0` suffices). Then the quadratic form of `A` is negative
semidefinite, and when the positive-entry graph of `A` is connected it vanishes exactly on the
vectors `x` proportional to `m`, that is, with `mⱼ xᵢ = mᵢ xⱼ` for all `i` and `j`
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)).

The intersection matrix of the special fibre of a regular model of a curve over a discrete
valuation ring has this shape, with `m` the vector of multiplicities of the components. The
statement is the source of the negative definiteness of the intersection form on vectors
supported on a proper subset of the components, which drives the classification of
configurations of components.

The proof is the first proof of the Stacks Project: for `x = (mᵢ yᵢ)ᵢ`, the relations
`A m = 0` and `mᵀ A = 0` turn the quadratic form into
`2 xᵀ A x = -∑ᵢⱼ aᵢⱼ mᵢ mⱼ (yᵢ - yⱼ)²`, in which every term with `i ≠ j` is nonnegative and
every term with `i = j` vanishes. Over a ring, an arbitrary vector `x` is not of this form, but
its multiple by `∏ₖ mₖ` is.

Over a noncommutative ring the criterion can fail for coefficients that are not central (see the
section on integer coefficients), and the identity above produces `xᵀ A x + xᵀ Aᵀ x` instead of
`2 xᵀ A x`. For an integer matrix `A` killing a positive integer vector `m` on both sides, such as
the intersection matrix of a special fibre, the criterion nevertheless holds over every ring,
commutative or not, by a different argument, which builds the vector up from its smallest entries.
Negative semidefiniteness holds over every ring with a linear order making it an ordered ring
(`IsOrderedRing`), and the characterization of the isotropic vectors over every such ring that is
moreover a strict ordered ring (`IsStrictOrderedRing`).

## Main results

* `Matrix.two_mul_dotProduct_mulVec_eq_neg_sum`: the identity above.
* `Matrix.dotProduct_mulVec_nonpos_of_mulVec_eq_zero`: the quadratic form is negative
  semidefinite.
* `Matrix.dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero`: under connectedness, its isotropic
  vectors are exactly the vectors proportional to `m`.
* `Matrix.dotProduct_mulVec_neg_of_mulVec_eq_zero`: under connectedness, the quadratic form is
  negative at every nonzero vector vanishing at some index.
* `Matrix.mulVec_eq_zero_iff_of_mulVec_eq_zero`: under the same hypotheses, so is its kernel.
* `Matrix.dotProduct_map_intCast_mulVec_nonpos_of_mulVec_eq_zero`,
  `Matrix.dotProduct_map_intCast_mulVec_eq_zero_iff_of_mulVec_eq_zero`,
  `Matrix.map_intCast_mulVec_eq_zero_iff_of_mulVec_eq_zero`: the last three results for an integer
  matrix, over a possibly noncommutative ring, linearly ordered as an ordered ring for the first
  and as a strict ordered ring for the other two.
* `Matrix.ker_mulVecLin_eq_span_of_mulVec_eq_zero`: over a linearly ordered field, the kernel of
  `A` is the line spanned by `m`.
-/

public section

namespace Matrix

open Finset

variable {C K : Type*} [Fintype C]

/-- If a matrix `A` over a commutative ring kills a vector `m` on both sides, then its quadratic
form at the vector `m * y = (mᵢ yᵢ)ᵢ` is given by
`2 (m * y)ᵀ A (m * y) = -∑ᵢⱼ aᵢⱼ mᵢ mⱼ (yᵢ - yⱼ)²`. -/
theorem two_mul_dotProduct_mulVec_eq_neg_sum [CommRing K] {A : Matrix C C K} {m : C → K}
    (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (y : C → K) :
    2 * ((m * y) ⬝ᵥ A *ᵥ (m * y)) = -∑ i, ∑ j, A i j * m i * m j * (y i - y j) ^ 2 := by
  have hrow (i : C) : ∑ j, A i j * m j = 0 := by
    simpa [mulVec, dotProduct] using congrFun hAm i
  have hcol (j : C) : ∑ i, m i * A i j = 0 := by
    simpa [vecMul, dotProduct] using congrFun hmA j
  have hterm (i j : C) : A i j * m i * m j * (y i - y j) ^ 2 =
      m i * y i ^ 2 * (A i j * m j) + m j * y j ^ 2 * (m i * A i j) -
        2 * (m i * y i * (A i j * (m j * y j))) := by
    ring
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, hrow]
  rw [sum_comm (f := fun i j ↦ m j * y j ^ 2 * (m i * A i j))]
  simp_rw [← mul_sum, hcol]
  simp [mulVec, dotProduct, mul_sum]

omit [Fintype C] in
/-- The summands of `Matrix.two_mul_dotProduct_mulVec_eq_neg_sum` are nonnegative when the
off-diagonal entries of `A` and the entries of `m` are nonnegative. -/
private lemma mul_sq_sub_nonneg [Ring K] [LinearOrder K] [IsOrderedRing K]
    {A : Matrix C C K} (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
    {m : C → K} (hm : ∀ i, 0 ≤ m i) (y : C → K) (i j : C) :
    0 ≤ A i j * m i * m j * (y i - y j) ^ 2 := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hnonneg i j hij) (hm i)) (hm j)) (sq_nonneg _)

/-- The identity `Matrix.two_mul_dotProduct_mulVec_eq_neg_sum` at an arbitrary vector `x`: if a
matrix `A` over a commutative ring kills `m` on both sides, then `(∏ₖ mₖ) • x = m * y` for some
`y` with `2 (∏ₖ mₖ)² xᵀ A x = -∑ᵢⱼ aᵢⱼ mᵢ mⱼ (yᵢ - yⱼ)²`. -/
private lemma exists_prod_smul_eq_mul_and_two_mul_eq_neg_sum [CommRing K]
    {A : Matrix C C K} {m : C → K} (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    ∃ y, (∏ k, m k) • x = m * y ∧
      2 * ((∏ k, m k) ^ 2 * (x ⬝ᵥ A *ᵥ x)) = -∑ i, ∑ j, A i j * m i * m j * (y i - y j) ^ 2 := by
  classical
  have hy : (∏ k, m k) • x = m * fun i ↦ (∏ k ∈ univ.erase i, m k) * x i :=
    Fintype.prod_smul_eq_smul_prod_erase_smul m x
  have hscale : ((∏ k, m k) • x) ⬝ᵥ A *ᵥ ((∏ k, m k) • x) = (∏ k, m k) ^ 2 * (x ⬝ᵥ A *ᵥ x) := by
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  refine ⟨_, hy, ?_⟩
  rw [← hscale, hy, two_mul_dotProduct_mulVec_eq_neg_sum hAm hmA]

section OrderedCommRing

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The quadratic form of a matrix over a linearly ordered commutative ring with nonnegative
off-diagonal entries is negative semidefinite as soon as the matrix kills a vector with positive
entries on both sides ([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem dotProduct_mulVec_nonpos_of_mulVec_eq_zero {A : Matrix C C K}
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j) {m : C → K} (hm : ∀ i, 0 < m i)
    (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    x ⬝ᵥ A *ᵥ x ≤ 0 := by
  obtain ⟨y, -, h⟩ := exists_prod_smul_eq_mul_and_two_mul_eq_neg_sum hAm hmA x
  have hsum : 0 ≤ ∑ i, ∑ j, A i j * m i * m j * (y i - y j) ^ 2 :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_sq_sub_nonneg hnonneg (fun i ↦ (hm i).le) y i j
  exact nonpos_of_mul_nonpos_left (by linarith) (pow_pos (prod_pos fun k _ ↦ hm k) 2)

/-- Let `A` be a matrix over a linearly ordered commutative ring with nonnegative off-diagonal
entries and connected positive-entry graph, killing a vector `m` with positive entries on both
sides. Then its quadratic form vanishes exactly at the vectors `x` proportional to `m`, that is,
with `mⱼ xᵢ = mᵢ xⱼ` for all `i` and `j`; over a field, these are the multiples of `m`
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero {A : Matrix C C K}
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j)
    {m : C → K} (hm : ∀ i, 0 < m i) (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    x ⬝ᵥ A *ᵥ x = 0 ↔ ∀ i j, m j * x i = m i * x j := by
  classical
  constructor
  · intro hx
    obtain ⟨y, hPx, h⟩ := exists_prod_smul_eq_mul_and_two_mul_eq_neg_sum hAm hmA x
    rw [hx, mul_zero, mul_zero, zero_eq_neg] at h
    -- Every summand vanishes, so the entries of `y` agree along each edge of the graph.
    have hnonneg' := mul_sq_sub_nonneg hnonneg (fun i ↦ (hm i).le) y
    have hzero (i j : C) : A i j * m i * m j * (y i - y j) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg' i j).mp
        ((sum_eq_zero_iff_of_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hnonneg' i j).mp h i
          (mem_univ i)) j (mem_univ j)
    have hedge {i j : C} (hij : i ≠ j ∧ 0 < A i j) : y i = y j := by
      simpa [hij.2.ne', (hm i).ne', (hm j).ne', sub_eq_zero] using hzero i j
    intro i j
    have hyij : y i = y j := by
      induction hconnected i j with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hedge hbc)
    refine mul_left_cancel₀ (prod_pos fun k (_ : k ∈ univ) ↦ hm k).ne' ?_
    have hi := congrFun hPx i
    have hj := congrFun hPx j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at hi hj
    linear_combination m j * hi - m i * hj + m i * m j * hyij
  · intro h
    rcases isEmpty_or_nonempty C with hC | ⟨⟨i₀⟩⟩
    · simp [dotProduct]
    have hscale : (m i₀ • x) ⬝ᵥ A *ᵥ (m i₀ • x) = m i₀ ^ 2 * (x ⬝ᵥ A *ᵥ x) := by
      simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have h₀ : (m i₀ • x) ⬝ᵥ A *ᵥ (m i₀ • x) = 0 := by
      rw [TauCeti.smul_eq_smul_of_forall_mul_eq_mul h, mulVec_smul, hAm, smul_zero,
        dotProduct_zero]
    rw [hscale] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero 2 (hm i₀).ne')

/-- Under the hypotheses of `Matrix.dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero`, the quadratic
form of `A` is negative at every nonzero vector `x` vanishing at some index: the isotropic vectors
are proportional to `m`, which has no zero entry
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem dotProduct_mulVec_neg_of_mulVec_eq_zero {A : Matrix C C K}
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j)
    {m : C → K} (hm : ∀ i, 0 < m i) (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) {x : C → K}
    (hx : x ≠ 0) {i : C} (hi : x i = 0) : x ⬝ᵥ A *ᵥ x < 0 := by
  refine (dotProduct_mulVec_nonpos_of_mulVec_eq_zero hnonneg hm hAm hmA x).lt_of_ne
    fun h ↦ hx (funext fun j ↦ ?_)
  have hji := (dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero hnonneg hconnected hm hAm hmA
    x).mp h j i
  rw [hi, mul_zero, mul_eq_zero] at hji
  exact hji.resolve_left (hm i).ne'

/-- Under the hypotheses of `Matrix.dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero`, the kernel
of `A` consists of the vectors proportional to `m`: `A x = 0` exactly when `mⱼ xᵢ = mᵢ xⱼ` for all
`i` and `j` ([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem mulVec_eq_zero_iff_of_mulVec_eq_zero {A : Matrix C C K}
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j)
    {m : C → K} (hm : ∀ i, 0 < m i) (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    A *ᵥ x = 0 ↔ ∀ i j, m j * x i = m i * x j := by
  refine ⟨fun hx ↦ (dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero hnonneg hconnected hm hAm
    hmA x).mp (by rw [hx, dotProduct_zero]), fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty C with hC | ⟨⟨i₀⟩⟩
  · exact Subsingleton.elim _ _
  have h₀ : m i₀ • (A *ᵥ x) = 0 := by
    rw [← mulVec_smul, TauCeti.smul_eq_smul_of_forall_mul_eq_mul h, mulVec_smul, hAm, smul_zero]
  exact (smul_eq_zero.mp h₀).resolve_left (hm i₀).ne'

end OrderedCommRing

section IntCast

/-! ### Integer coefficients

Over a noncommutative ring, the identity behind the criterion needs the coefficients `aᵢⱼ` and
`mᵢ` to commute with the entries of the vector, and it then produces `xᵀ A x + xᵀ Aᵀ x` rather
than `2 xᵀ A x`. For an integer matrix killing an integer vector on both sides, the criterion
still holds, by an argument that uses the linear order in place of the identity: the vector is
built up from its smallest entries, and each step adds only nonpositive terms. Negative
semidefiniteness needs a linear order making the ring an ordered ring (`IsOrderedRing`), and the
characterization of the isotropic vectors a strict ordered ring (`IsStrictOrderedRing`).

The coefficients cannot be arbitrary. Let `K` be a noncommutative ring with a linear order making
it a strict ordered ring, such as Hilbert's ordered skew field, and let `t > 0` and `x` in `K` not
commute (if `t` and `x` do not commute, neither do `-t` and `x`, so `t` can be taken positive).
The symmetric matrix `!![-t ^ 2, t; t, -1]` kills `(1, t)` on both sides, yet its quadratic form
at `(2 x, x t + t x)` is `(x t - t x) ^ 2`, which is positive: `x t - t x ≠ 0`, and nonzero squares
are positive in a linearly ordered strict ordered ring. So the commutative-ring results above do
not extend to such rings as stated. -/

variable [Ring K]

/-- If an integer matrix `A` kills an integer vector `m` on both sides, then the integers
`aᵢⱼ mᵢ mⱼ` have zero row sums and zero column sums. -/
private lemma sum_mul_mul_eq_zero {A : Matrix C C ℤ} {m : C → ℤ} (hAm : A *ᵥ m = 0)
    (hmA : m ᵥ* A = 0) :
    (∀ i, ∑ j, A i j * m i * m j = 0) ∧ ∀ j, ∑ i, A i j * m i * m j = 0 := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have h : ∑ j, A i j * m j = 0 := by simpa [mulVec, dotProduct] using congrFun hAm i
    simp only [mul_right_comm _ (m i), ← sum_mul, h, zero_mul]
  · have h : ∑ i, m i * A i j = 0 := by simpa [vecMul, dotProduct] using congrFun hmA j
    simp only [mul_comm (A _ j), ← sum_mul, h, zero_mul]

/-- Scaling an arbitrary vector `x` by the integer `∏ₖ mₖ` puts it in the form `(mᵢ yᵢ)ᵢ`, and
the quadratic form of an integer matrix `A` at such a vector is `∑ᵢⱼ aᵢⱼ mᵢ mⱼ yᵢ yⱼ`: the integer
coefficients commute with the entries of `y`, which need not commute with each other. -/
private lemma exists_prod_smul_eq_mul_and_smul_eq_sum (A : Matrix C C ℤ) (m : C → ℤ)
    (x : C → K) :
    ∃ y : C → K, (∏ k, m k) • x = (fun i ↦ (m i : K) * y i) ∧
      (∏ k, m k) ^ 2 • (x ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ x) =
        ∑ i, ∑ j, ((A i j * m i * m j : ℤ) : K) * (y i * y j) := by
  classical
  have hy : (∏ k, m k) • x = fun i ↦ (m i : K) * ((∏ k ∈ univ.erase i, m k : ℤ) * x i) := by
    rw [Fintype.prod_smul_eq_smul_prod_erase_smul m x]
    simp only [zsmul_eq_mul]
  refine ⟨_, hy, ?_⟩
  rw [sq, ← smul_smul, ← dotProduct_smul, ← mulVec_smul, ← smul_dotProduct, hy]
  simp only [dotProduct, mulVec, map_apply, mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [← zsmul_eq_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  ring_nf

/-- A family of integers with zero sum and nonnegative entries away from `i` pairs nonpositively
with every vector `w` whose largest entry is at `i`, and if the pairing vanishes then so does
every term `cⱼ (wⱼ - wᵢ)`. -/
private lemma sum_intCast_mul_nonpos [PartialOrder K] [IsOrderedRing K] {c : C → ℤ} {i : C}
    (hc : ∀ j, j ≠ i → 0 ≤ c j) (hsum : ∑ j, c j = 0) {w : C → K} (hw : ∀ j, w j ≤ w i) :
    ∑ j, (c j : K) * w j ≤ 0 ∧
      (∑ j, (c j : K) * w j = 0 → ∀ j, (c j : K) * (w j - w i) = 0) := by
  have h : ∑ j, (c j : K) * w j = ∑ j, (c j : K) * (w j - w i) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Int.cast_sum, hsum, Int.cast_zero, zero_mul,
      sub_zero]
  have hterm (j : C) : (c j : K) * (w j - w i) ≤ 0 := by
    rcases eq_or_ne j i with rfl | hj
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg (hc j hj)) (sub_nonpos.mpr (hw j))
  rw [h]
  exact ⟨sum_nonpos fun j _ ↦ hterm j, fun h0 j ↦
    (sum_eq_zero_iff_of_nonpos fun j _ ↦ hterm j).mp h0 j (mem_univ j)⟩

/-- The change of the quadratic form with integer coefficients `c` from a vector `z` to a vector
`g`, split into a term with `g - z` on the left and a term with `g - z` on the right. -/
private lemma sum_sum_intCast_mul_mul_eq_add (c : C → C → ℤ) (g z : C → K) :
    ∑ i, ∑ j, (c i j : K) * (g i * g j) = ∑ i, ∑ j, (c i j : K) * (z i * z j) +
      ∑ i, (g i - z i) * ∑ j, (c i j : K) * g j + ∑ j, (∑ i, (c i j : K) * z i) * (g j - z j) := by
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm (f := fun j i ↦ (c i j : K) * z i * (g j - z j)), ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [← zsmul_eq_mul, mul_smul_comm, smul_mul_assoc, ← smul_add]
  congr 1
  noncomm_ring

/-- The quadratic form with integer coefficients that are nonnegative off the diagonal and have
zero row and column sums is nonpositive over every linearly ordered ring, commutative or not. The
vector is built up from its smallest entries: moving the entries not yet in place from one level
up to the next adds only nonpositive terms. -/
private lemma sum_sum_intCast_mul_mul_nonpos [LinearOrder K] [IsOrderedRing K] {c : C → C → ℤ}
    (hc : ∀ i j, i ≠ j → 0 ≤ c i j) (hrow : ∀ i, ∑ j, c i j = 0) (hcol : ∀ j, ∑ i, c i j = 0)
    (y : C → K) : ∑ i, ∑ j, (c i j : K) * (y i * y j) ≤ 0 := by
  classical
  -- The claim for the vector equal to `y` on `s` and to an upper bound `t` of `y` on `s` elsewhere.
  have key (s : Finset C) : ∀ t, (∀ i ∈ s, y i ≤ t) → ∑ i, ∑ j,
      (c i j : K) * ((if i ∈ s then y i else t) * (if j ∈ s then y j else t)) ≤ 0 := by
    induction s using Finset.induction_on_max_value y with
    | empty => exact fun t _ ↦ by simp [← sum_mul, ← Int.cast_sum, hrow]
    | insert a s has hmax ih =>
      intro t ht
      have hta : y a ≤ t := ht a (mem_insert_self a s)
      -- Compare with the vector `z` in which the entries outside `insert a s` sit at level `y a`.
      rw [sum_sum_intCast_mul_mul_eq_add c _ fun i ↦ if i ∈ s then y i else y a]
      refine add_nonpos (add_nonpos (ih (y a) hmax) (sum_nonpos fun i _ ↦ ?_))
        (sum_nonpos fun j _ ↦ ?_)
      · by_cases hi : i ∈ insert a s
        · rcases mem_insert.mp hi with rfl | his <;> simp [*]
        · have his : i ∉ s := fun h ↦ hi (mem_insert_of_mem h)
          simp only [hi, his, ↓reduceIte]
          refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hta)
            (sum_intCast_mul_nonpos (w := fun j ↦ if j ∈ insert a s then y j else t)
              (fun j hj ↦ hc i j hj.symm) (hrow i) fun j ↦ ?_).1
          simp only [hi, ↓reduceIte]
          split_ifs with hj
          exacts [ht j hj, le_rfl]
      · by_cases hj : j ∈ insert a s
        · rcases mem_insert.mp hj with rfl | hjs <;> simp [*]
        · have hjs : j ∉ s := fun h ↦ hj (mem_insert_of_mem h)
          simp only [hj, hjs, ↓reduceIte]
          refine mul_nonpos_of_nonpos_of_nonneg
            (sum_intCast_mul_nonpos (w := fun i ↦ if i ∈ s then y i else y a)
              (fun i hi ↦ hc i j hi) (hcol j) fun i ↦ ?_).1 (sub_nonneg.mpr hta)
          simp only [hjs, ↓reduceIte]
          split_ifs with hi
          exacts [hmax i hi, le_rfl]
  rcases isEmpty_or_nonempty C with hC | hC
  · simp
  · obtain ⟨k, -, hk⟩ := exists_max_image univ y univ_nonempty
    simpa using key univ (y k) hk

/-- In the setting of `sum_sum_intCast_mul_mul_nonpos` over a strict ordered ring, if the positive
coefficients connect all indices, then the quadratic form vanishes only at constant vectors:
lowering the largest entries to the next level shows that their out-neighbours are largest too. -/
private lemma eq_of_sum_sum_intCast_mul_mul_eq_zero [LinearOrder K] [IsStrictOrderedRing K]
    {c : C → C → ℤ} (hc : ∀ i j, i ≠ j → 0 ≤ c i j) (hrow : ∀ i, ∑ j, c i j = 0)
    (hcol : ∀ j, ∑ i, c i j = 0)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < c i j) i j) {y : C → K}
    (hy : ∑ i, ∑ j, (c i j : K) * (y i * y j) = 0) (i j : C) : y i = y j := by
  classical
  obtain ⟨a, -, ha⟩ := exists_max_image univ y ⟨i, mem_univ i⟩
  have ha' (k : C) : y k ≤ y a := ha k (mem_univ k)
  have hstep {k l : C} (hk : y k = y a) (hkl : k ≠ l ∧ 0 < c k l) : y l = y a := by
    by_contra hl
    obtain ⟨b, hb, hbmax⟩ := exists_max_image (univ.filter fun i ↦ y i ≠ y a) y
      ⟨l, by simpa using hl⟩
    have hba : y b < y a := lt_of_le_of_ne (ha' b) (mem_filter.mp hb).2
    -- Compare with the vector `z` in which the largest entries are lowered to the level `y b`.
    have hexp := sum_sum_intCast_mul_mul_eq_add c y fun i ↦ if y i = y a then y b else y i
    have hz := sum_sum_intCast_mul_mul_nonpos hc hrow hcol fun i ↦ if y i = y a then y b else y i
    have h2 (i : C) : (y i - if y i = y a then y b else y i) * ∑ j, (c i j : K) * y j ≤ 0 := by
      split_ifs with hi
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hba.le.trans_eq hi.symm))
          (sum_intCast_mul_nonpos (fun j hj ↦ hc i j hj.symm) (hrow i)
            fun j ↦ (ha' j).trans_eq hi.symm).1
      · simp
    have hzb (i : C) : (if y i = y a then y b else y i) ≤ y b := by
      split_ifs with hi
      exacts [le_rfl, hbmax i (by simpa using hi)]
    have h3 (j : C) : (∑ i, (c i j : K) * if y i = y a then y b else y i) *
        (y j - if y j = y a then y b else y j) ≤ 0 := by
      by_cases hj : y j = y a
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sum_intCast_mul_nonpos (w := fun i ↦ if y i = y a then y b else y i)
            (fun i hi ↦ hc i j hi) (hcol j) fun i ↦ by simpa [hj] using hzb i).1
          (by simpa [hj] using hba.le)
      · simp [hj]
    -- The three parts of the form at `y` are nonpositive and add up to zero, so the middle one
    -- vanishes, and with it the row sum of `c` against `y` at `k`.
    rw [hy] at hexp
    have h2sum := eq_neg_of_add_eq_zero_right ((add_right_comm _ _ _).trans hexp.symm)
    have h2k := (sum_eq_zero_iff_of_nonpos fun i _ ↦ h2 i).mp (le_antisymm
      (sum_nonpos fun i _ ↦ h2 i) (h2sum ▸ neg_nonneg.mpr
        (add_nonpos hz (sum_nonpos fun j _ ↦ h3 j)))) k (mem_univ k)
    simp only [hk, ↓reduceIte, mul_eq_zero, sub_eq_zero] at h2k
    have hR := h2k.resolve_left hba.ne'
    rcases mul_eq_zero.mp ((sum_intCast_mul_nonpos (fun j hj ↦ hc k j hj.symm) (hrow k)
      fun j ↦ (ha' j).trans_eq hk.symm).2 hR l) with h | h
    · exact hkl.2.ne' (Int.cast_eq_zero.mp h)
    · exact hl ((sub_eq_zero.mp h).trans hk)
  have hall (k : C) : y k = y a := by
    induction hconn a k with
    | refl => rfl
    | tail _ hbc ih => exact hstep ih hbc
  rw [hall i, hall j]

/-- The quadratic form of an integer matrix with nonnegative off-diagonal entries is negative
semidefinite over every ring with a linear order making it an ordered ring (`IsOrderedRing`),
commutative or not, as soon as the matrix kills a vector with positive entries on both sides
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem dotProduct_map_intCast_mulVec_nonpos_of_mulVec_eq_zero [LinearOrder K] [IsOrderedRing K]
    {A : Matrix C C ℤ} (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j) {m : C → ℤ} (hm : ∀ i, 0 < m i)
    (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    x ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ x ≤ 0 := by
  obtain ⟨y, -, h⟩ := exists_prod_smul_eq_mul_and_smul_eq_sum A m x
  obtain ⟨hrow, hcol⟩ := sum_mul_mul_eq_zero hAm hmA
  -- The positive integer `(∏ₖ mₖ)²` cancels without strictness of the order.
  have hpos : (0 : ℤ) < (∏ k, m k) ^ 2 := pow_pos (prod_pos fun k _ ↦ hm k) 2
  rw [← smul_nonpos_iff_nonpos_of_pos_left hpos, h]
  exact sum_sum_intCast_mul_mul_nonpos (fun i j hij ↦
    mul_nonneg (mul_nonneg (hnonneg i j hij) (hm i).le) (hm j).le) hrow hcol y

/-- Let `A` be an integer matrix with nonnegative off-diagonal entries and connected
positive-entry graph, killing a vector `m` with positive entries on both sides. Then over every
ring with a linear order making it a strict ordered ring (`IsStrictOrderedRing`), commutative or
not, its quadratic form vanishes exactly at the vectors `x` proportional to `m`, that is, with
`mⱼ xᵢ = mᵢ xⱼ` for all `i` and `j`
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem dotProduct_map_intCast_mulVec_eq_zero_iff_of_mulVec_eq_zero [LinearOrder K]
    [IsStrictOrderedRing K] {A : Matrix C C ℤ} (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j)
    {m : C → ℤ} (hm : ∀ i, 0 < m i) (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    x ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ x = 0 ↔ ∀ i j, (m j : K) * x i = m i * x j := by
  constructor
  · intro hx i j
    obtain ⟨y, hPx, h⟩ := exists_prod_smul_eq_mul_and_smul_eq_sum A m x
    obtain ⟨hrow, hcol⟩ := sum_mul_mul_eq_zero hAm hmA
    rw [hx, smul_zero] at h
    -- The scaled vector has the form `(mᵢ yᵢ)ᵢ` with all `yᵢ` equal.
    have hyij : y i = y j := eq_of_sum_sum_intCast_mul_mul_eq_zero
      (fun i j hij ↦ mul_nonneg (mul_nonneg (hnonneg i j hij) (hm i).le) (hm j).le) hrow hcol
      (fun i j ↦ Relation.ReflTransGen.mono
        (fun k l hkl ↦ ⟨hkl.1, mul_pos (mul_pos hkl.2 (hm k)) (hm l)⟩) _ _ (hconnected i j))
      h.symm i j
    have hi := congrFun hPx i
    have hj := congrFun hPx j
    simp only [Pi.smul_apply, zsmul_eq_mul] at hi hj
    refine mul_left_cancel₀ (Int.cast_ne_zero.mpr (prod_pos fun k (_ : k ∈ univ) ↦ hm k).ne') ?_
    calc ((∏ k, m k : ℤ) : K) * ((m j : K) * x i) = m j * (m i * y i) := by
          rw [(Int.cast_commute _ _).left_comm, hi]
      _ = m i * (m j * y j) := by
          rw [hyij, ← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, mul_comm]
      _ = ((∏ k, m k : ℤ) : K) * ((m i : K) * x j) := by
          rw [(Int.cast_commute (∏ k, m k) (m i : K)).left_comm, hj]
  · intro h
    rcases isEmpty_or_nonempty C with hC | ⟨⟨i₀⟩⟩
    · simp [dotProduct]
    have hx : m i₀ • x = fun j ↦ (m j : K) * x i₀ := funext fun j ↦ by
      simpa [zsmul_eq_mul] using h j i₀
    have h₀ : (m i₀ • x) ⬝ᵥ A.map (Int.cast : ℤ → K) *ᵥ (m i₀ • x) = 0 := by
      rw [hx, map_intCast_mulVec_mul_const, hAm]
      simp [dotProduct]
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, zsmul_eq_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left
      (Int.cast_ne_zero.mpr (mul_ne_zero (hm i₀).ne' (hm i₀).ne'))

/-- Under the hypotheses of `Matrix.dotProduct_map_intCast_mulVec_eq_zero_iff_of_mulVec_eq_zero`,
the kernel of `A` over a ring with a linear order making it a strict ordered ring
(`IsStrictOrderedRing`), commutative or not, consists of the vectors proportional to `m`:
`A x = 0` exactly when `mⱼ xᵢ = mᵢ xⱼ` for all `i` and `j`
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem map_intCast_mulVec_eq_zero_iff_of_mulVec_eq_zero [LinearOrder K]
    [IsStrictOrderedRing K] {A : Matrix C C ℤ} (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j)
    {m : C → ℤ} (hm : ∀ i, 0 < m i) (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) (x : C → K) :
    A.map (Int.cast : ℤ → K) *ᵥ x = 0 ↔ ∀ i j, (m j : K) * x i = m i * x j := by
  refine ⟨fun hx ↦ (dotProduct_map_intCast_mulVec_eq_zero_iff_of_mulVec_eq_zero hnonneg
    hconnected hm hAm hmA x).mp (by rw [hx, dotProduct_zero]), fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty C with hC | ⟨⟨i₀⟩⟩
  · exact Subsingleton.elim _ _
  have hx : m i₀ • x = fun j ↦ (m j : K) * x i₀ := funext fun j ↦ by
    simpa [zsmul_eq_mul] using h j i₀
  -- Scaling by the positive integer `m i₀` turns `x` into a multiple of `m`, which `A` kills.
  have h₀ : m i₀ • (A.map (Int.cast : ℤ → K) *ᵥ x) = 0 := by
    rw [← mulVec_smul, hx, map_intCast_mulVec_mul_const, hAm]
    funext i
    simp
  funext i
  have hi := congrFun h₀ i
  simp only [Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left (Int.cast_ne_zero.mpr (hm i₀).ne')

end IntCast

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Under the hypotheses of `Matrix.mulVec_eq_zero_iff_of_mulVec_eq_zero`, over a linearly ordered
field the kernel of `A` is the line spanned by `m`
([Stacks, Tag 0C5X](https://stacks.math.columbia.edu/tag/0C5X)). -/
theorem ker_mulVecLin_eq_span_of_mulVec_eq_zero {A : Matrix C C K}
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j)
    {m : C → K} (hm : ∀ i, 0 < m i) (hAm : A *ᵥ m = 0) (hmA : m ᵥ* A = 0) :
    LinearMap.ker A.mulVecLin = Submodule.span K {m} := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply,
    mulVec_eq_zero_iff_of_mulVec_eq_zero hnonneg hconnected hm hAm hmA,
    Submodule.mem_span_singleton]
  constructor
  · intro h
    rcases isEmpty_or_nonempty C with hC | ⟨⟨i₀⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    refine ⟨x i₀ / m i₀, funext fun j ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff (hm i₀).ne']
    linear_combination -h j i₀
  · rintro ⟨a, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Field

end Matrix
