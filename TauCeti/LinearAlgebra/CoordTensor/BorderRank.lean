/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import TauCeti.LinearAlgebra.CoordTensor.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Approximate decompositions and border rank

An approximate decomposition of a coordinate tensor `t` replaces the factor matrices of a
decomposition by matrices with entries in the polynomial ring `F[X]`, the variable `X` playing the
role of a small parameter `ε`. It has degree `h` and `r` terms when the sum of the `r` products of
the columns, `∑ i, ∏ p, A p (x p) i`, is `Xʰ t x` up to higher powers of `X` at every index `x`:
its coefficient at `Xʰ` is `t x` and its coefficients at the lower powers vanish. The border rank
of `t` is the least number of terms of an approximate decomposition of some degree. This is the
polynomial definition of Bini, Capovani, Lotti and Romani, valid over every commutative semiring,
so over every field whatever its characteristic or size; the definition by Zariski closure is not
used.

Approximate decompositions behave like decompositions. One of degree `0` is the same thing as a
decomposition, by the constant coefficients. Restriction keeps the degree and the number of terms.
For the direct sum the numbers of terms add, and for the Kronecker product the degrees add and the
numbers of terms multiply. With at least one party, the degree and the number of terms may be
raised. Consequently the border rank is at most the tensor rank and is monotone under restriction,
and, with at least one party, it is subadditive and submultiplicative.
With at least one party, the degree-zero case also bounds the tensor rank of a finite direct
sum by the sum of the tensor ranks, and that of a Kronecker product by the product of the tensor
ranks.

Conversely, an approximate decomposition bounds the tensor rank, by interpolation: the coefficient
at `X ^ h` of a product of one polynomial for each of `n` parties is a sum of products of their
coefficients, one for each way of writing `h` as a sum of `n` degrees, and there are
`Nat.multichoose n h` of these. So an approximate decomposition of degree `h` with `r` terms gives
a decomposition with `Nat.multichoose n h * r` terms, and for three parties the tensor rank is at
most `C(h + 2, 2) r`. Only the coefficients up to `X ^ h` enter, so no evaluation point is needed
and the bound holds over every commutative semiring.

A flattening groups the parties into two sets to read the tensor as a matrix. With at least
one party, every square submatrix larger than the border rank has equal sums of even and odd
permutation terms. Factoring out the common power of `X` from the polynomial entries lets us
compare the two sums at constant degree over any commutative semiring.

With no party a tensor is a scalar, and subadditivity and submultiplicativity need a party: over
`ℚ` the scalar `1/2` has no approximate decomposition, so its border rank is the junk value `0`,
while `1/2 + 1/2 = 1` has border rank `1`.

## Main definitions

* `TauCeti.CoordTensor.HasBorderDecomposition`: `t.HasBorderDecomposition h r` says that `t` has
  an approximate decomposition of degree `h` with `r` terms.
* `TauCeti.CoordTensor.borderRank`: the border rank.

## Main results

* `TauCeti.CoordTensor.hasBorderDecomposition_zero_iff`: an approximate decomposition of degree
  `0` is a decomposition.
* `TauCeti.CoordTensor.HasBorderDecomposition.mono_degree`,
  `TauCeti.CoordTensor.HasBorderDecomposition.mono_terms`: with at least one party, the degree and
  the number of terms may be raised.
* `TauCeti.CoordTensor.HasBorderDecomposition.of_restrictLE`: restriction keeps the degree and the
  number of terms.
* `TauCeti.CoordTensor.HasBorderDecomposition.add`,
  `TauCeti.CoordTensor.HasBorderDecomposition.add_max`,
  `TauCeti.CoordTensor.HasBorderDecomposition.mul`,
  `TauCeti.CoordTensor.HasBorderDecomposition.npowRec`: approximate decompositions of the direct
  sum, of the Kronecker product and of powers.
* `TauCeti.CoordTensor.HasBorderDecomposition.borderRank_le`,
  `TauCeti.CoordTensor.borderRank_le_iff`: an approximate decomposition with `r` terms bounds the
  border rank by `r`, and with at least one party `borderRank t ≤ r` exactly when `t` has one of
  some degree.
* `TauCeti.CoordTensor.borderRank_le_tensorRank`,
  `TauCeti.CoordTensor.borderRank_le_of_restrictLE`, `TauCeti.CoordTensor.borderRank_add_le`,
  `TauCeti.CoordTensor.borderRank_mul_le`: the border rank is at most the tensor rank, monotone
  under restriction, and, with at least one party, subadditive and submultiplicative.
* `TauCeti.CoordTensor.HasBorderDecomposition.map`, `TauCeti.CoordTensor.borderRank_map_le`: a ring
  homomorphism applied to the coordinates preserves approximate decompositions, and with at least
  one party does not increase the border rank.
* `TauCeti.CoordTensor.tensorRank_add_le`, `List.tensorRank_sum_le`: with at least one party,
  tensor rank is subadditive for binary and finite direct sums.
* `TauCeti.CoordTensor.tensorRank_sum_replicate_le`,
  `TauCeti.CoordTensor.tensorRank_le_tensorRank_sum_replicate`: with at least one party, the direct
  sum of `f` copies of `t` has tensor rank at most `f` times that of `t`, and, for `f ≠ 0`, at
  least that of `t`.
* `TauCeti.CoordTensor.tensorRank_mul_le`: with at least one party, tensor rank is
  submultiplicative.
* `TauCeti.CoordTensor.HasBorderDecomposition.hasDecomposition_multichoose_mul`,
  `TauCeti.CoordTensor.HasBorderDecomposition.tensorRank_le_multichoose_mul`: an approximate
  decomposition of degree `h` with `r` terms gives a decomposition with
  `Nat.multichoose n h * r` terms, `n` the number of parties.
* `TauCeti.CoordTensor.HasBorderDecomposition.tensorRank_le_choose_mul`: for three parties, the
  tensor rank is at most `C(h + 2, 2) r`.
* `TauCeti.CoordTensor.card_le_borderRank_of_detp_ne`: with at least one party, a square
  submatrix of a flattening with unequal even and odd permutation sums has size at most
  the border rank.
* `TauCeti.CoordTensor.card_le_borderRank_of_det_ne_zero`: over a commutative ring with at
  least one party, the size of any nonzero flattening minor bounds the border rank from below.
* `TauCeti.CoordTensor.borderRank_unaryCast`, `TauCeti.CoordTensor.tensorRank_unaryCast`,
  `TauCeti.CoordTensor.unaryCast_restrictLE_unaryCast_iff`: with at least two parties over a
  nontrivial commutative semiring, `Nat.unaryCast n` has border rank and tensor rank `n`, since
  its flattening at one party has the identity matrix of size `n` as a submatrix, and restriction
  orders the unit tensors as `ℕ`. With one party this fails: the vector `(1, 1)` is the image of
  `(1)` under a `2 × 1` matrix.

## References

* D. Bini, M. Capovani, F. Romani and G. Lotti, *O(n^2.7799) complexity for n × n approximate
  matrix multiplication*, Inform. Process. Lett. 8 (1979), 234–235.
* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5 (2013),
  Definition 6.1, Remark 6.2, Theorem 6.3 and Lemma 6.4.
  See also Lemma 7.1(2) for the independent slices argument over a field.
-/

public section

open Matrix Polynomial

namespace TauCeti

namespace CoordTensor

variable {F ι : Type*} [CommSemiring F] [Fintype ι]

/-- `t.HasBorderDecomposition h r`: `t` has an approximate decomposition of degree `h` with `r`
terms, that is, there are factor matrices `A p` with entries in `F[X]` and `r` columns such that,
for every index `x`, the polynomial `∑ i, ∏ p, A p (x p) i` has coefficient `t x` at `X ^ h` and
coefficient `0` at every lower power of `X`. -/
def HasBorderDecomposition (t : CoordTensor F ι) (h r : ℕ) : Prop :=
  ∃ A : ∀ p, Matrix (Fin (t.dim p)) (Fin r) F[X], ∀ x,
    (∑ i, ∏ p, A p (x p) i).coeff h = t.coeff x ∧ ∀ j < h, (∑ i, ∏ p, A p (x p) i).coeff j = 0

/-- Having an approximate decomposition of degree `h` with `r` terms, unfolded. -/
theorem hasBorderDecomposition_iff {t : CoordTensor F ι} {h r : ℕ} :
    t.HasBorderDecomposition h r ↔
      ∃ A : ∀ p, Matrix (Fin (t.dim p)) (Fin r) F[X], ∀ x,
        (∑ i, ∏ p, A p (x p) i).coeff h = t.coeff x ∧
          ∀ j < h, (∑ i, ∏ p, A p (x p) i).coeff j = 0 :=
  Iff.rfl

/-- An approximate decomposition whose terms are indexed by a finite type `κ` is one with
`Fintype.card κ` terms. -/
theorem hasBorderDecomposition_card {κ : Type*} [Fintype κ] {t : CoordTensor F ι} {h : ℕ}
    (A : ∀ p, Matrix (Fin (t.dim p)) κ F[X])
    (hA : ∀ x, (∑ i, ∏ p, A p (x p) i).coeff h = t.coeff x ∧
      ∀ j < h, (∑ i, ∏ p, A p (x p) i).coeff j = 0) :
    t.HasBorderDecomposition h (Fintype.card κ) := by
  refine ⟨fun p x i => A p x ((Fintype.equivFin κ).symm i), fun x => ?_⟩
  rw [Equiv.sum_comp (Fintype.equivFin κ).symm fun i => ∏ p, A p (x p) i]
  exact hA x

/-- An approximate decomposition of degree `0` with `r` terms is the same thing as a
decomposition with `r` terms. -/
@[simp]
theorem hasBorderDecomposition_zero_iff {t : CoordTensor F ι} {r : ℕ} :
    t.HasBorderDecomposition 0 r ↔ t.HasDecomposition r := by
  constructor
  · -- The constant coefficients of the factor matrices form a decomposition.
    rintro ⟨A, hA⟩
    refine hasDecomposition_iff.2 ⟨fun p x i => (A p x i).coeff 0, funext fun x => ?_⟩
    rw [← (hA x).1]
    simp only [← constantCoeff_apply, map_sum, map_prod]
  · -- A decomposition, read with constant polynomials, has degree `0`.
    intro ht
    obtain ⟨A, hA⟩ := hasDecomposition_iff.1 ht
    refine ⟨fun p x i => C (A p x i), fun x => ⟨?_, fun j hj => absurd hj j.not_lt_zero⟩⟩
    rw [hA]
    simp only [← map_prod, ← map_sum, coeff_C_zero]

/-- A ring homomorphism carries an approximate decomposition of `t` to one of `t.map f` of the same
degree and with the same number of terms. -/
theorem HasBorderDecomposition.map {G : Type*} [CommSemiring G] {t : CoordTensor F ι} {h r : ℕ}
    (ht : t.HasBorderDecomposition h r) (f : F →+* G) : (t.map f).HasBorderDecomposition h r := by
  obtain ⟨A, hA⟩ := ht
  refine ⟨fun p => (A p).map (mapRingHom f), fun x => ?_⟩
  simp only [Matrix.map_apply, ← map_prod, ← map_sum]
  simp only [coe_mapRingHom, Polynomial.coeff_map, CoordTensor.coeff_map]
  exact ⟨congrArg f (hA x).1, fun j hj => by rw [(hA x).2 j hj, map_zero]⟩

/-- With at least one party, an approximate decomposition of degree `h` is also one of every
degree `h' ≥ h`, with the same number of terms. -/
theorem HasBorderDecomposition.mono_degree [Nonempty ι] {t : CoordTensor F ι} {h h' r : ℕ}
    (ht : t.HasBorderDecomposition h r) (hh : h ≤ h') : t.HasBorderDecomposition h' r := by
  classical
  obtain ⟨A, hA⟩ := ht
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  -- Multiply the factor matrix of the party `p₀` by `X ^ (h' - h)`.
  refine ⟨fun p x i => (if p = p₀ then X ^ (h' - h) else 1) * A p x i, fun x => ?_⟩
  have hX : ∑ i, ∏ p, (if p = p₀ then X ^ (h' - h) else 1) * A p (x p) i =
      X ^ (h' - h) * ∑ i, ∏ p, A p (x p) i := by
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      Finset.mul_sum]
  simp only [hX, coeff_X_pow_mul']
  refine ⟨by rw [ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hh, (hA x).1], fun j hj => ?_⟩
  split_ifs with hk
  · exact (hA x).2 _ (by omega)
  · rfl

/-- With at least one party, an approximate decomposition with `r` terms is also one with every
`r' ≥ r` terms, of the same degree. -/
theorem HasBorderDecomposition.mono_terms [Nonempty ι] {t : CoordTensor F ι} {h r r' : ℕ}
    (ht : t.HasBorderDecomposition h r) (hr : r ≤ r') : t.HasBorderDecomposition h r' := by
  obtain ⟨A, hA⟩ := ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  -- Add `k` zero columns; with a party, each contributes the product `0`.
  refine ⟨fun p x => Fin.append (A p x) 0, fun x => ?_⟩
  rw [Fin.sum_prod_append_zero fun p => A p (x p)]
  exact hA x

/-- Restriction keeps approximate decompositions: if `s` is a restriction of `t`, an approximate
decomposition of `t` gives one of `s` of the same degree and with the same number of terms. -/
theorem HasBorderDecomposition.of_restrictLE [DecidableEq ι] {s t : CoordTensor F ι} {h r : ℕ}
    (hst : s.restrictLE t) (ht : t.HasBorderDecomposition h r) : s.HasBorderDecomposition h r := by
  obtain ⟨B, hB⟩ := restrictLE_iff.1 hst
  obtain ⟨A, hA⟩ := ht
  -- The factor matrices of `s` are the products of the `B p`, read in `F[X]`, with the `A p`.
  refine ⟨fun p => (B p).map C * A p, fun x => ?_⟩
  -- The polynomials of `s` are the image of those of `t` under the Kronecker product of the `B p`.
  have hpoly : ∑ i, ∏ p, ((B p).map C * A p) (x p) i =
      ∑ y : ∀ p, Fin (t.dim p), C (∏ p, B p (x p) (y p)) * ∑ i, ∏ p, A p (y p) i := by
    simp only [Matrix.mul_apply, Matrix.map_apply, Fintype.prod_sum, map_prod, Finset.mul_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.sum_comm
  refine ⟨?_, fun j hj => ?_⟩ <;> rw [hpoly, finsetSum_coeff] <;> simp only [coeff_C_mul]
  · simp only [(hA _).1, hB, mulVec, dotProduct, kroneckerPi_apply]
  · simp only [(hA _).2 j hj, mul_zero, Finset.sum_const_zero]

/-- Approximate decompositions of `s` and `t` of the same degree `h`, with `r` and `r'` terms,
give one of the direct sum `s + t` of degree `h` with `r + r'` terms. -/
theorem HasBorderDecomposition.add {s t : CoordTensor F ι} {h r r' : ℕ}
    (hs : s.HasBorderDecomposition h r) (ht : t.HasBorderDecomposition h r') :
    (s + t).HasBorderDecomposition h (r + r') := by
  obtain ⟨A, hA⟩ := hs
  obtain ⟨A', hA'⟩ := ht
  -- The factor matrices of `s` fill the first `r` columns at the indices of `s`, those of `t` the
  -- last `r'` columns at the indices of `t`, and the other entries are `0`.
  let B (p : ι) : Matrix (Fin ((s + t).dim p)) (Fin (r + r')) F[X] :=
    Fin.append (fun x => Fin.append (A p x) 0) (fun y => Fin.append 0 (A' p y))
  -- The entries of `B p` in the columns of `s` and in the columns of `t`.
  have hBl (p : ι) (y : Fin (s.dim p + t.dim p)) (i : Fin r) :
      B p y (Fin.castAdd r' i) = if hy : (y : ℕ) < s.dim p then A p ⟨y, hy⟩ i else 0 := by
    induction y using Fin.addCases <;> simp [B]
  have hBr (p : ι) (y : Fin (s.dim p + t.dim p)) (i : Fin r') :
      B p y (Fin.natAdd r i) = if hy : s.dim p ≤ (y : ℕ) then
        A' p ⟨y - s.dim p, Nat.sub_lt_left_of_lt_add hy y.isLt⟩ i else 0 := by
    induction y using Fin.addCases <;> simp [B]
  -- The polynomial of `s + t` at `x` is that of `s` if `x` lies in `s`, plus that of `t` if `x`
  -- lies in `t`.
  have hpoly (x : ∀ p, Fin ((s + t).dim p)) : ∑ i, ∏ p, B p (x p) i =
      (if hx : ∀ p, (x p : ℕ) < s.dim p then ∑ i, ∏ p, A p ⟨x p, hx p⟩ i else 0) +
        (if hx : ∀ p, s.dim p ≤ (x p : ℕ) then
          ∑ i, ∏ p, A' p ⟨x p - s.dim p, Nat.sub_lt_left_of_lt_add (hx p) (x p).isLt⟩ i
        else 0) := by
    rw [Fin.sum_univ_add]
    congr 1
    · split_ifs with hx
      · simp [hBl, hx]
      · push Not at hx
        obtain ⟨p, hp⟩ := hx
        exact Finset.sum_eq_zero fun i _ =>
          Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hBl, dite_eq_right hp.not_gt])
    · split_ifs with hx
      · simp [hBr, hx]
      · push Not at hx
        obtain ⟨p, hp⟩ := hx
        exact Finset.sum_eq_zero fun i _ =>
          Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hBr, dite_eq_right hp.not_ge])
  refine ⟨B, fun x => ⟨?_, fun j hj => ?_⟩⟩
  · rw [hpoly, coeff_add, Polynomial.coeff_add]
    congr 1 <;> split_ifs
    exacts [(hA _).1, Polynomial.coeff_zero h, (hA' _).1, Polynomial.coeff_zero h]
  · rw [hpoly, Polynomial.coeff_add]
    split_ifs <;> simp only [(hA _).2 j hj, (hA' _).2 j hj, Polynomial.coeff_zero, add_zero]

/-- Approximate decompositions of `s` (degree `h`, `r` terms) and of `t` (degree `h'`, `r'` terms)
give one of the Kronecker product `s * t` of degree `h + h'` with `r * r'` terms. -/
theorem HasBorderDecomposition.mul {s t : CoordTensor F ι} {h h' r r' : ℕ}
    (hs : s.HasBorderDecomposition h r) (ht : t.HasBorderDecomposition h' r') :
    (s * t).HasBorderDecomposition (h + h') (r * r') := by
  obtain ⟨A, hA⟩ := hs
  obtain ⟨A', hA'⟩ := ht
  -- The factor matrices are the Kronecker products of those of `s` and `t`, and the polynomials of
  -- `s * t` are the products of those of `s` and `t`.
  have := hasBorderDecomposition_card (t := s * t) (h := h + h') (κ := Fin r × Fin r')
    (fun p x ii => A p x.divNat ii.1 * A' p x.modNat ii.2) fun x => ?_
  · simpa using this
  have hpoly : ∑ ii : Fin r × Fin r', ∏ p, A p (x p).divNat ii.1 * A' p (x p).modNat ii.2 =
      (∑ i, ∏ p, A p (x p).divNat i) * ∑ i, ∏ p, A' p (x p).modNat i := by
    rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    simp [Finset.prod_mul_distrib]
  -- Factor `X ^ h` and `X ^ h'` out of the polynomials of `s` and `t`.
  obtain ⟨q, hq⟩ := X_pow_dvd_iff.2 (hA fun p => (x p).divNat).2
  obtain ⟨q', hq'⟩ := X_pow_dvd_iff.2 (hA' fun p => (x p).modNat).2
  have h₁ := (hA fun p => (x p).divNat).1
  have h₂ := (hA' fun p => (x p).modNat).1
  rw [hpoly, hq, hq', mul_mul_mul_comm, ← pow_add]
  -- Read off the coefficients of the products with powers of `X`.
  simp only [hq, hq', coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at h₁ h₂ ⊢
  exact ⟨by rw [mul_coeff_zero, h₁, h₂, CoordTensor.coeff_mul], fun j hj => ite_eq_right (by omega)⟩

/-- Raising a tensor to the power `s` turns an approximate decomposition of degree `h` with `r`
terms into one of degree `h * s` with `r ^ s` terms. -/
theorem HasBorderDecomposition.npowRec {t : CoordTensor F ι} {h r : ℕ}
    (ht : t.HasBorderDecomposition h r) (s : ℕ) :
    (npowRec s t).HasBorderDecomposition (h * s) (r ^ s) := by
  classical
  induction s with
  | zero =>
    rw [mul_zero, pow_zero, npowRec.eq_1, hasBorderDecomposition_zero_iff,
      ← restrictLE_unaryCast_iff]
    exact antisymmRel_restrictLE_unaryCast_one.2
  | succ s ih =>
    rw [Nat.mul_succ, pow_succ, npowRec.eq_2]
    exact ih.mul ht

/-- With at least one party, approximate decompositions of `s` (degree `h`, `r` terms) and of `t`
(degree `h'`, `r'` terms) give one of the direct sum `s + t` of degree `max h h'` with `r + r'`
terms. -/
theorem HasBorderDecomposition.add_max [Nonempty ι] {s t : CoordTensor F ι} {h h' r r' : ℕ}
    (hs : s.HasBorderDecomposition h r) (ht : t.HasBorderDecomposition h' r') :
    (s + t).HasBorderDecomposition (max h h') (r + r') :=
  (hs.mono_degree (le_max_left h h')).add (ht.mono_degree (le_max_right h h'))

/-- The border rank: the least `r` for which `t` has an approximate decomposition with `r` terms
of some degree. With no party a tensor is a scalar, and the border rank of a scalar with no
approximate decomposition is the junk value `0`. -/
noncomputable def borderRank (t : CoordTensor F ι) : ℕ :=
  sInf {r | ∃ h, t.HasBorderDecomposition h r}

/-- The border rank is the least `r` for which `t` has an approximate decomposition with `r` terms
of some degree. -/
theorem borderRank_def (t : CoordTensor F ι) :
    t.borderRank = sInf {r | ∃ h, t.HasBorderDecomposition h r} := by
  rw [borderRank]

/-- An approximate decomposition with `r` terms bounds the border rank by `r`. -/
theorem HasBorderDecomposition.borderRank_le {t : CoordTensor F ι} {h r : ℕ}
    (ht : t.HasBorderDecomposition h r) : t.borderRank ≤ r :=
  Nat.sInf_le ⟨h, ht⟩

/-- With at least one party, a decomposition with as many terms as the tensor rank exists, and it
is an approximate decomposition of degree `0`. -/
private theorem hasBorderDecomposition_zero_tensorRank [Nonempty ι] (t : CoordTensor F ι) :
    t.HasBorderDecomposition 0 t.tensorRank :=
  hasBorderDecomposition_zero_iff.2 (tensorRank_le_iff.1 le_rfl)

/-- With at least one party, tensor rank is subadditive for direct sums. -/
theorem tensorRank_add_le [Nonempty ι] (s t : CoordTensor F ι) :
    (s + t).tensorRank ≤ s.tensorRank + t.tensorRank := by
  rw [tensorRank_le_iff, ← hasBorderDecomposition_zero_iff]
  exact (hasBorderDecomposition_zero_tensorRank s).add (hasBorderDecomposition_zero_tensorRank t)

/-- With at least one party, tensor rank is submultiplicative for Kronecker products. -/
theorem tensorRank_mul_le [Nonempty ι] (s t : CoordTensor F ι) :
    (s * t).tensorRank ≤ s.tensorRank * t.tensorRank := by
  rw [tensorRank_le_iff, ← hasBorderDecomposition_zero_iff]
  simpa only [Nat.add_zero] using
    (hasBorderDecomposition_zero_tensorRank s).mul (hasBorderDecomposition_zero_tensorRank t)

/-- With at least one party, the tensor rank of the direct sum of a list of tensors is at most
the sum of their tensor ranks. -/
theorem _root_.List.tensorRank_sum_le [Nonempty ι] (ts : List (CoordTensor F ι)) :
    ts.sum.tensorRank ≤ (ts.map tensorRank).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (t.tensorRank_add_le ts.sum).trans (add_le_add_right ih _)

/-- With at least one party, `f` disjoint copies of `t` have tensor rank at most `f` times that
of `t`. -/
theorem tensorRank_sum_replicate_le [Nonempty ι] (f : ℕ) (t : CoordTensor F ι) :
    (List.replicate f t).sum.tensorRank ≤ f * t.tensorRank := by
  refine (List.tensorRank_sum_le _).trans_eq ?_
  rw [List.map_replicate, List.sum_replicate, smul_eq_mul]

/-- With at least one party, for `f ≠ 0`, the tensor rank of `t` is at most that of `f` disjoint
copies of `t`. -/
theorem tensorRank_le_tensorRank_sum_replicate [Nonempty ι] {f : ℕ} (hf : f ≠ 0)
    (t : CoordTensor F ι) : t.tensorRank ≤ (List.replicate f t).sum.tensorRank := by
  classical
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf
  rw [List.replicate_succ, List.sum_cons]
  exact tensorRank_le_of_restrictLE (restrictLE_self_add _ _)

/-- With at least one party, `borderRank t ≤ r` exactly when `t` has an approximate decomposition
with `r` terms of some degree. -/
theorem borderRank_le_iff [Nonempty ι] {t : CoordTensor F ι} {r : ℕ} :
    t.borderRank ≤ r ↔ ∃ h, t.HasBorderDecomposition h r := by
  refine ⟨fun hr => ?_, fun ⟨_, ht⟩ => ht.borderRank_le⟩
  obtain ⟨h, ht⟩ : ∃ h, t.HasBorderDecomposition h t.borderRank := by
    rw [borderRank_def]
    exact Nat.sInf_mem (s := {r | ∃ h, t.HasBorderDecomposition h r})
      ⟨_, 0, hasBorderDecomposition_zero_tensorRank t⟩
  exact ⟨h, ht.mono_terms hr⟩

/-- With at least one party, a ring homomorphism applied to the coordinates does not increase the
border rank. -/
theorem borderRank_map_le [Nonempty ι] {G : Type*} [CommSemiring G] (t : CoordTensor F ι)
    (f : F →+* G) : (t.map f).borderRank ≤ t.borderRank := by
  obtain ⟨h, ht⟩ := borderRank_le_iff.1 (le_refl t.borderRank)
  exact (ht.map f).borderRank_le

/-- A tensor with an approximate decomposition has a decomposition. With no party, an approximate
decomposition with `r` terms says that the scalar is `r` (degree `0`) or `0` (positive degree). -/
private theorem exists_hasDecomposition_of_hasBorderDecomposition {t : CoordTensor F ι} {h r : ℕ}
    (ht : t.HasBorderDecomposition h r) : ∃ r', t.HasDecomposition r' := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨A, hA⟩ := ht
    obtain _ | h := h
    · exact ⟨r, hasDecomposition_iff.2
        ⟨fun p => isEmptyElim p, funext fun x => by simpa using ((hA x).1).symm⟩⟩
    · exact ⟨0, hasDecomposition_iff.2
        ⟨fun p => isEmptyElim p, funext fun x => by simpa using ((hA x).1).symm⟩⟩
  · exact ⟨_, tensorRank_le_iff.1 le_rfl⟩

/-- The border rank is at most the tensor rank. -/
theorem borderRank_le_tensorRank (t : CoordTensor F ι) : t.borderRank ≤ t.tensorRank := by
  rcases Set.eq_empty_or_nonempty {r | ∃ h, t.HasBorderDecomposition h r} with hB | ⟨_, _, ht⟩
  · rw [borderRank_def, hB, Nat.sInf_empty]
    exact Nat.zero_le _
  · obtain ⟨r, hr⟩ := exists_hasDecomposition_of_hasBorderDecomposition ht
    exact (hasBorderDecomposition_zero_iff.2 hr.hasDecomposition_tensorRank).borderRank_le

/-- The border rank is monotone under restriction. -/
theorem borderRank_le_of_restrictLE [DecidableEq ι] {s t : CoordTensor F ι}
    (hst : s.restrictLE t) : s.borderRank ≤ t.borderRank := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- With no party, `t` is also a restriction of `s`, so both have the same approximate
    -- decompositions.
    have hst' : {r | ∃ h, s.HasBorderDecomposition h r} = {r | ∃ h, t.HasBorderDecomposition h r} :=
      Set.ext fun r => ⟨fun ⟨h, hs⟩ => ⟨h, hs.of_restrictLE hst.symm_of_isEmpty⟩,
        fun ⟨h, ht⟩ => ⟨h, ht.of_restrictLE hst⟩⟩
    rw [borderRank_def, borderRank_def, hst']
  · obtain ⟨h, ht⟩ := (borderRank_le_iff (t := t)).1 le_rfl
    exact (ht.of_restrictLE hst).borderRank_le

/-- With at least one party, the border rank is subadditive. -/
theorem borderRank_add_le [Nonempty ι] (s t : CoordTensor F ι) :
    (s + t).borderRank ≤ s.borderRank + t.borderRank := by
  obtain ⟨h, hs⟩ := borderRank_le_iff.1 (le_refl s.borderRank)
  obtain ⟨h', ht⟩ := borderRank_le_iff.1 (le_refl t.borderRank)
  exact (hs.add_max ht).borderRank_le

/-- With at least one party, the border rank is submultiplicative. -/
theorem borderRank_mul_le [Nonempty ι] (s t : CoordTensor F ι) :
    (s * t).borderRank ≤ s.borderRank * t.borderRank := by
  obtain ⟨h, hs⟩ := borderRank_le_iff.1 (le_refl s.borderRank)
  obtain ⟨h', ht⟩ := borderRank_le_iff.1 (le_refl t.borderRank)
  exact (hs.mul ht).borderRank_le

/-- An approximate decomposition of degree `h` with `r` terms gives a decomposition with
`Nat.multichoose n h * r` terms, where `n` is the number of parties. -/
theorem HasBorderDecomposition.hasDecomposition_multichoose_mul {t : CoordTensor F ι} {h r : ℕ}
    (ht : t.HasBorderDecomposition h r) :
    t.HasDecomposition ((Fintype.card ι).multichoose h * r) := by
  classical
  obtain ⟨A, hA⟩ := ht
  -- One term for each column `i` and each way `l` of writing `h` as a sum of degrees `l p`.
  have hB := hasDecomposition_card (t := t)
    (κ := ↥((Finset.univ : Finset ι).finsuppAntidiag h) × Fin r)
    (fun p x l => (A p x l.2).coeff (l.1.val p)) (funext fun x => ?_)
  · simpa [Finset.card_finsuppAntidiag_nat_eq_multichoose] using hB
  · rw [← (hA x).1, finsetSum_coeff, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_prod]
    exact (Finset.sum_coe_sort _ fun l : ι →₀ ℕ => ∏ p, (A p (x p) i).coeff (l p)).symm

/-- An approximate decomposition of degree `h` with `r` terms bounds the tensor rank by
`Nat.multichoose n h * r`, where `n` is the number of parties. -/
theorem HasBorderDecomposition.tensorRank_le_multichoose_mul {t : CoordTensor F ι} {h r : ℕ}
    (ht : t.HasBorderDecomposition h r) :
    t.tensorRank ≤ (Fintype.card ι).multichoose h * r := by
  rw [tensorRank_def]
  exact Nat.sInf_le ht.hasDecomposition_multichoose_mul

/-- For three parties, an approximate decomposition of degree `h` with `r` terms bounds the tensor
rank by `C(h + 2, 2) r` (Bläser, Lemma 6.4). -/
theorem HasBorderDecomposition.tensorRank_le_choose_mul (hι : Fintype.card ι = 3)
    {t : CoordTensor F ι} {h r : ℕ} (ht : t.HasBorderDecomposition h r) :
    t.tensorRank ≤ (h + 2).choose 2 * r := by
  have := ht.tensorRank_le_multichoose_mul
  rwa [hι, Nat.multichoose_eq, show 3 + h - 1 = h + 2 by omega, Nat.choose_symm_add] at this

/-- With at least one party, if the permutation sums for signs `a` and `b` differ in a square
submatrix of a flattening, its size bounds the border rank from below. The tuples `x i`
select the rows on parties satisfying `s` and the columns on the remaining parties. -/
theorem card_le_borderRank_of_detp_ne {κ : Type*} [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (t : CoordTensor F ι) (s : ι → Prop) [DecidablePred s] (x : κ → ∀ p, Fin (t.dim p))
    {a b : ℤˣ} (hd : (Matrix.of fun i j => t.coeff fun p => if s p then x i p else x j p).detp a ≠
      (Matrix.of fun i j => t.coeff fun p => if s p then x i p else x j p).detp b) :
    Fintype.card κ ≤ t.borderRank := by
  obtain ⟨h, ht⟩ := borderRank_le_iff.mp (le_refl t.borderRank)
  obtain ⟨A, hA⟩ := hasBorderDecomposition_iff.mp ht
  let L := Matrix.of fun i l => ∏ p with s p, A p (x i p) l
  let B := Matrix.of fun l j => ∏ p with ¬s p, A p (x j p) l
  have hLB (i j : κ) :
      ((L * B) i j).coeff h = t.coeff (fun p => if s p then x i p else x j p) ∧
        ∀ d < h, ((L * B) i j).coeff d = 0 := by
    have splitFactor (p : ι) (l : Fin t.borderRank) :
        A p (if s p then x i p else x j p) l =
          if s p then A p (x i p) l else A p (x j p) l :=
      apply_ite (fun z => A p z l) _ _ _
    simpa only [L, B, Matrix.mul_apply, Matrix.of_apply, splitFactor, Finset.prod_ite]
      using hA (fun p => if s p then x i p else x j p)
  -- Remove the common power of X before taking constant coefficients.
  choose q hq using fun i j => X_pow_dvd_iff.mpr (hLB i j).2
  have hQ : L * B = (X : F[X]) ^ h • Matrix.of q := by
    ext i j : 1
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hq]
  have hC : (Matrix.of q).map constantCoeff =
      Matrix.of fun i j => t.coeff fun p => if s p then x i p else x j p := by
    ext i j
    simpa [hq, coeff_X_pow_mul', constantCoeff_apply] using (hLB i j).1
  by_contra! hlt
  have he := detp_mul_eq_of_card_lt L B (by simpa only [Fintype.card_fin] using hlt) a b
  rw [hQ, detp_smul, detp_smul, ← pow_mul] at he
  apply hd
  rw [← hC, detp_map, detp_map, (isRegular_X_pow _).left he]

/-- With at least one party, a nonzero minor of any flattening gives a lower bound on border rank.
The tuples `x i` select rows on parties satisfying `s` and columns on the remaining parties. -/
theorem card_le_borderRank_of_det_ne_zero {R κ : Type*} [CommRing R] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] (t : CoordTensor R ι) (s : ι → Prop) [DecidablePred s]
    (x : κ → ∀ p, Fin (t.dim p))
    (hd : (Matrix.of fun i j => t.coeff fun p => if s p then x i p else x j p).det ≠ 0) :
    Fintype.card κ ≤ t.borderRank := by
  rw [Matrix.det_eq_detp_sub_detp, sub_ne_zero] at hd
  exact t.card_le_borderRank_of_detp_ne s x hd

/-- With at least two parties over a nontrivial commutative semiring, the unit tensor
`Nat.unaryCast n` has border rank `n`. -/
@[simp]
theorem borderRank_unaryCast [Nontrivial F] [Nontrivial ι] (n : ℕ) :
    (Nat.unaryCast n : CoordTensor F ι).borderRank = n := by
  classical
  refine le_antisymm (hasBorderDecomposition_zero_iff.2
    (restrictLE_unaryCast_iff.1 (restrictLE_refl _))).borderRank_le ?_
  -- For the lower bound, the flattening at one party has the identity matrix of size `n` as a
  -- submatrix.
  obtain ⟨p₀, p₁, hp⟩ := exists_pair_ne ι
  let x (i : Fin n) (p : ι) : Fin ((Nat.unaryCast n : CoordTensor F ι).dim p) :=
    Fin.cast (dim_unaryCast n p).symm i
  have hM : (Matrix.of fun i j => (Nat.unaryCast n : CoordTensor F ι).coeff
      fun p => if p = p₀ then x i p else x j p) = 1 := by
    ext i j
    have key (k : Fin n) :
        (∀ p, (((if p = p₀ then x i p else x j p) : Fin _) : ℕ) = k) ↔ i = j ∧ k = i := by
      refine ⟨fun h => ?_, fun ⟨hij, hki⟩ p => by split_ifs <;> simp [x, hij, hki]⟩
      have h₀ := h p₀
      have h₁ := h p₁
      simp only [↓reduceIte, hp.symm, x, Fin.val_cast] at h₀ h₁
      exact ⟨Fin.ext (h₀.trans h₁.symm), Fin.ext h₀.symm⟩
    rw [Matrix.of_apply, coeff_unaryCast, Matrix.one_apply]
    simp only [Fintype.prod_boole, key, ite_and]
    split_ifs <;> simp
  have := card_le_borderRank_of_detp_ne (Nat.unaryCast n : CoordTensor F ι) (· = p₀) x
    (a := 1) (b := -1) (by rw [hM, detp_one_one, detp_neg_one_one]; exact one_ne_zero)
  simpa using this

/-- With at least two parties over a nontrivial commutative semiring, the unit tensor
`Nat.unaryCast n` has tensor rank `n`. -/
@[simp]
theorem tensorRank_unaryCast [Nontrivial F] [Nontrivial ι] (n : ℕ) :
    (Nat.unaryCast n : CoordTensor F ι).tensorRank = n := by
  classical
  refine le_antisymm ?_ ?_
  · rw [tensorRank_def]
    exact Nat.sInf_le (restrictLE_unaryCast_iff.1 (restrictLE_refl _))
  · simpa only [borderRank_unaryCast] using
      borderRank_le_tensorRank (Nat.unaryCast n : CoordTensor F ι)

/-- With at least two parties over a nontrivial commutative semiring, restriction orders the unit
tensors as `ℕ`: `Nat.unaryCast m` is a restriction of `Nat.unaryCast n` exactly when `m ≤ n`. -/
@[simp]
theorem unaryCast_restrictLE_unaryCast_iff [DecidableEq ι] [Nontrivial F] [Nontrivial ι]
    {m n : ℕ} :
    (Nat.unaryCast m : CoordTensor F ι).restrictLE (Nat.unaryCast n) ↔ m ≤ n := by
  refine ⟨fun h => ?_, fun h => restrictLE_unaryCast_iff.2 (tensorRank_le_iff.1 ?_)⟩
  · simpa only [tensorRank_unaryCast] using tensorRank_le_of_restrictLE h
  · rwa [tensorRank_unaryCast]

end CoordTensor

end TauCeti
