/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.OfArray3
public import TauCeti.Logic.Equiv.Fin.ProdFin
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Rectangular matrix multiplication tensors

The matrix multiplication tensor `mmRect F a b c`, written `⟨a, b, c⟩`, is the tensor of the
bilinear map multiplying an `a × b` matrix by a `b × c` matrix. It has three parties, of
dimensions `a * b`, `b * c` and `c * a`; an index of `Fin (u * v)` is read as the pair
`(x.divNat, x.modNat)` of `Fin u × Fin v`, and the coordinate is `1` exactly at the index triples
`((i, j), (j, k), (k, i))`. This is the trilinear form `Tr(XYZ)` of an `a × b`, a `b × c` and a
`c × a` matrix. The third index is `(k, i)` rather than `(i, k)` so that a cyclic permutation of
`a, b, c` is a rotation of the parties: the coordinate of `⟨b, c, a⟩` at `(y, z, x)` is that of
`⟨a, b, c⟩` at `(x, y, z)`.

The tensor rank of `⟨a, b, c⟩` is the least number of multiplications of a bilinear algorithm
for this product of matrices. It is invariant under all six permutations of `a, b, c`: rotating
`a, b, c` rotates the parties, and reversing them is transposing the matrix product,
`(XY)ᵀ = YᵀXᵀ`. Matrix multiplication tensors multiply like the sizes of the matrices: the
Kronecker product `⟨a, b, c⟩ ⊗ ⟨a', b', c'⟩` is equivalent, for restriction, to
`⟨a a', b b', c c'⟩`, since a matrix of size `a a' × b b'` is an `a × b` matrix of blocks of size
`a' × b'`.

Over any commutative semiring, approximate decompositions are preserved by all six permutations
of the sizes and combine under Kronecker products. A degree-`h` approximation with `r` terms
therefore gives one of degree `h * s` with `r ^ s` terms for the sizes `a ^ s`, `b ^ s`, `c ^ s`;
in degree `0`, the tensor rank of `⟨a ^ s, b ^ s, c ^ s⟩` is at most the `s`-th power of that of
`⟨a, b, c⟩`.

The usual algorithm bounds the tensor rank by `a * b * c` over any commutative semiring, and
enlarging the sizes, by padding the matrices with zeros, can only increase it.
Over a nontrivial commutative semiring, identity submatrices in the output and first input
flattenings give lower bounds on border rank. For outer and scalar products these bounds
match the usual algorithm.

## Main definitions

* `TauCeti.CoordTensor.mmRectArray`: the array of coordinates of `⟨a, b, c⟩`.
* `TauCeti.CoordTensor.mmRect`: the rectangular matrix multiplication tensor `⟨a, b, c⟩`.

## Main results

* `TauCeti.CoordTensor.antisymmRel_restrictLE_mmRect_mul`: `⟨a, b, c⟩ ⊗ ⟨a', b', c'⟩` and
  `⟨a a', b b', c c'⟩` are restrictions of each other.
* `TauCeti.CoordTensor.mmRect_one_one_one`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_npowRec_mmRect`: `⟨1, 1, 1⟩` is the unit tensor, and
  the `s`-th power of `⟨a, b, c⟩` is equivalent to `⟨a ^ s, b ^ s, c ^ s⟩`.
* `TauCeti.CoordTensor.one_restrictLE_mmRect`: `⟨a, b, c⟩` contains the unit tensor if no size is
  `0`.
* `TauCeti.CoordTensor.mmRect_rotate_eq`, `TauCeti.CoordTensor.mmRect_reverse_eq`: `⟨b, c, a⟩`
  and `⟨c, b, a⟩` are `⟨a, b, c⟩` with its parties rotated, and with its first two parties
  exchanged and the components of each index exchanged.
* `TauCeti.CoordTensor.tensorRank_mmRect_rotate`, `TauCeti.CoordTensor.tensorRank_mmRect_reverse`:
  `⟨b, c, a⟩` and `⟨c, b, a⟩` have the tensor rank of `⟨a, b, c⟩`.
* `TauCeti.CoordTensor.tensorRank_mmRect_le`: the usual algorithm uses `a * b * c` products.
* `TauCeti.CoordTensor.mmRect_restrictLE_mmRect`, `TauCeti.CoordTensor.tensorRank_mmRect_mono`:
  `⟨a, b, c⟩` is a restriction of `⟨a', b', c'⟩` for larger sizes, so its tensor rank is monotone
  in the sizes.
* `TauCeti.CoordTensor.tensorRank_mmRect_pow_le_pow`: the tensor rank of
  `⟨a ^ k, b ^ k, c ^ k⟩` is at most the `k`-th power of that of `⟨a, b, c⟩`.
* `TauCeti.CoordTensor.HasBorderDecomposition.mmRect_rotate`,
  `TauCeti.CoordTensor.HasBorderDecomposition.mmRect_reverse`,
  `TauCeti.CoordTensor.HasBorderDecomposition.mmRect_mul`,
  `TauCeti.CoordTensor.HasBorderDecomposition.mmRect_pow`: approximate decompositions for
  permuted sizes, products and powers.
* `TauCeti.CoordTensor.mul_le_borderRank_mmRect_of_pos_middle` and
  `TauCeti.CoordTensor.mul_le_borderRank_mmRect_of_pos_right`: over a nontrivial commutative
  semiring, the border rank is at least `a * c` if `0 < b` and at least `a * b` if `0 < c`.
* `TauCeti.CoordTensor.borderRank_mmRect_one_middle`,
  `TauCeti.CoordTensor.borderRank_mmRect_one_left_one_right`: over a nontrivial commutative
  semiring, the border ranks of a `k × n` outer product and a scalar product of length `m`
  are `k * n` and `m`, respectively.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5 (2013),
  Lemma 5.5 and p. 24.
  For products of approximate decompositions and their use in Bini's theorem, see
  Theorems 6.3 and 6.6.
  See also Lemma 7.1 for the outer and scalar products in Schönhage's example.
* D. Bini, *Relations between exact and approximate bilinear algorithms. Applications*,
  Calcolo 17 (1980), 87–97.
* A. Schönhage, *Partial and total matrix multiplication*, SIAM J. Comput. 10 (1981).
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Example 2.21.
-/

public section

namespace TauCeti

namespace CoordTensor

variable (F : Type*) (a b c : ℕ)

section Defs

variable [Zero F] [One F]

/-- The array of coordinates of the matrix multiplication tensor `⟨a, b, c⟩`: `1` at `(x, y, z)`
when `x`, `y`, `z`, read as pairs by `Fin.divNat` and `Fin.modNat`, are `(i, j)`, `(j, k)`,
`(k, i)`, and `0` otherwise. -/
def mmRectArray (x : Fin (a * b)) (y : Fin (b * c)) (z : Fin (c * a)) : F :=
  if x.modNat = y.divNat ∧ y.modNat = z.divNat ∧ z.modNat = x.divNat then 1 else 0

/-- The coordinate of `mmRectArray` at `(x, y, z)`: `1` when `x`, `y`, `z` read as pairs are
`(i, j)`, `(j, k)`, `(k, i)`, and `0` otherwise. -/
theorem mmRectArray_apply (x : Fin (a * b)) (y : Fin (b * c)) (z : Fin (c * a)) :
    mmRectArray F a b c x y z =
      if x.modNat = y.divNat ∧ y.modNat = z.divNat ∧ z.modNat = x.divNat then 1 else 0 := by
  rw [mmRectArray]

/-- The rectangular matrix multiplication tensor `⟨a, b, c⟩`: three parties of dimensions `a * b`,
`b * c` and `c * a`, an index `x` of `Fin (u * v)` standing for the pair
`(x.divNat, x.modNat)`, and coordinate `1` exactly at the index triples
`((i, j), (j, k), (k, i))`, `0` elsewhere. It is the trilinear form `Tr(XYZ)`. The body is
exposed, as that of `ofArray3` is: statements about the coordinates read an index at the party
`0` as an element of `Fin (a * b)`, and so on. -/
@[expose]
def mmRect : CoordTensor F (Fin 3) :=
  ofArray3 F (a * b) (b * c) (c * a) (mmRectArray F a b c)

/-- `⟨a, b, c⟩` is the three-party tensor of its array of coordinates. -/
theorem mmRect_eq_ofArray3 :
    mmRect F a b c = ofArray3 F (a * b) (b * c) (c * a) (mmRectArray F a b c) :=
  rfl

@[simp]
theorem dim_mmRect : (mmRect F a b c).dim = ![a * b, b * c, c * a] :=
  rfl

/-- The coordinate of `⟨a, b, c⟩` at `(x, y, z)` is `1` when `x`, `y`, `z` read as pairs are
`(i, j)`, `(j, k)`, `(k, i)`, and `0` otherwise. -/
@[simp]
theorem coeff_mmRect (x : ∀ p, Fin ((mmRect F a b c).dim p)) :
    (mmRect F a b c).coeff x =
      if (x 0).modNat = (x 1).divNat ∧ (x 1).modNat = (x 2).divNat ∧
          (x 2).modNat = (x 0).divNat then 1 else 0 :=
  mmRectArray_apply F a b c (x 0) (x 1) (x 2)

/-- `⟨1, 1, 1⟩` is the unit tensor `⟨1⟩`: every party has dimension `1`, with coordinate `1`. -/
@[simp]
theorem mmRect_one_one_one : mmRect F 1 1 1 = 1 := by
  refine CoordTensor.ext (funext fun p => by fin_cases p <;> rfl) fun x => ?_
  rw [coeff_mmRect, coeff_one, ite_eq_left]
  exact ⟨Subsingleton.elim (α := Fin 1) _ _, Subsingleton.elim (α := Fin 1) _ _,
    Subsingleton.elim (α := Fin 1) _ _⟩

/-- `⟨b, c, a⟩` is `⟨a, b, c⟩` with its parties rotated: its coordinate at `(y, z, x)` is the
coordinate of `⟨a, b, c⟩` at `(x, y, z)`. -/
theorem mmRect_rotate_eq :
    mmRect F b c a = ofArray3 F (b * c) (c * a) (a * b) fun y z x => mmRectArray F a b c x y z := by
  rw [mmRect_eq_ofArray3]
  congr
  funext y z x
  unfold mmRectArray
  exact if_congr (by tauto) rfl rfl

/-- `⟨c, b, a⟩` is `⟨a, b, c⟩` with its first two parties exchanged and the two components of
each index exchanged: as `(XY)ᵀ = YᵀXᵀ`, its coordinate at `(v, u, w)` is the coordinate of
`⟨a, b, c⟩` at the exchanged indices of `(u, v, w)`. -/
theorem mmRect_reverse_eq :
    mmRect F c b a = ofArray3 F (c * b) (b * a) (a * c) fun v u w =>
      mmRectArray F a b c (finMulCommEquiv u) (finMulCommEquiv v) (finMulCommEquiv w) := by
  rw [mmRect_eq_ofArray3]
  congr
  funext v u w
  simp only [mmRectArray, Fin.divNat_finMulCommEquiv, Fin.modNat_finMulCommEquiv]
  exact if_congr (by tauto) rfl rfl

end Defs

variable [CommSemiring F]

/-- Rotating the sizes, `⟨b, c, a⟩` has the tensor rank of `⟨a, b, c⟩`. -/
theorem tensorRank_mmRect_rotate :
    (mmRect F b c a).tensorRank = (mmRect F a b c).tensorRank := by
  rw [mmRect_rotate_eq, tensorRank_ofArray3_rotate, mmRect_eq_ofArray3]

/-- Reversing the sizes, `⟨c, b, a⟩` has the tensor rank of `⟨a, b, c⟩`. -/
theorem tensorRank_mmRect_reverse :
    (mmRect F c b a).tensorRank = (mmRect F a b c).tensorRank := by
  rw [mmRect_reverse_eq]
  exact (tensorRank_ofArray3_swap _).trans (tensorRank_ofArray3_equiv _ _ _ _)

/-- The Kronecker product of matrix multiplication tensors is equivalent, for restriction, to a
matrix multiplication tensor:
`⟨a, b, c⟩ ⊗ ⟨a', b', c'⟩` and `⟨a a', b b', c c'⟩` are restrictions of each other, by the
regrouping of each index `((i₁, j₁), (i₂, j₂))` as `((i₁, i₂), (j₁, j₂))`. -/
theorem antisymmRel_restrictLE_mmRect_mul (a' b' c' : ℕ) :
    AntisymmRel restrictLE (mmRect F a b c * mmRect F a' b' c')
      (mmRect F (a * a') (b * b') (c * c')) := by
  rw [mmRect_eq_ofArray3, mmRect_eq_ofArray3, ofArray3_mul_ofArray3, mmRect_eq_ofArray3]
  refine antisymmRel_restrictLE_ofArray3 finMulMulMulCommEquiv finMulMulMulCommEquiv
    finMulMulMulCommEquiv fun x y z => ?_
  simp only [mmRectArray, Fin.divNat_finMulMulMulCommEquiv, Fin.modNat_finMulMulMulCommEquiv,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_zero_mul_ite_zero, mul_one]
  exact if_congr (by tauto) rfl rfl

/-- The `s`-th power of `⟨a, b, c⟩` is equivalent to `⟨a ^ s, b ^ s, c ^ s⟩`. -/
theorem antisymmRel_restrictLE_npowRec_mmRect (s : ℕ) :
    AntisymmRel restrictLE (npowRec s (mmRect F a b c)) (mmRect F (a ^ s) (b ^ s) (c ^ s)) := by
  induction s with
  | zero =>
    simp only [pow_zero, mmRect_one_one_one, npowRec.eq_1]
    exact .refl _ 1
  | succ s ih =>
    simp only [pow_succ, npowRec.eq_2]
    exact (antisymmRel_restrictLE_mul_congr ih (.refl _ _)).trans
      (antisymmRel_restrictLE_mmRect_mul F _ _ _ _ _ _)

/-- The tensor rank of rectangular matrix multiplication is at most the number of
scalar multiplications in the usual algorithm. -/
theorem tensorRank_mmRect_le : (mmRect F a b c).tensorRank ≤ a * b * c := by
  -- A term is indexed by an entry of the first matrix and a column of the second.
  let A (x : Fin (a * b)) (t : Fin (a * b) × Fin c) : F := if x = t.1 then 1 else 0
  let B (y : Fin (b * c)) (t : Fin (a * b) × Fin c) : F :=
    if y.modNat = t.2 ∧ t.1.modNat = y.divNat then 1 else 0
  let D (z : Fin (c * a)) (t : Fin (a * b) × Fin c) : F :=
    if t.2 = z.divNat ∧ z.modNat = t.1.divNat then 1 else 0
  have h := hasDecomposition_ofArray3_equiv_iff (Fin (a * b) × Fin c)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (mmRectArray F a b c)
  simp only [Equiv.refl_symm, Equiv.refl_apply, Fintype.card_prod, Fintype.card_fin] at h
  rw [tensorRank_le_iff, mmRect_eq_ofArray3, h]
  refine ⟨A, B, D, fun x y z => ?_⟩
  simp only [Fintype.sum_prod_type, A, B, D, ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_irrel, mmRectArray_apply, ite_and]

/-- For `a ≤ a'`, `b ≤ b'` and `c ≤ c'`, `⟨a, b, c⟩` is a restriction of `⟨a', b', c'⟩`: it
reads off the coordinates of `⟨a', b', c'⟩` at the index pairs lying in the smaller ranges, as
multiplying matrices padded by zeros multiplies their upper left blocks. -/
theorem mmRect_restrictLE_mmRect {a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    (mmRect F a b c).restrictLE (mmRect F a' b' c') := by
  -- An index pair `(u, v)` is sent to the same pair in the larger ranges.
  let e {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (x : Fin (m * n)) : Fin (m' * n') :=
    finProdFinEquiv (Fin.castLE hm x.divNat, Fin.castLE hn x.modNat)
  rw [mmRect_eq_ofArray3, mmRect_eq_ofArray3]
  refine ofArray3_restrictLE_ofArray3 (e ha hb) (e hb hc) (e hc ha) fun x y z => ?_
  simp only [e, mmRectArray_apply, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv,
    Fin.castLE_inj]

/-- A matrix multiplication tensor with no size `0` contains the unit tensor `1`. -/
theorem one_restrictLE_mmRect {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (1 : CoordTensor F (Fin 3)).restrictLE (mmRect F a b c) := by
  rw [← mmRect_one_one_one]
  exact mmRect_restrictLE_mmRect F 1 1 1 (Nat.one_le_iff_ne_zero.2 ha)
    (Nat.one_le_iff_ne_zero.2 hb) (Nat.one_le_iff_ne_zero.2 hc)

/-- The tensor rank of `⟨a, b, c⟩` is monotone in each of the three sizes. -/
theorem tensorRank_mmRect_mono {a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    (mmRect F a b c).tensorRank ≤ (mmRect F a' b' c').tensorRank :=
  tensorRank_le_of_restrictLE (mmRect_restrictLE_mmRect F a b c ha hb hc)

namespace HasBorderDecomposition

variable {F a b c} {h r : ℕ}

/-- Rotating the three sizes preserves the degree and term count of an approximate
decomposition of rectangular matrix multiplication. -/
theorem mmRect_rotate (ht : (mmRect F a b c).HasBorderDecomposition h r) :
    (mmRect F b c a).HasBorderDecomposition h r := by
  rwa [mmRect_rotate_eq, hasBorderDecomposition_ofArray3_rotate_iff, ← mmRect_eq_ofArray3]

/-- Reversing the three sizes preserves the degree and term count of an approximate
decomposition of rectangular matrix multiplication. -/
theorem mmRect_reverse (ht : (mmRect F a b c).HasBorderDecomposition h r) :
    (mmRect F c b a).HasBorderDecomposition h r := by
  rw [mmRect_reverse_eq, hasBorderDecomposition_ofArray3_swap_iff]
  rw [mmRect_eq_ofArray3] at ht
  exact ht.of_restrictLE (antisymmRel_restrictLE_ofArray3 finMulCommEquiv finMulCommEquiv
    finMulCommEquiv fun _ _ _ => rfl).1

/-- For componentwise products of the three sizes, approximate decompositions combine
by adding the degrees and multiplying the term counts. -/
theorem mmRect_mul {a' b' c' h' r' : ℕ} (ht : (mmRect F a b c).HasBorderDecomposition h r)
    (hu : (mmRect F a' b' c').HasBorderDecomposition h' r') :
    (mmRect F (a * a') (b * b') (c * c')).HasBorderDecomposition (h + h') (r * r') :=
  (ht.mul hu).of_restrictLE (antisymmRel_restrictLE_mmRect_mul F a b c a' b' c').2

/-- Raising the three sizes to the power `s` gives an approximate decomposition of degree
`h * s` with `r ^ s` terms from one of degree `h` with `r` terms. -/
theorem mmRect_pow (ht : (mmRect F a b c).HasBorderDecomposition h r) (s : ℕ) :
    (mmRect F (a ^ s) (b ^ s) (c ^ s)).HasBorderDecomposition (h * s) (r ^ s) :=
  (ht.npowRec s).of_restrictLE (antisymmRel_restrictLE_npowRec_mmRect F a b c s).2

end HasBorderDecomposition

/-- The tensor rank of `⟨a ^ k, b ^ k, c ^ k⟩` is at most the `k`-th power of that of
`⟨a, b, c⟩`, as `⟨a ^ k, b ^ k, c ^ k⟩` is a restriction of the `k`-th Kronecker power of
`⟨a, b, c⟩`. -/
theorem tensorRank_mmRect_pow_le_pow (k : ℕ) :
    (mmRect F (a ^ k) (b ^ k) (c ^ k)).tensorRank ≤ (mmRect F a b c).tensorRank ^ k := by
  have h : (mmRect F a b c).HasBorderDecomposition 0 (mmRect F a b c).tensorRank :=
    hasBorderDecomposition_zero_iff.2 (tensorRank_le_iff.1 le_rfl)
  have hk := h.mmRect_pow k
  rw [zero_mul, hasBorderDecomposition_zero_iff] at hk
  exact tensorRank_le_iff.2 hk

variable [Nontrivial F]

/-- Over a nontrivial commutative semiring, if the middle dimension is positive, the
output flattening bounds the border rank below by the number of output entries. -/
theorem mul_le_borderRank_mmRect_of_pos_middle (hb : 0 < b) :
    a * c ≤ (mmRect F a b c).borderRank := by
  rw [mmRect_eq_ofArray3]
  have hcard : Fintype.card (Fin a × Fin c) = a * c := by simp
  refine hcard.symm.trans_le (card_le_borderRank_ofArray3_of_eq_ite _ 2
    (fun p => finProdFinEquiv (p.1, ⟨0, hb⟩)) (fun p => finProdFinEquiv (⟨0, hb⟩, p.2))
    (fun p => finProdFinEquiv (p.2, p.1)) fun i j => ?_)
  simp [mmRectArray_apply, Prod.ext_iff, and_comm, eq_comm]

/-- Over a nontrivial commutative semiring, if the right dimension is positive, the first
input flattening bounds the border rank below by the number of entries of the first matrix. -/
theorem mul_le_borderRank_mmRect_of_pos_right (hc : 0 < c) :
    a * b ≤ (mmRect F a b c).borderRank := by
  rw [mmRect_eq_ofArray3]
  have hcard : Fintype.card (Fin a × Fin b) = a * b := by simp
  refine hcard.symm.trans_le (card_le_borderRank_ofArray3_of_eq_ite _ 0
    (fun p => finProdFinEquiv p) (fun p => finProdFinEquiv (p.2, ⟨0, hc⟩))
    (fun p => finProdFinEquiv (⟨0, hc⟩, p.1)) fun ⟨i, j⟩ p => ?_)
  simp [mmRectArray_apply, Prod.ext_iff, and_comm, eq_comm]

/-- Over a nontrivial commutative semiring, an `a × c` outer product has border rank
`a * c`. -/
@[simp]
theorem borderRank_mmRect_one_middle : (mmRect F a 1 c).borderRank = a * c := by
  refine le_antisymm ((borderRank_le_tensorRank _).trans ?_)
    (mul_le_borderRank_mmRect_of_pos_middle F a 1 c Nat.one_pos)
  simpa using tensorRank_mmRect_le F a 1 c

/-- Over a nontrivial commutative semiring, a scalar product of length `b` has border rank `b`. -/
@[simp]
theorem borderRank_mmRect_one_left_one_right : (mmRect F 1 b 1).borderRank = b := by
  refine le_antisymm ((borderRank_le_tensorRank _).trans ?_) ?_
  · simpa using tensorRank_mmRect_le F 1 b 1
  · simpa using mul_le_borderRank_mmRect_of_pos_right F 1 b 1 Nat.one_pos

end CoordTensor

end TauCeti
