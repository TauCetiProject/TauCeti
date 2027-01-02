/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Block
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.ProdFin
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Coordinate tensors, restriction and tensor rank

A coordinate tensor `t : CoordTensor F ι` over a commutative semiring `F`, with a finite type `ι`
of parties, has a dimension `t.dim p : ℕ` at each party and coordinates
`t.coeff : (∀ p, Fin (t.dim p)) → F`, indexed by one `Fin (t.dim p)` for each party. Tensors
of all formats are collected in one type so that they can be added, multiplied and compared,
which is how Strassen organises them into a preordered semiring up to equivalence.

* `0` has every dimension `0`, and `1` is the unit tensor of dimension `1` with coordinate `1`.
* `s + t` is the direct sum: dimensions add, an index `i < s.dim p` of
  `Fin (s.dim p + t.dim p)` stands for `i` in `s` and `s.dim p + j` for `j` in `t`, and the
  coordinates are those of `s` on tuples lying in `s`, those of `t` on tuples lying in `t`, and
  `0` on mixed tuples (with no party, the two scalars are added).
* `s * t` is the Kronecker product: dimensions multiply, and an index of
  `Fin (s.dim p * t.dim p)` is read as a pair by `Fin.divNat` and `Fin.modNat`, the inverse of
  `finProdFinEquiv`, in the order of `Matrix.kronecker`.
* `s.restrictLE t`, restriction, says that the coordinates of `s` are the image of those of `t`
  under the Kronecker product `Matrix.kroneckerPi A` of a family of matrices `A p`, one for each
  party.
* `t.HasDecomposition r` says that `t` is a sum of `r` products of vectors, one for each party:
  `t x = ∑ i, ∏ p, A p (x p) i` for factor matrices `A p` with `r` columns.
* `t.tensorRank`, the tensor rank (CP rank), is the least `r` such that `t.HasDecomposition r`,
  or `0` if there is no such `r`. The zero tensor has a decomposition with no terms, even with
  no parties.

Restriction is a preorder compatible with the direct sum and the Kronecker product, and
relabelling the indices of a tensor by bijections gives a tensor equivalent to it. The natural
number `Nat.unaryCast r` is, with at least one party, the unit tensor `⟨r⟩` of dimension `r` with
coordinate `1` exactly on the diagonal tuples. Being a restriction of it is having a decomposition
with `r` terms, for any finite set of parties. Thus the tensor rank is the infimum of the `r` with
`t` a restriction of `Nat.unaryCast r`, and it is monotone under restriction.

The semiring identities hold up to the equivalence `AntisymmRel restrictLE`: each one is a
relabelling of the indices of each party by a bijection (`finAddFlip`, `finCongr`, or
`TauCeti.finMulCommEquiv`), which `TauCeti.CoordTensor.antisymmRel_restrictLE_of_coeff_eq` turns
into restrictions both ways. They hold over every commutative semiring and for every finite set of
parties, even with no party, where a tensor is a scalar.

## Main definitions

* `TauCeti.CoordTensor`: coordinate tensors with parties `ι`.
* `TauCeti.CoordTensor.restrictLE`: restriction of tensors.
* `TauCeti.CoordTensor.npowRecIndex`: the `n` indices of `t`, one for each factor, that make up
  an index of the Kronecker power `npowRec n t`.
* `TauCeti.CoordTensor.map`: a map applied to every coordinate, which carries a tensor along a
  ring homomorphism.
* `TauCeti.CoordTensor.HasDecomposition`: decompositions into sums of products of vectors.
* `TauCeti.CoordTensor.tensorRank`: the tensor rank.

## Main results

* `TauCeti.CoordTensor.restrictLE_refl`, `TauCeti.CoordTensor.restrictLE.trans`: restriction is a
  preorder.
* `TauCeti.CoordTensor.restrictLE.add`, `TauCeti.CoordTensor.restrictLE.mul`: restriction is
  compatible with the direct sum and the Kronecker product.
* `TauCeti.CoordTensor.coeff_one_ne_zero`: the unit tensor has a nonzero coordinate. It is a
  two-sided unit for the Kronecker product, as an equality of tensors (a `MulOneClass` instance).
* `TauCeti.CoordTensor.coeff_add_eq_kroneckerPi_mulVec`,
  `TauCeti.CoordTensor.coeff_mul_eq_kroneckerPi_mulVec`: the direct sum and the Kronecker product
  of two restrictions are the restrictions by the block-diagonal matrices and by the Kronecker
  products of the matrices.
* `TauCeti.CoordTensor.restrictLE.npowRec`: restriction is compatible with Kronecker powers.
* `TauCeti.CoordTensor.exists_coeff_npowRec_eq_kroneckerPi_mulVec_of_mul`,
  `TauCeti.CoordTensor.exists_coeff_npowRec_eq_kroneckerPi_mulVec_of_mem`: the Kronecker powers
  of a restriction are restrictions, by matrices whose entries inherit a property that may depend
  on the power, and in particular by matrices with entries in a multiplicative submonoid if the
  original ones have entries in it.
* `TauCeti.CoordTensor.sum_map_coeff_mul`, `TauCeti.CoordTensor.sum_map_coeff_npowRec`: for a
  multiplicative map `f`, the sum of the values of `f` at the coordinates is multiplicative under
  the Kronecker product, and so compatible with Kronecker powers when `f` is a monoid homomorphism.
* `TauCeti.CoordTensor.sum_abs_coeff_mul`, `TauCeti.CoordTensor.sum_abs_coeff_npowRec`,
  `TauCeti.CoordTensor.sum_coeff_mul_sq`: the cases of the absolute value, also for Kronecker
  powers, and of the square.
* `TauCeti.CoordTensor.exists_coeff_npowRec_eq_pow`: every power `t_x ^ n` of a coordinate is a
  coordinate of the Kronecker power `npowRec n t`.
* `TauCeti.CoordTensor.coeff_npowRec_mem`: the coordinates of `npowRec n t` lie in every
  submonoid containing those of `t`.
* `TauCeti.CoordTensor.npowRecIndex_bijective`: an index of `npowRec n t` is the same as `n`
  indices of `t`.
* `TauCeti.CoordTensor.coeff_npowRec_eq_prod`: a coordinate of `npowRec n t` is the product of the
  coordinates of `t` at the indices `TauCeti.CoordTensor.npowRecIndex` of the factors.
* `TauCeti.CoordTensor.coeff_map_eq_zero_iff`: if `f` vanishes exactly at `0`, then `t.map f` is
  zero exactly when `t` is.
* `TauCeti.CoordTensor.restrictLE_of_coeff_eq`: reading the coordinates of `t` through maps of
  indices gives a restriction of `t`.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_of_coeff_eq`: relabelling the indices by bijections
  gives an equivalent tensor.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_add_comm`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_add_assoc`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_zero_add`: the direct sum is commutative and
  associative with unit `0`, up to equivalence.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_unaryCast_one`: `Nat.unaryCast 1` is equivalent to
  the unit tensor `1`.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_mul_comm`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_mul_assoc`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_one_mul`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_zero_mul`: the Kronecker product is commutative and
  associative with unit `1` and absorbing `0`, up to equivalence.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_mul_mul_mul_comm`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_npowRec_mul`: the factors of a product of products
  can be exchanged, and the Kronecker power of a product is the product of the powers, up to
  equivalence.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_add_mul`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_mul_add`: the Kronecker product distributes over the
  direct sum, up to equivalence.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_add_congr`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_mul_congr`: the direct sum and the Kronecker product
  are compatible with the equivalence.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_unaryCast_add`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_unaryCast_mul`: `Nat.unaryCast` sends sums and
  products of natural numbers to direct sums and Kronecker products, up to equivalence.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_sum_replicate`: the direct sum of `f` copies of `t`
  is equivalent to `Nat.unaryCast f * t`.
* `TauCeti.CoordTensor.restrictLE.sum_replicate`: if `s` is a restriction of `t`, then the direct
  sum of `f` copies of `s` is a restriction of that of `f` copies of `t`.
* `TauCeti.CoordTensor.restrictLE_zero_iff`: `t` is a restriction of `0` exactly when its
  coordinates vanish.
* `TauCeti.CoordTensor.one_restrictLE_of_isUnit_coeff`: with at least one party, a tensor with a
  unit coordinate contains the unit tensor `1`.
* `TauCeti.CoordTensor.zero_restrictLE`, `TauCeti.CoordTensor.restrictLE_self_add`: with at least
  one party, `0` is a restriction of every tensor, and `s` is a restriction of `s + t`.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_add_of_coeff_eq_zero`: `s + t` is equivalent to `s`
  when the coordinates of `t` vanish.
* `TauCeti.CoordTensor.hasDecomposition_card`: a decomposition whose terms are indexed by a finite
  type is one with as many terms as the cardinality of that type.
* `TauCeti.CoordTensor.coeff_unaryCast`: the coordinates of `Nat.unaryCast r`.
* `TauCeti.CoordTensor.coeff_unaryCast_eq_zero_iff`: with at least one party over a nontrivial
  commutative semiring, the coordinates of `Nat.unaryCast n` vanish exactly when `n = 0`.
* `TauCeti.CoordTensor.restrictLE_unaryCast_iff`: `t` is a restriction of `Nat.unaryCast r`
  exactly when it has a decomposition with `r` terms.
* `TauCeti.CoordTensor.tensorRank_eq_sInf_restrictLE_unaryCast`: the tensor rank is the infimum
  of the `r` with `t` a restriction of `Nat.unaryCast r`.
* `TauCeti.CoordTensor.tensorRank_zero`: the zero tensor has rank zero, even with no parties.
* `TauCeti.CoordTensor.tensorRank_le_iff`: with at least one party, `tensorRank t ≤ r` exactly when
  `t` has a decomposition with `r` terms.
* `TauCeti.CoordTensor.tensorRank_le_card`, `TauCeti.CoordTensor.tensorRank_le_prod_dim`: a
  decomposition indexed by a finite type bounds the tensor rank by its cardinality, and with at
  least one party the tensor rank is at most the number of index tuples.
* `TauCeti.CoordTensor.restrictLE_unaryCast_tensorRank`: with at least one party, every tensor is
  a restriction of the unit tensor of its tensor rank.
* `TauCeti.CoordTensor.tensorRank_le_of_restrictLE`,
  `TauCeti.CoordTensor.tensorRank_eq_of_antisymmRel`: the tensor rank is monotone under
  restriction, so equivalent tensors have the same tensor rank.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Example 2.20.
* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, §2.3.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti

/-- A coordinate tensor over `F` with parties `ι`: a format `dim`, giving the dimension of the
space of each party, and the array of coordinates, indexed by one `Fin (dim p)` for each
party. A dimension may be `0`; the array is then empty. -/
structure CoordTensor (F : Type*) (ι : Type*) where
  /-- The dimension of the space of each party. -/
  dim : ι → ℕ
  /-- The coordinates. -/
  coeff : (∀ p, Fin (dim p)) → F

namespace CoordTensor

variable {F ι : Type*}

/-- Two tensors are equal when they have the same format and the same coordinates, read through
the identification `Fin.cast` of the indices given by the equality of formats. -/
@[ext (iff := false)]
theorem ext {s t : CoordTensor F ι} (hd : s.dim = t.dim)
    (hc : ∀ x, s.coeff x = t.coeff fun p => Fin.cast (congrFun hd p) (x p)) : s = t := by
  obtain ⟨d, c⟩ := s
  obtain ⟨d', c'⟩ := t
  dsimp only at hd hc
  subst hd
  exact congrArg _ (funext hc)

/-- Equal tensors have the same coordinates, read through the identification of their index
tuples. This is the converse of `TauCeti.CoordTensor.ext`. -/
theorem coeff_eq_of_eq {s t : CoordTensor F ι} (hst : s = t) (x : ∀ p, Fin (s.dim p)) :
    s.coeff x = t.coeff fun p => Fin.cast (congrFun (congrArg dim hst) p) (x p) := by
  cases hst
  rfl

section Operations

/-- The zero tensor: dimension `0` at every party. -/
instance [Zero F] : Zero (CoordTensor F ι) := ⟨⟨fun _ => 0, fun _ => 0⟩⟩

/-- The unit tensor `⟨1⟩`: dimension `1` at every party, with coordinate `1`. -/
instance [One F] : One (CoordTensor F ι) := ⟨⟨fun _ => 1, fun _ => 1⟩⟩

/-- The direct sum: dimensions add, and an index `i < s.dim p` of `Fin (s.dim p + t.dim p)`
stands for `i` in `s`, an index `s.dim p + j` for `j` in `t`. The coordinates are those of `s`
where every index lies in `s`, those of `t` where every index lies in `t`, and `0` elsewhere;
with no party, the two scalars are added. -/
instance [Zero F] [Add F] [Fintype ι] : Add (CoordTensor F ι) :=
  ⟨fun s t => ⟨fun p => s.dim p + t.dim p, fun x =>
    (if h : ∀ p, (x p : ℕ) < s.dim p then s.coeff (fun p => ⟨x p, h p⟩) else 0) +
      (if h : ∀ p, s.dim p ≤ (x p : ℕ) then
        t.coeff (fun p => ⟨x p - s.dim p, Nat.sub_lt_left_of_lt_add (h p) (x p).isLt⟩)
      else 0)⟩⟩

/-- The Kronecker product: dimensions multiply, and an index of `Fin (s.dim p * t.dim p)` is read
as a pair by `Fin.divNat` and `Fin.modNat`, the inverse of `finProdFinEquiv`, in the order of
`Matrix.kronecker`. -/
instance [Mul F] : Mul (CoordTensor F ι) :=
  ⟨fun s t => ⟨fun p => s.dim p * t.dim p, fun x =>
    s.coeff (fun p => (x p).divNat) * t.coeff (fun p => (x p).modNat)⟩⟩

@[simp]
theorem dim_zero [Zero F] (p : ι) : (0 : CoordTensor F ι).dim p = 0 := rfl

@[simp]
theorem dim_one [One F] (p : ι) : (1 : CoordTensor F ι).dim p = 1 := rfl

@[simp]
theorem dim_add [Zero F] [Add F] [Fintype ι] (s t : CoordTensor F ι) (p : ι) :
    (s + t).dim p = s.dim p + t.dim p := rfl

@[simp]
theorem dim_mul [Mul F] (s t : CoordTensor F ι) (p : ι) :
    (s * t).dim p = s.dim p * t.dim p := rfl

@[simp]
theorem coeff_zero [Zero F] (x : ∀ p, Fin ((0 : CoordTensor F ι).dim p)) :
    (0 : CoordTensor F ι).coeff x = 0 := rfl

@[simp]
theorem coeff_one [One F] (x : ∀ p, Fin ((1 : CoordTensor F ι).dim p)) :
    (1 : CoordTensor F ι).coeff x = 1 := rfl

/-- The coordinates of a direct sum: those of `s` on tuples lying in `s`, plus those of `t` on
tuples lying in `t`. With at least one party, at most one of the two terms is nonzero. -/
theorem coeff_add [Zero F] [Add F] [Fintype ι] (s t : CoordTensor F ι)
    (x : ∀ p, Fin ((s + t).dim p)) :
    (s + t).coeff x =
      (if h : ∀ p, (x p : ℕ) < s.dim p then s.coeff (fun p => ⟨x p, h p⟩) else 0) +
        (if h : ∀ p, s.dim p ≤ (x p : ℕ) then
          t.coeff (fun p => ⟨x p - s.dim p, Nat.sub_lt_left_of_lt_add (h p) (x p).isLt⟩)
        else 0) := rfl

@[simp]
theorem coeff_mul [Mul F] (s t : CoordTensor F ι) (x : ∀ p, Fin ((s * t).dim p)) :
    (s * t).coeff x = s.coeff (fun p => (x p).divNat) * t.coeff (fun p => (x p).modNat) := rfl

@[simp]
theorem dim_unaryCast [Zero F] [One F] [Add F] [Fintype ι] (n : ℕ) (p : ι) :
    (Nat.unaryCast n : CoordTensor F ι).dim p = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.unaryCast, ih]

/-- With at least one party, the natural number `Nat.unaryCast r` is the unit tensor `⟨r⟩`: its
coordinate at `x` is `1` when all the indices `x p` are equal and `0` otherwise. Written as a sum
over `i < r` of the products of the indicators of `x p = i`, this also covers the case of no
party, where the coordinate is `r`. -/
theorem coeff_unaryCast [CommSemiring F] [Fintype ι] (r : ℕ)
    (x : ∀ p, Fin ((Nat.unaryCast r : CoordTensor F ι).dim p)) :
    (Nat.unaryCast r : CoordTensor F ι).coeff x =
      ∑ i : Fin r, ∏ p, if (x p : ℕ) = i then 1 else 0 := by
  -- `Nat.unaryCast 0` is `0`, and `Nat.unaryCast (r + 1)` is `Nat.unaryCast r + 1`, by definition.
  induction r with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ r ih =>
    have hx (p : ι) : (x p : ℕ) < r + 1 := by simpa using (x p).isLt
    refine (coeff_add (Nat.unaryCast r) 1 x).trans ?_
    simp only [ih, coeff_one, dim_unaryCast, dite_eq_ite, Fin.sum_univ_castSucc, Fin.val_castSucc,
      Fin.val_last, Fintype.prod_boole]
    congr 1
    · split_ifs with h
      · rfl
      · push Not at h
        obtain ⟨p, hp⟩ := h
        refine (Finset.sum_eq_zero fun i _ => (ite_eq_right_iff.2 fun h' => ?_)).symm
        exact absurd (h' p) (by omega)
    · exact if_congr (forall_congr' fun p => by have := hx p; omega) rfl rfl

/-- The unit tensor has a nonzero coordinate, for any set of parties. -/
@[simp]
theorem coeff_one_ne_zero [Zero F] [One F] [NeZero (1 : F)] : (1 : CoordTensor F ι).coeff ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => ⟨0, by simp⟩, by simp⟩

/-- Over a semiring without zero divisors, a Kronecker product of tensors has all its coordinates
zero exactly when one of the factors does. -/
@[simp]
theorem coeff_mul_eq_zero_iff [MulZeroClass F] [NoZeroDivisors F] {s t : CoordTensor F ι} :
    (s * t).coeff = 0 ↔ s.coeff = 0 ∨ t.coeff = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! hst
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hst.1
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hst.2
    -- The index pairing `x p` with `y p` at every party, read back by `divNat` and `modNat`.
    have h' := congrFun h fun p => finProdFinEquiv (x p, y p)
    simp only [coeff_mul, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv,
      Pi.zero_apply] at h'
    exact mul_ne_zero hx hy h'
  · rintro (h | h) <;> funext z <;> simp [h]

/-- The unit tensor is a two-sided unit for the Kronecker product, as an equality of tensors: the
dimensions of `1 * t` and `t * 1` are those of `t`. -/
instance [MulOneClass F] : MulOneClass (CoordTensor F ι) where
  one_mul t := CoordTensor.ext (funext fun p => Nat.one_mul (t.dim p)) fun x => by
    rw [coeff_mul, coeff_one, one_mul]
    exact congrArg t.coeff (funext fun p => Fin.ext (by
      simpa using Nat.mod_eq_of_lt (by simpa using (x p).isLt)))
  mul_one t := CoordTensor.ext (funext fun p => Nat.mul_one (t.dim p)) fun x => by
    rw [coeff_mul, coeff_one, mul_one]
    exact congrArg t.coeff (funext fun p => Fin.ext (by simp))

/-- Every power `t.coeff x ^ n` of a coordinate of `t` is a coordinate of the Kronecker power
`npowRec n t`. -/
theorem exists_coeff_npowRec_eq_pow [Monoid F] (t : CoordTensor F ι) (n : ℕ)
    (x : ∀ p, Fin (t.dim p)) : ∃ y, (npowRec n t).coeff y = t.coeff x ^ n := by
  induction n with
  | zero =>
    rw [npowRec]
    exact ⟨fun _ => ⟨0, by simp⟩, by rw [coeff_one, pow_zero]⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    rw [npowRec]
    exact ⟨fun p => finProdFinEquiv (y p, x p), by
      simp only [coeff_mul, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv, hy, pow_succ]⟩

/-- If every coordinate of `t` lies in a submonoid `A`, so does every coordinate of the Kronecker
power `npowRec n t`: each is a product of coordinates of `t`. -/
theorem coeff_npowRec_mem [Monoid F] {S : Type*} [SetLike S F] [SubmonoidClass S F] {A : S}
    {t : CoordTensor F ι} (ht : ∀ x, t.coeff x ∈ A) (n : ℕ) (x : ∀ p, Fin ((npowRec n t).dim p)) :
    (npowRec n t).coeff x ∈ A := by
  -- `npowRec 0 t = 1` and `npowRec (n + 1) t = npowRec n t * t` by definition, and the
  -- coordinates of `1` and of a product are `1` and products by definition (`coeff_one`,
  -- `coeff_mul`).
  induction n with
  | zero => exact one_mem A
  | succ n ih => exact mul_mem (ih _) (ht _)

/-- The `n` indices of `t` that make up an index `x` of the Kronecker power `npowRec n t`, one for
each factor. Since `npowRec (n + 1) t = npowRec n t * t`, the index `x p` at a party `p` is read as
a pair by `Fin.divNat` and `Fin.modNat`: the first part carries the indices of the first `n`
factors and the second the index of the last factor. -/
def npowRecIndex [One F] [Mul F] (t : CoordTensor F ι) :
    (n : ℕ) → (∀ p, Fin ((npowRec n t).dim p)) → Fin n → ∀ p, Fin (t.dim p)
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.snoc (α := fun _ => ∀ p, Fin (t.dim p))
      (npowRecIndex t n fun p => (x p).divNat) fun p => (x p).modNat

/-- The indices of the first `n` factors of `npowRec (n + 1) t` are those of `npowRec n t` read
off from the first part of the index. -/
@[simp]
theorem npowRecIndex_succ_castSucc [One F] [Mul F] (t : CoordTensor F ι) (n : ℕ)
    (x : ∀ p, Fin ((npowRec (n + 1) t).dim p)) (l : Fin n) :
    t.npowRecIndex (n + 1) x l.castSucc = t.npowRecIndex n (fun p => (x p).divNat) l := by
  rw [npowRecIndex, Fin.snoc_castSucc]

/-- The index of the last factor of `npowRec (n + 1) t` is the second part of the index. -/
@[simp]
theorem npowRecIndex_succ_last [One F] [Mul F] (t : CoordTensor F ι) (n : ℕ)
    (x : ∀ p, Fin ((npowRec (n + 1) t).dim p)) :
    t.npowRecIndex (n + 1) x (Fin.last n) = fun p => (x p).modNat := by
  rw [npowRecIndex, Fin.snoc_last]

/-- An index of the Kronecker power `npowRec n t` is the same as `n` indices of `t`: every choice
of an index for each factor comes from exactly one index of the power. -/
theorem npowRecIndex_bijective [One F] [Mul F] (t : CoordTensor F ι) (n : ℕ) :
    Function.Bijective (t.npowRecIndex n) := by
  induction n with
  | zero =>
    -- `npowRec 0 t = 1` has dimension `1` at every party by definition.
    exact ⟨fun _ _ _ => funext fun _ => Subsingleton.elim (α := Fin 1) _ _,
      fun _ => ⟨fun _ => ⟨0, Nat.one_pos⟩, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    -- `npowRec (n + 1) t = npowRec n t * t` by definition, so `npowRecIndex (n + 1)` is the
    -- composite of splitting every `x p` into a pair, splitting the first parts, and `Fin.snoc`.
    exact (Fin.snocEquiv fun _ => ∀ p, Fin (t.dim p)).bijective.comp <|
      (Function.bijective_id.prodMap ih).comp
        (((Equiv.piCongrRight fun _ => finProdFinEquiv.symm).trans
          (Equiv.arrowProdEquivProdArrow _ _ _)).trans (Equiv.prodComm _ _)).bijective

/-- A coordinate of the Kronecker power `npowRec n t` is the product of the coordinates of `t` at
the `n` indices that make up its index. -/
theorem coeff_npowRec_eq_prod [CommMonoid F] (t : CoordTensor F ι) (n : ℕ)
    (x : ∀ p, Fin ((npowRec n t).dim p)) :
    (npowRec n t).coeff x = ∏ l, t.coeff (t.npowRecIndex n x l) := by
  -- `npowRec 0 t = 1` and `npowRec (n + 1) t = npowRec n t * t` by definition, and the
  -- coordinates of `1` and of a product are `1` and products by definition (`coeff_one`,
  -- `coeff_mul`).
  induction n with
  | zero => rw [Fin.prod_univ_zero]; rfl
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, npowRecIndex_succ_last]
    simp only [npowRecIndex_succ_castSucc, ← ih]
    rfl

/-- The tensor `t.map f` in the format of `t`, with `f` applied to every coordinate. For a ring
homomorphism `f : F →+* G` this carries a tensor over `F` to one over `G`. The body is exposed and
`implicit_reducible`: an index tuple of `t.map f` is one of `t`, which statements about the
coordinates use, and `rw` and `simp` have to see it to rewrite in them. -/
@[expose, implicit_reducible]
def map {G : Type*} (t : CoordTensor F ι) (f : F → G) : CoordTensor G ι where
  dim := t.dim
  coeff x := f (t.coeff x)

@[simp]
theorem dim_map {G : Type*} (t : CoordTensor F ι) (f : F → G) : (t.map f).dim = t.dim :=
  rfl

@[simp]
theorem coeff_map {G : Type*} (t : CoordTensor F ι) (f : F → G)
    (x : ∀ p, Fin ((t.map f).dim p)) :
    (t.map f).coeff x = f (t.coeff x) :=
  rfl

@[simp]
protected theorem map_id (t : CoordTensor F ι) : t.map id = t :=
  ext rfl fun _ => rfl

/-- Applying `f` and then `g` to the coordinates applies `g ∘ f` to them. -/
@[simp]
protected theorem map_map {G H : Type*} (t : CoordTensor F ι) (f : F → G) (g : G → H) :
    (t.map f).map g = t.map (g ∘ f) :=
  ext rfl fun _ => rfl

/-- When `f` vanishes exactly at `0`, as an injective ring homomorphism does, the coordinates of
`t.map f` vanish exactly when those of `t` do. -/
@[simp]
theorem coeff_map_eq_zero_iff {G : Type*} [Zero F] [Zero G] {t : CoordTensor F ι} {f : F → G}
    (hf : ∀ a, f a = 0 ↔ a = 0) : (t.map f).coeff = 0 ↔ t.coeff = 0 := by
  simp only [funext_iff, Pi.zero_apply, coeff_map, hf, dim_map]

end Operations

/-- For a multiplicative map `f`, the sum of the values of `f` at the coordinates of a Kronecker
product is the product of those sums for the factors. -/
theorem sum_map_coeff_mul {R G : Type*} [Mul F] [NonUnitalNonAssocSemiring R] [FunLike G F R]
    [MulHomClass G F R] [Fintype ι] [DecidableEq ι] (f : G) (s t : CoordTensor F ι) :
    ∑ x, f ((s * t).coeff x) = (∑ x, f (s.coeff x)) * ∑ y, f (t.coeff y) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.piCongrRight fun p => finProdFinEquiv.symm).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)) _ _ fun x => ?_
  simp [coeff_mul, finProdFinEquiv_symm_apply]

/-- For a monoid homomorphism `f`, the sum of the values of `f` at the coordinates of the Kronecker
power `npowRec n t` is the `n`-th power of that of `t`. -/
theorem sum_map_coeff_npowRec {R G : Type*} [MulOneClass F] [Semiring R] [FunLike G F R]
    [MonoidHomClass G F R] [Fintype ι] [DecidableEq ι] (f : G) (t : CoordTensor F ι) (n : ℕ) :
    ∑ x, f ((npowRec n t).coeff x) = (∑ x, f (t.coeff x)) ^ n := by
  induction n with
  | zero => rw [npowRec, pow_zero]; simp
  | succ n ih => rw [npowRec, sum_map_coeff_mul, ih, pow_succ]

section Abs

variable [Ring F] [LinearOrder F] [IsOrderedRing F] [Fintype ι] [DecidableEq ι]

/-- The sum of the absolute values of the coordinates of a Kronecker product is the product of
those of the factors. -/
theorem sum_abs_coeff_mul (s t : CoordTensor F ι) :
    ∑ x, |(s * t).coeff x| = (∑ x, |s.coeff x|) * ∑ y, |t.coeff y| :=
  sum_map_coeff_mul (absHom : F →*₀ F) s t

/-- The sum of the absolute values of the coordinates of the Kronecker power `npowRec n t` is the
`n`-th power of that of `t`. -/
theorem sum_abs_coeff_npowRec (t : CoordTensor F ι) (n : ℕ) :
    ∑ x, |(npowRec n t).coeff x| = (∑ x, |t.coeff x|) ^ n := by
  -- `absHom` applies `|·|`, by definition; Mathlib proves `abs_prod` from it the same way.
  exact sum_map_coeff_npowRec absHom t n

end Abs

/-- The sum of the squares of the coordinates of a Kronecker product is the product of those of the
factors. -/
theorem sum_coeff_mul_sq [CommSemiring F] [Fintype ι] [DecidableEq ι] (s t : CoordTensor F ι) :
    ∑ x, (s * t).coeff x ^ 2 = (∑ x, s.coeff x ^ 2) * ∑ y, t.coeff y ^ 2 :=
  sum_map_coeff_mul (powMonoidHom 2 : F →* F) s t

section Decomposition

variable [CommSemiring F] [Fintype ι]

/-- `t.HasDecomposition r`: `t` is a sum of `r` products of vectors, one for each party, that is,
there are factor matrices `A p` with `r` columns with `t x = ∑ i, ∏ p, A p (x p) i` for every
index `x`. -/
def HasDecomposition (t : CoordTensor F ι) (r : ℕ) : Prop :=
  ∃ A : ∀ p, Matrix (Fin (t.dim p)) (Fin r) F, t.coeff = fun x => ∑ i, ∏ p, A p (x p) i

/-- Having a decomposition with `r` terms, unfolded. -/
theorem hasDecomposition_iff {t : CoordTensor F ι} {r : ℕ} :
    t.HasDecomposition r ↔
      ∃ A : ∀ p, Matrix (Fin (t.dim p)) (Fin r) F, t.coeff = fun x => ∑ i, ∏ p, A p (x p) i :=
  Iff.rfl

/-- A decomposition whose terms are indexed by a finite type `κ` is one with `Fintype.card κ`
terms. -/
theorem hasDecomposition_card {κ : Type*} [Fintype κ] {t : CoordTensor F ι}
    (A : ∀ p, Matrix (Fin (t.dim p)) κ F) (h : t.coeff = fun x => ∑ i, ∏ p, A p (x p) i) :
    t.HasDecomposition (Fintype.card κ) := by
  refine ⟨fun p x i => A p x ((Fintype.equivFin κ).symm i), ?_⟩
  rw [h]
  exact funext fun x => (Equiv.sum_comp (Fintype.equivFin κ).symm _).symm

end Decomposition

section Restriction

variable [CommSemiring F] [Fintype ι] [DecidableEq ι]

/-- Restriction: `s` is a restriction of `t` when, for some matrices `A p` from the dimensions of
`t` to those of `s`, the coordinates of `s` are the image of those of `t` under the Kronecker
product `Matrix.kroneckerPi A` of the family `A`, the matrix with entries
`∏ p, A p (x p) (y p)`. -/
def restrictLE (s t : CoordTensor F ι) : Prop :=
  ∃ A : ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F, s.coeff = kroneckerPi A *ᵥ t.coeff

/-- Restriction unfolded: `s` is a restriction of `t` when its coordinates are the image of those
of `t` under a Kronecker product of matrices. -/
theorem restrictLE_iff {s t : CoordTensor F ι} :
    s.restrictLE t ↔
      ∃ A : ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F, s.coeff = kroneckerPi A *ᵥ t.coeff :=
  Iff.rfl

/-- Every tensor is a restriction of itself, by identity matrices. -/
@[refl]
theorem restrictLE_refl (t : CoordTensor F ι) : t.restrictLE t :=
  ⟨fun _ => 1, by rw [kroneckerPi_one, one_mulVec]⟩

/-- Restriction is transitive, by the products of the matrices. -/
@[trans]
theorem restrictLE.trans {s t u : CoordTensor F ι} (h₁ : s.restrictLE t) (h₂ : t.restrictLE u) :
    s.restrictLE u := by
  obtain ⟨A, hA⟩ := h₁
  obtain ⟨B, hB⟩ := h₂
  exact ⟨fun p => A p * B p, by rw [hA, hB, mulVec_mulVec, kroneckerPi_mul]⟩

instance : IsPreorder (CoordTensor F ι) restrictLE where
  refl := restrictLE_refl
  trans _ _ _ := restrictLE.trans

/-- Reading the coordinates of `t` through maps `f p` of the indices of each party gives a
restriction of `t`. -/
theorem restrictLE_of_coeff_eq {s t : CoordTensor F ι} (f : ∀ p, Fin (s.dim p) → Fin (t.dim p))
    (h : ∀ x, s.coeff x = t.coeff fun p => f p (x p)) : s.restrictLE t :=
  ⟨fun p => (1 : Matrix (Fin (t.dim p)) (Fin (t.dim p)) F).submatrix (f p) id,
    (funext h).trans (kroneckerPi_one_submatrix_mulVec f t.coeff).symm⟩

/-- Relabelling the indices of each party by bijections gives an equivalent tensor: if the
coordinates of `s` are those of `t` read through bijections `e p` of the indices, then `s` and `t`
are restrictions of each other. -/
theorem antisymmRel_restrictLE_of_coeff_eq {s t : CoordTensor F ι}
    (e : ∀ p, Fin (s.dim p) ≃ Fin (t.dim p)) (h : ∀ x, s.coeff x = t.coeff fun p => e p (x p)) :
    AntisymmRel restrictLE s t :=
  ⟨restrictLE_of_coeff_eq (fun p => e p) h,
    restrictLE_of_coeff_eq (fun p => (e p).symm) fun y => by simp [h]⟩

/-- With no party, a restriction is an equality of scalars. -/
private theorem coeff_eq_of_restrictLE_of_isEmpty [IsEmpty ι] {s t : CoordTensor F ι}
    (h : s.restrictLE t) (x : ∀ p, Fin (s.dim p)) (y : ∀ p, Fin (t.dim p)) :
    s.coeff x = t.coeff y := by
  obtain ⟨A, hA⟩ := h
  simp [hA, mulVec, dotProduct, Subsingleton.elim _ y]

/-- With no party, restriction is symmetric: a tensor and a restriction of it are the same
scalar. -/
theorem restrictLE.symm_of_isEmpty [IsEmpty ι] {s t : CoordTensor F ι} (h : s.restrictLE t) :
    t.restrictLE s :=
  restrictLE_of_coeff_eq (fun p => isEmptyElim p) fun y =>
    (coeff_eq_of_restrictLE_of_isEmpty h _ y).symm

/-- A sum over the index tuples of `t + t'` against the coordinates of `t + t'` lying in `t` is a
sum over the index tuples of `t`. -/
private theorem sum_mul_dite_castAdd (t t' : CoordTensor F ι)
    (g : (∀ p, Fin ((t + t').dim p)) → F) :
    ∑ y, g y * (if h : ∀ p, (y p : ℕ) < t.dim p then t.coeff (fun p => ⟨y p, h p⟩) else 0) =
      ∑ y, g (fun p => Fin.castAdd (t'.dim p) (y p)) * t.coeff y := by
  refine (Fintype.sum_of_injective (fun y p => Fin.castAdd (t'.dim p) (y p)) ?_ _ _ ?_ ?_).symm
  · exact fun y z h => funext fun p => Fin.castAdd_injective _ _ (congrFun h p)
  · refine fun y hy => by rw [dite_eq_right fun h => hy ⟨fun p => ⟨y p, h p⟩, rfl⟩, mul_zero]
  · exact fun y => by simp

/-- A sum over the index tuples of `t + t'` against the coordinates of `t + t'` lying in `t'` is a
sum over the index tuples of `t'`. -/
private theorem sum_mul_dite_natAdd (t t' : CoordTensor F ι)
    (g : (∀ p, Fin ((t + t').dim p)) → F) :
    ∑ y, g y * (if h : ∀ p, t.dim p ≤ (y p : ℕ) then
        t'.coeff (fun p => ⟨y p - t.dim p, Nat.sub_lt_left_of_lt_add (h p) (y p).isLt⟩) else 0) =
      ∑ y, g (fun p => Fin.natAdd (t.dim p) (y p)) * t'.coeff y := by
  refine (Fintype.sum_of_injective (fun y p => Fin.natAdd (t.dim p) (y p)) ?_ _ _ ?_ ?_).symm
  · exact fun y z h => funext fun p => Fin.natAdd_injective _ _ (congrFun h p)
  · refine fun y hy => by
      rw [dite_eq_right fun h => hy ⟨fun p => ⟨y p - t.dim p,
        Nat.sub_lt_left_of_lt_add (h p) (y p).isLt⟩,
        funext fun p => Fin.ext (by simp [Nat.add_sub_cancel' (h p)])⟩, mul_zero]
  · exact fun y => by simp

/-- The coordinates of a direct sum of images under Kronecker products `kroneckerPi A` and
`kroneckerPi A'` are the image of those of the direct sum under the Kronecker product of the
block-diagonal matrices `Matrix.fromBlocks (A p) 0 0 (A' p)`. -/
theorem coeff_add_eq_kroneckerPi_mulVec {s s' t t' : CoordTensor F ι}
    {A : ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F}
    {A' : ∀ p, Matrix (Fin (s'.dim p)) (Fin (t'.dim p)) F}
    (hA : s.coeff = kroneckerPi A *ᵥ t.coeff) (hA' : s'.coeff = kroneckerPi A' *ᵥ t'.coeff) :
    (s + s').coeff = kroneckerPi (a := fun p => Fin ((s + s').dim p))
      (b := fun p => Fin ((t + t').dim p)) (fun p =>
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks (A p) 0 0 (A' p))) *ᵥ (t + t').coeff := by
  set B : ∀ p, Matrix (Fin (s.dim p + s'.dim p)) (Fin (t.dim p + t'.dim p)) F := fun p =>
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks (A p) 0 0 (A' p))
  -- The entries of `B p` in the columns of `t` and in the columns of `t'`.
  have hBl (p : ι) (i : Fin (s.dim p + s'.dim p)) (j : Fin (t.dim p)) :
      B p i (Fin.castAdd (t'.dim p) j) = if h : (i : ℕ) < s.dim p then A p ⟨i, h⟩ j else 0 := by
    induction i using Fin.addCases <;> simp [B]
  have hBr (p : ι) (i : Fin (s.dim p + s'.dim p)) (j : Fin (t'.dim p)) :
      B p i (Fin.natAdd (t.dim p) j) = if h : s.dim p ≤ (i : ℕ) then
        A' p ⟨i - s.dim p, Nat.sub_lt_left_of_lt_add h i.isLt⟩ j else 0 := by
    induction i using Fin.addCases <;> simp [B]
  funext x
  rw [coeff_add, mulVec, dotProduct]
  simp only [coeff_add, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_dite_castAdd t t', sum_mul_dite_natAdd t t']
  simp only [kroneckerPi_apply, hBl, hBr]
  congr 1
  · split_ifs with hx
    · simp [hA, mulVec, dotProduct, hx]
    · push Not at hx
      obtain ⟨p, hp⟩ := hx
      exact (Finset.sum_eq_zero fun y _ => by
        rw [Finset.prod_eq_zero (Finset.mem_univ p) (dite_eq_right hp.not_gt), zero_mul]).symm
  · split_ifs with hx
    · simp [hA', mulVec, dotProduct, hx]
    · push Not at hx
      obtain ⟨p, hp⟩ := hx
      exact (Finset.sum_eq_zero fun y _ => by
        rw [Finset.prod_eq_zero (Finset.mem_univ p) (dite_eq_right hp.not_ge), zero_mul]).symm

/-- Restriction is compatible with the direct sum, by the block-diagonal matrices
`Matrix.fromBlocks (A p) 0 0 (A' p)`. -/
theorem restrictLE.add {s s' t t' : CoordTensor F ι} (h : s.restrictLE t)
    (h' : s'.restrictLE t') : (s + s').restrictLE (t + t') :=
  let ⟨_, hA⟩ := h
  let ⟨_, hA'⟩ := h'
  ⟨_, coeff_add_eq_kroneckerPi_mulVec hA hA'⟩

/-- If `s` is the restriction of `t` by matrices `A p` and `s'` that of `t'` by matrices `A' p`,
then `s * s'` is the restriction of `t * t'` by the Kronecker products `A p ⊗ₖ A' p`, reindexed by
`finProdFinEquiv`. -/
theorem coeff_mul_eq_kroneckerPi_mulVec {s s' t t' : CoordTensor F ι}
    {A : ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F}
    {A' : ∀ p, Matrix (Fin (s'.dim p)) (Fin (t'.dim p)) F}
    (hA : s.coeff = kroneckerPi A *ᵥ t.coeff) (hA' : s'.coeff = kroneckerPi A' *ᵥ t'.coeff) :
    (s * s').coeff =
      kroneckerPi (fun p => reindex finProdFinEquiv finProdFinEquiv (A p ⊗ₖ A' p)) *ᵥ
        (t * t').coeff := by
  funext x
  rw [coeff_mul, hA, hA']
  simp only [mulVec, dotProduct, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.piCongrRight fun p => finProdFinEquiv)) _ _ fun y => ?_
  simp only [kroneckerPi_apply, reindex_apply, Equiv.trans_apply, Equiv.piCongrRight_apply,
    Pi.map_apply, Equiv.arrowProdEquivProdArrow_symm_apply, submatrix_apply,
    finProdFinEquiv_symm_apply, Equiv.symm_apply_apply, kroneckerMap_apply,
    Finset.prod_mul_distrib, coeff_mul, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv]
  ring

/-- Restriction is compatible with the Kronecker product. See `coeff_mul_eq_kroneckerPi_mulVec` for
the matrices. -/
theorem restrictLE.mul {s s' t t' : CoordTensor F ι} (h : s.restrictLE t)
    (h' : s'.restrictLE t') : (s * s').restrictLE (t * t') := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨A', hA'⟩ := h'
  exact ⟨_, coeff_mul_eq_kroneckerPi_mulVec hA hA'⟩

/-- Restriction is compatible with Kronecker powers. -/
theorem restrictLE.npowRec {s t : CoordTensor F ι} (h : s.restrictLE t) (n : ℕ) :
    (npowRec n s).restrictLE (npowRec n t) := by
  induction n with
  | zero => rw [npowRec.eq_1, npowRec.eq_1]
  | succ n ih =>
    rw [npowRec.eq_2, npowRec.eq_2]
    exact ih.mul h

/-- **Kronecker powers of a restriction.** If `s` is the restriction of `t` by matrices `A p`, then
the Kronecker power `npowRec n s` is the restriction of `npowRec n t` by the iterated Kronecker
products of the `A p`. The entries of these matrices are products of `n` entries of the `A p`, so
they satisfy `P n` for every family `P` of properties such that `1` satisfies `P 0` and multiplying
by an entry of an `A p` leads from `P n` to `P (n + 1)`. -/
theorem exists_coeff_npowRec_eq_kroneckerPi_mulVec_of_mul {P : ℕ → F → Prop}
    {s t : CoordTensor F ι} {A : ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F}
    (h1 : P 0 1) (hmul : ∀ n b, P n b → ∀ p i j, P (n + 1) (b * A p i j))
    (hst : s.coeff = kroneckerPi A *ᵥ t.coeff) (n : ℕ) :
    ∃ B : ∀ p, Matrix (Fin ((npowRec n s).dim p)) (Fin ((npowRec n t).dim p)) F,
      (∀ p i j, P n (B p i j)) ∧ (npowRec n s).coeff = kroneckerPi B *ᵥ (npowRec n t).coeff := by
  induction n with
  | zero =>
    -- The zeroth powers are both the unit tensor `1`, of dimension `1` at every party, restricted
    -- to each other by identities.
    rw [npowRec.eq_1, npowRec.eq_1]
    refine ⟨fun _ => 1, fun p i j => ?_, by rw [kroneckerPi_one, one_mulVec]⟩
    have hij : i = j := Fin.cast_injective (dim_one p) (Subsingleton.elim _ _)
    dsimp only
    rwa [hij, Matrix.one_apply_eq]
  | succ n ih =>
    -- `s ^ (n + 1) = s ^ n * s` is restricted to `t ^ (n + 1) = t ^ n * t` by the Kronecker
    -- products of the matrices of the previous step with the `A p`.
    obtain ⟨B, hB, hBst⟩ := ih
    rw [npowRec.eq_2, npowRec.eq_2]
    refine ⟨fun p => reindex finProdFinEquiv finProdFinEquiv (B p ⊗ₖ A p), fun p i j => ?_,
      coeff_mul_eq_kroneckerPi_mulVec hBst hst⟩
    simp only [reindex_apply, submatrix_apply, kroneckerMap_apply]
    exact hmul n _ (hB _ _ _) _ _ _

/-- **Kronecker powers of a restriction by matrices with entries in a submonoid.** If `s` is the
restriction of `t` by matrices `A p` with entries in a multiplicative submonoid `O`, for instance a
subsemiring, then the Kronecker power `npowRec n s` is the restriction of `npowRec n t` by matrices
with entries in `O`. For dyadic entries over `ℚ`, where the height of the entries grows with the
power, see
`TauCeti.CoordTensor.exists_coeff_npowRec_eq_kroneckerPi_mulVec`. -/
theorem exists_coeff_npowRec_eq_kroneckerPi_mulVec_of_mem {R : Type*} [SetLike R F]
    [SubmonoidClass R F] {O : R} {s t : CoordTensor F ι}
    {A : ∀ p, Matrix (Fin (s.dim p)) (Fin (t.dim p)) F} (hA : ∀ p i j, A p i j ∈ O)
    (hst : s.coeff = kroneckerPi A *ᵥ t.coeff) (n : ℕ) :
    ∃ B : ∀ p, Matrix (Fin ((npowRec n s).dim p)) (Fin ((npowRec n t).dim p)) F,
      (∀ p i j, B p i j ∈ O) ∧ (npowRec n s).coeff = kroneckerPi B *ᵥ (npowRec n t).coeff :=
  exists_coeff_npowRec_eq_kroneckerPi_mulVec_of_mul (P := fun _ x => x ∈ O) (one_mem O)
    (fun _ _ hb p i j => mul_mem hb (hA p i j)) hst n

/-- The image of the coordinates of `Nat.unaryCast r` under a Kronecker product of matrices
`B p`: the sum over `i < r` of the products of the entries of the `B p` in the columns `i`. -/
private theorem kroneckerPi_mulVec_coeff_unaryCast {t : CoordTensor F ι} {r : ℕ}
    (B : ∀ p, Matrix (Fin (t.dim p)) (Fin ((Nat.unaryCast r : CoordTensor F ι).dim p)) F) :
    kroneckerPi B *ᵥ (Nat.unaryCast r : CoordTensor F ι).coeff =
      fun x => ∑ i : Fin r, ∏ p, B p (x p) (Fin.cast (dim_unaryCast r p).symm i) := by
  funext x
  simp only [mulVec, dotProduct, coeff_unaryCast, kroneckerPi_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun p (j : Fin ((Nat.unaryCast r : CoordTensor F ι).dim p)) =>
    B p (x p) j * if (j : ℕ) = i then 1 else 0]
  refine Finset.prod_congr rfl fun p _ => ?_
  have key (j : Fin ((Nat.unaryCast r : CoordTensor F ι).dim p)) :
      ((j : ℕ) = i) ↔ j = Fin.cast (dim_unaryCast r p).symm i := by
    simp [Fin.ext_iff]
  simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A tensor is a restriction of the natural number `Nat.unaryCast r`, the unit tensor `⟨r⟩`,
exactly when it is a sum of `r` products of vectors, one for each party. -/
theorem restrictLE_unaryCast_iff {t : CoordTensor F ι} {r : ℕ} :
    t.restrictLE (Nat.unaryCast r) ↔ t.HasDecomposition r := by
  refine ⟨fun ⟨B, hB⟩ => ⟨fun p x i => B p x (Fin.cast (dim_unaryCast r p).symm i), ?_⟩,
    fun ⟨A, hA⟩ => ⟨fun p => Matrix.of fun x j => A p x (Fin.cast (dim_unaryCast r p) j), ?_⟩⟩
  · rw [hB, kroneckerPi_mulVec_coeff_unaryCast]
  · rw [kroneckerPi_mulVec_coeff_unaryCast, hA]
    simp

end Restriction

/-- Coordinates of a tensor at two index tuples with the same values agree. -/
private theorem coeff_congr (t : CoordTensor F ι) {x y : ∀ p, Fin (t.dim p)}
    (h : ∀ p, (x p : ℕ) = y p) : t.coeff x = t.coeff y :=
  congrArg t.coeff (funext fun p => Fin.ext (h p))

section SemiringLaws

variable [CommSemiring F] [Fintype ι] [DecidableEq ι]

/-! ### The semiring identities up to equivalence -/

/-- The direct sum is commutative up to equivalence: `s + t` and `t + s` are restrictions of each
other, by exchanging the two blocks of indices at every party. -/
theorem antisymmRel_restrictLE_add_comm (s t : CoordTensor F ι) :
    AntisymmRel restrictLE (s + t) (t + s) := by
  refine antisymmRel_restrictLE_of_coeff_eq (fun _ => finAddFlip) fun x => ?_
  have hv (p : ι) : ((finAddFlip (x p) : Fin (t.dim p + s.dim p)) : ℕ) =
      if (x p : ℕ) < s.dim p then t.dim p + x p else x p - s.dim p := by
    induction x p using Fin.addCases <;> simp [finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]
  have hx (p : ι) : (x p : ℕ) < s.dim p + t.dim p := (x p).isLt
  have h₁ : (∀ p, ((finAddFlip (x p) : Fin (t.dim p + s.dim p)) : ℕ) < t.dim p) ↔
      ∀ p, s.dim p ≤ x p :=
    forall_congr' fun p => by have := hx p; rw [hv]; split <;> omega
  have h₂ : (∀ p, t.dim p ≤ ((finAddFlip (x p) : Fin (t.dim p + s.dim p)) : ℕ)) ↔
      ∀ p, (x p : ℕ) < s.dim p :=
    forall_congr' fun p => by have := hx p; rw [hv]; split <;> omega
  rw [coeff_add, coeff_add, add_comm]
  simp only [h₁, h₂]
  congr 1 <;> split_ifs with h <;> first
    | rfl
    | exact coeff_congr _ fun p => by
        have := h p
        simp only [hv]
        split <;> omega

/-- `0` is a left unit for the direct sum up to equivalence. -/
theorem antisymmRel_restrictLE_zero_add (t : CoordTensor F ι) :
    AntisymmRel restrictLE (0 + t) t := by
  refine antisymmRel_restrictLE_of_coeff_eq (fun p => finCongr (Nat.zero_add (t.dim p)))
    fun x => ?_
  rw [coeff_add]
  simp only [coeff_zero, dite_eq_ite, ite_self, zero_add, dim_zero, Nat.zero_le, implies_true,
    dite_true, Nat.sub_zero]
  exact coeff_congr _ fun p => by simp

/-- The natural number `Nat.unaryCast 1` is equivalent to the unit tensor `1`. -/
theorem antisymmRel_restrictLE_unaryCast_one :
    AntisymmRel restrictLE (Nat.unaryCast 1 : CoordTensor F ι) 1 := by
  rw [Nat.unaryCast.eq_2, Nat.unaryCast.eq_1]
  exact antisymmRel_restrictLE_zero_add 1

/-- The direct sum is associative up to equivalence. -/
theorem antisymmRel_restrictLE_add_assoc (s t u : CoordTensor F ι) :
    AntisymmRel restrictLE (s + t + u) (s + (t + u)) := by
  refine antisymmRel_restrictLE_of_coeff_eq
    (fun p => finCongr (Nat.add_assoc (s.dim p) (t.dim p) (u.dim p))) fun x => ?_
  simp only [coeff_add, dim_add, finCongr_apply, Fin.val_cast]
  split_ifs <;> simp only [add_zero, zero_add, add_assoc]
  all_goals first
    | (exfalso; grind)
    | exact coeff_congr _ fun p => by dsimp only; omega
    | (congr 2; exact coeff_congr _ fun p => by dsimp only; omega)

/-- The Kronecker product is commutative up to equivalence: `s * t` and `t * s` are restrictions
of each other, by exchanging the two factors of the index pair at every party. -/
theorem antisymmRel_restrictLE_mul_comm (s t : CoordTensor F ι) :
    AntisymmRel restrictLE (s * t) (t * s) := by
  refine antisymmRel_restrictLE_of_coeff_eq (fun _ => finMulCommEquiv) fun x => ?_
  rw [coeff_mul, coeff_mul, mul_comm]
  -- The equivalence is typed by `(s * t).dim p`, which is `s.dim p * t.dim p` by `dim_mul`, so
  -- `simp` does not match the `Fin.divNat` and `Fin.modNat` lemmas; apply them pointwise.
  exact congrArg₂ (· * ·)
    (congrArg t.coeff (funext fun p => (Fin.divNat_finMulCommEquiv (x p)).symm))
    (congrArg s.coeff (funext fun p => (Fin.modNat_finMulCommEquiv (x p)).symm))

/-- The Kronecker product is associative up to equivalence. -/
theorem antisymmRel_restrictLE_mul_assoc (s t u : CoordTensor F ι) :
    AntisymmRel restrictLE (s * t * u) (s * (t * u)) := by
  refine antisymmRel_restrictLE_of_coeff_eq
    (fun p => finCongr (Nat.mul_assoc (s.dim p) (t.dim p) (u.dim p))) fun x => ?_
  simp only [coeff_mul, mul_assoc]
  congr 1
  · exact coeff_congr _ fun p => by simp [Nat.div_div_eq_div_mul, mul_comm]
  congr 1
  · exact coeff_congr _ fun p => by simp [Nat.mod_mul_left_div_self]
  · exact coeff_congr _ fun p => by simp

/-- The unit tensor `1` is a left unit for the Kronecker product up to equivalence. -/
theorem antisymmRel_restrictLE_one_mul (t : CoordTensor F ι) :
    AntisymmRel restrictLE (1 * t) t := by
  rw [one_mul]

/-- The zero tensor is absorbing for the Kronecker product up to equivalence. -/
theorem antisymmRel_restrictLE_zero_mul (t : CoordTensor F ι) :
    AntisymmRel restrictLE (0 * t) 0 :=
  antisymmRel_restrictLE_of_coeff_eq (fun p => finCongr (Nat.zero_mul (t.dim p))) fun x => by
    simp

/-- The Kronecker product distributes over the direct sum on the right, up to equivalence: an index
of `(s + t) * u` lies in the block of `s * u` or of `t * u` according to its first factor. -/
theorem antisymmRel_restrictLE_add_mul (s t u : CoordTensor F ι) :
    AntisymmRel restrictLE ((s + t) * u) (s * u + t * u) := by
  refine antisymmRel_restrictLE_of_coeff_eq
    (fun p => finCongr (Nat.add_mul (s.dim p) (t.dim p) (u.dim p))) fun x => ?_
  have hu (p : ι) : 0 < u.dim p := Nat.pos_of_mul_pos_left (Fin.pos (x p))
  have c₁ (p : ι) : ((x p).divNat : ℕ) < s.dim p ↔ (x p : ℕ) < s.dim p * u.dim p :=
    Nat.div_lt_iff_lt_mul (hu p)
  have c₂ (p : ι) : s.dim p ≤ ((x p).divNat : ℕ) ↔ s.dim p * u.dim p ≤ (x p : ℕ) :=
    Nat.le_div_iff_mul_le (hu p)
  -- The `t`-block: the first factor is shifted by `s.dim p`, the second is unchanged.
  have ht_block (ht : ∀ p, s.dim p ≤ ((x p).divNat : ℕ)) :
      t.coeff (fun p => ⟨(x p).divNat - s.dim p,
          Nat.sub_lt_left_of_lt_add (ht p) (x p).divNat.isLt⟩) *
        u.coeff (fun p => (x p).modNat) =
      (t * u).coeff (fun p => ⟨x p - s.dim p * u.dim p,
        Nat.sub_lt_left_of_lt_add ((c₂ p).1 (ht p))
          ((x p).isLt.trans_eq (Nat.add_mul (s.dim p) (t.dim p) (u.dim p)))⟩) := by
    rw [coeff_mul]
    congr 1
    · refine coeff_congr _ fun p => ?_
      simp only [Fin.coe_divNat]
      rw [Nat.mul_comm (s.dim p), Nat.sub_mul_div]
    · refine coeff_congr _ fun p => ?_
      have h := (c₂ p).1 (ht p)
      simp only [Fin.coe_modNat]
      rw [Nat.mul_comm (s.dim p)] at h ⊢
      exact (Nat.sub_mul_mod h).symm
  rw [coeff_mul, coeff_add, coeff_add]
  -- Both sides now split on the same two blocks, read on the first factor of `(s + t) * u`.
  simp only [finCongr_apply, Fin.val_cast, dim_mul, ← c₁, ← c₂]
  split_ifs with hs ht ht
  · -- With no party, both blocks are the whole tensor and the identity is `add_mul`.
    rw [add_mul, ht_block ht, coeff_mul s u]
    -- The `s`-blocks read the same coordinates.
    refine congrArg (· + _) (congrArg₂ (· * ·) (coeff_congr _ fun p => ?_)
      (coeff_congr _ fun p => ?_)) <;> simp [Fin.coe_divNat, Fin.coe_modNat]
  · -- The `s`-block: both sides read the same coordinates.
    rw [add_zero, add_zero, coeff_mul]
    exact congrArg₂ (· * ·) (coeff_congr _ fun p => by simp [Fin.coe_divNat])
      (coeff_congr _ fun p => by simp [Fin.coe_modNat])
  · rw [zero_add, zero_add, ht_block ht]
  · -- Neither block: both sides vanish.
    rw [add_zero, zero_mul]

/-- The direct sum is compatible with the equivalence `AntisymmRel restrictLE`: if `s ≈ t` and
`s' ≈ t'`, then `s + s' ≈ t + t'`. -/
theorem antisymmRel_restrictLE_add_congr {s s' t t' : CoordTensor F ι}
    (h : AntisymmRel restrictLE s t) (h' : AntisymmRel restrictLE s' t') :
    AntisymmRel restrictLE (s + s') (t + t') :=
  ⟨h.1.add h'.1, h.2.add h'.2⟩

/-- The Kronecker product is compatible with the equivalence `AntisymmRel restrictLE`: if `s ≈ t`
and `s' ≈ t'`, then `s * s' ≈ t * t'`. -/
theorem antisymmRel_restrictLE_mul_congr {s s' t t' : CoordTensor F ι}
    (h : AntisymmRel restrictLE s t) (h' : AntisymmRel restrictLE s' t') :
    AntisymmRel restrictLE (s * s') (t * t') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

/-- The Kronecker product is commutative and associative up to equivalence, so the factors of a
product of two products can be exchanged: `(s * t) * (u * v) ≈ (s * u) * (t * v)`. -/
theorem antisymmRel_restrictLE_mul_mul_mul_comm (s t u v : CoordTensor F ι) :
    AntisymmRel restrictLE (s * t * (u * v)) (s * u * (t * v)) := by
  -- `(s t)(u v) ≈ s (t (u v)) ≈ s ((t u) v) ≈ s ((u t) v) ≈ s (u (t v)) ≈ (s u)(t v)`.
  refine (antisymmRel_restrictLE_mul_assoc _ _ _).trans ?_
  refine (antisymmRel_restrictLE_mul_congr (.refl _ s)
    (antisymmRel_restrictLE_mul_assoc t u v).symm).trans ?_
  refine (antisymmRel_restrictLE_mul_congr (.refl _ s)
    (antisymmRel_restrictLE_mul_congr (antisymmRel_restrictLE_mul_comm t u) (.refl _ v))).trans ?_
  exact (antisymmRel_restrictLE_mul_congr (.refl _ s)
    (antisymmRel_restrictLE_mul_assoc u t v)).trans
    (antisymmRel_restrictLE_mul_assoc s u (t * v)).symm

/-- The Kronecker power of a product is the product of the Kronecker powers, up to equivalence. -/
theorem antisymmRel_restrictLE_npowRec_mul (s t : CoordTensor F ι) (n : ℕ) :
    AntisymmRel restrictLE (npowRec n (s * t)) (npowRec n s * npowRec n t) := by
  induction n with
  | zero =>
    rw [npowRec, npowRec, npowRec, mul_one]
  | succ n ih =>
    rw [npowRec, npowRec, npowRec]
    exact (antisymmRel_restrictLE_mul_congr ih (.refl _ _)).trans
      (antisymmRel_restrictLE_mul_mul_mul_comm _ _ _ _)

/-- The Kronecker product distributes over the direct sum on the left, up to equivalence. -/
theorem antisymmRel_restrictLE_mul_add (s t u : CoordTensor F ι) :
    AntisymmRel restrictLE (s * (t + u)) (s * t + s * u) := by
  have hc := antisymmRel_restrictLE_mul_comm (F := F) (ι := ι)
  refine ((hc s (t + u)).trans (antisymmRel_restrictLE_add_mul t u s)).trans
    (antisymmRel_restrictLE_add_congr (hc t s) (hc u s))

/-- The unit tensor of a sum is the direct sum of the unit tensors, up to equivalence:
`Nat.unaryCast (a + b)` and `Nat.unaryCast a + Nat.unaryCast b` are restrictions of each other. -/
theorem antisymmRel_restrictLE_unaryCast_add (a b : ℕ) :
    AntisymmRel restrictLE (Nat.unaryCast (a + b) : CoordTensor F ι)
      (Nat.unaryCast a + Nat.unaryCast b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero, Nat.unaryCast.eq_1]
    exact ((antisymmRel_restrictLE_add_comm _ _).trans (antisymmRel_restrictLE_zero_add _)).symm
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.unaryCast.eq_2, Nat.unaryCast.eq_2]
    exact (antisymmRel_restrictLE_add_congr ih ⟨restrictLE_refl 1, restrictLE_refl 1⟩).trans
      (antisymmRel_restrictLE_add_assoc _ _ _)

/-- The unit tensor of a product is the Kronecker product of the unit tensors, up to equivalence:
`Nat.unaryCast (a * b)` and `Nat.unaryCast a * Nat.unaryCast b` are restrictions of each other. -/
theorem antisymmRel_restrictLE_unaryCast_mul (a b : ℕ) :
    AntisymmRel restrictLE (Nat.unaryCast (a * b) : CoordTensor F ι)
      (Nat.unaryCast a * Nat.unaryCast b) := by
  induction a with
  | zero =>
    rw [Nat.zero_mul, Nat.unaryCast.eq_1]
    exact (antisymmRel_restrictLE_zero_mul _).symm
  | succ a ih =>
    -- `⟨a b + b⟩ ≈ ⟨a⟩ ⟨b⟩ + 1 ⟨b⟩ ≈ (⟨a⟩ + 1) ⟨b⟩`.
    rw [Nat.succ_mul, Nat.unaryCast.eq_2]
    exact (antisymmRel_restrictLE_unaryCast_add _ _).trans
      ((antisymmRel_restrictLE_add_congr ih (antisymmRel_restrictLE_one_mul _).symm).trans
        (antisymmRel_restrictLE_add_mul _ _ _).symm)

/-- `f` disjoint copies of `t`, the direct sum `(List.replicate f t).sum`, are equivalent to the
Kronecker product `Nat.unaryCast f * t` of the unit tensor `⟨f⟩` with `t`. -/
theorem antisymmRel_restrictLE_sum_replicate (f : ℕ) (t : CoordTensor F ι) :
    AntisymmRel restrictLE (List.replicate f t).sum (Nat.unaryCast f * t) := by
  induction f with
  | zero =>
    rw [List.replicate_zero, List.sum_nil, Nat.unaryCast.eq_1]
    exact (antisymmRel_restrictLE_zero_mul t).symm
  | succ f ih =>
    -- `t + f ⊙ t ≈ ⟨f⟩ t + 1 t ≈ (⟨f⟩ + 1) t`, where `f ⊙ t` is the sum of `f` copies of `t`.
    rw [List.replicate_succ, List.sum_cons, Nat.unaryCast.eq_2]
    exact (antisymmRel_restrictLE_add_comm _ _).trans
      ((antisymmRel_restrictLE_add_congr ih (antisymmRel_restrictLE_one_mul t).symm).trans
        (antisymmRel_restrictLE_add_mul _ _ _).symm)

/-- If `s` is a restriction of `t`, then `f` disjoint copies of `s` are a restriction of `f`
disjoint copies of `t`. -/
theorem restrictLE.sum_replicate {s t : CoordTensor F ι} (h : s.restrictLE t) (f : ℕ) :
    (List.replicate f s).sum.restrictLE (List.replicate f t).sum :=
  (antisymmRel_restrictLE_sum_replicate f s).1.trans <|
    ((restrictLE_refl _).mul h).trans (antisymmRel_restrictLE_sum_replicate f t).2

/-! ### The zero tensor and the unit tensor -/

/-- A tensor is a restriction of the zero tensor exactly when all its coordinates vanish. -/
@[simp]
theorem restrictLE_zero_iff {t : CoordTensor F ι} : t.restrictLE 0 ↔ t.coeff = 0 := by
  have h0 : (0 : CoordTensor F ι).coeff = 0 := funext fun x => coeff_zero x
  refine ⟨fun h => ?_, fun h => restrictLE_iff.2 ⟨fun _ => 0, ?_⟩⟩
  · obtain ⟨A, hA⟩ := restrictLE_iff.1 h
    rw [hA, h0, mulVec_zero]
  · rw [h, h0, mulVec_zero]

/-- A tensor of which a tensor with a nonzero coordinate is a restriction has a nonzero
coordinate itself. -/
theorem restrictLE.coeff_ne_zero {s t : CoordTensor F ι} (h : s.restrictLE t) (hs : s.coeff ≠ 0) :
    t.coeff ≠ 0 :=
  fun ht => hs (restrictLE_zero_iff.1 (h.trans (restrictLE_zero_iff.2 ht)))

/-- With at least one party, a tensor with a unit coordinate contains the unit tensor `1`. -/
theorem one_restrictLE_of_isUnit_coeff [Nonempty ι] {t : CoordTensor F ι}
    {x : ∀ p, Fin (t.dim p)} (hx : IsUnit (t.coeff x)) :
    (1 : CoordTensor F ι).restrictLE t := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  -- Select the coordinate `x` at every party, scaling by its inverse at the party `p₀`.
  refine restrictLE_iff.2
    ⟨fun p => Matrix.of fun _ y =>
      if y = x p then (Pi.mulSingle p₀ (↑hx.unit⁻¹ : F) : ι → F) p else 0, funext fun z => ?_⟩
  rw [coeff_one, mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [kroneckerPi_apply]
  · intro y _ hy
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hy
    rw [kroneckerPi_apply, Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp]), zero_mul]
  · simp

/-- With at least one party, the zero tensor is a restriction of every tensor: it has no index
tuple. -/
@[simp]
theorem zero_restrictLE [Nonempty ι] (t : CoordTensor F ι) : (0 : CoordTensor F ι).restrictLE t :=
  restrictLE_of_coeff_eq (fun _ i => absurd i.isLt (by simp)) fun x =>
    absurd (x (Classical.arbitrary ι)).isLt (by simp)

/-- With at least one party, `s` is a restriction of the direct sum `s + t`. -/
@[simp]
theorem restrictLE_self_add [Nonempty ι] (s t : CoordTensor F ι) : s.restrictLE (s + t) :=
  (antisymmRel_restrictLE_zero_add s).2.trans <|
    ((zero_restrictLE t).add (restrictLE_refl s)).trans (antisymmRel_restrictLE_add_comm t s).1

/-- With at least one party, the unit tensors `⟨m⟩` grow with `m`. Over a nontrivial commutative
semiring and with at least two parties the converse is
`TauCeti.CoordTensor.unaryCast_restrictLE_unaryCast_iff`. -/
theorem unaryCast_restrictLE_unaryCast [Nonempty ι] {m n : ℕ} (h : m ≤ n) :
    (Nat.unaryCast m : CoordTensor F ι).restrictLE (Nat.unaryCast n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (restrictLE_self_add _ _).trans (antisymmRel_restrictLE_unaryCast_add m k).2

omit [DecidableEq ι] in
/-- With at least one party over a nontrivial commutative semiring, the unit tensor `⟨n⟩` has all
its coordinates zero exactly when `n = 0`. -/
@[simp]
theorem coeff_unaryCast_eq_zero_iff [Nonempty ι] [Nontrivial F] {n : ℕ} :
    (Nat.unaryCast n : CoordTensor F ι).coeff = 0 ↔ n = 0 := by
  classical
  refine ⟨not_imp_not.1 fun hn => ?_, ?_⟩
  · exact (antisymmRel_restrictLE_unaryCast_one.2.trans
      (unaryCast_restrictLE_unaryCast (Nat.one_le_iff_ne_zero.2 hn))).coeff_ne_zero
        coeff_one_ne_zero
  · rintro rfl
    funext x
    simp [coeff_unaryCast]

omit [DecidableEq ι] in
/-- With at least one party over a nontrivial commutative semiring, the unit tensor `⟨n⟩` has a
nonzero coordinate for `n ≠ 0`. -/
theorem coeff_unaryCast_ne_zero [Nonempty ι] [Nontrivial F] {n : ℕ} (hn : n ≠ 0) :
    (Nat.unaryCast n : CoordTensor F ι).coeff ≠ 0 :=
  coeff_unaryCast_eq_zero_iff.not.2 hn

/-- Adding to `s` a tensor `t` with zero coordinates, of any format, gives a tensor equivalent to
`s`. -/
theorem antisymmRel_restrictLE_add_of_coeff_eq_zero (s : CoordTensor F ι) {t : CoordTensor F ι}
    (ht : t.coeff = 0) : AntisymmRel restrictLE (s + t) s := by
  have h0 : (0 : CoordTensor F ι).coeff = 0 := funext fun x => coeff_zero x
  have ht₀ : AntisymmRel restrictLE t 0 :=
    ⟨restrictLE_zero_iff.2 ht, restrictLE_iff.2 ⟨fun _ => 0, by rw [ht, h0, mulVec_zero]⟩⟩
  exact (antisymmRel_restrictLE_add_congr (AntisymmRel.refl _ s) ht₀).trans
    ((antisymmRel_restrictLE_add_comm s 0).trans (antisymmRel_restrictLE_zero_add s))

end SemiringLaws

section Rank

variable [CommSemiring F] [Fintype ι]

/-- The tensor rank (CP rank): the least `r` for which there are factor matrices `A p` with `r`
columns, one for each party, with `t x = ∑ i, ∏ p, A p (x p) i` for every index `x`; that is, `t`
is the sum of the `r` products of the `i`-th columns of the `A p`. With no party a tensor is a
scalar `c`, a decomposition with `r` terms says `c = r`, and the tensor rank of a scalar which is
not a natural number is the junk value `0`. -/
noncomputable def tensorRank (t : CoordTensor F ι) : ℕ :=
  sInf {r | t.HasDecomposition r}

/-- The tensor rank is the least `r` for which `t` has a decomposition with `r` terms. -/
theorem tensorRank_def (t : CoordTensor F ι) : t.tensorRank = sInf {r | t.HasDecomposition r} := by
  rw [tensorRank]

/-- If `t` has a decomposition with some number of terms, it has one with as many terms as its
tensor rank. -/
theorem HasDecomposition.hasDecomposition_tensorRank {t : CoordTensor F ι} {r : ℕ}
    (h : t.HasDecomposition r) : t.HasDecomposition t.tensorRank := by
  rw [tensorRank_def]
  exact Nat.sInf_mem (s := {r | t.HasDecomposition r}) ⟨r, h⟩

/-- A decomposition of `t` whose terms are indexed by a finite type `κ` bounds the tensor rank by
the cardinality of `κ`. -/
theorem tensorRank_le_card {κ : Type*} [Fintype κ] {t : CoordTensor F ι}
    (A : ∀ p, Matrix (Fin (t.dim p)) κ F) (h : t.coeff = fun x => ∑ i, ∏ p, A p (x p) i) :
    t.tensorRank ≤ Fintype.card κ :=
  Nat.sInf_le (hasDecomposition_card A h)

/-- The zero tensor has rank zero for any finite set of parties. -/
@[simp]
theorem tensorRank_zero : (0 : CoordTensor F ι).tensorRank = 0 := by
  simpa using tensorRank_le_card (t := (0 : CoordTensor F ι)) (κ := Fin 0)
    (fun _ => 0) (by funext x; simp)

/-- With at least one party, every tensor is the sum of one product of vectors for each of its
index tuples. -/
private theorem exists_coeff_eq_sum_prod_pi [DecidableEq ι] [Nonempty ι]
    (t : CoordTensor F ι) :
    ∃ A : ∀ p, Matrix (Fin (t.dim p)) (∀ q, Fin (t.dim q)) F,
      t.coeff = fun x => ∑ y, ∏ p, A p (x p) y := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  refine ⟨fun p x y => if x = y p then (if p = p₀ then t.coeff y else 1) else 0, funext fun x => ?_⟩
  simp [Fintype.prod_ite_zero, ← funext_iff]

/-- With at least one party, the tensor rank is at most the number of index tuples. -/
theorem tensorRank_le_prod_dim [Nonempty ι] (t : CoordTensor F ι) :
    t.tensorRank ≤ ∏ p, t.dim p := by
  classical
  obtain ⟨A, hA⟩ := exists_coeff_eq_sum_prod_pi t
  simpa using tensorRank_le_card A hA

/-- With at least one party, `tensorRank t ≤ r` exactly when `t` is a sum of `r` products of
vectors, one for each party. -/
theorem tensorRank_le_iff [Nonempty ι] {t : CoordTensor F ι} {r : ℕ} :
    t.tensorRank ≤ r ↔ t.HasDecomposition r := by
  classical
  refine ⟨fun h => ?_, fun ⟨A, hA⟩ => by simpa using tensorRank_le_card A hA⟩
  obtain ⟨B, hB⟩ := exists_coeff_eq_sum_prod_pi t
  obtain ⟨A, hA⟩ := (hasDecomposition_card B hB).hasDecomposition_tensorRank
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  -- pad the decomposition with `k` zero columns
  refine ⟨fun p x => Fin.append (A p x) 0, ?_⟩
  rw [hA]
  exact funext fun x => (Fin.sum_prod_append_zero fun p => A p (x p)).symm

/-- The tensor rank is the least `r` for which `t` is a restriction of the natural number
`Nat.unaryCast r`, the unit tensor `⟨r⟩`: it is the rank of `t` for the preorder of
restriction. -/
theorem tensorRank_eq_sInf_restrictLE_unaryCast [DecidableEq ι] (t : CoordTensor F ι) :
    t.tensorRank = sInf {r : ℕ | t.restrictLE (Nat.unaryCast r)} := by
  simp only [tensorRank_def, restrictLE_unaryCast_iff]

/-- With no party, a tensor and a restriction of it have decompositions with the same numbers of
terms: a decomposition with `r` terms says that the scalar is `r`, and the two tensors are the
same scalar. -/
theorem hasDecomposition_iff_of_restrictLE_of_isEmpty [DecidableEq ι] [IsEmpty ι]
    {s t : CoordTensor F ι} (h : s.restrictLE t) {r : ℕ} :
    s.HasDecomposition r ↔ t.HasDecomposition r := by
  refine ⟨fun ⟨A, hA⟩ => ⟨fun p => isEmptyElim p, ?_⟩,
    fun ⟨A, hA⟩ => ⟨fun p => isEmptyElim p, ?_⟩⟩
  · funext y
    rw [← coeff_eq_of_restrictLE_of_isEmpty h (fun p => isEmptyElim p), hA]
    simp
  · funext x
    rw [coeff_eq_of_restrictLE_of_isEmpty h x (fun p => isEmptyElim p), hA]
    simp

/-- With at least one party, every tensor is a restriction of the unit tensor `⟨R(t)⟩` of its
tensor rank. -/
theorem restrictLE_unaryCast_tensorRank [DecidableEq ι] [Nonempty ι] (t : CoordTensor F ι) :
    t.restrictLE (Nat.unaryCast t.tensorRank) :=
  restrictLE_unaryCast_iff.2 (tensorRank_le_iff.1 le_rfl)

/-- The tensor rank is monotone under restriction. -/
theorem tensorRank_le_of_restrictLE [DecidableEq ι] {s t : CoordTensor F ι}
    (h : s.restrictLE t) : s.tensorRank ≤ t.tensorRank := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [tensorRank_def, hasDecomposition_iff_of_restrictLE_of_isEmpty h, le_refl]
  · exact tensorRank_le_iff.2 (restrictLE_unaryCast_iff.1
      (h.trans (restrictLE_unaryCast_tensorRank t)))

/-- Equivalent tensors, restrictions of each other, have the same tensor rank. -/
theorem tensorRank_eq_of_antisymmRel [DecidableEq ι] {s t : CoordTensor F ι}
    (h : AntisymmRel restrictLE s t) : s.tensorRank = t.tensorRank :=
  (tensorRank_le_of_restrictLE h.1).antisymm (tensorRank_le_of_restrictLE h.2)

end Rank

end CoordTensor

end TauCeti
