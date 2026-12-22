/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Data.Fin.DistinctPairs
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.Gram.Basic

/-!
# The classical integral roots of type `Dₙ`

This file constructs the classical integral root set of type `Dₙ` and gives the concrete
infrastructure needed to build its pinned integral root datum. The squared-length-two root type and
its reflection API are rank-polymorphic. The enumeration requires `4 ≤ n`, the rank range on which
`TauCeti.DynkinType.Valid` admits `D n` and on which its consumers, the simply connected root datum
of type `Dₙ`, live: the smaller ranks name no type of the classification, `D 2` being reducible and
`D 3` being `A 3`. The simple-root API, including the Gram identity with `CartanMatrix.D n`, the
linear independence, the coordinates and their signs, holds for `2 ≤ n`.

The simple roots come in two numberings. The Bourbaki numbering (`typeDBourbakiSimpleRoot`) puts
the chain roots `e_i - e_(i+1)` at indices `0` to `n - 2` and the fork root `e_(n-2) + e_(n-1)` at
index `n - 1`. The numbering of Mathlib's `CartanMatrix.D n` (`typeDSimpleRoot`) is its reverse:
the fork nodes are `0` and `1` and the branch node is `2`, so index `i` carries the Bourbaki simple
root at index `i.rev`. The pinned root datum uses the second numbering, whose Gram matrix is
`CartanMatrix.D n` itself.

The classical roots are the `2 * n * (n - 1)` vectors `±e_a ±e_b`, `a < b`. They are first
enumerated by a sign and an ordered pair of distinct coordinates: increasing pairs represent
`e_a - e_b`, decreasing pairs represent `e_b + e_a`. The enumeration `typeDRootEquiv` puts the
simple roots first, in the numbering of `CartanMatrix.D n`; the remaining order is explicit but
mathematically immaterial.

Every integral vector of even coordinate sum, in particular every root, is expanded explicitly in
the simple roots. Reflections are constructed directly on the set of squared-length-two vectors and
proved involutive.

## Main definitions and results

* `TauCeti.DynkinType.TypeDRoot` is the set of integral vectors of squared length two.
* `TauCeti.DynkinType.typeDRootSub` and `TauCeti.DynkinType.typeDRootAdd` are the classical roots
  `eᵢ - eⱼ` and `eᵢ + eⱼ`; by `TauCeti.DynkinType.TypeDRoot.exists_eq_single_sub_or_add_or_neg_add`
  every root is one of these or the negative of a sum root.
* `TauCeti.DynkinType.natCard_typeDRoot`: there are `2 * n * (n - 1)` of them in every rank.
* `TauCeti.DynkinType.typeDRootEquiv` enumerates these roots by `Fin (2 * n * (n - 1))`, and
  `TauCeti.DynkinType.typeDBourbakiRootEquiv` is the same enumeration with the simple roots first
  in Bourbaki's order.
* `TauCeti.DynkinType.typeDBourbakiSimpleRoot` gives the Bourbaki-numbered simple roots, computed
  by `TauCeti.DynkinType.typeDBourbakiSimpleRoot_of_add_one_lt` on the chain and by
  `TauCeti.DynkinType.typeDBourbakiSimpleRoot_of_not_add_one_lt` at the fork.
* `TauCeti.DynkinType.typeDSimpleRoot` gives the simple roots in the numbering of
  `CartanMatrix.D n`, computed by `TauCeti.DynkinType.typeDSimpleRoot_zero` and
  `TauCeti.DynkinType.typeDSimpleRoot_of_pos`.
* `TauCeti.DynkinType.sum_smul_typeDSimpleRootCoordinates` expands in that basis every integral
  vector of even coordinate sum, as every root is by `TauCeti.DynkinType.even_sum_typeDRoot`, and
  `TauCeti.DynkinType.typeDSimpleRootCoordinates_eq_of_sum_smul_eq` says the expansion is unique.
  By `TauCeti.DynkinType.typeDSimpleRootCoordinates_nonneg_or_nonpos` the coefficients of a root
  have one sign. The Bourbaki-numbered counterparts carry `Bourbaki` in their names.
* `TauCeti.DynkinType.mem_span_range_typeDSimpleRoot_iff`: their integral span is the lattice of
  integral vectors of even coordinate sum.
* `TauCeti.DynkinType.sum_typeDSimpleRoot` gives their coordinate sums and
  `TauCeti.DynkinType.typeDSimpleRoot_dotProduct_typeDSimpleRoot` their Gram matrix, the Cartan
  matrix `CartanMatrix.D n`.
* `TauCeti.DynkinType.typeDSimpleRoot_mul_transpose_self` packages that Gram identity as a matrix
  product for determinant and scalar-extension arguments.
* `TauCeti.DynkinType.det_typeDBourbakiSimpleRoot_eq_two`: the Bourbaki-ordered simple-root matrix
  has determinant `2`.
* `TauCeti.DynkinType.linearIndependent_typeDSimpleRoot_cast` says that basis stays linearly
  independent over any ring in which `2` is right-regular; `linearIndependent_typeDSimpleRoot` is
  its case `ℤ`.
* `TauCeti.DynkinType.typeDSimpleRootBasis` gives the simple roots as a basis over a commutative
  ring with invertible two; `typeDSimpleRootBasis_repr_apply` computes its coordinates.
* `TauCeti.DynkinType.typeDRootReflectionEquiv` is reflection in a root, acting on the coordinates
  by `TauCeti.DynkinType.typeDSimpleRootCoordinates_typeDRootReflection`.

## References

The coordinates and the Bourbaki numbering follow Bourbaki, *Lie Groups and Lie Algebras,
Chapters 4--6*, Plate IV, and Humphreys, *Introduction to Lie Algebras and Representation Theory*,
section 12.1.
-/

public section

namespace TauCeti

open Function Set Submodule

namespace DynkinType

variable {n : ℕ}

/-! ## Classical roots and their enumeration -/

/-- Ordered pairs of distinct coordinate indices. Increasing pairs encode difference roots and
decreasing pairs encode sum roots. -/
private abbrev TypeDPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- The positive type `Dₙ` root encoded by an ordered pair: `e_a - e_b` for `a < b`, and
`e_b + e_a` for `b < a`. -/
private def typeDPairVector (p : TypeDPair n) : Fin n → ℤ :=
  if p.val.1 < p.val.2 then Pi.single p.val.1 1 - Pi.single p.val.2 1
  else Pi.single p.val.2 1 + Pi.single p.val.1 1

/-- A sign and an ordered pair encode all roots of type `Dₙ`. Sign `0` is positive and sign `1`
is negative. -/
private abbrev TypeDRawIndex (n : ℕ) := Fin 2 × TypeDPair n

private def typeDRawVector (r : TypeDRawIndex n) : Fin n → ℤ :=
  if r.1 = 0 then typeDPairVector r.2 else -typeDPairVector r.2

private lemma typeDPairVector_dotProduct_self (p : TypeDPair n) :
    typeDPairVector p ⬝ᵥ typeDPairVector p = 2 := by
  unfold typeDPairVector
  split_ifs <;> simp [p.property, p.property.symm]

private lemma typeDRawVector_dotProduct_self (r : TypeDRawIndex n) :
    typeDRawVector r ⬝ᵥ typeDRawVector r = 2 := by
  unfold typeDRawVector
  split_ifs <;> simp [typeDPairVector_dotProduct_self]

/-- The integral vectors of squared length two. For `n ≥ 2`, these are exactly the classical
roots `±e_a ±e_b` of type `Dₙ`. -/
abbrev TypeDRoot (n : ℕ) := {x : Fin n → ℤ // x ⬝ᵥ x = 2}

private def typeDRawRoot (r : TypeDRawIndex n) : TypeDRoot n :=
  ⟨typeDRawVector r, typeDRawVector_dotProduct_self r⟩

private lemma support_typeDPairVector (p : TypeDPair n) :
    Function.support (typeDPairVector p) = {p.val.1, p.val.2} := by
  ext i
  unfold typeDPairVector
  split_ifs <;> by_cases hi : i = p.val.1 <;> by_cases hj : i = p.val.2 <;> simp_all

private lemma support_typeDRawVector (r : TypeDRawIndex n) :
    Function.support (typeDRawVector r) = {r.2.val.1, r.2.val.2} := by
  unfold typeDRawVector
  split_ifs <;> simp [support_typeDPairVector]

private lemma typeDRawVector_injective : Injective (typeDRawVector (n := n)) := by
  rintro ⟨s, p⟩ ⟨t, q⟩ h
  have hsupp : ({p.val.1, p.val.2} : Set (Fin n)) = {q.val.1, q.val.2} := by
    rw [← support_typeDRawVector (s, p), ← support_typeDRawVector (t, q), h]
  rcases Set.pair_eq_pair_iff.mp hsupp with hsame | hswap
  · have hpq : p = q := Subtype.ext (Prod.ext hsame.1 hsame.2)
    subst q
    apply Prod.ext
    · apply Fin.ext
      have hv := congrFun h p.val.1
      have hp : p.val.1 ≠ p.val.2 := p.property
      by_cases hlt : p.val.1 < p.val.2 <;> fin_cases s <;> fin_cases t <;>
        simp [typeDRawVector, typeDPairVector, hlt, hp] at hv <;> simp_all
    · rfl
  · have hp : p.val.1 ≠ p.val.2 := p.property
    have qeq : q = (⟨(p.val.2, p.val.1), Ne.symm hp⟩ : TypeDPair n) := by
      apply Subtype.ext
      exact Prod.ext hswap.2.symm hswap.1.symm
    rw [qeq] at h
    exfalso
    have hv₁ := congrFun h p.val.1
    have hv₂ := congrFun h p.val.2
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · fin_cases s <;> fin_cases t <;>
        simp [typeDRawVector, typeDPairVector, hlt, not_lt_of_ge (le_of_lt hlt), hp] at hv₁ hv₂
    · fin_cases s <;> fin_cases t <;>
        simp [typeDRawVector, typeDPairVector, hgt, not_lt_of_ge (le_of_lt hgt), hp] at hv₁ hv₂

private lemma typeDRawRoot_injective : Injective (typeDRawRoot (n := n)) :=
  Subtype.coind_injective _ typeDRawVector_injective

private lemma typeDRoot_sq_le_two (x : TypeDRoot n) (i : Fin n) : x.val i ^ 2 ≤ 2 :=
  (Finset.single_le_sum (fun j _ => sq_nonneg (x.val j)) (Finset.mem_univ i)).trans_eq
    (by simpa [dotProduct, sq] using x.property)

private lemma typeDRoot_support_card (x : TypeDRoot n) :
    (Finset.univ.filter fun i : Fin n => x.val i ≠ 0).card = 2 := by
  have hsquare : ∀ i : Fin n, x.val i ^ 2 = if x.val i = 0 then 0 else 1 := by
    intro i
    split_ifs with hi
    · simp [hi]
    · exact Int.sq_eq_one_of_sq_le_three ((typeDRoot_sq_le_two x i).trans (by norm_num)) hi
  have hsum : ∑ i : Fin n, (if x.val i = 0 then 0 else (1 : ℤ)) = 2 := by
    calc
      _ = ∑ i : Fin n, x.val i ^ 2 := Finset.sum_congr rfl fun i _ => (hsquare i).symm
      _ = x.val ⬝ᵥ x.val := by simp [dotProduct, pow_two]
      _ = 2 := x.property
  have hsum' : ((Finset.univ.filter fun i : Fin n => x.val i ≠ 0).card : ℤ) = 2 := by
    simpa [Finset.sum_ite] using hsum
  exact_mod_cast hsum'

private lemma exists_typeDRawRoot_eq_of_lt (x : TypeDRoot n) {a b : Fin n} (hab : a < b)
    (hsupp : (Finset.univ.filter fun i : Fin n => x.val i ≠ 0) = {a, b})
    (ha : x.val a = 1 ∨ x.val a = -1) (hb : x.val b = 1 ∨ x.val b = -1) :
    ∃ r, typeDRawRoot r = x := by
  have hx : x.val = Pi.single a (x.val a) + Pi.single b (x.val b) := by
    funext i
    by_cases hia : i = a
    · subst hia; simp [hab.ne]
    by_cases hib : i = b
    · subst hib; simp [hab.ne']
    have hi : i ∉ Finset.univ.filter fun i : Fin n => x.val i ≠ 0 := by simp [hsupp, hia, hib]
    simpa [hia, hib] using hi
  have hba : ¬b < a := hab.not_gt
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hx
  · exact ⟨(0, ⟨(b, a), hab.ne'⟩), Subtype.ext <| by
      simp [typeDRawRoot, typeDRawVector, typeDPairVector, hba, hx]⟩
  · exact ⟨(0, ⟨(a, b), hab.ne⟩), Subtype.ext <| by
      simp [typeDRawRoot, typeDRawVector, typeDPairVector, hab, hx, Pi.single_neg, sub_eq_add_neg]⟩
  · exact ⟨(1, ⟨(a, b), hab.ne⟩), Subtype.ext <| by
      simp [typeDRawRoot, typeDRawVector, typeDPairVector, hab, hx, Pi.single_neg]; abel⟩
  · exact ⟨(1, ⟨(b, a), hab.ne'⟩), Subtype.ext <| by
      simp [typeDRawRoot, typeDRawVector, typeDPairVector, hba, hx, Pi.single_neg]; abel⟩

private lemma typeDRawRoot_surjective : Surjective (typeDRawRoot (n := n)) := by
  intro x
  obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp (typeDRoot_support_card x)
  have h : ∀ i ∈ ({a, b} : Finset (Fin n)), x.val i = 1 ∨ x.val i = -1 := fun i hi =>
    sq_eq_one_iff.mp <| Int.sq_eq_one_of_sq_le_three
      ((typeDRoot_sq_le_two x i).trans (by norm_num)) (Finset.mem_filter.mp (hsupp ▸ hi :)).2
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact exists_typeDRawRoot_eq_of_lt x hab hsupp (h a (by simp)) (h b (by simp))
  · exact exists_typeDRawRoot_eq_of_lt x hba (by simpa [Finset.pair_comm] using hsupp)
      (h b (by simp)) (h a (by simp))

/-- The explicit signed-pair model enumerates every integral vector of squared length two. -/
private noncomputable def typeDRawRootEquiv (n : ℕ) : TypeDRawIndex n ≃ TypeDRoot n :=
  Equiv.ofBijective typeDRawRoot ⟨typeDRawRoot_injective, typeDRawRoot_surjective⟩

/-- There are finitely many integral vectors of squared length two. -/
instance instFiniteTypeDRoot (n : ℕ) : Finite (TypeDRoot n) :=
  .of_equiv _ (typeDRawRootEquiv n)

/-- There are no roots of type `D₁`: no vector of `ℤ¹` has squared length two. -/
instance instIsEmptyTypeDRootOne : IsEmpty (TypeDRoot 1) :=
  have : IsEmpty (TypeDPair 1) := ⟨fun p => p.property (Subsingleton.elim _ _)⟩
  (typeDRawRootEquiv 1).symm.isEmpty

/-- **There are `2 * n * (n - 1)` integral vectors of squared length two in `ℤⁿ`**, in every
rank: each is determined by a sign and an ordered pair of distinct coordinates. -/
theorem natCard_typeDRoot (n : ℕ) : Nat.card (TypeDRoot n) = 2 * n * (n - 1) := by
  rw [← Nat.card_congr (typeDRawRootEquiv n), Nat.card_prod,
    Nat.card_congr (finDistinctPairsEquiv n), Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  ring

/-- Every classical type-`D` root has one of the three coordinate shapes
`eᵢ - eⱼ`, `eᵢ + eⱼ`, or `-eᵢ - eⱼ`, for distinct coordinates `i` and `j`.

The fourth apparent sign choice is a difference root with the two coordinates exchanged. -/
theorem TypeDRoot.exists_eq_single_sub_or_add_or_neg_add (x : TypeDRoot n) :
    ∃ i j : Fin n, i ≠ j ∧
      (x.val = Pi.single i 1 - Pi.single j 1 ∨
        x.val = Pi.single i 1 + Pi.single j 1 ∨
        x.val = -(Pi.single i 1 + Pi.single j 1)) := by
  obtain ⟨⟨s, p⟩, hx⟩ := typeDRawRoot_surjective x
  have hxv : x.val = typeDRawVector (s, p) := (congrArg Subtype.val hx).symm
  let i := p.val.1
  let j := p.val.2
  have hij : i ≠ j := p.property
  by_cases hp : i < j
  · by_cases hs : s = 0
    · refine ⟨i, j, hij, Or.inl ?_⟩
      simpa [typeDRawVector, hs, typeDPairVector, hp, i, j] using hxv
    · refine ⟨j, i, hij.symm, Or.inl ?_⟩
      calc
        x.val = -(Pi.single i 1 - Pi.single j 1) := by
          simpa [typeDRawVector, hs, typeDPairVector, hp, i, j] using hxv
        _ = Pi.single j 1 - Pi.single i 1 := by abel
  · by_cases hs : s = 0
    · refine ⟨j, i, hij.symm, Or.inr (Or.inl ?_)⟩
      simpa [typeDRawVector, hs, typeDPairVector, hp, i, j] using hxv
    · refine ⟨j, i, hij.symm, Or.inr (Or.inr ?_)⟩
      simpa [typeDRawVector, hs, typeDPairVector, hp, i, j] using hxv

/-- The classical root `eᵢ - eⱼ`. -/
def typeDRootSub {i j : Fin n} (hij : i ≠ j) : TypeDRoot n :=
  ⟨Pi.single i 1 - Pi.single j 1, by simp [dotProduct_sub, hij, hij.symm]⟩

/-- The coordinates of the classical root `eᵢ - eⱼ`. -/
@[simp]
theorem coe_typeDRootSub {i j : Fin n} (hij : i ≠ j) :
    (typeDRootSub hij : Fin n → ℤ) = Pi.single i 1 - Pi.single j 1 :=
  (rfl)

/-- The classical root `eᵢ + eⱼ`. -/
def typeDRootAdd {i j : Fin n} (hij : i ≠ j) : TypeDRoot n :=
  ⟨Pi.single i 1 + Pi.single j 1, by simp [dotProduct_add, hij, hij.symm]⟩

/-- The coordinates of the classical root `eᵢ + eⱼ`. -/
@[simp]
theorem coe_typeDRootAdd {i j : Fin n} (hij : i ≠ j) :
    (typeDRootAdd hij : Fin n → ℤ) = Pi.single i 1 + Pi.single j 1 :=
  (rfl)

/-! ### The Bourbaki order -/

/-- Enumerate ordered distinct pairs by their nonzero cyclic difference first, then their source
(`finDistinctPairsEquiv`). -/
private def typeDPairFinEquiv (n : ℕ) : TypeDPair n ≃ Fin (n * (n - 1)) :=
  (finDistinctPairsEquiv n).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm (n - 1) n)))

/-- The numerical value of the pair enumeration: the source index runs fastest, the cyclic
difference of the pair slowest. -/
private lemma typeDPairFinEquiv_val (p : TypeDPair n) :
    (typeDPairFinEquiv n p : ℕ) = (p.val.1 : ℕ) + n * (((p.val.2 - p.val.1 : Fin n) : ℕ) - 1) := by
  simp [typeDPairFinEquiv, finProdFinEquiv, finDistinctPairsEquiv_apply_fst_val]

private def typeDChainEndIndex (n : ℕ) (hn : 2 ≤ n) : Fin (n * (n - 1)) :=
  ⟨n - 1, lt_mul_of_one_lt_left (by omega) hn⟩

private def typeDForkOldIndex (n : ℕ) (hn : 2 ≤ n) : Fin (n * (n - 1)) :=
  ⟨n * (n - 1) - 1, Nat.sub_lt (mul_pos (by omega) (by omega)) (by omega)⟩

/-- The pair enumeration with the fork root moved directly after the `n - 1` chain roots. -/
private def typeDBourbakiPairEquiv (n : ℕ) (hn : 2 ≤ n) :
    TypeDPair n ≃ Fin (n * (n - 1)) :=
  (typeDPairFinEquiv n).trans
    (Equiv.swap (typeDChainEndIndex n hn) (typeDForkOldIndex n hn))

/-- The explicit signed-pair enumeration of all `2 * n * (n - 1)` roots, with positive roots
before negative roots and the Bourbaki simple roots in the first `n` positions. -/
private def typeDRawFinEquiv (n : ℕ) (hn : 2 ≤ n) :
    TypeDRawIndex n ≃ Fin (2 * n * (n - 1)) :=
  ((Equiv.refl (Fin 2)).prodCongr (typeDBourbakiPairEquiv n hn)).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

/-- Enumerate the `2 * n * (n - 1)` roots of type `Dₙ`, with the Bourbaki simple roots first. -/
noncomputable def typeDBourbakiRootEquiv (n : ℕ) (hn : 4 ≤ n) :
    Fin (2 * n * (n - 1)) ≃ TypeDRoot n :=
  (typeDRawFinEquiv n (by omega)).symm.trans (typeDRawRootEquiv n)

private lemma typeDBourbakiRootEquiv_apply (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1))) :
    typeDBourbakiRootEquiv n hn k = typeDRawRoot ((typeDRawFinEquiv n (by omega)).symm k) := rfl

/-- There is room for the first `n` indices in the type `Dₙ` enumeration of `2 * n * (n - 1)`
roots. -/
private lemma typeD_le_two_mul_mul (hn : 2 ≤ n) : n ≤ 2 * n * (n - 1) :=
  (Nat.le_mul_of_pos_left n two_pos).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- The `i`-th simple root occupies root index `i`. -/
def typeDSimpleIndex (n : ℕ) (hn : 4 ≤ n) (i : Fin n) : Fin (2 * n * (n - 1)) :=
  Fin.castLE (typeD_le_two_mul_mul (by omega)) i

/-- The root index of the `i`-th simple root has value `i`. -/
@[simp] lemma typeDSimpleIndex_val (hn : 4 ≤ n) (i : Fin n) :
    (typeDSimpleIndex n hn i : ℕ) = i := by
  simp [typeDSimpleIndex]

/-- Distinct simple roots occupy distinct root indices. -/
lemma typeDSimpleIndex_injective (hn : 4 ≤ n) : Injective (typeDSimpleIndex n hn) :=
  Fin.castLE_injective (typeD_le_two_mul_mul (by omega))

private def typeDSimpleRawIndex (n : ℕ) (hn : 4 ≤ n) (i : Fin n) : TypeDRawIndex n :=
  if h : (i : ℕ) + 1 < n then
    (0, ⟨(i, ⟨(i : ℕ) + 1, h⟩), by simp [Fin.ext_iff]⟩)
  else
    (0, ⟨(⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩), by simp [Fin.ext_iff]; omega⟩)

private lemma typeDPairFinEquiv_chain (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    typeDPairFinEquiv n
        ⟨(i, ⟨(i : ℕ) + 1, hi⟩), by simp [Fin.ext_iff]⟩ =
      ⟨i, lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right n (by omega))⟩ := by
  ext
  rw [typeDPairFinEquiv_val, Fin.sub_val_of_le (by simp [Fin.le_def])]
  simp

private lemma typeDPairFinEquiv_fork (hn : 2 ≤ n) :
    typeDPairFinEquiv n
        ⟨(⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩), by simp [Fin.ext_iff]; omega⟩ =
      typeDForkOldIndex n hn := by
  ext
  rw [typeDPairFinEquiv_val, Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def]; omega)]
  simp only [typeDForkOldIndex]
  have hsub : n + (n - 2) - (n - 1) - 1 = n - 2 := by omega
  have hpred : n - 1 = n - 2 + 1 := by omega
  rw [hsub, hpred, Nat.mul_succ]
  omega

private lemma typeDRawFinEquiv_simple (hn : 4 ≤ n) (i : Fin n) :
    typeDRawFinEquiv n (by omega) (typeDSimpleRawIndex n hn i) = typeDSimpleIndex n hn i := by
  have hle : n ≤ n * (n - 1) := Nat.le_mul_of_pos_right n (by omega)
  ext
  rw [typeDSimpleIndex_val]
  unfold typeDSimpleRawIndex
  split_ifs with hi
  all_goals simp only [typeDRawFinEquiv, typeDBourbakiPairEquiv, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
  · rw [typeDPairFinEquiv_chain i hi, Equiv.swap_apply_of_ne_of_ne]
    · rfl
    all_goals simp [Fin.ext_iff, typeDChainEndIndex, typeDForkOldIndex]; omega
  · rw [typeDPairFinEquiv_fork (by omega), Equiv.swap_apply_right]
    simp [finProdFinEquiv, typeDChainEndIndex]
    omega

private lemma typeDBourbakiRootEquiv_simple (hn : 4 ≤ n) (i : Fin n) :
    typeDBourbakiRootEquiv n hn (typeDSimpleIndex n hn i) =
      typeDRawRoot (typeDSimpleRawIndex n hn i) := by
  rw [typeDBourbakiRootEquiv_apply, ← typeDRawFinEquiv_simple, Equiv.symm_apply_apply]

/-! ## The Bourbaki simple roots -/

/-- The Bourbaki-numbered simple roots of type `Dₙ` in classical orthogonal coordinates. -/
def typeDBourbakiSimpleRoot (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n → ℤ :=
  if h : (i : ℕ) + 1 < n then
    Pi.single i 1 - Pi.single ⟨(i : ℕ) + 1, h⟩ 1
  else
    Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1

/-- The chain simple roots of type `Dₙ`, the `Fin`-indices `0` to `n - 2`: the `i`-th one is
`e_i - e_{i+1}`. Here and below both the simple roots and the coordinates `e_j` are indexed from
zero, so `Fin`-index `i` is Bourbaki node `i + 1`. -/
@[simp] theorem typeDBourbakiSimpleRoot_of_add_one_lt (hn : 2 ≤ n) {i : Fin n}
    (hi : (i : ℕ) + 1 < n) :
    typeDBourbakiSimpleRoot n hn i = Pi.single i 1 - Pi.single ⟨(i : ℕ) + 1, hi⟩ 1 :=
  dite_eq_left hi

/-- The fork simple root of type `Dₙ`, the `Fin`-index `n - 1` and so Bourbaki node `n`: in the
zero-based coordinates it is `e_{n-2} + e_{n-1}`, the only simple root that is not a difference of
two coordinates. -/
@[simp] theorem typeDBourbakiSimpleRoot_of_not_add_one_lt (hn : 2 ≤ n) {i : Fin n} (hi : ¬(i : ℕ) +
    1 < n) :
    typeDBourbakiSimpleRoot n hn i =
      Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1 :=
  dite_eq_right hi

/-- The coordinate sum of a Bourbaki simple root of type `Dₙ`: a chain root `eᵢ - eᵢ₊₁` has sum
zero and the fork root `e_{n-2} + e_{n-1}` has sum two. In particular every simple root has even
coordinate sum. -/
@[simp]
theorem sum_typeDBourbakiSimpleRoot (hn : 2 ≤ n) (i : Fin n) :
    ∑ j : Fin n, typeDBourbakiSimpleRoot n hn i j = if (i : ℕ) + 1 < n then 0 else 2 := by
  split_ifs with hi
  · simp only [typeDBourbakiSimpleRoot_of_add_one_lt hn hi, Pi.sub_apply, Finset.sum_sub_distrib,
      Fintype.sum_pi_single', sub_self]
  · simp only [typeDBourbakiSimpleRoot_of_not_add_one_lt hn hi, Pi.add_apply,
      Finset.sum_add_distrib,
      Fintype.sum_pi_single', one_add_one_eq_two]

/-- Every simple root has even coordinate sum. -/
theorem even_sum_typeDBourbakiSimpleRoot (hn : 2 ≤ n) (i : Fin n) :
    Even (∑ j : Fin n, typeDBourbakiSimpleRoot n hn i j) := by
  rw [sum_typeDBourbakiSimpleRoot hn i]
  split_ifs <;> simp

/-- Every integral combination of the simple roots has even coordinate sum. -/
theorem even_sum_sum_smul_typeDBourbakiSimpleRoot (hn : 2 ≤ n) (c : Fin n → ℤ) :
    Even (∑ j : Fin n, (∑ i : Fin n, c i • typeDBourbakiSimpleRoot n hn i) j) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.even_sum _ fun i _ => by
    rw [← Finset.mul_sum]
    exact (even_sum_typeDBourbakiSimpleRoot hn i).mul_left (c i)

/-! ## The Gram matrix of the Bourbaki simple roots -/

/-- **The simple roots of type `Dₙ` have the Cartan matrix as Gram matrix.** Type `Dₙ` is simply
laced and its roots have squared length two, so the coroot of a root is the root itself and the
Cartan integer `⟨αᵢ, αⱼ^∨⟩` is the classical dot product. -/
@[simp]
theorem typeDBourbakiSimpleRoot_dotProduct_typeDBourbakiSimpleRoot (hn : 2 ≤ n) (i j : Fin n) :
    typeDBourbakiSimpleRoot n hn i ⬝ᵥ typeDBourbakiSimpleRoot n hn j =
      CartanMatrix.D n i.rev j.rev := by
  by_cases hi : (i : ℕ) + 1 < n <;> by_cases hj : (j : ℕ) + 1 < n <;>
    simp [hi, hj, Pi.single_apply, Fin.ext_iff, CartanMatrix.D, Fin.val_rev] <;>
    grind

/-! The simple-root Gram matrix is the type-D Cartan matrix. -/

/-- The matrix of type-D simple roots times its transpose is the type-D Cartan matrix:
the Gram identity whose determinant gives the type-D determinant-square calculation. -/
theorem typeDBourbakiSimpleRoot_mul_transpose_self (hn : 2 ≤ n) :
    Matrix.of (typeDBourbakiSimpleRoot n hn) *
        Matrix.transpose (Matrix.of (typeDBourbakiSimpleRoot n hn)) =
      (CartanMatrix.D n).submatrix Fin.rev Fin.rev := by
  ext i j
  rw [Matrix.mul_apply, Matrix.submatrix_apply,
    ← typeDBourbakiSimpleRoot_dotProduct_typeDBourbakiSimpleRoot hn i j]
  simp [dotProduct]

/-- The determinant of the type-D Cartan matrix is the square of the simple-root determinant. -/
theorem det_cartanMatrixD_eq_det_typeDBourbakiSimpleRoot_sq (hn : 2 ≤ n) :
    (CartanMatrix.D n).det = (Matrix.of (typeDBourbakiSimpleRoot n hn)).det ^ 2 := by
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
  change ((CartanMatrix.D n).submatrix Fin.rev Fin.rev).det = _
  rw [← typeDBourbakiSimpleRoot_mul_transpose_self hn, Matrix.det_mul, Matrix.det_transpose, sq]

/-- The simple-root matrix of type `Dₙ` has determinant `2`. -/
@[simp]
theorem det_typeDBourbakiSimpleRoot_eq_two (hn : 2 ≤ n) : (Matrix.of (typeDBourbakiSimpleRoot n
    hn)).det = 2 := by
  set A := Matrix.of (typeDBourbakiSimpleRoot n hn)
  have hlp : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
  -- Subtracting the chain row `e_(n-2) - e_(n-1)` from the fork row leaves `2 e_(n-1)`, so the
  -- matrix becomes upper triangular with diagonal `1, …, 1, 2`.
  have key : ∀ i j : Fin n, A.updateRow ⟨n - 1, by omega⟩
      (A ⟨n - 1, by omega⟩ + (-1 : ℤ) • A ⟨n - 2, by omega⟩) i j =
        if (j : ℕ) = i then (if (i : ℕ) + 1 < n then 1 else 2)
        else if (j : ℕ) = i + 1 then -1 else 0 := by
    intro i j
    by_cases hi : (i : ℕ) + 1 < n
    · rw [Matrix.updateRow_ne (by simp [Fin.ext_iff]; omega)]
      simp only [A, Matrix.of_apply]
      rw [typeDBourbakiSimpleRoot_of_add_one_lt hn hi]
      simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]; grind
    · have hi_last : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi_last, Matrix.updateRow_self]
      simp only [A, Pi.add_apply, Pi.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [typeDBourbakiSimpleRoot_of_not_add_one_lt hn (by simp; omega),
        typeDBourbakiSimpleRoot_of_add_one_lt hn (by simp; omega)]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]; grind
  rw [← Matrix.det_updateRow_add_smul_self A hlp (-1), Matrix.det_of_isUpperTriangular
    (fun i j (hij : j < i) => by rw [key]; grind), Finset.prod_eq_single ⟨n - 1, by omega⟩
    (fun i _ hi => by rw [key]; grind) (by simp), key]
  simp; omega

/-- The first `n` entries of `typeDBourbakiRootEquiv` are the Bourbaki-numbered simple roots. -/
@[simp] theorem typeDBourbakiRootEquiv_apply_typeDSimpleIndex (hn : 4 ≤ n) (i : Fin n) :
    (typeDBourbakiRootEquiv n hn (typeDSimpleIndex n hn i)).val = typeDBourbakiSimpleRoot n (by
        omega) i := by
  rw [typeDBourbakiRootEquiv_simple]
  have hlast : ¬n - 1 < n - 2 := by omega
  by_cases hi : (i : ℕ) + 1 < n <;> simp [typeDSimpleRawIndex, typeDRawRoot, typeDRawVector,
    typeDPairVector, hi, Fin.lt_def, hlast]

/-! ## Coordinates in the simple-root basis -/

/-- The coordinate sum of a squared-length-two integral vector is even: it differs from
`x ⬝ᵥ x = 2` by a sum of products of consecutive integers. -/
theorem even_sum_typeDRoot (x : TypeDRoot n) : Even (∑ i : Fin n, x.val i) := by
  have h : ∑ i : Fin n, x.val i = x.val ⬝ᵥ x.val - ∑ i : Fin n, x.val i * (x.val i - 1) := by
    simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [h, x.property]
  exact even_two.sub (Finset.even_sum _ fun i _ => Int.even_mul_pred_self _)

/-- Half the sum of the classical coordinates, rounded down. It is exact when the coordinate sum
is even, as it is on the type `Dₙ` roots. -/
private def typeDHalfTotal (v : Fin n → ℤ) : ℤ := (∑ i : Fin n, v i) / 2

private lemma two_mul_typeDHalfTotal {v : Fin n → ℤ} (hv : Even (∑ i : Fin n, v i)) :
    2 * typeDHalfTotal v = ∑ i : Fin n, v i :=
  Int.two_mul_ediv_two_of_even hv

/-- The coefficients of an integral vector in the Bourbaki simple-root basis of type `Dₙ`. They
expand the vector in that basis whenever its coordinate sum is even
(`TauCeti.DynkinType.sum_smul_typeDBourbakiSimpleRootCoordinates`),
in particular for every root; for a
vector of odd coordinate sum they are meaningless. -/
def typeDBourbakiSimpleRootCoordinates (n : ℕ) (hn : 2 ≤ n) (v : Fin n → ℤ) : Fin n → ℤ := fun k =>
  if (k : ℕ) + 2 < n then ∑ j ∈ Finset.Iic k, v j
  else if (k : ℕ) + 1 < n then typeDHalfTotal v - v ⟨n - 1, by omega⟩
  else typeDHalfTotal v

/-- On the chain of the Bourbaki numbering except its last node, that is, for `k + 2 < n`, the
coefficients are the partial sums of the entries. -/
theorem typeDBourbakiSimpleRootCoordinates_of_add_two_lt (hn : 2 ≤ n) (v : Fin n → ℤ) {k : Fin n}
    (hk : (k : ℕ) + 2 < n) :
    typeDBourbakiSimpleRootCoordinates n hn v k = ∑ j ∈ Finset.Iic k, v j :=
  ite_eq_left hk

/-- At the last chain node of the Bourbaki numbering, twice the coefficient is the sum of the
entries minus twice the last entry. -/
theorem two_mul_typeDBourbakiSimpleRootCoordinates_of_add_two_eq (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : Even (∑ i, v i)) {k : Fin n} (hk : (k : ℕ) + 2 = n) :
    2 * typeDBourbakiSimpleRootCoordinates n hn v k = ∑ i, v i - 2 * v ⟨n - 1, by omega⟩ := by
  rw [typeDBourbakiSimpleRootCoordinates, ite_eq_right (by omega), ite_eq_left (by omega), mul_sub,
    two_mul_typeDHalfTotal hv]

/-- At the last node of the Bourbaki numbering, twice the coefficient is the sum of the entries. -/
theorem two_mul_typeDBourbakiSimpleRootCoordinates_of_add_one_eq (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : Even (∑ i, v i)) {k : Fin n} (hk : (k : ℕ) + 1 = n) :
    2 * typeDBourbakiSimpleRootCoordinates n hn v k = ∑ i, v i := by
  rw [typeDBourbakiSimpleRootCoordinates, ite_eq_right (by omega), ite_eq_right (by omega),
    two_mul_typeDHalfTotal hv]

/-! ## The doubled fundamental coweights

The coefficients of a root in the Bourbaki simple-root basis are read off the classical vector by
pairing it against an explicit integral family, twice the fundamental coweights. Halving is
unavoidable — the last two fundamental coweights of type `Dₙ` are not integral vectors — and
doubling is harmless, since `ℤ` is torsion free. That one family does two jobs: it is a dual family
for the simple roots up to the factor two, which gives their linear independence, and it exhibits
twice the coefficient map as the restriction of a linear map, which shows that the coefficients
expand every vector of even coordinate sum. -/

/-- Twice the `k`-th fundamental coweight of type `Dₙ`, in classical orthogonal coordinates. The
last two fundamental coweights of type `Dₙ` are half-integral, so the doubling is what keeps this
family inside `ℤ ^ n`; over `ℤ` it is still enough to separate the simple roots. -/
private def typeDDoubleCoweight (n : ℕ) (k : Fin n) : Fin n → ℤ := fun j =>
  if (k : ℕ) + 2 < n then (if (j : ℕ) ≤ (k : ℕ) then 2 else 0)
  else if (k : ℕ) + 1 < n then (if (j : ℕ) + 1 = n then -1 else 1)
  else 1

/-- The doubled fundamental coweights are dual to the simple roots, up to the factor two. -/
private lemma typeDDoubleCoweight_dotProduct_typeDBourbakiSimpleRoot (hn : 2 ≤ n) (k i : Fin n) :
    typeDDoubleCoweight n k ⬝ᵥ typeDBourbakiSimpleRoot n hn i = if (k : ℕ) = (i : ℕ) then 2 else 0
        := by
  by_cases hi : (i : ℕ) + 1 < n
  · rw [typeDBourbakiSimpleRoot_of_add_one_lt hn hi, dotProduct_sub, dotProduct_single,
      dotProduct_single]
    simp only [typeDDoubleCoweight, mul_one]
    split_ifs <;> omega
  · rw [typeDBourbakiSimpleRoot_of_not_add_one_lt hn hi, dotProduct_add, dotProduct_single,
      dotProduct_single]
    simp only [typeDDoubleCoweight, mul_one]
    split_ifs <;> omega

private lemma cast_typeDDoubleCoweight_dotProduct_cast_typeDBourbakiSimpleRoot {R : Type*} [Ring R]
    (hn : 2 ≤ n) (k i : Fin n) :
    (fun j => (typeDDoubleCoweight n k j : R)) ⬝ᵥ
      (fun j => (typeDBourbakiSimpleRoot n hn i j : R)) = if k = i then 2 else 0 := by
  calc
    _ = ((typeDDoubleCoweight n k ⬝ᵥ typeDBourbakiSimpleRoot n hn i : ℤ) : R) :=
      ((Int.castRingHom R).map_dotProduct _ _).symm
    _ = _ := by simp [typeDDoubleCoweight_dotProduct_typeDBourbakiSimpleRoot, Fin.val_inj]

private lemma cast_typeDDoubleCoweight_dotProduct {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (a : Fin n → R) (k : Fin n) :
    (fun j => (typeDDoubleCoweight n k j : R)) ⬝ᵥ a =
      if (k : ℕ) + 2 < n then 2 * ∑ j ∈ Finset.Iic k, a j
      else if (k : ℕ) + 1 < n then (∑ j, a j) - 2 * a ⟨n - 1, by omega⟩
      else ∑ j, a j := by
  simp only [typeDDoubleCoweight, dotProduct]
  split_ifs with h₁ h₂
  · simp only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero, ite_mul, zero_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  · have hterm (j : Fin n) :
        ((if (j : ℕ) + 1 = n then (-1 : ℤ) else 1) : R) * a j =
          a j - 2 * if j = ⟨n - 1, by omega⟩ then a j else 0 := by
      have hj : (j : ℕ) + 1 = n ↔ j = ⟨n - 1, by omega⟩ := by
        simp only [Fin.ext_iff]
        omega
      by_cases hlast : (j : ℕ) + 1 = n
      · simp only [ite_eq_left hlast, ite_eq_left (hj.mp hlast), Int.cast_neg, Int.cast_one]
        ring
      · simp only [ite_eq_right hlast, ite_eq_right (mt hj.mpr hlast)]
        ring
    simp only [Int.cast_ite, Int.cast_neg, Int.cast_one] at hterm ⊢
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  · simp

/-- Pairing an integral combination of the simple roots against a doubled fundamental coweight
isolates twice the corresponding coefficient. -/
private lemma typeDDoubleCoweight_dotProduct_sum_smul (hn : 2 ≤ n) (c : Fin n → ℤ) (k : Fin n) :
    typeDDoubleCoweight n k ⬝ᵥ ∑ i : Fin n, c i • typeDBourbakiSimpleRoot n hn i = 2 * c k := by
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, typeDDoubleCoweight_dotProduct_typeDBourbakiSimpleRoot,
    Fin.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **The Bourbaki simple roots of type `Dₙ` are linearly independent over any ring in which `2`
is right-regular.** The doubled fundamental coweights pair with them diagonally, by `2`. -/
theorem linearIndependent_typeDBourbakiSimpleRoot_cast {R : Type*} [Ring R]
    (h2 : IsRightRegular (2 : R)) (hn : 2 ≤ n) :
    LinearIndependent R (fun i j => (typeDBourbakiSimpleRoot n hn i j : R)) := by
  have hpair (i k : Fin n) :
      (fun j => (typeDBourbakiSimpleRoot n hn i j : R)) ⬝ᵥ
        (fun j => (typeDDoubleCoweight n k j : R)) = if k = i then 2 else 0 := by
    calc
      _ = ((typeDBourbakiSimpleRoot n hn i ⬝ᵥ typeDDoubleCoweight n k : ℤ) : R) :=
        ((Int.castRingHom R).map_dotProduct _ _).symm
      _ = ((typeDDoubleCoweight n k ⬝ᵥ typeDBourbakiSimpleRoot n hn i : ℤ) : R) := by
        rw [dotProduct_comm]
      _ = _ := ((Int.castRingHom R).map_dotProduct _ _).trans
        (cast_typeDDoubleCoweight_dotProduct_cast_typeDBourbakiSimpleRoot hn k i)
  exact linearIndependent_of_dotProduct_diagonal (c := fun _ => 2)
    (w := fun k j => (typeDDoubleCoweight n k j : R)) (fun _ => h2)
    (fun i => by rw [hpair]; simp)
    (fun i j hij => by rw [hpair]; simp [Ne.symm hij])

/-- **The Bourbaki simple roots of type `Dₙ` are linearly independent** over `ℤ`. -/
theorem linearIndependent_typeDBourbakiSimpleRoot (hn : 2 ≤ n) :
    LinearIndependent ℤ (typeDBourbakiSimpleRoot n hn) :=
  linearIndependent_typeDBourbakiSimpleRoot_cast (IsRegular.of_ne_zero (by norm_num)).right hn

section InvertibleTwo

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

private theorem isBasis_typeDBourbakiSimpleRoot_cast (hn : 2 ≤ n) :
    LinearIndependent R (fun i j => (typeDBourbakiSimpleRoot n hn i j : R)) ∧
      Submodule.span R (Set.range (fun i j => (typeDBourbakiSimpleRoot n hn i j : R))) = ⊤ := by
  apply (Pi.basisFun R (Fin n)).is_basis_iff_det.mpr
  rw [Pi.basisFun_det_apply]
  have hmap : Matrix.of (fun i j => (typeDBourbakiSimpleRoot n hn i j : R)) =
      (Int.castRingHom R).mapMatrix (Matrix.of (typeDBourbakiSimpleRoot n hn)) := by
    ext i j
    rfl
  rw [hmap, ← RingHom.map_det, det_typeDBourbakiSimpleRoot_eq_two]
  simpa using isUnit_of_invertible (2 : R)

/-- The Bourbaki simple roots of type `Dₙ` form a basis when two is invertible. -/
noncomputable def typeDBourbakiSimpleRootBasis (n : ℕ) (hn : 2 ≤ n) :
    Module.Basis (Fin n) R (Fin n → R) :=
  Module.Basis.mk (isBasis_typeDBourbakiSimpleRoot_cast R hn).1
    (isBasis_typeDBourbakiSimpleRoot_cast R hn).2.ge

/-- The simple-root basis consists of the cast Bourbaki simple roots. -/
@[simp]
theorem typeDBourbakiSimpleRootBasis_apply (hn : 2 ≤ n) (i : Fin n) :
    typeDBourbakiSimpleRootBasis R n hn i = fun j => (typeDBourbakiSimpleRoot n hn i j : R) :=
  Module.Basis.mk_apply _ _ _

private theorem typeDBourbakiSimpleRootBasis_repr_eq_pairing (hn : 2 ≤ n)
    (a : Fin n → R) (k : Fin n) :
    (typeDBourbakiSimpleRootBasis R n hn).repr a k =
      ⅟ (2 : R) * ((fun j => (typeDDoubleCoweight n k j : R)) ⬝ᵥ a) := by
  have h := congrArg (fun v => (fun j => (typeDDoubleCoweight n k j : R)) ⬝ᵥ v)
    ((typeDBourbakiSimpleRootBasis R n hn).sum_repr a)
  simp only [dotProduct_sum, dotProduct_smul, typeDBourbakiSimpleRootBasis_apply,
    cast_typeDDoubleCoweight_dotProduct_cast_typeDBourbakiSimpleRoot,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [← h, mul_comm ((typeDBourbakiSimpleRootBasis R n hn).repr a k), invOf_mul_cancel_left]

/-- Simple-root coordinates are prefix sums for `k < n - 2`. At the two fork nodes they are,
respectively, half the total minus the last coordinate and half the total. -/
theorem typeDBourbakiSimpleRootBasis_repr_apply (hn : 2 ≤ n) (a : Fin n → R) (k : Fin n) :
    (typeDBourbakiSimpleRootBasis R n hn).repr a k =
      if (k : ℕ) + 2 < n then ∑ j ∈ Finset.Iic k, a j
      else if (k : ℕ) + 1 < n then ⅟ (2 : R) * (∑ j, a j) - a ⟨n - 1, by omega⟩
      else ⅟ (2 : R) * (∑ j, a j) := by
  rw [typeDBourbakiSimpleRootBasis_repr_eq_pairing, cast_typeDDoubleCoweight_dotProduct hn]
  split_ifs <;> simp only [mul_sub, invOf_mul_cancel_left]

end InvertibleTwo

/-- Twice the coefficients of a vector of even coordinate sum in the Bourbaki simple-root basis
are its dot products with the doubled fundamental coweights. -/
private lemma two_mul_typeDBourbakiSimpleRootCoordinates (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : Even (∑ i : Fin n, v i)) (k : Fin n) :
    2 * typeDBourbakiSimpleRootCoordinates n hn v k = typeDDoubleCoweight n k ⬝ᵥ v := by
  have hpair : typeDDoubleCoweight n k ⬝ᵥ v =
      if (k : ℕ) + 2 < n then 2 * ∑ j ∈ Finset.Iic k, v j
      else if (k : ℕ) + 1 < n then (∑ j, v j) - 2 * v ⟨n - 1, by omega⟩
      else ∑ j, v j :=
    cast_typeDDoubleCoweight_dotProduct hn v k
  rw [hpair]
  simp only [typeDBourbakiSimpleRootCoordinates]
  split_ifs <;> simp only [mul_sub, two_mul_typeDHalfTotal hv]

/-- Every integral vector of even coordinate sum, in particular every type `Dₙ` root, is the
indicated integral combination of the Bourbaki simple roots. -/
theorem sum_smul_typeDBourbakiSimpleRootCoordinates (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : Even (∑ i : Fin n, v i)) :
    ∑ i : Fin n,
        typeDBourbakiSimpleRootCoordinates n hn v i • typeDBourbakiSimpleRoot n hn i = v := by
  -- The doubled coweights pair with the simple roots by `2 • 1`, so their matrix is nonsingular
  -- and a vector that every doubled coweight annihilates is zero.
  have hWA : Matrix.of (typeDDoubleCoweight n) *
      Matrix.transpose (Matrix.of (typeDBourbakiSimpleRoot n hn)) = Matrix.diagonal fun _ => 2 := by
    ext k i
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, Fin.val_inj] using
      typeDDoubleCoweight_dotProduct_typeDBourbakiSimpleRoot hn k i
  have hdet : (Matrix.of (typeDDoubleCoweight n)).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hWA
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_diagonal] at this
    simp at this
    exact pow_ne_zero n two_ne_zero this.symm
  -- Row `k` of the coweight matrix acts on a vector by the dot product with the `k`-th coweight.
  have hrow (v : Fin n → ℤ) (k : Fin n) :
      (Matrix.of (typeDDoubleCoweight n)).mulVec v k = typeDDoubleCoweight n k ⬝ᵥ v := by
    rw [Matrix.mulVec_apply, Matrix.row_of]
  have hsep (v : Fin n → ℤ) (hv : ∀ k, typeDDoubleCoweight n k ⬝ᵥ v = 0) : v = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun k => (hrow v k).trans (hv k))
  refine sub_eq_zero.mp (hsep _ fun k => ?_)
  rw [dotProduct_sub, typeDDoubleCoweight_dotProduct_sum_smul,
    two_mul_typeDBourbakiSimpleRootCoordinates hn hv, sub_self]

/-- The coefficients in the Bourbaki simple-root basis are unique: any integral expansion of a
vector in the simple roots has the coefficients `typeDBourbakiSimpleRootCoordinates`. -/
theorem typeDBourbakiSimpleRootCoordinates_eq_of_sum_smul_eq (hn : 2 ≤ n) {v c : Fin n → ℤ}
    (h : ∑ i, c i • typeDBourbakiSimpleRoot n hn i = v) :
    typeDBourbakiSimpleRootCoordinates n hn v = c := by
  have hv : Even (∑ j : Fin n, v j) := by
    rw [← h]
    exact even_sum_sum_smul_typeDBourbakiSimpleRoot hn c
  exact funext <| Fintype.linearIndependent_iffₛ.mp
    (linearIndependent_typeDBourbakiSimpleRoot hn) _ _
    ((sum_smul_typeDBourbakiSimpleRootCoordinates hn hv).trans h.symm)

/-- **The integral span of the simple roots is the lattice of integral vectors of even coordinate
sum.** -/
theorem mem_span_range_typeDBourbakiSimpleRoot_iff (hn : 2 ≤ n) {v : Fin n → ℤ} :
    v ∈ span ℤ (range (typeDBourbakiSimpleRoot n hn)) ↔ Even (∑ i : Fin n, v i) := by
  rw [mem_span_range_iff_exists_fun]
  refine ⟨?_, fun hv => ⟨_, sum_smul_typeDBourbakiSimpleRootCoordinates hn hv⟩⟩
  rintro ⟨c, rfl⟩
  exact even_sum_sum_smul_typeDBourbakiSimpleRoot hn c

/-- The coordinates of the `i`-th simple root are the `i`-th standard basis vector. -/
@[simp] theorem typeDBourbakiSimpleRootCoordinates_typeDBourbakiSimpleRoot (hn : 2 ≤ n)
    (i : Fin n) :
    typeDBourbakiSimpleRootCoordinates n hn (typeDBourbakiSimpleRoot n hn i) = Pi.single i 1 :=
  typeDBourbakiSimpleRootCoordinates_eq_of_sum_smul_eq hn (by simp [Pi.single_apply])

/-! ## Reflections of the concrete roots -/

/-- Reflection in a type `Dₙ` root, as a linear equivalence of the ambient coordinate space:
Mathlib's `Module.reflection` for the dot-product form of `u`. -/
private def typeDAmbientReflection (u : TypeDRoot n) : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
  Module.reflection (f := dotProductBilin ℤ ℤ u.val) u.property

private lemma typeDAmbientReflection_apply (u : TypeDRoot n) (v : Fin n → ℤ) :
    typeDAmbientReflection u v = v - (v ⬝ᵥ u.val) • u.val := by
  rw [typeDAmbientReflection]
  exact (Module.reflection_apply v _).trans (by rw [dotProductBilin_apply_apply, dotProduct_comm])

/-- Reflection of a type `Dₙ` root `v` in the root `u`. -/
def typeDRootReflection (u v : TypeDRoot n) : TypeDRoot n :=
  ⟨typeDAmbientReflection u v.val, by
    rw [typeDAmbientReflection_apply, reflect_dotProduct_self u.property, v.property]⟩

/-- Reflection in a root acts by the classical formula on coordinates. -/
@[simp] lemma typeDRootReflection_val (u v : TypeDRoot n) :
    (typeDRootReflection u v).val = v.val - (v.val ⬝ᵥ u.val) • u.val :=
  typeDAmbientReflection_apply u v.val

/-- Reflection in a type `Dₙ` root is involutive. -/
lemma typeDRootReflection_involutive (u : TypeDRoot n) :
    Function.Involutive (typeDRootReflection u) := fun v =>
  Subtype.ext (Module.involutive_reflection (f := dotProductBilin ℤ ℤ u.val) u.property v.val)

/-- Reflection in a type `Dₙ` root, as an involutive permutation of all roots. -/
def typeDRootReflectionEquiv (u : TypeDRoot n) : TypeDRoot n ≃ TypeDRoot n :=
  (typeDRootReflection_involutive u).toPerm _

/-- The reflection equivalence acts by `typeDRootReflection`. -/
@[simp] lemma typeDRootReflectionEquiv_apply (u v : TypeDRoot n) :
    typeDRootReflectionEquiv u v = typeDRootReflection u v := by
  rw [typeDRootReflectionEquiv, Function.Involutive.coe_toPerm]

/-! ## Positivity of the coordinates

Every classical root is a nonnegative or a nonpositive integral combination of the Bourbaki simple
roots. The four positive coordinate patterns are read off the two shapes of a positive root,
`e_a - e_b` and `e_a + e_b`, and the negative roots follow by negating. -/

private lemma typeDHalfTotal_of_eq_neg {x y : TypeDRoot n} (h : y.val = -x.val) :
    typeDHalfTotal y.val = -typeDHalfTotal x.val := by
  have h2x := two_mul_typeDHalfTotal (even_sum_typeDRoot x)
  have h2y := two_mul_typeDHalfTotal (even_sum_typeDRoot y)
  have hs : ∑ i : Fin n, y.val i = -∑ i : Fin n, x.val i := by rw [h]; simp
  linarith

private lemma typeDBourbakiSimpleRootCoordinates_of_eq_neg (hn : 2 ≤ n) {x y : TypeDRoot n}
    (h : y.val = -x.val) (k : Fin n) :
    typeDBourbakiSimpleRootCoordinates n hn y k = -typeDBourbakiSimpleRootCoordinates n hn x k := by
  simp only [typeDBourbakiSimpleRootCoordinates]
  split_ifs
  · rw [h]; simp
  · rw [typeDHalfTotal_of_eq_neg h, h]
    simp only [Pi.neg_apply]
    ring
  · exact typeDHalfTotal_of_eq_neg h

/-- A positive classical root, one of the two shapes `e_a - e_b` with `a < b` and `e_a + e_b`, has
nonnegative coordinates in the Bourbaki simple-root basis. -/
private lemma typeDBourbakiSimpleRootCoordinates_nonneg_of_pairVector (hn : 2 ≤ n) (x : TypeDRoot n)
    (p : TypeDPair n) (hx : x.val = typeDPairVector p) (k : Fin n) :
    0 ≤ typeDBourbakiSimpleRootCoordinates n hn x k := by
  have h2 := two_mul_typeDHalfTotal (even_sum_typeDRoot x)
  simp only [typeDBourbakiSimpleRootCoordinates, hx] at h2 ⊢
  by_cases hp : p.val.1 < p.val.2 <;>
    simp only [typeDPairVector, hp, ite_true, ite_false, Pi.sub_apply, Pi.add_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_Iic,
      Finset.mem_univ] at h2 ⊢ <;>
    simp only [Pi.single_apply, Fin.ext_iff, Fin.le_def, Fin.lt_def] at h2 hp ⊢ <;>
    split_ifs at h2 ⊢ <;> omega

/-- **Every classical type `Dₙ` root is positive or negative.** Its coefficients in the
Bourbaki simple-root basis are either all nonnegative or all nonpositive, which is what makes the
first `n` root indices a base of the pinned root datum. -/
theorem typeDBourbakiSimpleRootCoordinates_nonneg_or_nonpos (hn : 2 ≤ n) (x : TypeDRoot n) :
    (∀ k, 0 ≤ typeDBourbakiSimpleRootCoordinates n hn x k) ∨
      (∀ k, typeDBourbakiSimpleRootCoordinates n hn x k ≤ 0) := by
  obtain ⟨⟨s, p⟩, hx⟩ := typeDRawRoot_surjective x
  have hxv : x.val = typeDRawVector (s, p) := (congrArg Subtype.val hx).symm
  by_cases hs : s = 0
  · exact Or.inl (typeDBourbakiSimpleRootCoordinates_nonneg_of_pairVector hn x p
      (by rw [hxv, typeDRawVector, ite_eq_left hs]))
  · refine Or.inr fun k => ?_
    have hyv : (typeDRawRoot ((0 : Fin 2), p)).val = typeDPairVector p := by
      simp [typeDRawRoot, typeDRawVector]
    have hneg : x.val = -(typeDRawRoot ((0 : Fin 2), p)).val := by
      rw [hyv, hxv, typeDRawVector, ite_eq_right hs]
    rw [typeDBourbakiSimpleRootCoordinates_of_eq_neg hn hneg k, neg_nonpos]
    exact typeDBourbakiSimpleRootCoordinates_nonneg_of_pairVector hn _ p hyv k

/-- **Reflection acts on the simple-root coordinates by the classical formula.** -/
theorem typeDBourbakiSimpleRootCoordinates_typeDRootReflection (hn : 2 ≤ n) (u v : TypeDRoot n) :
    typeDBourbakiSimpleRootCoordinates n hn (typeDRootReflection u v) =
      typeDBourbakiSimpleRootCoordinates n hn v - (v.val ⬝ᵥ u.val) •
          typeDBourbakiSimpleRootCoordinates n hn u :=
  typeDBourbakiSimpleRootCoordinates_eq_of_sum_smul_eq hn <| by
    simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc, Finset.sum_sub_distrib,
      ← Finset.smul_sum, sum_smul_typeDBourbakiSimpleRootCoordinates hn (even_sum_typeDRoot _),
      typeDRootReflection_val]

/-! ## The simple roots in the numbering of `CartanMatrix.D`

Mathlib's `CartanMatrix.D n` numbers the nodes of `Dₙ` in the reverse of Bourbaki's order: the
fork nodes are `0` and `1`, the branch node is `2`, and the chain continues to `n - 1`, so that
Bourbaki node `n - i` sits at index `i`. The simple roots, their coordinates and the root
enumeration below use that numbering; index `i` carries the Bourbaki-numbered object at
index `i.rev`. -/

/-- The simple roots of type `Dₙ` in the numbering of `CartanMatrix.D n`: index `i` is the
Bourbaki-numbered simple root at index `i.rev`. -/
def typeDSimpleRoot (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n → ℤ :=
  typeDBourbakiSimpleRoot n hn i.rev

/-- The simple root at index `i` is the Bourbaki-numbered simple root at index `i.rev`. -/
theorem typeDSimpleRoot_eq (hn : 2 ≤ n) (i : Fin n) :
    typeDSimpleRoot n hn i = typeDBourbakiSimpleRoot n hn i.rev := (rfl)

/-- The simple root at index `i.rev` is the Bourbaki-numbered simple root at index `i`. -/
@[simp] theorem typeDSimpleRoot_rev (hn : 2 ≤ n) (i : Fin n) :
    typeDSimpleRoot n hn i.rev = typeDBourbakiSimpleRoot n hn i := by
  rw [typeDSimpleRoot_eq, Fin.rev_rev]

/-- The fork simple root at index `0` is `e_{n-2} + e_{n-1}`. -/
theorem typeDSimpleRoot_zero (hn : 2 ≤ n) :
    typeDSimpleRoot n hn ⟨0, by omega⟩ =
      Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1 := by
  rw [typeDSimpleRoot_eq,
    typeDBourbakiSimpleRoot_of_not_add_one_lt hn (by simp only [Fin.val_rev]; omega)]

/-- The simple root at a nonzero index `i` is the chain root `e_{n-1-i} - e_{n-i}`; at index `1`
this is the second fork root `e_{n-2} - e_{n-1}`. -/
theorem typeDSimpleRoot_of_pos (hn : 2 ≤ n) {i : Fin n} (hi : 0 < (i : ℕ)) :
    typeDSimpleRoot n hn i = Pi.single i.rev 1 - Pi.single ⟨n - i, by omega⟩ 1 := by
  rw [typeDSimpleRoot_eq,
    typeDBourbakiSimpleRoot_of_add_one_lt hn (by simp only [Fin.val_rev]; omega)]
  congr 2
  ext
  simp only [Fin.val_rev]
  omega

/-- The coordinate sum of a simple root: zero for the chain roots and two for the fork root at
index `0`. -/
@[simp]
theorem sum_typeDSimpleRoot (hn : 2 ≤ n) (i : Fin n) :
    ∑ j : Fin n, typeDSimpleRoot n hn i j = if 0 < (i : ℕ) then 0 else 2 := by
  rw [typeDSimpleRoot_eq, sum_typeDBourbakiSimpleRoot]
  simp only [Fin.val_rev]
  split_ifs <;> omega

/-- Every simple root has even coordinate sum. -/
theorem even_sum_typeDSimpleRoot (hn : 2 ≤ n) (i : Fin n) :
    Even (∑ j : Fin n, typeDSimpleRoot n hn i j) :=
  even_sum_typeDBourbakiSimpleRoot hn i.rev

/-- Every integral combination of the simple roots has even coordinate sum. -/
theorem even_sum_sum_smul_typeDSimpleRoot (hn : 2 ≤ n) (c : Fin n → ℤ) :
    Even (∑ j : Fin n, (∑ i : Fin n, c i • typeDSimpleRoot n hn i) j) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.even_sum _ fun i _ => by
    rw [← Finset.mul_sum]
    exact (even_sum_typeDSimpleRoot hn i).mul_left (c i)

/-- **The simple roots of type `Dₙ` have the Cartan matrix `CartanMatrix.D n` as Gram matrix.** -/
@[simp]
theorem typeDSimpleRoot_dotProduct_typeDSimpleRoot (hn : 2 ≤ n) (i j : Fin n) :
    typeDSimpleRoot n hn i ⬝ᵥ typeDSimpleRoot n hn j = CartanMatrix.D n i j := by
  rw [typeDSimpleRoot_eq, typeDSimpleRoot_eq,
    typeDBourbakiSimpleRoot_dotProduct_typeDBourbakiSimpleRoot, Fin.rev_rev, Fin.rev_rev]

/-- The matrix of simple roots times its transpose is the type-D Cartan matrix. -/
theorem typeDSimpleRoot_mul_transpose_self (hn : 2 ≤ n) :
    Matrix.of (typeDSimpleRoot n hn) * Matrix.transpose (Matrix.of (typeDSimpleRoot n hn)) =
      CartanMatrix.D n := by
  ext i j
  rw [Matrix.mul_apply, ← typeDSimpleRoot_dotProduct_typeDSimpleRoot hn i j]
  simp [dotProduct]

/-- The simple roots stay linearly independent over any ring in which `2` is right-regular. -/
theorem linearIndependent_typeDSimpleRoot_cast {R : Type*} [Ring R] (h2 : IsRightRegular (2 : R))
    (hn : 2 ≤ n) : LinearIndependent R (fun i j => (typeDSimpleRoot n hn i j : R)) :=
  (linearIndependent_typeDBourbakiSimpleRoot_cast h2 hn).comp _ Fin.rev_injective

/-- The simple roots of type `Dₙ` are linearly independent over `ℤ`. -/
theorem linearIndependent_typeDSimpleRoot (hn : 2 ≤ n) :
    LinearIndependent ℤ (typeDSimpleRoot n hn) :=
  (linearIndependent_typeDBourbakiSimpleRoot hn).comp _ Fin.rev_injective

section InvertibleTwo

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The simple roots of type `Dₙ`, in the numbering of `CartanMatrix.D n`, as a basis over a
commutative ring with invertible two. -/
noncomputable def typeDSimpleRootBasis (n : ℕ) (hn : 2 ≤ n) :
    Module.Basis (Fin n) R (Fin n → R) :=
  (typeDBourbakiSimpleRootBasis R n hn).reindex Fin.revPerm

/-- The simple-root basis consists of the cast simple roots. -/
@[simp]
theorem typeDSimpleRootBasis_apply (hn : 2 ≤ n) (i : Fin n) :
    typeDSimpleRootBasis R n hn i = fun j => (typeDSimpleRoot n hn i j : R) := by
  simp [typeDSimpleRootBasis, typeDSimpleRoot_eq]

/-- Simple-root coordinates are prefix sums up to `k.rev` for `2 ≤ k`. At the two fork nodes `1`
and `0` they are, respectively, half the total minus the last coordinate and half the total. -/
theorem typeDSimpleRootBasis_repr_apply (hn : 2 ≤ n) (a : Fin n → R) (k : Fin n) :
    (typeDSimpleRootBasis R n hn).repr a k =
      if 2 ≤ (k : ℕ) then ∑ j ∈ Finset.Iic k.rev, a j
      else if (k : ℕ) = 1 then ⅟ (2 : R) * (∑ j, a j) - a ⟨n - 1, by omega⟩
      else ⅟ (2 : R) * (∑ j, a j) := by
  rw [typeDSimpleRootBasis, Module.Basis.repr_reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    typeDBourbakiSimpleRootBasis_repr_apply]
  simp only [Fin.val_rev]
  split_ifs <;> first | rfl | omega

end InvertibleTwo

/-- The coefficients of an integral vector in the simple-root basis of type `Dₙ`, in the
numbering of `CartanMatrix.D n`. They expand the vector whenever its coordinate sum is even
(`TauCeti.DynkinType.sum_smul_typeDSimpleRootCoordinates`). -/
def typeDSimpleRootCoordinates (n : ℕ) (hn : 2 ≤ n) (v : Fin n → ℤ) : Fin n → ℤ := fun k =>
  typeDBourbakiSimpleRootCoordinates n hn v k.rev

/-- The coefficient at index `k` is the Bourbaki-numbered coefficient at index `k.rev`. -/
theorem typeDSimpleRootCoordinates_apply (hn : 2 ≤ n) (v : Fin n → ℤ) (k : Fin n) :
    typeDSimpleRootCoordinates n hn v k = typeDBourbakiSimpleRootCoordinates n hn v k.rev :=
  (rfl)

/-- Every integral vector of even coordinate sum, in particular every type `Dₙ` root, is the
indicated integral combination of the simple roots. -/
theorem sum_smul_typeDSimpleRootCoordinates (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : Even (∑ i : Fin n, v i)) :
    ∑ i : Fin n, typeDSimpleRootCoordinates n hn v i • typeDSimpleRoot n hn i = v :=
  (Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl).trans
    (sum_smul_typeDBourbakiSimpleRootCoordinates hn hv)

/-- The coefficients in the simple-root basis are unique. -/
theorem typeDSimpleRootCoordinates_eq_of_sum_smul_eq (hn : 2 ≤ n) {v c : Fin n → ℤ}
    (h : ∑ i, c i • typeDSimpleRoot n hn i = v) :
    typeDSimpleRootCoordinates n hn v = c := by
  have h' : ∑ i, (c ∘ Fin.rev) i • typeDBourbakiSimpleRoot n hn i = v :=
    (Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [typeDSimpleRoot_eq]).trans h
  funext k
  rw [typeDSimpleRootCoordinates_apply, typeDBourbakiSimpleRootCoordinates_eq_of_sum_smul_eq hn h',
    Function.comp_apply, Fin.rev_rev]

/-- **The integral span of the simple roots is the lattice of integral vectors of even coordinate
sum.** -/
theorem mem_span_range_typeDSimpleRoot_iff (hn : 2 ≤ n) {v : Fin n → ℤ} :
    v ∈ span ℤ (range (typeDSimpleRoot n hn)) ↔ Even (∑ i : Fin n, v i) := by
  have : range (typeDSimpleRoot n hn) = range (typeDBourbakiSimpleRoot n hn) :=
    Fin.rev_surjective.range_comp (typeDBourbakiSimpleRoot n hn)
  rw [this, mem_span_range_typeDBourbakiSimpleRoot_iff]

/-- The coordinates of the `i`-th simple root are the `i`-th standard basis vector. -/
@[simp] theorem typeDSimpleRootCoordinates_typeDSimpleRoot (hn : 2 ≤ n) (i : Fin n) :
    typeDSimpleRootCoordinates n hn (typeDSimpleRoot n hn i) = Pi.single i 1 :=
  typeDSimpleRootCoordinates_eq_of_sum_smul_eq hn (by simp [Pi.single_apply])

/-- **Every classical type `Dₙ` root is positive or negative.** -/
theorem typeDSimpleRootCoordinates_nonneg_or_nonpos (hn : 2 ≤ n) (x : TypeDRoot n) :
    (∀ k, 0 ≤ typeDSimpleRootCoordinates n hn x k) ∨
      (∀ k, typeDSimpleRootCoordinates n hn x k ≤ 0) :=
  (typeDBourbakiSimpleRootCoordinates_nonneg_or_nonpos hn x).imp (fun h k => h k.rev)
    fun h k => h k.rev

/-- **Reflection acts on the simple-root coordinates by the classical formula.** -/
theorem typeDSimpleRootCoordinates_typeDRootReflection (hn : 2 ≤ n) (u v : TypeDRoot n) :
    typeDSimpleRootCoordinates n hn (typeDRootReflection u v) =
      typeDSimpleRootCoordinates n hn v - (v.val ⬝ᵥ u.val) • typeDSimpleRootCoordinates n hn u :=
  funext fun k => congrFun (typeDBourbakiSimpleRootCoordinates_typeDRootReflection hn u v) k.rev

/-- Reversal of the first `n` root indices of type `Dₙ`. -/
private def typeDRevPrefixFun (n : ℕ) (hn : 4 ≤ n) (k : Fin (2 * n * (n - 1))) :
    Fin (2 * n * (n - 1)) :=
  if h : (k : ℕ) < n then
    ⟨n - 1 - k, Nat.lt_of_lt_of_le (by omega) (typeD_le_two_mul_mul (by omega))⟩
  else k

private lemma typeDRevPrefixFun_involutive (hn : 4 ≤ n) :
    Function.Involutive (typeDRevPrefixFun n hn) := fun k => by
  by_cases h : (k : ℕ) < n
  · have h' : n - 1 - (k : ℕ) < n := by omega
    simp only [typeDRevPrefixFun, h, h', dite_true, Fin.ext_iff]
    omega
  · simp only [typeDRevPrefixFun, h, dite_false]

/-- Reversal of the first `n` root indices, an involution of the root indices of type `Dₙ`. -/
private def typeDRevPrefix (n : ℕ) (hn : 4 ≤ n) : Equiv.Perm (Fin (2 * n * (n - 1))) :=
  Function.Involutive.toPerm _ (typeDRevPrefixFun_involutive hn)

private lemma typeDRevPrefix_typeDSimpleIndex (hn : 4 ≤ n) (i : Fin n) :
    typeDRevPrefix n hn (typeDSimpleIndex n hn i) = typeDSimpleIndex n hn i.rev := by
  have hi : ((typeDSimpleIndex n hn i : Fin (2 * n * (n - 1))) : ℕ) < n := by
    rw [typeDSimpleIndex_val]
    exact i.isLt
  ext
  rw [typeDRevPrefix, Function.Involutive.coe_toPerm, typeDRevPrefixFun, dite_eq_left hi]
  simp only [typeDSimpleIndex_val, Fin.val_rev]
  omega

/-- Enumerate the `2 * n * (n - 1)` roots of type `Dₙ`, with the simple roots, in the numbering
of `CartanMatrix.D n`, first. -/
noncomputable def typeDRootEquiv (n : ℕ) (hn : 4 ≤ n) :
    Fin (2 * n * (n - 1)) ≃ TypeDRoot n :=
  (typeDRevPrefix n hn).trans (typeDBourbakiRootEquiv n hn)

/-- The first `n` entries of `typeDRootEquiv` are the simple roots. -/
@[simp] theorem typeDRootEquiv_apply_typeDSimpleIndex (hn : 4 ≤ n) (i : Fin n) :
    (typeDRootEquiv n hn (typeDSimpleIndex n hn i)).val = typeDSimpleRoot n (by omega) i := by
  rw [typeDRootEquiv, Equiv.trans_apply, typeDRevPrefix_typeDSimpleIndex,
    typeDBourbakiRootEquiv_apply_typeDSimpleIndex, typeDSimpleRoot_eq]

end DynkinType

end TauCeti
