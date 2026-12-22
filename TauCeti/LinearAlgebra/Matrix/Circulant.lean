/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.Data.ZMod.Units

/-!
# The cyclic shift and the circulant matrices

For an additive group `n` and `k : n`, the matrix `circulant (Pi.single k 1)` is the permutation
matrix of the left translation by `k`: it sends the basis vector at `j` to the basis vector at
`k + j`. For `n = ZMod N` with `N ≠ 0` and `k = 1` it is the cyclic shift. This file proves that
the matrices commuting with the cyclic shift are exactly the circulant matrices. The vector
`circulant v *ᵥ x` is the cyclic convolution of `v` and `x`. Thus, for `N ≠ 0` and a commutative
semiring `α` such as `ℂ`, the `α`-linear maps of `ZMod N → α` that commute with the cyclic shift
are exactly the convolutions. Conversely, every circulant matrix is a linear combination of the
powers of the cyclic shift, and every circulant matrix multiplies each additive character by a
scalar.

The commutant results hold over any `NonAssocSemiring`, the entry lemmas over any
`NonUnitalNonAssocSemiring`, and the characterization of circulant matrices needs no hypothesis on
the coefficients. The shift has entries `0` and `1` only, so no commutativity of the coefficients
is needed.

## Main results

* `Matrix.mul_circulant_single_apply`, `Matrix.circulant_single_mul_apply`: multiplying by
  `circulant (Pi.single k a)` on the right or on the left translates the column index by `k` or
  the row index by `-k`, and multiplies by `a`.
* `Matrix.one_add_circulant_single_apply`: the entries of the identity plus
  `circulant (Pi.single k 1)`.
* `Matrix.circulant_single_mul_circulant_single`, `Matrix.circulant_single_one_pow`: the
  translation matrices multiply as the translations compose.
* `Matrix.circulant_eq_sum_smul_circulant_single`: a circulant matrix is the linear combination
  of the translation matrices with the entries of its first column as coefficients.
* `Matrix.circulant_eq_sum_smul_shift_pow`: for `N ≠ 0`, a circulant matrix indexed by `ZMod N`
  is a polynomial in the cyclic shift, `circulant a = ∑ₖ a k • circulant (Pi.single 1 1) ^ k.val`.
* `Matrix.circulant_mulVec_addChar`: `circulant v` multiplies an additive character `ψ` by
  `∑ m, v m * ψ (-m)`.
* `Matrix.exists_eq_circulant_iff`: a matrix is circulant exactly when its entries are invariant
  under the simultaneous right translation of both indices by the same element.
* `Matrix.commute_circulant_single_iff_apply_add_add`: a matrix commutes with
  `circulant (Pi.single k 1)` exactly when its entries are invariant under the simultaneous left
  translation of both indices by `k`.
* `Matrix.commute_circulant_single_iff_of_zmultiples_eq_top`: if `g` generates `n`, a matrix
  commutes with `circulant (Pi.single g 1)` exactly when it is circulant.
* `Matrix.commute_circulant_single_iff`: for `N ≠ 0`, a matrix indexed by `ZMod N` commutes with
  the cyclic shift `circulant (Pi.single 1 1)` exactly when it is circulant.
-/

public section

namespace Matrix

variable {α m n : Type*}

section Apply

variable [NonUnitalNonAssocSemiring α] [Fintype n] [DecidableEq n] [AddGroup n]

/-- Right multiplication by `circulant (Pi.single k a)` translates the columns by `k` and
multiplies on the right by `a`. -/
@[simp]
theorem mul_circulant_single_apply (M : Matrix m n α) (k : n) (a : α) (i : m) (j : n) :
    (M * circulant (Pi.single k a)) i j = M i (k + j) * a := by
  have hcol : (fun l => circulant (Pi.single k a) l j) = Pi.single (k + j) a := by
    ext l
    simp [Pi.single_apply, sub_eq_iff_eq_add]
  rw [mul_apply', hcol, dotProduct_single]

/-- Left multiplication by `circulant (Pi.single k a)` translates the rows by `-k` and multiplies
on the left by `a`. -/
@[simp]
theorem circulant_single_mul_apply (M : Matrix n m α) (k : n) (a : α) (i : n) (j : m) :
    (circulant (Pi.single k a) * M) i j = a * M (-k + i) j := by
  have hrow : circulant (Pi.single k a) i = Pi.single (-k + i) a := by
    ext l
    simp only [circulant_apply, Pi.single_apply]
    exact if_congr (by rw [sub_eq_iff_eq_add, ← neg_add_eq_iff_eq_add, eq_comm]) rfl rfl
  rw [mul_apply', hrow, single_dotProduct]

/-- The translation matrices multiply as the translations compose: the product of
`circulant (Pi.single k a)` and `circulant (Pi.single l b)` is
`circulant (Pi.single (k + l) (a * b))`. -/
@[simp]
theorem circulant_single_mul_circulant_single (k l : n) (a b : α) :
    circulant (Pi.single k a) * circulant (Pi.single l b) =
      circulant (Pi.single (k + l) (a * b)) := by
  ext i j
  simp only [circulant_single_mul_apply, circulant_apply, Pi.single_apply, add_sub_assoc,
    neg_add_eq_iff_eq_add, mul_ite, mul_zero]

end Apply

/-- A circulant matrix is the linear combination of the translation matrices
`circulant (Pi.single k 1)` with the entries of its first column as coefficients. -/
theorem circulant_eq_sum_smul_circulant_single [NonAssocSemiring α] [Fintype n] [DecidableEq n]
    [Sub n] (v : n → α) :
    circulant v = ∑ k, v k • circulant (Pi.single k 1) := by
  ext i j
  simp [Matrix.sum_apply, Pi.single_apply]

section Pow

variable [Semiring α] [Fintype n] [DecidableEq n] [AddGroup n]

/-- The `m`-th power of the translation matrix `circulant (Pi.single k 1)` is the translation
matrix of `m • k`. -/
@[simp]
theorem circulant_single_one_pow (k : n) (m : ℕ) :
    circulant (Pi.single k (1 : α)) ^ m = circulant (Pi.single (m • k) 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, circulant_single_mul_circulant_single, mul_one, succ_nsmul]

/-- For `N ≠ 0`, a circulant matrix indexed by `ZMod N` is a polynomial in the cyclic shift
`circulant (Pi.single 1 1)`: `circulant a = ∑ₖ a k • circulant (Pi.single 1 1) ^ k.val`. See
Plonka, Potts, Steidl and Tasche, *Numerical Fourier Analysis*, §3.3, (3.50). -/
theorem circulant_eq_sum_smul_shift_pow {N : ℕ} [NeZero N] (a : ZMod N → α) :
    circulant a = ∑ k : ZMod N, a k • circulant (Pi.single (1 : ZMod N) (1 : α)) ^ k.val := by
  simp only [circulant_single_one_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  exact circulant_eq_sum_smul_circulant_single a

end Pow

/-- The circulant with first column `v` multiplies every additive character `ψ`, viewed as a
vector, by `∑ m, v m * ψ (-m)`. Over a nontrivial semiring `ψ` is nonzero, since `ψ 0 = 1`, so it
is an eigenvector. -/
theorem circulant_mulVec_addChar [Semiring α] [Fintype n] [AddGroup n] (v : n → α)
    (ψ : AddChar n α) :
    circulant v *ᵥ ⇑ψ = (∑ m, v m * ψ (-m)) • ⇑ψ := by
  ext i
  simp only [mulVec, dotProduct, circulant_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ ?_
  rw [Equiv.subLeft_apply, mul_assoc, ← AddChar.map_add_eq_mul, neg_sub, sub_add_cancel]

/-- The entries of the identity plus `circulant (Pi.single k 1)`: the entry in row `i` and column
`j` is the sum of the indicators of `i = j` and `i = j + k`. -/
theorem one_add_circulant_single_apply [Zero α] [One α] [Add α] [AddCommGroup n] [DecidableEq n]
    (k i j : n) :
    (1 + circulant (Pi.single k 1) : Matrix n n α) i j =
      (if i = j then 1 else 0) + if i = j + k then 1 else 0 := by
  simp only [Matrix.add_apply, Matrix.one_apply, circulant_apply, Pi.single_apply,
    sub_eq_iff_eq_add']

/-- A matrix indexed by an additive group is circulant exactly when its entries are invariant
under the simultaneous right translation of both indices by the same element. The vector is then
the first column `fun i => M i 0`. -/
theorem exists_eq_circulant_iff [AddGroup n] (M : Matrix n n α) :
    (∃ v, M = circulant v) ↔ ∀ i j k, M (i + k) (j + k) = M i j := by
  constructor
  · rintro ⟨v, rfl⟩ i j k
    simp [add_sub_add_right_eq_sub]
  · intro h
    exact ⟨fun i => M i 0, ext fun i j => by simpa using h (i - j) 0 j⟩

section Commute

variable [NonAssocSemiring α] [Fintype n] [DecidableEq n] [AddGroup n]

/-- A matrix commutes with `circulant (Pi.single k 1)`, the permutation matrix of the left
translation by `k`, exactly when its entries are invariant under the simultaneous left translation
of both indices by `k`. -/
theorem commute_circulant_single_iff_apply_add_add (M : Matrix n n α) (k : n) :
    Commute M (circulant (Pi.single k 1)) ↔ ∀ i j, M (k + i) (k + j) = M i j := by
  simp only [commute_iff_eq, ← Matrix.ext_iff, mul_circulant_single_apply,
    circulant_single_mul_apply, mul_one, one_mul]
  constructor
  · intro h i j
    simpa using h (k + i) j
  · intro h i j
    simpa using h (-k + i) j

open scoped IsMulCommutative in
/-- If `g` generates the additive group `n`, a matrix commutes with `circulant (Pi.single g 1)`,
the permutation matrix of the left translation by `g`, exactly when it is circulant. -/
theorem commute_circulant_single_iff_of_zmultiples_eq_top (M : Matrix n n α) {g : n}
    (hg : AddSubgroup.zmultiples g = ⊤) :
    Commute M (circulant (Pi.single g 1)) ↔ ∃ v, M = circulant v := by
  -- A cyclic group is commutative.
  have : IsAddCyclic n := isAddCyclic_iff_exists_zmultiples_eq_top.2 ⟨g, hg⟩
  rw [commute_circulant_single_iff_apply_add_add, exists_eq_circulant_iff]
  refine ⟨fun h i j k => ?_, fun h i j => by rw [add_comm g i, add_comm g j, h]⟩
  -- Along each diagonal the entries of `M` have period `g`, and `k` is an integer multiple of `g`.
  have hp : Function.Periodic (fun t => M (i + t) (j + t)) g := fun t => by
    dsimp only
    rw [add_comm t g, add_left_comm i, add_left_comm j, h]
  obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg.ge (AddSubgroup.mem_top k))
  simpa using hp.zsmul_eq z

/-- For `N ≠ 0`, a matrix indexed by `ZMod N` commutes with the cyclic shift
`circulant (Pi.single 1 1)` exactly when it is circulant. -/
theorem commute_circulant_single_iff {N : ℕ} [NeZero N] (M : Matrix (ZMod N) (ZMod N) α) :
    Commute M (circulant (Pi.single 1 1)) ↔ ∃ v, M = circulant v :=
  commute_circulant_single_iff_of_zmultiples_eq_top M <| by
    simpa using ZMod.zmultiples_coe_unit_eq_top (1 : (ZMod N)ˣ)

end Commute

end Matrix
