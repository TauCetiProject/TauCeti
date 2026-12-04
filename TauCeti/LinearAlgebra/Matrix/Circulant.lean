/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.Data.ZMod.Units
public import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# The commutant of the cyclic shift

For an additive group `n` and `k : n`, the matrix `circulant (Pi.single k 1)` is the permutation
matrix of the left translation by `k`: it sends the basis vector at `j` to the basis vector at
`k + j`. For `n = ZMod N` with `N ≠ 0` and `k = 1` it is the cyclic shift. This file proves that
the matrices commuting with the cyclic shift are exactly the circulant matrices. The vector
`circulant v *ᵥ x` is the cyclic convolution of `v` and `x`. Thus, for `N ≠ 0` and a commutative
semiring `α` such as `ℂ`, the `α`-linear maps of `ZMod N → α` that commute with the cyclic shift
are exactly the convolutions.

The commutant results hold over any `NonAssocSemiring`, the entry lemmas over any
`NonUnitalNonAssocSemiring`, and the characterization of circulant matrices needs no hypothesis on
the coefficients. The shift has entries `0` and `1` only, so no commutativity of the coefficients
is needed.

## Main results

* `Matrix.circulant_mulVec_eq_addRingConvolution`: a circulant matrix acts by additive
  convolution with its first column.

* `Matrix.mul_circulant_single_apply`, `Matrix.circulant_single_mul_apply`: multiplying by
  `circulant (Pi.single k a)` on the right or on the left translates the column index by `k` or
  the row index by `-k`, and multiplies by `a`.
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

open scoped DiscreteConvolution in
/-- Over a finite additive group, multiplication by a circulant matrix is left additive
convolution by its first column. -/
theorem circulant_mulVec_eq_addRingConvolution
    [AddGroup n] [Fintype n] [NonUnitalNonAssocSemiring α] [TopologicalSpace α]
    (f g : n → α) : circulant f *ᵥ g = f ⋆ᵣ₊ g := by
  funext k
  simp only [DiscreteConvolution.addRingConvolution_eq_tsum_sub, tsum_fintype,
    mulVec, dotProduct, circulant_apply]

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

end Apply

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
