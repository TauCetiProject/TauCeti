/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.DemazureProduct

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.HighestRoot
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The affine Weyl group of `GL_n` in coordinates

The extended affine Weyl group of the diagonal root datum of `GL_(n+1)` is `ℤ^(n+1) ⋊ S_(n+1)`
(`TauCeti.GeneralLinear.diagonalExtendedAffineWeylGroupMulEquiv`). The affine Weyl group is its
subgroup of the pairs `(a, w)` with `∑ i, a i = 0`. For `n ≥ 1` it is a Coxeter group of type
`Ã_n`, whose simple reflections are

* the adjacent transpositions `(0, (k k+1))` for `0 ≤ k < n`;
* the affine reflection `(e_0 - e_n, (0 n))` in the highest root `e_0 - e_n` at level one.

They are indexed here by `Option (Fin n)`, the value `none` being the affine node.

The reflection of the node `s` moves the fundamental alcove across the wall of one affine root. The
finite part of this affine root is `e_a - e_b`, where `(a, b)` is `(k, k + 1)` or `(n, 0)`
(`TauCeti.GeneralLinear.affineSimpleRootIndex`). The alcove is shifted along `e_a - e_b` and its
negative only (`TauCeti.GeneralLinear.alcoveShift_affineSimpleReflection`).

For `n ≥ 1` the affine Dynkin diagram is a cycle with `n + 1` nodes. The element
`x ↦ (x_n + 1, x_0, …, x_(n-1))` of the extended affine Weyl group preserves the fundamental alcove,
and conjugation by it rotates this cycle (`TauCeti.GeneralLinear.alcoveRotation`). So every simple
reflection is conjugate to an adjacent transposition by an element of length zero.

## Main definitions

* `TauCeti.GeneralLinear.affineSimpleReflection`: the simple reflections in coordinates.
* `TauCeti.GeneralLinear.affineSimpleRootIndex`: the matrix position of the corresponding affine
  root.
* `TauCeti.GeneralLinear.affineSimpleTransvection`: the root subgroup of a simple affine root.
* `TauCeti.GeneralLinear.alcoveRotation`: the rotation of the fundamental alcove, an element of
  length zero.

## Main results

* `TauCeti.GeneralLinear.coe_diagonalExtendedAffineWeylGroupMulEquiv_mem_affineWeylGroup_iff`: the
  affine Weyl group consists of the pairs `(a, w)` with `∑ i, a i = 0`.
* `TauCeti.GeneralLinear.iwahoriWeylLift_mul_affineSimpleTransvection_mul_apply_snd`: one row of a
  matrix after multiplication by an element of this root subgroup and by the lift of the reflection.
* `TauCeti.GeneralLinear.iwahoriWeylLength_affineSimpleReflection`: for `n ≠ 0` the simple
  reflections have length one.
* `TauCeti.GeneralLinear.mem_range_componentAffineWeylCoxeterSystem_simple_iff`: these are the
  simple reflections of the Coxeter system
  `RootPairing.Base.componentAffineWeylCoxeterSystem` of the affine Weyl group.
* `TauCeti.GeneralLinear.exists_inclusion_simple_eq_affineSimpleReflection`: conversely, for
  `n ≠ 0` every reflection given by the coordinates of a node is one of these.
* `TauCeti.GeneralLinear.iwahoriWeylLength_affineSimpleReflection_mul_eq_or` and
  `TauCeti.GeneralLinear.iwahoriWeylLength_mul_affineSimpleReflection_eq_or`: for `n ≠ 0`,
  multiplication by a simple reflection changes the length by one.
* `TauCeti.GeneralLinear.iwahoriWeylLength_affineSimpleReflection_mul_of_lt` and
  `TauCeti.GeneralLinear.iwahoriWeylLength_mul_affineSimpleReflection_of_lt`: the lengths add up if
  the simple reflection increases the length.
* `TauCeti.GeneralLinear.alcoveShift_inv_nonneg_of_iwahoriWeylLength_lt`: the sign of a shift of the
  alcove if the simple reflection increases the length.
* `TauCeti.GeneralLinear.iwahoriWeylLength_lt_or_lt_or_affineSimpleReflection_mul_eq_mul`: the
  exchange property.
* `TauCeti.GeneralLinear.exists_mul_affineSimpleReflection_eq_mul`: for `n ≠ 0` every simple
  reflection is conjugate to an adjacent transposition by an element of length zero.
* `TauCeti.GeneralLinear.exists_eq_mul_affineSimpleReflection_some_mul`: an element of positive
  length is the product of an element of length zero, an adjacent transposition and an element which
  is shorter by one.
* `TauCeti.GeneralLinear.exists_eq_mul_affineSimpleReflection_some_mul_of_length_mul_eq`: the same
  for the second factor of a product in which the lengths add up.
* `TauCeti.GeneralLinear.iwahoriWeylLength_induction`: the resulting induction principle.
* `TauCeti.GeneralLinear.iwahoriWeylBruhatLE_affineSimpleReflection_mul_iff`: the elements below
  `s w` in the Bruhat order, if the simple reflection `s` lengthens `w`.
* `TauCeti.GeneralLinear.iwahoriWeyl_induction_right`: induction on the length, with right
  multiplication by elements of length zero and by adjacent transpositions.
* `TauCeti.GeneralLinear.iwahoriWeylDemazureMul_mul_affineSimpleReflection_of_lt` and
  `TauCeti.GeneralLinear.iwahoriWeylDemazureMul_mul_affineSimpleReflection_of_gt`: the Demazure
  product `u ⋆ (v s)` for a simple reflection `s`, if `s` lengthens `u ⋆ v`, or if it shortens
  `u ⋆ v` and lengthens `v`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §2 and Plate I.
-/

public section

open Equiv

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}

/-- **The affine Weyl group in coordinates.** The pair `(a, w)` lies in the affine Weyl group of the
diagonal root datum if and only if `∑ i, a i = 0`. -/
theorem coe_diagonalExtendedAffineWeylGroupMulEquiv_mem_affineWeylGroup_iff
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    (diagonalExtendedAffineWeylGroupMulEquiv.{u} n g).val ∈
        (diagonalRootDatum.{u} n).affineWeylGroup ↔ ∑ i, (g.left i).toAdd = 0 := by
  rw [RootPairing.mem_affineWeylGroup_iff, and_iff_right
    ((RootPairing.mem_extendedAffineWeylGroup_iff _).1
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} n g).property).1,
    mem_corootSpan_diagonalRootDatum_iff, ← Equiv.ulift.{u}.symm.sum_comp]
  simp

/-! ### The simple reflections -/

/-- The simple reflections of the affine Weyl group of `GL_(n+1)`, for `n ≥ 1`: the node `some k`
gives the transposition of `k` and `k + 1`, and the affine node `none` gives the affine reflection
in the highest root `e_0 - e_n` at level one, whose translation part is `e_0 - e_n`. -/
def affineSimpleReflection (n : ℕ) :
    Option (Fin n) → PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))
  | none => ⟨fun i ↦ .ofAdd ((if i = 0 then 1 else 0) - if i = Fin.last n then 1 else 0),
      swap 0 (Fin.last n)⟩
  | some k => .inr (swap k.castSucc k.succ)

/-- The affine simple reflection has translation part `e_0 - e_n` and permutation `(0 n)`. -/
@[simp]
theorem affineSimpleReflection_none (n : ℕ) :
    affineSimpleReflection n none =
      ⟨fun i ↦ .ofAdd ((if i = 0 then 1 else 0) - if i = Fin.last n then 1 else 0),
        swap 0 (Fin.last n)⟩ :=
  (rfl)

/-- The other simple reflections are the adjacent transpositions. -/
@[simp]
theorem affineSimpleReflection_some (k : Fin n) :
    affineSimpleReflection n (some k) = .inr (swap k.castSucc k.succ) :=
  (rfl)

/-- The matrix position `(a, b)` of the simple affine root of a node: it is `(k, k + 1)` for the
node `some k`, and `(n, 0)` for the affine node, whose affine root has the finite part `e_n - e_0`.
-/
def affineSimpleRootIndex (n : ℕ) : Option (Fin n) → Fin (n + 1) × Fin (n + 1)
  | none => (Fin.last n, 0)
  | some k => (k.castSucc, k.succ)

/-- The affine root of the affine node is at the position `(n, 0)`. -/
@[simp]
theorem affineSimpleRootIndex_none (n : ℕ) : affineSimpleRootIndex n none = (Fin.last n, 0) :=
  (rfl)

/-- The affine root of the node `some k` is at the position `(k, k + 1)`. -/
@[simp]
theorem affineSimpleRootIndex_some (k : Fin n) :
    affineSimpleRootIndex n (some k) = (k.castSucc, k.succ) :=
  (rfl)

/-- For `n ≥ 1` the position of a simple affine root is off the diagonal. -/
theorem affineSimpleRootIndex_fst_ne_snd (hn : n ≠ 0) (s : Option (Fin n)) :
    (affineSimpleRootIndex n s).1 ≠ (affineSimpleRootIndex n s).2 := by
  cases s <;> simp [Fin.ext_iff, hn]

/-- The position of a simple affine root is `(k, k + 1)` for some `k`, or `(n, 0)`. -/
theorem affineSimpleRootIndex_fst_add_one_eq_snd_or (n : ℕ) (s : Option (Fin n)) :
    ((affineSimpleRootIndex n s).1 : ℕ) + 1 = (affineSimpleRootIndex n s).2 ∨
      ((affineSimpleRootIndex n s).1 : ℕ) = n ∧ ((affineSimpleRootIndex n s).2 : ℕ) = 0 := by
  cases s <;> simp

/-- Let `(a, b)` be the position of a simple affine root. The difference of the indicators of
`a < k` and `a < l` is at most the one for some index `i ≠ a` in place of `a`, unless
`(l, k) = (a, b)`. -/
theorem exists_ne_affineSimpleRootIndex_fst_ite_lt_sub_ite_lt_le {t : Option (Fin n)}
    {k l : Fin (n + 1)}
    (h : ¬(l = (affineSimpleRootIndex n t).1 ∧ k = (affineSimpleRootIndex n t).2)) :
    ∃ i ≠ (affineSimpleRootIndex n t).1,
      (if (affineSimpleRootIndex n t).1 < k then 1 else 0 : ℤ) -
          (if (affineSimpleRootIndex n t).1 < l then 1 else 0) ≤
        (if i < k then 1 else 0) - if i < l then 1 else 0 := by
  have hn : n ≠ 0 := by rintro rfl; exact h ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hab := affineSimpleRootIndex_fst_ne_snd hn t
  have := affineSimpleRootIndex_fst_add_one_eq_snd_or n t
  refine ⟨if l = (affineSimpleRootIndex n t).1 then (affineSimpleRootIndex n t).2 else l,
    by split_ifs with h; exacts [hab.symm, h], ?_⟩
  split_ifs <;> omega

/-- The permutation of a simple reflection exchanges the two indices of its affine root. -/
theorem affineSimpleReflection_right (s : Option (Fin n)) :
    (affineSimpleReflection n s).right =
      swap (affineSimpleRootIndex n s).1 (affineSimpleRootIndex n s).2 := by
  cases s <;> simp [swap_comm]

/-- The translation part of the simple reflection with affine root at the position `(a, b)` is
`e_b - e_a` if this position is below the diagonal, and zero otherwise. -/
theorem toAdd_affineSimpleReflection_left (s : Option (Fin n)) (i : Fin (n + 1)) :
    ((affineSimpleReflection n s).left i).toAdd =
      if (affineSimpleRootIndex n s).2 < (affineSimpleRootIndex n s).1 then
        (if i = (affineSimpleRootIndex n s).2 then 1 else 0) -
          if i = (affineSimpleRootIndex n s).1 then 1 else 0
      else 0 := by
  cases s with
  | none =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · fin_cases i
      simp
    · simp [Fin.lt_def, hn]
  | some k => simp [(Fin.castSucc_lt_succ (i := k)).le]

/-- The translation part of a simple reflection has sum zero. -/
@[simp]
theorem sum_toAdd_affineSimpleReflection_left (s : Option (Fin n)) :
    ∑ i, ((affineSimpleReflection n s).left i).toAdd = 0 := by
  cases s <;> simp

/-- For `GL_1` the affine Weyl group is trivial, and so is the coordinate of the only node. -/
@[simp]
theorem affineSimpleReflection_zero (s : Option (Fin 0)) : affineSimpleReflection 0 s = 1 :=
  SemidirectProduct.ext (funext fun i ↦ Multiplicative.toAdd.injective <| by
    simpa [Fin.fin_one_eq_zero i] using sum_toAdd_affineSimpleReflection_left s)
    (Equiv.ext fun i ↦ (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm)

/-- A simple reflection is an involution. -/
@[simp]
theorem affineSimpleReflection_mul_self (s : Option (Fin n)) :
    affineSimpleReflection n s * affineSimpleReflection n s = 1 := by
  cases s with
  | none =>
    refine SemidirectProduct.ext (funext fun i ↦ Multiplicative.toAdd.injective ?_) (by simp)
    obtain rfl | h0 := eq_or_ne i 0
    · simp
    obtain rfl | hn := eq_or_ne i (Fin.last n)
    · simp
    simp [swap_apply_of_ne_of_ne, h0, hn]
  | some k => rw [affineSimpleReflection_some, ← map_mul, swap_mul_self, map_one]

/-- A simple reflection is its own inverse. -/
@[simp]
theorem inv_affineSimpleReflection (s : Option (Fin n)) :
    (affineSimpleReflection n s)⁻¹ = affineSimpleReflection n s :=
  inv_eq_of_mul_eq_one_left (affineSimpleReflection_mul_self s)

/-- The value of the root `e_i - e_j` on the translation part of a simple reflection, in terms of
the orders of `i` and `j` and of their images: a simple reflection preserves the integer parts of
all roots on the fundamental alcove except those at the position of its affine root and at the
opposite position. -/
theorem toAdd_affineSimpleReflection_left_sub (s : Option (Fin n)) (i j : Fin (n + 1)) :
    ((affineSimpleReflection n s).left i).toAdd - ((affineSimpleReflection n s).left j).toAdd =
      (if i < j then 0 else -1) - (if (affineSimpleReflection n s).right.symm i <
        (affineSimpleReflection n s).right.symm j then 0 else -1) +
        ((if (i, j) = (affineSimpleRootIndex n s).swap then 1 else 0) -
          if (i, j) = affineSimpleRootIndex n s then 1 else 0) := by
  cases s with
  | none =>
    simp only [affineSimpleReflection_none, affineSimpleRootIndex_none, symm_swap, toAdd_ofAdd,
      Prod.swap, Prod.mk.injEq, swap_apply_def, Fin.ext_iff, Fin.lt_def, apply_ite Fin.val,
      Fin.val_zero, Fin.val_last]
    split_ifs <;> omega
  | some k =>
    simp only [affineSimpleReflection_some, affineSimpleRootIndex_some, symm_swap,
      SemidirectProduct.right_inr, SemidirectProduct.left_inr, Pi.one_apply, toAdd_one, Prod.swap,
      Prod.mk.injEq, swap_apply_def, Fin.ext_iff, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc,
      Fin.val_succ]
    split_ifs <;> omega

/-- **A simple reflection moves the fundamental alcove across one wall**: the shift is `-1` along
its affine root, `1` along the opposite root, and zero along all other roots. -/
theorem alcoveShift_affineSimpleReflection (s : Option (Fin n))
    (p : DiagonalRootIndex.{u} (n + 1)) :
    (diagonalRootBase n).alcoveShift
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n s)) p =
      (if (p.val.1.down, p.val.2.down) = (affineSimpleRootIndex n s).swap then 1 else 0) -
        if (p.val.1.down, p.val.2.down) = affineSimpleRootIndex n s then 1 else 0 := by
  rw [alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv, toAdd_affineSimpleReflection_left_sub]
  ring

/-- **The root subgroup of a simple affine root.** This is the matrix `1 + c E_(k,k+1)` for the node
`some k` and the matrix `1 + ϖ c E_(n,0)` for the affine node. For `n = 0` there are no roots, and
it is `1`. -/
def affineSimpleTransvection {O : Type*} [Ring O] (s : Option (Fin n)) (ϖ c : O) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) O :=
  if h : (affineSimpleRootIndex n s).1 ≠ (affineSimpleRootIndex n s).2 then
    transvectionUnit h
      (if (affineSimpleRootIndex n s).1 < (affineSimpleRootIndex n s).2 then c else ϖ * c)
  else 1

section AffineSimpleTransvection

section Ring

variable {O : Type*} [Ring O] (s : Option (Fin n)) (ϖ c d : O)

/-- For `n ≠ 0`, the elements of the root subgroup of a simple affine root are transvections. -/
theorem affineSimpleTransvection_of_ne_zero (hn : n ≠ 0) :
    affineSimpleTransvection s ϖ c =
      transvectionUnit (affineSimpleRootIndex_fst_ne_snd hn s)
        (if (affineSimpleRootIndex n s).1 < (affineSimpleRootIndex n s).2 then c else ϖ * c) :=
  dite_eq_left (affineSimpleRootIndex_fst_ne_snd hn s)

/-- The root subgroup of the node `some k` consists of the matrices `1 + c E_(k,k+1)`. This is not
a `simp` lemma, because it would rewrite the left side of
`TauCeti.ProjectiveLattice.affineSimpleTransvection_smul_standardChain`. -/
theorem affineSimpleTransvection_some (k : Fin n) :
    affineSimpleTransvection (some k) ϖ c = transvectionUnit k.castSucc_lt_succ.ne c := by
  simp [affineSimpleTransvection, k.castSucc_lt_succ.ne, k.castSucc_lt_succ]

/-- For `n ≠ 0`, the root subgroup of the affine node consists of the matrices `1 + ϖ c E_(n,0)`.
This is not a `simp` lemma, as for `TauCeti.GeneralLinear.affineSimpleTransvection_some`. -/
theorem affineSimpleTransvection_none (hn : n ≠ 0) :
    affineSimpleTransvection none ϖ c =
      transvectionUnit (mt Fin.last_eq_zero_iff.1 hn) (ϖ * c) := by
  simp [affineSimpleTransvection, hn]

/-- For `GL_1` there are no roots, and the root subgroup of the only node is trivial. -/
@[simp]
theorem affineSimpleTransvection_fin_zero (s : Option (Fin 0)) :
    affineSimpleTransvection s ϖ c = 1 :=
  dite_eq_right (not_not_intro (Subsingleton.elim (α := Fin 1) _ _))

@[simp]
theorem affineSimpleTransvection_zero : affineSimpleTransvection s ϖ 0 = 1 := by
  simp [affineSimpleTransvection]

/-- The root subgroup of a simple affine root is a one-parameter subgroup. -/
@[simp]
theorem affineSimpleTransvection_add :
    affineSimpleTransvection s ϖ (c + d) =
      affineSimpleTransvection s ϖ c * affineSimpleTransvection s ϖ d := by
  simp only [affineSimpleTransvection, mul_add]
  split_ifs <;> simp

@[simp]
theorem affineSimpleTransvection_inv :
    (affineSimpleTransvection s ϖ c)⁻¹ = affineSimpleTransvection s ϖ (-c) := by
  rw [inv_eq_iff_mul_eq_one, ← affineSimpleTransvection_add, add_neg_cancel,
    affineSimpleTransvection_zero]

end Ring

variable {O O' : Type*} [CommRing O] [CommRing O'] (s : Option (Fin n)) (ϖ c : O)

@[simp]
theorem map_affineSimpleTransvection (f : O →+* O') :
    Matrix.GeneralLinearGroup.map f (affineSimpleTransvection s ϖ c) =
      affineSimpleTransvection s (f ϖ) (f c) := by
  simp only [affineSimpleTransvection]
  split_ifs <;> simp

/-- The root subgroup of a simple affine root consists of matrices that are upper triangular modulo
`ϖ`. -/
theorem affineSimpleTransvection_mem_upperTriangularCongruenceSubgroup :
    affineSimpleTransvection s ϖ c ∈
      upperTriangularCongruenceSubgroup (Fin (n + 1)) (Ideal.span {ϖ}) := by
  rw [affineSimpleTransvection]
  split_ifs with h h'
  · exact (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2 (.inl h')
  · exact (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff _ _).2
      (.inr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)))
  · exact one_mem _

/-- Let `(a, b)` be the position of the affine root of the node `s`, let `m` be the lift of its
simple reflection for the unit `u`, and let `y` be the element of its root subgroup with parameter
`c`. Then the row `b` of `m y x` is the row `a` of `y x`, multiplied by `u⁻¹` for the affine node.
-/
theorem iwahoriWeylLift_mul_affineSimpleTransvection_mul_apply_snd {κ : Type*} (hn : n ≠ 0)
    (u : Oˣ) (x : Matrix (Fin (n + 1)) κ O) (j : κ) :
    ((iwahoriWeylLift u (affineSimpleReflection n s)).val *
        ((affineSimpleTransvection s ϖ c).val * x)) (affineSimpleRootIndex n s).2 j =
      (u ^ (if (affineSimpleRootIndex n s).2 < (affineSimpleRootIndex n s).1
          then -1 else 0 : ℤ) : Oˣ) *
        (x (affineSimpleRootIndex n s).1 j +
          (if (affineSimpleRootIndex n s).1 < (affineSimpleRootIndex n s).2 then c else ϖ * c) *
            x (affineSimpleRootIndex n s).2 j) := by
  have hab := affineSimpleRootIndex_fst_ne_snd hn s
  rw [← Matrix.col_apply (_ * _)]
  simp only [Matrix.col_mul_eq_mulVec_col, iwahoriWeylLift_mulVec_apply,
    affineSimpleTransvection_of_ne_zero _ _ _ hn, transvectionUnit_mulVec]
  -- The simple reflection moves the row `a` to the row `b`.
  simp only [affineSimpleReflection_right, swap_inv, swap_apply_right, Function.update_self,
    toAdd_affineSimpleReflection_left, Matrix.col_apply]
  obtain hlt | hlt := hab.lt_or_gt <;> simp [hlt, hlt.not_gt, hab.symm]

end AffineSimpleTransvection

/-! ### The rotation of the fundamental alcove -/

/-- **The rotation of the fundamental alcove** of `GL_(n+1)`: the element
`x ↦ (x_n + 1, x_0, …, x_(n-1))` of the extended affine Weyl group, with translation part `e_0` and
permutation `i ↦ i + 1`. It has length zero, and conjugation by it rotates the affine Dynkin
diagram. -/
def alcoveRotation (n : ℕ) :
    PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)) :=
  ⟨fun i ↦ .ofAdd (if i = 0 then 1 else 0), finRotate (n + 1)⟩

/-- The translation part of the rotation of the alcove is `e_0`. -/
@[simp]
theorem alcoveRotation_left_apply (i : Fin (n + 1)) :
    (alcoveRotation n).left i = .ofAdd (if i = 0 then 1 else 0) :=
  (rfl)

/-- The permutation of the rotation of the alcove is `i ↦ i + 1`. -/
@[simp]
theorem alcoveRotation_right : (alcoveRotation n).right = finRotate (n + 1) :=
  (rfl)

/-- The rotation of the alcove does not shift the alcove along any root. -/
@[simp]
theorem alcoveShift_alcoveRotation (p : DiagonalRootIndex.{u} (n + 1)) :
    (diagonalRootBase n).alcoveShift
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (alcoveRotation n)) p = 0 := by
  obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, hp⟩ := p
  rw [alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv, alcoveRotation_right,
    alcoveRotation_left_apply, alcoveRotation_left_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Fin.finRotate_symm_zero, Fin.finRotate_symm_succ, -finRotate_symm_apply,
      Fin.castSucc_lt_last, (Fin.le_last _).not_gt] at hp ⊢

/-- The rotation of the alcove carries the affine node to the node `0`. -/
theorem alcoveRotation_mul_affineSimpleReflection_none (m : ℕ) :
    alcoveRotation (m + 1) * affineSimpleReflection (m + 1) none =
      affineSimpleReflection (m + 1) (some 0) * alcoveRotation (m + 1) := by
  refine SemidirectProduct.ext (funext fun i ↦ Multiplicative.toAdd.injective ?_) ?_
  · have h : swap (0 : Fin (m + 2)) 1 i = 0 ↔ i = 1 := by
      rw [swap_apply_eq_iff, swap_apply_left]
    cases i using Fin.cases with
    | zero => simp [Fin.finRotate_symm_zero, -finRotate_symm_apply]
    | succ i =>
      have h' : i.succ = 1 ↔ i = 0 := by rw [← Fin.succ_zero_eq_one', Fin.succ_inj]
      simp [Fin.finRotate_symm_succ, -finRotate_symm_apply, h, h']
  · simp [Equiv.mul_swap_eq_swap_mul, swap_comm]

/-- The rotation of the alcove carries the last node of the finite Dynkin diagram to the affine
node. -/
theorem alcoveRotation_mul_affineSimpleReflection_some_last (m : ℕ) :
    alcoveRotation (m + 1) * affineSimpleReflection (m + 1) (some (Fin.last m)) =
      affineSimpleReflection (m + 1) none * alcoveRotation (m + 1) := by
  refine SemidirectProduct.ext (funext fun i ↦ Multiplicative.toAdd.injective ?_) ?_
  · have h : swap (0 : Fin (m + 2)) (Fin.last _) i = 0 ↔ i = Fin.last _ := by
      rw [swap_apply_eq_iff, swap_apply_left]
    simp [h]
  · simp [Equiv.mul_swap_eq_swap_mul, swap_comm]

/-- The rotation of the alcove carries the node `k` of the finite Dynkin diagram to the node
`k + 1`, if `k` is not the last one. -/
theorem alcoveRotation_mul_affineSimpleReflection_some_castSucc (m : ℕ) (k : Fin m) :
    alcoveRotation (m + 1) * affineSimpleReflection (m + 1) (some k.castSucc) =
      affineSimpleReflection (m + 1) (some k.succ) * alcoveRotation (m + 1) := by
  refine SemidirectProduct.ext (funext fun i ↦ Multiplicative.toAdd.injective ?_) ?_
  · have h : swap k.succ.castSucc k.succ.succ i = 0 ↔ i = 0 := by
      rw [swap_apply_eq_iff, swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
    simp [h, -Fin.castSucc_succ]
  · simp [Equiv.mul_swap_eq_swap_mul, -finRotate_apply, Fin.finRotate_castSucc, Fin.succ_castSucc,
      -Fin.castSucc_succ]

section Length

variable [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]

/-- For `n ≥ 1` the simple reflections have length one. -/
theorem iwahoriWeylLength_affineSimpleReflection (hn : n ≠ 0) (s : Option (Fin n)) :
    (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n s)) = 1 := by
  have h := affineSimpleRootIndex_fst_ne_snd hn s
  rw [RootPairing.Base.iwahoriWeylLength_eq_sum_toNat_alcoveShift, Finset.sum_eq_single
    ⟨(⟨(affineSimpleRootIndex n s).2⟩, ⟨(affineSimpleRootIndex n s).1⟩), by simpa using h.symm⟩]
  · simp [alcoveShift_affineSimpleReflection, Prod.ext_iff, h]
  · rintro ⟨⟨⟨i⟩, ⟨j⟩⟩, hp⟩ - h
    have h : (i, j) ≠ (affineSimpleRootIndex n s).swap := fun h' ↦ h <| by
      simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at h'
      simp [h']
    rw [alcoveShift_affineSimpleReflection, ite_eq_right h]
    split_ifs <;> simp
  · simp

/-- **The simple reflections of the affine Weyl group in coordinates.** An element of the affine
Weyl group of `GL_(n+1)` is a simple reflection of the Coxeter system
`RootPairing.Base.componentAffineWeylCoxeterSystem` if and only if `n ≥ 1` and it has the
coordinates `TauCeti.GeneralLinear.affineSimpleReflection n s` for a node `s`. -/
theorem mem_range_componentAffineWeylCoxeterSystem_simple_iff
    {w : (diagonalRootDatum.{u} (n + 1)).affineWeylGroup} :
    w ∈ Set.range (diagonalRootBase.{u} n).componentAffineWeylCoxeterSystem.simple ↔
      n ≠ 0 ∧ ∃ s, (diagonalExtendedAffineWeylGroupMulEquiv.{u} _
        (affineSimpleReflection n s)).val = w.val := by
  constructor
  · rintro ⟨⟨C, s⟩, rfl⟩
    cases s with
    | none =>
      have hw' := (diagonalRootBase.{u} n).coe_componentAffineWeylCoxeterSystem_simple_none C
      rw [RootPairing.Base.coe_highestRoot_componentBase,
        ← coe_diagonalExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection.{u}] at hw'
      refine ⟨?_, none, ?_⟩
      · rintro rfl
        exact ((diagonalRootBase.{u} 0).rationalBase.componentHighestRoot C).property
          (by rw [coe_componentHighestRoot_diagonalRootBase, Fin.last_zero])
      rw [hw']
      simp
    | some i =>
      have hi := ((diagonalRootBase.{u} n).rationalBase.mem_support_componentBase C).1 i.property
      rw [RootPairing.Base.support_rationalBase, mem_diagonalRootBase_support] at hi
      obtain ⟨k, hk⟩ := hi
      refine ⟨by rintro rfl; exact k.elim0, some k, ?_⟩
      rw [RootPairing.Base.coe_componentAffineWeylCoxeterSystem_simple_some,
        ← RootPairing.affineCoreflection_zero,
        ← coe_diagonalExtendedAffineWeylGroupMulEquiv_eq_affineCoreflection.{u}, ← hk,
        affineSimpleReflection_some]
      congr 2
      exact SemidirectProduct.ext (by ext; simp) (by simp)
  · rintro ⟨hn, s, hs⟩
    have hw : diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n s) =
        Subgroup.inclusion (diagonalRootDatum.{u} _).affineWeylGroup_le_extendedAffineWeylGroup w :=
      Subtype.ext hs
    have h := iwahoriWeylLength_affineSimpleReflection.{u} hn s
    rw [hw, RootPairing.Base.iwahoriWeylLength_inclusion_affineWeylGroup,
      CoxeterSystem.length_eq_one_iff] at h
    exact h.imp fun _ ↦ Eq.symm

/-- Every simple reflection of the Coxeter system
`RootPairing.Base.componentAffineWeylCoxeterSystem` is one of the simple reflections
`TauCeti.GeneralLinear.affineSimpleReflection` in coordinates. -/
theorem exists_affineSimpleReflection_eq_inclusion_simple
    (s : (diagonalRootBase.{u} n).AffineDynkinNode) :
    ∃ t : Option (Fin n),
      diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n t) =
        Subgroup.inclusion (diagonalRootDatum.{u} _).affineWeylGroup_le_extendedAffineWeylGroup
          ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s) :=
  (mem_range_componentAffineWeylCoxeterSystem_simple_iff.1 ⟨s, rfl⟩).2.imp
    fun _ h ↦ Subtype.ext (by rw [h, Subgroup.coe_inclusion])

/-- For `n ≠ 0`, every simple reflection `TauCeti.GeneralLinear.affineSimpleReflection` in
coordinates is one of the simple reflections of the Coxeter system
`RootPairing.Base.componentAffineWeylCoxeterSystem`. -/
theorem exists_inclusion_simple_eq_affineSimpleReflection (hn : n ≠ 0) (t : Option (Fin n)) :
    ∃ s : (diagonalRootBase.{u} n).AffineDynkinNode,
      Subgroup.inclusion (diagonalRootDatum.{u} _).affineWeylGroup_le_extendedAffineWeylGroup
          ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s) =
        diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n t) := by
  obtain ⟨s, hs⟩ := (mem_range_componentAffineWeylCoxeterSystem_simple_iff (w := ⟨_,
    (coe_diagonalExtendedAffineWeylGroupMulEquiv_mem_affineWeylGroup_iff _).2
      (sum_toAdd_affineSimpleReflection_left t)⟩)).2 ⟨hn, t, rfl⟩
  exact ⟨s, Subtype.ext (by rw [hs, Subgroup.coe_inclusion])⟩

/-- For `n ≥ 1`, multiplication on the left by a simple reflection changes the length by one. -/
theorem iwahoriWeylLength_affineSimpleReflection_mul_eq_or (hn : n ≠ 0) (t : Option (Fin n))
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n t * w)) =
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ w) + 1 ∨
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n t * w)) + 1 =
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ w) := by
  obtain ⟨s, hs⟩ := exists_inclusion_simple_eq_affineSimpleReflection hn t
  rw [map_mul, ← hs]
  exact (diagonalRootBase n).iwahoriWeylLength_inclusion_simple_mul s _

/-- For `n ≥ 1`, multiplication on the right by a simple reflection changes the length by one. -/
theorem iwahoriWeylLength_mul_affineSimpleReflection_eq_or (hn : n ≠ 0) (t : Option (Fin n))
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (w * affineSimpleReflection n t)) =
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ w) + 1 ∨
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (w * affineSimpleReflection n t)) + 1 =
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ w) := by
  obtain ⟨s, hs⟩ := exists_inclusion_simple_eq_affineSimpleReflection hn t
  rw [map_mul, ← hs]
  exact (diagonalRootBase n).iwahoriWeylLength_mul_inclusion_simple _ s

/-- If a simple reflection lengthens `w` from the left, then the lengths add up. -/
theorem iwahoriWeylLength_affineSimpleReflection_mul_of_lt {t : Option (Fin n)}
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) <
      (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ (affineSimpleReflection n t * w))) :
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n t * w)) =
      (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv _ (affineSimpleReflection n t)) +
        (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ w) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have := iwahoriWeylLength_affineSimpleReflection_mul_eq_or.{u} hn t w
  rw [iwahoriWeylLength_affineSimpleReflection hn]
  omega

/-- If a simple reflection lengthens `w` from the right, then the lengths add up. -/
theorem iwahoriWeylLength_mul_affineSimpleReflection_of_lt {t : Option (Fin n)}
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) <
      (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ (w * affineSimpleReflection n t))) :
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (w * affineSimpleReflection n t)) =
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ w) +
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv _ (affineSimpleReflection n t)) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have := iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{u} hn t w
  rw [iwahoriWeylLength_affineSimpleReflection hn]
  omega

/-- If the simple reflection of the node `t` lengthens `w` from the right, then `w⁻¹` does not shift
the alcove in the negative direction along the affine root of `t`. -/
theorem alcoveShift_inv_nonneg_of_iwahoriWeylLength_lt {t : Option (Fin n)}
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) <
      (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ (w * affineSimpleReflection n t)))
    {p : DiagonalRootIndex.{u} (n + 1)}
    (hp : (p.val.1.down, p.val.2.down) = affineSimpleRootIndex n t) :
    0 ≤ (diagonalRootBase n).alcoveShift (diagonalExtendedAffineWeylGroupMulEquiv _ w)⁻¹ p := by
  have h := iwahoriWeylLength_mul_affineSimpleReflection_of_lt hw
  rw [map_mul] at h
  refine ((diagonalRootBase n).iwahoriWeylLength_mul_eq_add_iff.1 h p).resolve_right ?_
  have hne : (p.val.1.down, p.val.2.down) ≠ (affineSimpleRootIndex n t).swap := by
    rw [← hp]
    exact fun h ↦ p.property (ULift.down_injective (Prod.ext_iff.1 h).1)
  rw [alcoveShift_affineSimpleReflection, ite_eq_left hp, ite_eq_right hne]
  decide

/-- If the transposition of the indices `k` and `k + 1` lengthens `w = (x, r)` from the left, then
`x k ≥ x (k + 1)`, and the inequality is strict if `r⁻¹` reverses the order of `k` and `k + 1`. -/
theorem ite_le_toAdd_left_sub_of_iwahoriWeylLength_lt
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} {k : Fin n}
    (hw : (diagonalRootBase.{u} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) <
      (diagonalRootBase.{u} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (.inr (swap k.castSucc k.succ) * w))) :
    (if w.right⁻¹ k.castSucc < w.right⁻¹ k.succ then 0 else 1) ≤
      (w.left k.castSucc).toAdd - (w.left k.succ).toAdd := by
  have hs : w⁻¹ * affineSimpleReflection n (some k) = (.inr (swap k.castSucc k.succ) * w)⁻¹ := by
    rw [mul_inv_rev, ← affineSimpleReflection_some, inv_affineSimpleReflection]
  have h := alcoveShift_inv_nonneg_of_iwahoriWeylLength_lt.{u} (t := some k) (w := w⁻¹)
    (by rwa [hs, map_inv, map_inv, RootPairing.Base.iwahoriWeylLength_inv,
      RootPairing.Base.iwahoriWeylLength_inv])
    (p := diagonalSimpleRootIndex n k) (by simp)
  rw [map_inv, inv_inv] at h
  simp only [alcoveShift_diagonalExtendedAffineWeylGroupMulEquiv, diagonalSimpleRootIndex_fst,
    diagonalSimpleRootIndex_snd, k.castSucc_lt_succ, ite_true, ← Perm.inv_def] at h
  split_ifs at h ⊢ <;> omega

/-- **The exchange property.** Let `s` and `t` be simple reflections of the affine Weyl group. If
`ℓ(s w t) ≤ ℓ(w)`, then `ℓ(s w) < ℓ(w)`, or `ℓ(w t) < ℓ(w)`, or `s w = w t`. -/
theorem iwahoriWeylLength_lt_or_lt_or_affineSimpleReflection_mul_eq_mul {s t : Option (Fin n)}
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _
        (affineSimpleReflection n s * w * affineSimpleReflection n t)) ≤
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ w)) :
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n s * w)) <
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ w) ∨
    (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (w * affineSimpleReflection n t)) <
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv _ w) ∨
    affineSimpleReflection n s * w = w * affineSimpleReflection n t := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  obtain ⟨s', hs⟩ := exists_inclusion_simple_eq_affineSimpleReflection.{u} hn s
  obtain ⟨t', ht⟩ := exists_inclusion_simple_eq_affineSimpleReflection.{u} hn t
  rw [map_mul, map_mul, ← hs, ← ht] at hw
  have h :=
    RootPairing.Base.iwahoriWeylLength_lt_or_lt_or_inclusion_simple_mul_eq_mul_inclusion_simple _
      hw
  rwa [hs, ht, ← map_mul, ← map_mul, EmbeddingLike.apply_eq_iff_eq] at h

/-- The rotation of the alcove has length zero. -/
@[simp]
theorem iwahoriWeylLength_alcoveRotation :
    (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (alcoveRotation n)) = 0 :=
  (diagonalRootBase n).iwahoriWeylLength_eq_zero_iff_alcoveShift.2 alcoveShift_alcoveRotation

/-- For `n ≥ 1` every simple reflection of the affine Weyl group is conjugate to the transposition
of two adjacent indices by an element of length zero. -/
theorem exists_mul_affineSimpleReflection_eq_mul (hn : n ≠ 0) (t : Option (Fin n)) :
    ∃ τ k, (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) τ) = 0 ∧
      τ * affineSimpleReflection n t = affineSimpleReflection n (some k) * τ := by
  obtain _ | k := t
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    exact ⟨_, 0, iwahoriWeylLength_alcoveRotation, alcoveRotation_mul_affineSimpleReflection_none m⟩
  · exact ⟨1, k, by simp, by rw [one_mul, mul_one]⟩

/-- **Shortening an element of positive length** on the left: it is the product of an element of
length zero, the transposition of two adjacent indices and an element which is shorter by one. -/
theorem exists_eq_mul_affineSimpleReflection_some_mul
    {g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hg : (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ g) ≠ 0) :
    ∃ τ k g', (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) τ) = 0 ∧
      g = τ * affineSimpleReflection n (some k) * g' ∧
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ g) =
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ g') + 1 := by
  obtain ⟨s, hs⟩ := (diagonalRootBase n).exists_iwahoriWeylLength_inclusion_simple_mul_add_one hg
  obtain ⟨hn, t, ht⟩ := mem_range_componentAffineWeylCoxeterSystem_simple_iff.1 ⟨s, rfl⟩
  have ht : diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n t) =
      Subgroup.inclusion (diagonalRootDatum.{u} _).affineWeylGroup_le_extendedAffineWeylGroup
        ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s) :=
    Subtype.ext (by rw [ht, Subgroup.coe_inclusion])
  obtain ⟨τ, k, hτ, hk⟩ := exists_mul_affineSimpleReflection_eq_mul.{u} hn t
  refine ⟨τ⁻¹, k, τ * (affineSimpleReflection n t * g), ?_, ?_, ?_⟩
  · rwa [map_inv, RootPairing.Base.iwahoriWeylLength_inv]
  · calc g = τ⁻¹ * (τ * affineSimpleReflection n t) * (affineSimpleReflection n t * g) := by
          rw [inv_mul_cancel_left, ← mul_assoc, affineSimpleReflection_mul_self, one_mul]
      _ = _ := by rw [hk]; simp only [mul_assoc]
  · rw [map_mul, (diagonalRootBase n).iwahoriWeylLength_mul_of_left_eq_zero hτ, map_mul, ht, hs]

/-- **Splitting off a factor of length one when lengths add up.** If `ℓ(x y) = ℓ(x) + ℓ(y)` and
`ℓ(y) ≠ 0`, then `y = τ s y'` with an element `τ` of length zero, the transposition `s` of two
adjacent indices, `ℓ(τ s) = 1` and `ℓ(y) = ℓ(y') + 1`, and the lengths also add up in the products
`x (τ s)` and `(x (τ s)) y'`. -/
theorem exists_eq_mul_affineSimpleReflection_some_mul_of_length_mul_eq
    {x y : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hxy : (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) (x * y)) =
      (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) x) +
      (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) y))
    (hy : (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) y) ≠ 0) :
    ∃ τ k y', (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) τ) = 0 ∧
      y = τ * affineSimpleReflection n (some k) * y' ∧
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)
          (τ * affineSimpleReflection n (some k))) = 1 ∧
      (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) y) =
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) y') + 1 ∧
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)
          (x * (τ * affineSimpleReflection n (some k)))) =
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) x) + 1 ∧
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)
          (x * (τ * affineSimpleReflection n (some k)) * y')) =
        (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)
          (x * (τ * affineSimpleReflection n (some k)))) +
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) y') := by
  obtain ⟨τ, k, y', hτ, rfl, hy'⟩ := exists_eq_mul_affineSimpleReflection_some_mul hy
  have hs : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u}
      (n + 1) (τ * affineSimpleReflection n (some k))) = 1 := by
    rw [map_mul, RootPairing.Base.iwahoriWeylLength_mul_of_left_eq_zero _ hτ,
      iwahoriWeylLength_affineSimpleReflection (Nat.ne_zero_of_lt k.isLt)]
  have h := (diagonalRootBase n).iwahoriWeylLength_mul_eq_add_and_mul_mul_eq_add
    (by simpa only [map_mul] using hxy)
    ((congrArg _ (map_mul _ _ _)).symm.trans (hy'.trans (by rw [hs, add_comm])))
  simp only [← map_mul, hs] at h
  exact ⟨τ, k, y', hτ, rfl, hs, hy', h⟩

/-- **The lifting property in coordinates.** If a simple reflection `s` lengthens `w` from the left,
then the elements below `s w` in the Bruhat order are those `v` for which `v` or `s v` lies below
`w`. -/
theorem iwahoriWeylBruhatLE_affineSimpleReflection_mul_iff {t : Option (Fin n)}
    {v w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) <
      (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ (affineSimpleReflection n t * w))) :
    (diagonalRootBase n).IwahoriWeylBruhatLE (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ v)
        (diagonalExtendedAffineWeylGroupMulEquiv _ (affineSimpleReflection n t * w)) ↔
      (diagonalRootBase n).IwahoriWeylBruhatLE (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ v)
          (diagonalExtendedAffineWeylGroupMulEquiv _ w) ∨
        (diagonalRootBase n).IwahoriWeylBruhatLE
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (affineSimpleReflection n t * v))
          (diagonalExtendedAffineWeylGroupMulEquiv _ w) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp at hw
  obtain ⟨s, hs⟩ := exists_inclusion_simple_eq_affineSimpleReflection hn t
  rw [map_mul, ← hs] at hw ⊢
  rw [map_mul, ← hs]
  exact (diagonalRootBase n).iwahoriWeylBruhatLE_inclusion_simple_mul_iff hw

/-- **Induction on the length** in the Iwahori–Weyl group of `GL_(n+1)`. Every element of positive
length is a product `τ s x` of an element `τ` of length zero, an adjacent transposition `s`, and an
element `x` which is lengthened by `s`. So a property holds for all elements if it holds for the
elements of length zero and passes from `x` to these products. -/
@[elab_as_elim]
theorem iwahoriWeylLength_induction
    {P : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)) → Prop}
    (zero : ∀ w, (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) = 0 → P w)
    (mul : ∀ τ k x,
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ τ) = 0 →
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ x) <
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv _ (affineSimpleReflection n (some k) * x)) →
      P x → P (τ * (affineSimpleReflection n (some k) * x))) (w) : P w := by
  induction hN : (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) generalizing w with
  | zero => exact zero w hN
  | succ N ih =>
    obtain ⟨τ, k, x, hτ, rfl, hx⟩ := exists_eq_mul_affineSimpleReflection_some_mul
      (g := w) (by omega)
    rw [mul_assoc] at hx hN ⊢
    refine mul τ k x hτ ?_ (ih x (by omega))
    rw [map_mul, RootPairing.Base.iwahoriWeylLength_mul_of_left_eq_zero _ hτ] at hx
    omega

/-- **Induction on the length in the Iwahori–Weyl group of `GL_(n+1)`.** A property holds for all
elements if it holds for `1` and is inherited under right multiplication by elements of length zero
and by those transpositions of two adjacent indices that increase the length. The reflection of the
affine node is not needed, since an element of length zero conjugates it to an adjacent
transposition. -/
@[elab_as_elim]
theorem iwahoriWeyl_induction_right
    {motive : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)) → Prop}
    (one : motive 1)
    (mul_zero : ∀ w τ, (diagonalRootBase n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ τ) = 0 → motive w → motive (w * τ))
    (mul_swap : ∀ w (k : Fin n), (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) <
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _
        (w * .inr (swap k.castSucc k.succ))) → motive w →
      motive (w * .inr (swap k.castSucc k.succ)))
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    motive w := by
  obtain ⟨m, hm⟩ : ∃ m, (diagonalRootBase n).iwahoriWeylLength
    (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w) = m := ⟨_, rfl⟩
  induction m generalizing w with
  | zero => simpa using mul_zero 1 w hm one
  | succ m ih =>
    -- Write `w⁻¹ = τ s g` with `τ` of length zero, so that `w = (g⁻¹ s) τ⁻¹`.
    obtain ⟨τ, k, g, hτ, hg, hℓ⟩ := exists_eq_mul_affineSimpleReflection_some_mul.{u} (g := w⁻¹)
      (by simp [hm])
    rw [map_inv, RootPairing.Base.iwahoriWeylLength_inv, hm] at hℓ
    have hw : w = g⁻¹ * .inr (swap k.castSucc k.succ) * τ⁻¹ := by
      rw [← inv_inv w, hg, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_affineSimpleReflection,
        affineSimpleReflection_some, mul_assoc]
    have hτ' : (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ τ⁻¹) = 0 := by simpa using hτ
    have hg' : (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ g⁻¹) = m := by
      rw [map_inv, RootPairing.Base.iwahoriWeylLength_inv]
      omega
    rw [hw, map_mul, RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hτ'] at hm
    rw [hw]
    exact mul_zero _ _ hτ' (mul_swap _ _ (by omega) (ih _ hg'))

/-! ### The Demazure product with a simple reflection -/

/-- Let `z` be the Demazure product `u ⋆ v`, and let `s` be a simple reflection with
`ℓ(z s) > ℓ(z)`. Then `z s` is the Demazure product `u ⋆ (v s)`. -/
theorem iwahoriWeylDemazureMul_mul_affineSimpleReflection_of_lt
    {u v z : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    {t : Option (Fin n)}
    (h : diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) z =
      (diagonalRootBase n).iwahoriWeylDemazureMul (diagonalExtendedAffineWeylGroupMulEquiv _ u)
        (diagonalExtendedAffineWeylGroupMulEquiv _ v))
    (hz : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ z) <
      (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (z * affineSimpleReflection n t))) :
    diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) (z * affineSimpleReflection n t) =
      (diagonalRootBase n).iwahoriWeylDemazureMul (diagonalExtendedAffineWeylGroupMulEquiv _ u)
        (diagonalExtendedAffineWeylGroupMulEquiv _ (v * affineSimpleReflection n t)) := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hz
  obtain ⟨s, hs⟩ := exists_inclusion_simple_eq_affineSimpleReflection.{u} hn t
  rw [map_mul, ← hs, h] at hz ⊢
  rw [map_mul, ← hs, RootPairing.Base.iwahoriWeylDemazureMul_mul_inclusion_simple_of_lt _ hz]

/-- Let `z` be the Demazure product `u ⋆ v`, and let `s` be a simple reflection with `ℓ(v s) > ℓ(v)`
and `ℓ(z s) < ℓ(z)`. Then `z` is also the Demazure product `u ⋆ (v s)`. -/
theorem iwahoriWeylDemazureMul_mul_affineSimpleReflection_of_gt
    {u v z : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    {t : Option (Fin n)}
    (h : diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) z =
      (diagonalRootBase n).iwahoriWeylDemazureMul (diagonalExtendedAffineWeylGroupMulEquiv _ u)
        (diagonalExtendedAffineWeylGroupMulEquiv _ v))
    (hv : (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ v) <
      (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (v * affineSimpleReflection n t)))
    (hz : (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (z * affineSimpleReflection n t)) <
      (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ z)) :
    diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1) z =
      (diagonalRootBase n).iwahoriWeylDemazureMul (diagonalExtendedAffineWeylGroupMulEquiv _ u)
        (diagonalExtendedAffineWeylGroupMulEquiv _ (v * affineSimpleReflection n t)) := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hv
  obtain ⟨s, hs⟩ := exists_inclusion_simple_eq_affineSimpleReflection.{u} hn t
  rw [map_mul, ← hs] at hv hz
  rw [h] at hz ⊢
  rw [map_mul, ← hs, RootPairing.Base.iwahoriWeylDemazureMul_mul_inclusion_simple_of_gt _ hv hz]

end Length

end TauCeti.GeneralLinear
