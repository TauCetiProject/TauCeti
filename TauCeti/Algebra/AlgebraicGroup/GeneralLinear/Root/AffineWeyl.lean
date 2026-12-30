/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.HighestRoot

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

## Main definitions

* `TauCeti.GeneralLinear.affineSimpleReflection`: the simple reflections in coordinates.
* `TauCeti.GeneralLinear.affineSimpleRootIndex`: the matrix position of the corresponding affine
  root.

## Main results

* `TauCeti.GeneralLinear.coe_diagonalExtendedAffineWeylGroupMulEquiv_mem_affineWeylGroup_iff`: the
  affine Weyl group consists of the pairs `(a, w)` with `∑ i, a i = 0`.
* `TauCeti.GeneralLinear.exists_eq_mul_and_iwahoriWeylLength_eq_zero`: every element of the
  Iwahori–Weyl group is the product of an element of the affine Weyl group and one of length zero.
* `TauCeti.GeneralLinear.iwahoriWeylLength_affineSimpleReflection`: the simple reflections have
  length one.
* `TauCeti.GeneralLinear.mem_range_componentAffineWeylCoxeterSystem_simple_iff`: these are the
  simple reflections of the Coxeter system
  `RootPairing.Base.componentAffineWeylCoxeterSystem` of the affine Weyl group.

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

/-- An element `w` of the Iwahori–Weyl group of `GL_(n+1)` is a product `y ω` with `y` in the
affine Weyl group and `ω` of length zero. -/
theorem exists_eq_mul_and_iwahoriWeylLength_eq_zero
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    ∃ y ω, w = y * ω ∧ ∑ i, (y.left i).toAdd = 0 ∧
      (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ ω) = 0 := by
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)
  obtain ⟨x, hx⟩ := ((diagonalRootDatum.{u} (n + 1)).componentAlcoveStabilizerMulEquiv
    (diagonalRootBase n)).surjective (e w)
  obtain ⟨y, hy⟩ := e.surjective (Subgroup.inclusion
    (diagonalRootDatum.{u} (n + 1)).affineWeylGroup_le_extendedAffineWeylGroup x.left)
  obtain ⟨ω, hω⟩ := e.surjective (Subgroup.inclusion
    (RootPairing.componentAlcoveStabilizer_le_extendedAffineWeylGroup (diagonalRootBase n)) x.right)
  refine ⟨y, ω, e.injective ?_, ?_, ?_⟩
  · rw [map_mul, hy, hω, ← hx]
    exact Subtype.ext (by simp)
  · rw [← coe_diagonalExtendedAffineWeylGroupMulEquiv_mem_affineWeylGroup_iff.{u}]
    rw [hy, Subgroup.coe_inclusion]
    exact x.left.property
  · exact (congrArg _ hω).trans
      (RootPairing.Base.iwahoriWeylLength_inclusion_componentAlcoveStabilizer _ _)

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

end Length

end TauCeti.GeneralLinear
