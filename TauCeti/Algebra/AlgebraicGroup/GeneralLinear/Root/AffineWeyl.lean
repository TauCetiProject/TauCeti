/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.RootSystem.Component.HighestRoot
import TauCeti.LinearAlgebra.Basis.SumCoords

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
* `TauCeti.GeneralLinear.coe_componentHighestRoot_diagonalRootBase`: the highest root is
  `e_0 - e_n`.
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

/-- The coroot lattice of `GL_n` consists of the cocharacters whose coordinates have sum zero. -/
private theorem mem_corootSpan_iff_sum_eq_zero {x : ULift.{u} (Fin n) → ℤ} :
    x ∈ (diagonalRootDatum.{u} n).corootSpan ℤ ↔ ∑ i, x i = 0 := by
  have hsum (y : ULift.{u} (Fin n) → ℤ) : (Pi.basisFun ℤ _).sumCoords y = ∑ i, y i := by
    rw [Module.Basis.coe_sumCoords_of_fintype]
    simp
  rw [← hsum, ← LinearMap.mem_ker]
  refine ⟨fun hx ↦ Submodule.span_le.2 ?_ hx, fun hx ↦ ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hsum]
    simp
  · obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (ULift.{u} (Fin n))
    · rw [Subsingleton.elim x 0]
      exact zero_mem _
    rw [Module.Basis.ker_sumCoords_eq_span _ j] at hx
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨i, rfl⟩
    obtain rfl | hij := eq_or_ne i j
    · simp
    · refine Submodule.subset_span ⟨⟨(i, j), hij⟩, ?_⟩
      ext k
      simp [Pi.single_apply]

/-- **The affine Weyl group in coordinates.** The pair `(a, w)` lies in the affine Weyl group of the
diagonal root datum if and only if `∑ i, a i = 0`. -/
theorem coe_diagonalExtendedAffineWeylGroupMulEquiv_mem_affineWeylGroup_iff
    (g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    (diagonalExtendedAffineWeylGroupMulEquiv.{u} n g).val ∈
        (diagonalRootDatum.{u} n).affineWeylGroup ↔ ∑ i, (g.left i).toAdd = 0 := by
  rw [RootPairing.mem_affineWeylGroup_iff, and_iff_right
    ((RootPairing.mem_extendedAffineWeylGroup_iff _).1
      (diagonalExtendedAffineWeylGroupMulEquiv.{u} n g).property).1,
    mem_corootSpan_iff_sum_eq_zero, ← Equiv.ulift.{u}.symm.sum_comp]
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

/-- **The highest root of `GL_(n+1)`**: the highest root of every irreducible component of the
diagonal root datum is `e_0 - e_n`. -/
@[simp]
theorem coe_componentHighestRoot_diagonalRootBase
    (C : (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component) :
    ((diagonalRootBase.{u} n).rationalBase.componentHighestRoot C).val =
      (.up 0, .up (Fin.last n)) := by
  set θ := (diagonalRootBase.{u} n).rationalBase.componentHighestRoot C with hθ
  have hlt : θ.val.1.down < θ.val.2.down := by
    rw [← diagonalRootBase_isPos_iff, ← RootPairing.Base.isPos_rationalBase_iff]
    exact RootPairing.Base.isPos_componentHighestRoot _ C
  -- A root `e_i - e_j` which is not orthogonal to `θ = e_a - e_b` satisfies `j - i ≤ b - a`.
  have hmax (p : DiagonalRootIndex.{u} (n + 1))
      (hp : (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.pairing p θ ≠ 0) :
      (p.val.2.down : ℤ) - p.val.1.down ≤ θ.val.2.down - θ.val.1.down := by
    have h := (diagonalRootBase.{u} n).rationalBase.root'_le_root'_componentHighestRoot
      (C := C) (x := (diagonalRootDatum.{u} (n + 1)).rationalCoweight fun i ↦ -(i.down : ℤ))
      (fun i hi _ ↦ ?_) ((RootPairing.componentOf_eq_of_pairing_ne_zero hp).trans
        (RootPairing.Base.componentOf_componentHighestRoot _ C))
    · rw [← hθ] at h
      simp only [RootPairing.root'_rationalCoweight, diagonalRootDatum_root'_apply,
        Int.cast_le] at h
      omega
    · rw [RootPairing.Base.support_rationalBase, mem_diagonalRootBase_support] at hi
      obtain ⟨k, rfl⟩ := hi
      simp
  clear_value θ
  obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, hab⟩ := θ
  dsimp only at hlt hmax ⊢
  have ha : a = 0 := by
    by_contra h0
    have h0 : 0 < a := Fin.pos_iff_ne_zero.2 h0
    have := hmax ⟨(.up 0, .up b), by simpa using (h0.trans hlt).ne⟩
      (by simp [diagonalRootDatum_pairing_apply, h0.ne, (h0.trans hlt).ne, hlt.ne'])
    dsimp only [Fin.val_zero] at this
    rw [Fin.lt_def] at h0
    omega
  have hb : b = Fin.last n := by
    by_contra hn
    have hn : b < Fin.last n := Fin.lt_last_iff_ne_last.2 hn
    have := hmax ⟨(.up a, .up (Fin.last n)), by simpa using (hlt.trans hn).ne⟩
      (by simp [diagonalRootDatum_pairing_apply, hn.ne', (hlt.trans hn).ne', hlt.ne])
    dsimp only at this
    rw [Fin.lt_def] at hn
    omega
  rw [ha, hb]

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

end Length

end TauCeti.GeneralLinear
