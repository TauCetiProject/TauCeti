/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.DynkinType
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Basic

/-!
# Fundamental weights in type `A` are minuscule

Let `P` be a finite reduced root datum with a base `b`, and let `C` be an irreducible component of
`P`, of Dynkin type `t`. The roots of `C` correspond to those of the pinned simply connected root
datum of type `t` (`RootPairing.Base.componentIndexEquiv`), in which the coroots are given by their
coordinates in the basis of simple coroots. This file proves that these are also the coordinates of
the coroots of `C` in the simple coroots of `P`
(`RootPairing.Base.coroot_eq_sum_componentIndexEquiv`).

In type `A` every coordinate is `-1`, `0` or `1`. Hence, if the component of the simple root `αᵢ`
has type `A`, a weight `x` with `⟨x, αⱼ^∨⟩ = δᵢⱼ` for every simple root `αⱼ` pairs with every coroot
to `-1`, `0` or `1` (`RootPairing.Base.abs_coroot'_le_one_of_componentDynkinType_eq_A`). Such a
weight `x`, a fundamental weight, is therefore minuscule. The other components of `P` may have any
type, the roots need not span, and a fundamental weight need not exist in the weight lattice of
`P`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Plate I, and Chapters 7–9, Ch. VIII,
  §7, no. 3.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
  {P : RootPairing ι ℤ X Y} [P.IsReduced]

/-- **The coordinates of a coroot in the simple coroots are those of its Dynkin type**: a coroot of
an irreducible component is the combination of the simple coroots of the component whose
coefficients are the coordinates of the corresponding coroot in the pinned simply connected root
datum. -/
theorem coroot_eq_sum_componentIndexEquiv (b : P.Base) (C : P.Component) (j : C.supp) :
    P.coroot j = ∑ k, ((b.componentDynkinType C).simplyConnectedRootDatum
        (b.valid_componentDynkinType C)).coroot (b.componentIndexEquiv C j) k •
      P.coroot ((b.componentIndexEquiv C).symm
        ((b.componentDynkinType C).simpleIndex (b.valid_componentDynkinType C) k)) := by
  set t := b.componentDynkinType C
  set ht := b.valid_componentDynkinType C
  set e := b.componentIndexEquiv C
  set Q := t.simplyConnectedRootDatum ht
  -- Both sides lie in the coroot lattice, and every root takes the same value on them.
  rw [← sub_eq_zero]
  refine P.eq_zero_of_mem_corootSpan_of_forall_abs_root'_lt_two ?_ fun i ↦ ?_
  · exact sub_mem (Submodule.subset_span ⟨_, rfl⟩) (sum_mem fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  suffices h : P.root' i (P.coroot j) = ∑ k, Q.coroot (e j) k *
      P.root' i (P.coroot (e.symm (t.simpleIndex ht k))) by
    have h0 := h.trans ((Finset.sum_congr rfl fun k _ ↦ (map_smul (P.root' i) _ _).symm).trans
      (map_sum (P.root' i) _ _).symm)
    rw [map_sub, sub_eq_zero.mpr h0, abs_zero]
    exact two_pos
  simp only [root'_coroot_eq_pairing]
  by_cases hi : i ∈ C.supp
  · have hQ : Q.coroot (e j) = ∑ k, Q.coroot (e j) k • Q.coroot (t.simpleIndex ht k) := by
      simp only [Q, DynkinType.coroot_simpleIndex]
      exact pi_eq_sum_univ' _
    have h := congrArg (Q.root' (e ⟨i, hi⟩)) hQ
    rw [map_sum] at h
    simp only [map_smul, root'_coroot_eq_pairing, smul_eq_mul] at h
    rw [← b.pairing_componentIndexEquiv C ⟨i, hi⟩ j, h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← b.pairing_componentIndexEquiv C ⟨i, hi⟩, Equiv.apply_symm_apply]
  · have hne (j : C.supp) : P.pairing i j = 0 :=
      (isOrthogonal_of_componentOf_ne fun h ↦ hi (h.trans j.property)).1
    simp [hne]

/-- The coordinates of a coroot of the pinned datum of type `Aₙ` are `-1`, `0` or `1`. -/
private theorem abs_coroot_typeA_le_one {n : ℕ} (j : Fin (n * (n + 1))) (k : Fin n) :
    |(DynkinType.typeASimplyConnectedRootDatum n).coroot j k| ≤ 1 := by
  obtain ⟨p, rfl⟩ := (DynkinType.typeAIndexEquiv n).surjective j
  rw [DynkinType.coroot_typeAIndexEquiv]
  split_ifs <;> simp

/-- The coordinates of a coroot of type `A` in the simple coroots are `-1`, `0` or `1`. -/
private theorem abs_coroot_le_one_of_eq_A {t : DynkinType} {n : ℕ} (h : t = .A n) (ht : t.Valid)
    (j : Fin t.numRoots) (k : Fin t.rank) : |(t.simplyConnectedRootDatum ht).coroot j k| ≤ 1 := by
  subst h
  rw [DynkinType.simplyConnectedRootDatum_A]
  exact abs_coroot_typeA_le_one j k

/-- **Fundamental weights in type `A` are minuscule.** If the irreducible component of the simple
root `αᵢ` has type `A`, a weight `x` with `⟨x, αᵢ^∨⟩ = 1` and `⟨x, αⱼ^∨⟩ = 0` for the other simple
roots `αⱼ` pairs with every coroot to `-1`, `0` or `1`. -/
theorem abs_coroot'_le_one_of_componentDynkinType_eq_A (b : P.Base) {i : ι} {n : ℕ}
    (hn : b.componentDynkinType (P.componentOf i) = .A n) {x : X} (hx : P.coroot' i x = 1)
    (hx' : ∀ j ∈ b.support, j ≠ i → P.coroot' j x = 0) (j : ι) : |P.coroot' j x| ≤ 1 := by
  classical
  set C := P.componentOf j with hC
  set e := b.componentIndexEquiv C with he
  set s := (b.componentDynkinType C).simpleIndex (b.valid_componentDynkinType C) with hs
  have hsupp (k) : ((e.symm (s k) : C.supp) : ι) ∈ b.support := by
    rw [← b.componentIndexEquiv_mem_support_iff C, ← he, Equiv.apply_symm_apply]
    simp [hs]
  have key := congrArg (P.toLinearMap x) (b.coroot_eq_sum_componentIndexEquiv C ⟨j, rfl⟩)
  rw [map_sum] at key
  simp only [map_smul, smul_eq_mul] at key
  replace key : P.coroot' j x = ∑ k, ((b.componentDynkinType C).simplyConnectedRootDatum
        (b.valid_componentDynkinType C)).coroot (e ⟨j, rfl⟩) k * P.coroot' (e.symm (s k)) x := key
  rw [key]
  by_cases h : ∃ k, ((e.symm (s k) : C.supp) : ι) = i
  · obtain ⟨k, hk⟩ := h
    have hCi : P.componentOf i = C := by rw [← hk]; exact (e.symm (s k)).property
    rw [Finset.sum_eq_single k (fun l _ hl ↦ ?_) (by simp), hk, hx, mul_one]
    · rw [hCi] at hn
      exact abs_coroot_le_one_of_eq_A hn _ _ _
    · rw [hx' _ (hsupp l) fun h ↦ hl ?_, mul_zero]
      exact (b.componentDynkinType C).simpleIndex_injective _
        (e.symm.injective (Subtype.ext (h.trans hk.symm)))
  · push Not at h
    rw [Finset.sum_eq_zero fun k _ ↦ by rw [hx' _ (hsupp k) (h k), mul_zero]]
    simp

end RootPairing.Base
