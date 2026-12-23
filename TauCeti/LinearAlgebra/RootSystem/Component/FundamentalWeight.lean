/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.DynkinType

/-!
# Fundamental weights in type `A` are minuscule

Let `P` be a finite reduced root datum with a base `b`, and let `C` be an irreducible component of
`P`, of Dynkin type `t`. The roots of `C` correspond to those of the pinned simply connected root
datum of type `t` (`RootPairing.Base.componentIndexEquiv`), in which the coroots are given by their
coordinates in the basis of simple coroots. These are also the coordinates of the coroots of `C` in
the simple coroots of `P`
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

/-- The coordinates of a coroot of type `A` in the simple coroots are `-1`, `0` or `1`. -/
private theorem abs_coroot_le_one_of_eq_A {t : DynkinType} {n : ℕ} (h : t = .A n) (ht : t.Valid)
    (j : Fin t.numRoots) (k : Fin t.rank) : |(t.simplyConnectedRootDatum ht).coroot j k| ≤ 1 := by
  subst h
  rw [DynkinType.simplyConnectedRootDatum_A]
  exact DynkinType.abs_coroot_typeASimplyConnectedRootDatum_le_one j k

/-- **Fundamental weights in type `A` are minuscule.** If the irreducible component of the simple
root `αᵢ` has type `A`, a weight `x` with `⟨x, αᵢ^∨⟩ = 1` and `⟨x, αⱼ^∨⟩ = 0` for the other simple
roots `αⱼ` pairs with every coroot to `-1`, `0` or `1`. -/
theorem abs_coroot'_le_one_of_componentDynkinType_eq_A (b : P.Base) {i : ι} {n : ℕ}
    (hn : b.componentDynkinType (P.componentOf i) = .A n) {x : X} (hx : P.coroot' i x = 1)
    (hx' : ∀ j ∈ b.support, j ≠ i → P.coroot' j x = 0) (j : ι) : |P.coroot' j x| ≤ 1 := by
  classical
  set C := P.componentOf j with hC
  have hj : j ∈ C.supp := (C.mem_supp_iff j).mpr hC.symm
  set e := b.componentIndexEquiv C with he
  set s := (b.componentDynkinType C).simpleIndex (b.valid_componentDynkinType C) with hs
  have hsupp (k) : ((e.symm (s k) : C.supp) : ι) ∈ b.support := by
    rw [← b.componentIndexEquiv_mem_support_iff C, ← he, Equiv.apply_symm_apply]
    simp [hs]
  have key := congrArg (P.toLinearMap x) (b.coroot_eq_sum_componentIndexEquiv C ⟨j, hj⟩)
  rw [map_sum] at key
  simp only [map_smul, smul_eq_mul] at key
  replace key : P.coroot' j x = ∑ k, ((b.componentDynkinType C).simplyConnectedRootDatum
        (b.valid_componentDynkinType C)).coroot (e ⟨j, hj⟩) k * P.coroot' (e.symm (s k)) x := by
    simpa only [RootPairing.coroot', LinearMap.flip_apply] using key
  rw [key]
  by_cases h : ∃ k, ((e.symm (s k) : C.supp) : ι) = i
  · obtain ⟨k, hk⟩ := h
    have hCi : P.componentOf i = C := by
      rw [← hk]
      exact (C.mem_supp_iff _).mp (e.symm (s k)).property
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
