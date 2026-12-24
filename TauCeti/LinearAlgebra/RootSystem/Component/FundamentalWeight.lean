/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.DynkinType
import TauCeti.LinearAlgebra.RootSystem.Base.Basic

/-!
# The values of a fundamental weight on the coroots

Let `P` be a finite reduced root datum with a base `b`, and let `C` be an irreducible component of
`P`, of Dynkin type `t`. The roots of `C` correspond to those of the pinned simply connected root
datum of type `t` (`RootPairing.Base.componentIndexEquiv`), in which the coroots are given by their
coordinates in the basis of simple coroots. These are also the coordinates of the coroots of `C` in
the simple coroots of `P`
(`RootPairing.Base.coroot_eq_sum_componentIndexEquiv`).

Let `x` be a weight with `⟨x, αⱼ^∨⟩ = δᵢⱼ` for every simple root `αⱼ`, a fundamental weight. If `αᵢ`
is in `C`, the values of `x` on the coroots of `C` are the coordinates of the coroots of the pinned
root datum at the node of `αᵢ` (`RootPairing.Base.coroot'_eq_coroot_componentIndexEquiv`), and `x`
vanishes on the coroots of the other components
(`RootPairing.Base.coroot'_eq_zero_of_forall_componentOf_eq`).

In type `A` every coordinate is `-1`, `0` or `1`. Hence, if the component of the simple root `αᵢ`
has type `A`, the fundamental weight `x` pairs with every coroot to `-1`, `0` or `1`
(`RootPairing.Base.abs_coroot'_le_one_of_componentDynkinType_eq_A`), so it is minuscule. The
minuscule fundamental weights in all types are in
`TauCeti.LinearAlgebra.RootSystem.Weyl.Minuscule.FundamentalWeight`. The other components of `P` may
have any type, the roots need not span, and a fundamental weight need not exist in the weight
lattice of `P`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Plate I, and Chapters 7–9, Ch. VIII,
  §7, no. 3.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
  {P : RootPairing ι ℤ X Y} [P.IsReduced]

/-- The simple root that belongs to a node of the Dynkin diagram of a component. -/
private theorem val_componentIndexEquiv_symm_simpleIndex (b : P.Base) (C : P.Component)
    (k : Fin (b.componentDynkinType C).rank) :
    (((b.componentIndexEquiv C).symm ((b.componentDynkinType C).simpleIndex
      (b.valid_componentDynkinType C) k) : C.supp) : ι) = (b.componentSupportEquiv C).symm k := by
  have h := b.componentIndexEquiv_eq_simpleIndex C ((b.componentSupportEquiv C).symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, Equiv.symm_apply_apply]

/-- The value of a weight on a coroot of a component, from its values on the simple coroots of the
component. -/
private theorem coroot'_eq_sum_componentIndexEquiv (b : P.Base) (C : P.Component) (j : C.supp)
    (x : X) : P.coroot' j x = ∑ k, ((b.componentDynkinType C).simplyConnectedRootDatum
        (b.valid_componentDynkinType C)).coroot (b.componentIndexEquiv C j) k *
      P.coroot' ((b.componentSupportEquiv C).symm k) x := by
  have h := congrArg (P.toLinearMap x) (b.coroot_eq_sum_componentIndexEquiv C j)
  simpa only [map_sum, map_smul, smul_eq_mul, val_componentIndexEquiv_symm_simpleIndex,
    RootPairing.coroot', LinearMap.flip_apply] using h

/-- **The values of a fundamental weight on the coroots of its component.** Let `αᵢ` be a simple
root in the component `C`, and let `x` be a weight with `⟨x, αᵢ^∨⟩ = 1` and `⟨x, αⱼ^∨⟩ = 0` for the
other simple roots `αⱼ` in `C`. On a coroot of `C`, the value of `x` is the coordinate of the
corresponding coroot of the pinned root datum at the node of `αᵢ`. -/
theorem coroot'_eq_coroot_componentIndexEquiv (b : P.Base) {i : b.support} {x : X}
    {C : P.Component} (hi : P.componentOf i = C) (hx : P.coroot' i x = 1)
    (hx' : ∀ j ∈ b.support, P.componentOf j = C → j ≠ i → P.coroot' j x = 0) (j : C.supp) :
    P.coroot' j x = ((b.componentDynkinType C).simplyConnectedRootDatum
      (b.valid_componentDynkinType C)).coroot (b.componentIndexEquiv C j)
        (b.componentSupportEquiv C ⟨i, hi⟩) := by
  rw [b.coroot'_eq_sum_componentIndexEquiv C j x,
    Finset.sum_eq_single (b.componentSupportEquiv C ⟨i, hi⟩) (fun k _ hk ↦ ?_) (by simp),
    Equiv.symm_apply_apply, hx, mul_one]
  have hkC := ((b.componentSupportEquiv C).symm k).property
  rw [hx' _ ((b.componentSupportEquiv C).symm k).val.property hkC fun h ↦ hk ?_, mul_zero]
  rw [← Equiv.symm_apply_eq]
  exact Subtype.ext (Subtype.ext h)

/-- A weight that vanishes on the simple coroots of a component vanishes on all coroots of that
component. -/
theorem coroot'_eq_zero_of_forall_componentOf_eq (b : P.Base) {x : X} {j : ι}
    (hx : ∀ k ∈ b.support, P.componentOf k = P.componentOf j → P.coroot' k x = 0) :
    P.coroot' j x = 0 := by
  rw [b.coroot'_eq_sum_componentIndexEquiv (P.componentOf j)
    ⟨j, ((P.componentOf j).mem_supp_iff j).mpr rfl⟩ x]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk := ((b.componentSupportEquiv (P.componentOf j)).symm k).property
  rw [hx _ ((b.componentSupportEquiv _).symm k).val.property hk, mul_zero]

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
  have hi : i ∈ b.support := by
    by_contra hi
    refine one_ne_zero (α := ℤ) (hx.symm.trans ?_)
    exact P.coroot'_eq_zero_of_forall_mem_support b
      (fun k hk ↦ hx' k hk (ne_of_mem_of_not_mem hk hi)) i
  by_cases hj : P.componentOf j = P.componentOf i
  · rw [b.coroot'_eq_coroot_componentIndexEquiv (i := ⟨i, hi⟩) rfl hx (fun k hk _ ↦ hx' k hk)
      ⟨j, ((P.componentOf i).mem_supp_iff j).mpr hj⟩]
    exact abs_coroot_le_one_of_eq_A hn _ _ _
  · rw [b.coroot'_eq_zero_of_forall_componentOf_eq fun k hk hkj ↦
      hx' k hk fun h ↦ hj (hkj.symm.trans (congrArg P.componentOf h)), abs_zero]
    exact zero_le_one

end RootPairing.Base
