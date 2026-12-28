/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.DynkinType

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
root datum at the node of `αᵢ` (`RootPairing.Base.coroot'_eq_coroot_componentIndexEquiv`). On the
coroots of the other components `x` vanishes, by
`RootPairing.Base.coroot'_eq_zero_of_forall_componentOf_eq` in
`TauCeti.LinearAlgebra.RootSystem.Component.Base`. The other components of `P` may have any type,
the roots need not span, and a fundamental weight need not exist in the weight lattice of `P`.

The minuscule fundamental weights are determined from these values in
`TauCeti.LinearAlgebra.RootSystem.Weyl.Minuscule.FundamentalWeight`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI, §1, no. 10.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
  {P : RootPairing ι ℤ X Y} [P.IsReduced]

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

end RootPairing.Base
