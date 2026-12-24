/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.Minuscule
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Minuscule.Basic
import TauCeti.LinearAlgebra.RootSystem.Component.FundamentalWeight
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Minuscule

/-!
# The minuscule fundamental weights of a root datum

Let `P` be a finite reduced root datum with a base `b`. A **fundamental weight** for the simple root
`αᵢ` is a weight `x` with `⟨x, αⱼ^∨⟩ = δᵢⱼ` for every simple root `αⱼ`. It need not exist in the
weight lattice of `P`, and it is unique only up to weights that vanish on all coroots. This file
shows that such an `x` is minuscule (`RootPairing.IsMinuscule`) exactly when the node of `αᵢ`, in
the Dynkin type of its irreducible component, is one of the nodes listed in
`TauCeti.DynkinType.IsMinuscule`. The other components may have any type, and the roots need not
span.

## Main results

* `TauCeti.DynkinType.isMinuscule_single_iff`: the case of the pinned simply connected root datum
  of a Dynkin type.
* `RootPairing.Base.isMinuscule_iff_componentDynkinType`: the general case.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Plates I–IX, and Chapters 7–9, Ch. VIII,
  §7, no. 3.
-/

public section

open TauCeti

/-- The fundamental weight `ωₖ` of the pinned simply connected root datum of type `t` is minuscule
exactly when `k` is one of the nodes listed in `TauCeti.DynkinType.IsMinuscule`. -/
@[simp]
theorem TauCeti.DynkinType.isMinuscule_single_iff {t : DynkinType} (ht : t.Valid)
    {k : Fin t.rank} :
    (t.simplyConnectedRootDatum ht).IsMinuscule (Pi.single k 1) ↔ t.IsMinuscule k :=
  RootPairing.isMinuscule_iff.trans (DynkinType.isMinuscule_iff ht).symm

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
  {P : RootPairing ι ℤ X Y} [P.IsReduced]

/-- **The minuscule fundamental weights of a root datum.** Let `x` be a weight with
`⟨x, αᵢ^∨⟩ = 1` and `⟨x, αⱼ^∨⟩ = 0` for the other simple roots `αⱼ`. Then `x` is minuscule exactly
when the node of `αᵢ` is one of the nodes listed in `TauCeti.DynkinType.IsMinuscule` for the Dynkin
type of the irreducible component of `αᵢ`. -/
theorem isMinuscule_iff_componentDynkinType (b : P.Base) {i : b.support} {x : X}
    (hx : P.coroot' i x = 1) (hx' : ∀ j ∈ b.support, j ≠ i → P.coroot' j x = 0) :
    P.IsMinuscule x ↔ (b.componentDynkinType (P.componentOf i)).IsMinuscule
      (b.componentSupportEquiv (P.componentOf i) ⟨i, rfl⟩) := by
  rw [DynkinType.isMinuscule_iff_forall_abs_coroot_le_one (b.valid_componentDynkinType _),
    isMinuscule_iff]
  have hC := b.coroot'_eq_coroot_componentIndexEquiv rfl hx fun j hj _ ↦ hx' j hj
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h ((b.componentIndexEquiv (P.componentOf i)).symm j)
    rwa [hC, Equiv.apply_symm_apply] at hj
  · by_cases hj : P.componentOf j = P.componentOf i
    · rw [hC ⟨j, ((P.componentOf i).mem_supp_iff j).mpr hj⟩]
      exact h _
    · rw [b.coroot'_eq_zero_of_forall_componentOf_eq fun k hk hkj ↦
        hx' k hk fun h ↦ hj (hkj.symm.trans (congrArg P.componentOf h)), abs_zero]
      exact zero_le_one

end RootPairing.Base
