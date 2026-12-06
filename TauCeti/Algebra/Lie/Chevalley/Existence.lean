/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Components
public import TauCeti.Algebra.Lie.Chevalley.Semisimple
public import TauCeti.LinearAlgebra.RootSystem.Component.DynkinType

import TauCeti.LinearAlgebra.RootSystem.Base.Integral

/-!
# Existence of Chevalley constants on a reductive root datum

Every based finite reduced integral root datum carries a table of Chevalley constants on its
original root indices. The entries on an irreducible component are those of the pinned simply
connected root datum of its Dynkin type, and the entries on different components are zero. The
table gives the integral Lie algebra `RootPairing.ChevalleyLieAlgebra` on the full cocharacter
lattice: the coroots need not span it, and it need not split into central and coroot summands.

The table depends on the chosen index bijections `RootPairing.Base.componentIndexEquiv`.

## Main definitions

* `RootPairing.Base.chevalleyConstants`: the table of Chevalley constants.

## Main results

* `RootPairing.Base.chevalleyConstants_structConst_of_mem`: its entries on a component.
* `RootPairing.nonempty_chevalleyConstants_iff`: a finite integral root datum has Chevalley
  constants exactly when it is reduced.

## References

* C. Chevalley, *Sur certains groupes simples*, Tohoku Math. J. (2) **7** (1955), 14--66.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1 and §4.
-/

public section

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
  {P : RootPairing ι ℤ X Y} [P.IsReduced] (b : P.Base)

/-- **Chevalley constants on a reductive root datum**, on its original root indices and with its
full cocharacter lattice. On each irreducible component they are the constants of the pinned simply
connected root datum of the same Dynkin type. -/
noncomputable def chevalleyConstants : P.ChevalleyConstants :=
  .ofComponents
    (fun C ↦ (b.componentDynkinType C).simplyConnectedRootDatum (b.valid_componentDynkinType C))
    b.componentIndexEquiv b.pairing_componentIndexEquiv
    fun C ↦ (b.componentDynkinType C).simplyConnectedChevalleyConstants
      (b.valid_componentDynkinType C)

/-- On a component the Chevalley constants are those of the pinned simply connected root datum,
read along the index bijection of the component. Entries on different components vanish by
`RootPairing.ChevalleyConstants.structConst_eq_zero_of_componentOf_ne`. -/
@[simp]
theorem chevalleyConstants_structConst_of_mem (C : P.Component) (i j : C.supp) :
    b.chevalleyConstants.structConst i j =
      ((b.componentDynkinType C).simplyConnectedChevalleyConstants
        (b.valid_componentDynkinType C)).structConst
          (b.componentIndexEquiv C i) (b.componentIndexEquiv C j) := by
  simp [chevalleyConstants]

end RootPairing.Base

/-- **A finite integral root datum has Chevalley constants exactly when it is reduced.** -/
theorem RootPairing.nonempty_chevalleyConstants_iff {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] [Module.Finite ℤ Y] (P : RootPairing ι ℤ X Y) :
    Nonempty P.ChevalleyConstants ↔ P.IsReduced :=
  ⟨fun ⟨c⟩ ↦ c.isReduced, fun _ ↦ P.nonempty_base_int.map fun b ↦ b.chevalleyConstants⟩
