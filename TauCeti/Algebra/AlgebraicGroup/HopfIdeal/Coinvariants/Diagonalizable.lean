/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Flat

/-!
# Functions invariant under a closed diagonalizable subgroup

Let `D(X) → G = Spec H` be a closed diagonalizable subgroup, given by a surjective coordinate map
`π : H → R[X]`, over a commutative ring `R`. The functions on `G` that are invariant under right
translation by `D(X)` are the functions of weight `1`. So they are a direct summand of `H`, and if
`H` is flat, then so are the invariant functions and the quotient of `H` by them. These are the
flatness conditions under which the invariant functions of a normal subgroup form a Hopf algebra
(`TauCeti.CommHopfAlgCat.coinvariants`), so the quotient of a flat affine group by a normal closed
diagonalizable subgroup is defined over every commutative ring. The subgroup need not be finite or
smooth.

## Main results

* `TauCeti.HopfIdeal.toSubmodule_coinvariants_kerOfSurjective`: the invariant functions are the
  functions of weight `1`.
* `TauCeti.HopfIdeal.flat_coinvariants_kerOfSurjective` and
  `TauCeti.HopfIdeal.flat_quotient_coinvariants_kerOfSurjective`: the invariant functions are flat,
  and so is the quotient by them.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé VIII, §5.
-/

public section

open TauCeti.DiagonalizableGroup

namespace TauCeti.HopfIdeal

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)

/-- **The functions invariant under a closed diagonalizable subgroup are the functions of
weight `1`.** -/
theorem toSubmodule_coinvariants_kerOfSurjective :
    Subalgebra.toSubmodule (kerOfSurjective π hπ).coinvariants = weightSpace H π.toCoalgHom 1 := by
  ext h
  rw [Subalgebra.mem_toSubmodule, mem_coinvariants_kerOfSurjective_iff, mem_weightSpace,
    MonoidAlgebra.one_def, LinearMap.lTensor_def, Comodule.instSelf_coact,
    CoalgHom.toLinearMap_eq_ofClass]

variable [Module.Flat R H]

/-- The functions invariant under a closed diagonalizable subgroup of a flat affine group are
flat. -/
instance flat_coinvariants_kerOfSurjective :
    Module.Flat R (kerOfSurjective π hπ).coinvariants := by
  have : Module.Flat R (Subalgebra.toSubmodule (kerOfSurjective π hπ).coinvariants) := by
    rw [toSubmodule_coinvariants_kerOfSurjective π hπ]
    exact flat_weightSpace _ 1
  exact .of_linearEquiv (Subalgebra.toSubmoduleEquiv _).symm

/-- The functions on a flat affine group modulo the functions invariant under a closed
diagonalizable subgroup are flat. -/
instance flat_quotient_coinvariants_kerOfSurjective :
    Module.Flat R (H ⧸ Subalgebra.toSubmodule (kerOfSurjective π hπ).coinvariants) := by
  rw [toSubmodule_coinvariants_kerOfSurjective π hπ]
  exact flat_quotient_weightSpace _ 1

end TauCeti.HopfIdeal
