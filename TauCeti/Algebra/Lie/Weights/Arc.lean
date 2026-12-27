/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Weights.Linear
public import TauCeti.RingTheory.JetAlgebra.Slice
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.Subalgebra.Engel
import TauCeti.Algebra.Lie.Weights.Rank

/-!
# Invariants on arcs and a splitting Cartan subalgebra

Let `L` be a finite-dimensional Lie algebra over a field `K`, with a splitting Cartan subalgebra
`H`. The formal currents `L⟦u⟧` act on the functions on the arc space `L⟦u⟧` of `L`, the arc algebra
of `S(L*)`. This file restricts the invariants of this action to the arcs of `H`.

Suppose that `K` is infinite and that the weights of `H` on `L` are linear, which is automatic in
characteristic zero. At a regular element `x` of `H` the subalgebra `H` is the Engel subalgebra of
`x`, so that `H + ⁅L, x⁆ = L` by the Fitting decomposition of `ad x`. So `H` is transversal to the
adjoint orbits at `x`, and hence generically. In characteristic zero it follows that the restriction
is injective.
This is the jet form of the injectivity in Chevalley's restriction theorem; the Lie algebra need not
be semisimple.

## Main results

* `LieSubalgebra.isGenericallyTransversal_map_dualMap`: a splitting Cartan subalgebra is
  transversal to the orbits, in the sense needed for arcs, if `K` is infinite and the weights are
  linear.
* `LieSubalgebra.map_dualMap_injOn_currentInvariants`: in characteristic zero, invariants on arcs
  are determined on the arcs of a splitting Cartan subalgebra.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge University Press, 2007,
  Chapter 3.
-/

public section

open LieAlgebra _root_.LieModule Module _root_.SymmetricAlgebra
open TauCeti TauCeti.SymmetricAlgebra TauCeti.ArcAlgebra

namespace LieSubalgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- **A splitting Cartan subalgebra is generically transversal** to the adjoint orbits, as a slice
for the action on polynomial functions, for a finite-dimensional Lie algebra `L` over an infinite
field such that the weights of `H` on `L` are linear, which is automatic in characteristic zero. The
Lie algebra need not be semisimple. -/
theorem isGenericallyTransversal_map_dualMap [Infinite K] [LinearWeights K H L] :
    IsGenericallyTransversal (lieModuleDerivation K L (Dual K L))
      (_root_.SymmetricAlgebra.map K H.incl.toLinearMap.dualMap) := by
  obtain ⟨x, hx⟩ := H.exists_engel_eq_cartan
  have key := ArcAlgebra.isGenericallyTransversal_restrictAffine (R := K) (L := L) (e := (0 : L))
    (x := (x : L)) (V := H.toSubmodule) (by simp) fun u ↦ by
      obtain ⟨v, _, hv, ⟨y, rfl⟩, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1
        (codisjoint_engel_range_ad (R := K) (x : L)) u
      rw [hx] at hv
      exact ⟨-y, by simpa using hv⟩
  have hincl : H.incl.toLinearMap = H.toSubmodule.subtype := LinearMap.ext fun v ↦ by
    rw [LieHom.coe_toLinearMap, coe_incl, Submodule.subtype_apply]
  rwa [restrictAffine_zero, Submodule.dualRestrict_def, ← hincl] at key

/-- **Chevalley's restriction theorem on arcs, injectivity.** For a finite-dimensional Lie algebra
`L` over a field of characteristic zero, restriction from the arcs of `L` to the arcs of a splitting
Cartan subalgebra is injective on the invariants of the formal currents. The Lie algebra need not be
semisimple. -/
theorem map_dualMap_injOn_currentInvariants [CharZero K] :
    Set.InjOn (HasseSchmidtAlgebra.map (_root_.SymmetricAlgebra.map K H.incl.toLinearMap.dualMap) :
        ArcAlgebra K _ →ₐ[K] _)
      (currentInvariants (lieModuleDerivation K L (Dual K L))) :=
  map_injOn_currentInvariants H.isGenericallyTransversal_map_dualMap

end LieSubalgebra
