/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Module

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.Algebra.CrossedProduct.Noncommutative.Simple
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Semilinear actions with the same factors are determined by their dimension

Let `k` be a commutative semiring and `L` a field with a `k`-algebra structure. Let `c` be a
crossed system of a finite group `G` acting faithfully on `L` by `k`-algebra automorphisms.
The crossed product is a simple ring finite over `L`, so its modules are determined by their
rank over `L`.
Two families of semilinear operators with the same factors and the same rank over `L` are
conjugate by an `L`-linear isomorphism under these assumptions. For trivial factors this is
Hilbert's Theorem 90 for general linear groups.

## Main results

* `TauCeti.CrossedSystem.SemilinearAction.exists_linearEquiv_of_lift_rank_eq`: for finite `G`,
  equal rank over `L` suffices for arbitrary modules.
* `TauCeti.CrossedSystem.SemilinearAction.exists_linearEquiv_of_finrank_eq`: semilinear actions of
  the same crossed system for finite `G` on spaces of equal finite dimension over `L`
  are isomorphic.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, §2.1 and §4.4.
-/

public section

namespace TauCeti.CrossedSystem.SemilinearAction

open Module

universe u v w

variable {k : Type*} {L : Type u} {G : Type*} {M : Type v} {N : Type w}
  [CommSemiring k] [Field L] [_root_.Algebra k L] [Group G]
  {c : CrossedSystem k L G}
  [AddCommGroup M] [Module k M] [Module L M] [IsScalarTower k L M]
  [AddCommGroup N] [Module k N] [Module L N] [IsScalarTower k L N]

/-- For a finite group acting faithfully on a coefficient field by automorphisms over a
commutative semiring, semilinear actions of the same crossed system on spaces of equal rank
over the field are isomorphic. -/
theorem exists_linearEquiv_of_lift_rank_eq [Finite G]
    (hc : Function.Injective c.action) (s : SemilinearAction c M) (t : SemilinearAction c N)
    (h : Cardinal.lift.{w} (Module.rank L M) = Cardinal.lift.{v} (Module.rank L N)) :
    ∃ e : M ≃ₗ[L] N, ∀ g m, e (s.operator g m) = t.operator g (e m) := by
  have hsimple := Algebra.isSimpleRing_of_injective_action hc
  let := s.module
  let := t.module
  have := s.coefficientIsScalarTower
  have := t.coefficientIsScalarTower
  let := Fintype.ofFinite G
  have : Module.Finite L (Algebra c) := Module.Finite.of_basis (Algebra.basis c)
  obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_lift_rank_eq (R := Algebra c) L h
  refine ⟨e.restrictScalars L, fun g m ↦ ?_⟩
  simpa using e.map_smul (Algebra.basis c g) m

/-- Finite-dimensional actions of the same crossed system are isomorphic when their dimensions
over `L` agree and the finite group acts faithfully. -/
theorem exists_linearEquiv_of_finrank_eq [Finite G] [FiniteDimensional L M] [FiniteDimensional L N]
    (hc : Function.Injective c.action) (s : SemilinearAction c M) (t : SemilinearAction c N)
    (h : finrank L M = finrank L N) :
    ∃ e : M ≃ₗ[L] N, ∀ g m, e (s.operator g m) = t.operator g (e m) := by
  apply exists_linearEquiv_of_lift_rank_eq hc s t
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, Cardinal.lift_natCast,
    Cardinal.lift_natCast, h]

end TauCeti.CrossedSystem.SemilinearAction
