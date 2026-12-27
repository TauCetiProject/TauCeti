/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Module

import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Algebra.CrossedProduct.Noncommutative.Simple
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Semilinear actions with the same factors are determined by their dimension

Let `c` be a crossed system of a group `G` on a field extension `L / k`, such that distinct elements
of `G` act on `L` by distinct automorphisms. The crossed product of `c` is a simple ring, so its
finite-dimensional modules are determined by their dimension. In terms of operators: two families of
semilinear operators with the same factors on spaces finite-dimensional over `k` and of the same
dimension over `L` are conjugate by an `L`-linear isomorphism. For trivial factors this is Hilbert's
Theorem 90 for general linear groups.

## Main result

* `TauCeti.CrossedSystem.SemilinearAction.exists_linearEquiv_of_finrank_eq`: semilinear actions of
  the same crossed system on spaces finite-dimensional over `k` and of equal dimension over `L`
  are isomorphic.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, §2.1 and §4.4.
-/

public section

namespace TauCeti.CrossedSystem.SemilinearAction

open Module

variable {k L G M N : Type*} [Field k] [Field L] [_root_.Algebra k L] [Group G]
  {c : CrossedSystem k L G}
  [AddCommGroup M] [Module k M] [Module L M] [IsScalarTower k L M] [FiniteDimensional k M]
  [AddCommGroup N] [Module k N] [Module L N] [IsScalarTower k L N] [FiniteDimensional k N]

/-- **Semilinear actions of a crossed system are determined by the dimension.** Let `G` act on the
field `L` by pairwise distinct automorphisms. If `M` and `N` are finite-dimensional over `k`, carry
semilinear operators with the same factors and have the same `L`-dimension, then an `L`-linear
isomorphism `M ≃ₗ[L] N` commutes with the operators. -/
theorem exists_linearEquiv_of_finrank_eq (hc : Function.Injective c.action)
    (s : SemilinearAction c M) (t : SemilinearAction c N) (h : finrank L M = finrank L N) :
    ∃ e : M ≃ₗ[L] N, ∀ g m, e (s.operator g m) = t.operator g (e m) := by
  have hsimple : IsSimpleRing (Algebra c) := by
    refine (Algebra.isSimpleRing_iff c fun g hg x hx ↦ ?_).2
      ⟨inferInstance, fun J _ ↦ eq_bot_or_eq_top J⟩
    obtain ⟨y, hy⟩ : ∃ y, c.action g y ≠ y := by
      by_contra! hall
      exact hg (hc (by rw [c.action_one]; exact AlgEquiv.ext hall))
    exact (mul_eq_zero.1 (hx y)).resolve_right (sub_ne_zero.2 hy)
  let := s.module
  let := t.module
  have := s.isScalarTower
  have := t.isScalarTower
  have hk : finrank k M = finrank k N := by
    rw [← finrank_mul_finrank k L M, ← finrank_mul_finrank k L N, h]
  obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := Algebra c) k hk
  refine ⟨{ e with map_smul' := fun d m ↦ ?_ }, fun g m ↦ ?_⟩
  · simpa using e.map_smul (Algebra.inc c d) m
  · simpa using e.map_smul (Algebra.basis c g) m

end TauCeti.CrossedSystem.SemilinearAction
