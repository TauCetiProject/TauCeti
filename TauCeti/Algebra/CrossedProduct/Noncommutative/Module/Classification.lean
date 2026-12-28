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
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.Algebra.CrossedProduct.Noncommutative.Simple
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Semilinear actions with the same factors are determined by their dimension

Let `c` be a crossed system of a group `G` on a field extension `L / k`, such that distinct elements
of `G` act on `L` by distinct automorphisms. The crossed product of `c` is a simple ring, so its
modules are determined by their rank over `k` when `G` and the extension degree are finite.
Two families of semilinear operators with the same factors and the same rank over `L` are
conjugate by an `L`-linear isomorphism under these assumptions. For trivial factors this is
Hilbert's Theorem 90 for general linear groups.

## Main results

* `TauCeti.CrossedSystem.SemilinearAction.exists_linearEquiv_of_lift_rank_eq`: for finite `G` and
  finite `L / k`, equal rank over `L` suffices for arbitrary modules.
* `TauCeti.CrossedSystem.SemilinearAction.exists_linearEquiv_of_finrank_eq`: semilinear actions of
  the same crossed system on spaces finite-dimensional over `k` and of equal dimension over `L`
  are isomorphic.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, §2.1 and §4.4.
-/

public section

namespace TauCeti.CrossedSystem.SemilinearAction

open Module

universe u v w

variable {k : Type*} {L : Type u} {G : Type*} {M : Type v} {N : Type w}
  [Field k] [Field L] [_root_.Algebra k L] [Group G]
  {c : CrossedSystem k L G}
  [AddCommGroup M] [Module k M] [Module L M] [IsScalarTower k L M]
  [AddCommGroup N] [Module k N] [Module L N] [IsScalarTower k L N]

/-- The coefficient field has no nontrivial ideals, and distinct group elements induce
distinct automorphisms. Hence the crossed product is simple. -/
private theorem simple_of_injective_action (hc : Function.Injective c.action) :
    IsSimpleRing (Algebra c) := by
  refine (Algebra.isSimpleRing_iff c fun g hg x hx ↦ ?_).2
    ⟨inferInstance, fun J _ ↦ eq_bot_or_eq_top J⟩
  obtain ⟨y, hy⟩ : ∃ y, c.action g y ≠ y := by
    by_contra! hall
    exact hg (hc (by rw [c.action_one]; exact AlgEquiv.ext hall))
  exact (mul_eq_zero.1 (hx y)).resolve_right (sub_ne_zero.2 hy)

/-- For a finite group acting faithfully on a finite extension, semilinear actions of the
same crossed system on spaces of equal rank over the extension are isomorphic. -/
theorem exists_linearEquiv_of_lift_rank_eq [Finite G] [FiniteDimensional k L]
    (hc : Function.Injective c.action) (s : SemilinearAction c M) (t : SemilinearAction c N)
    (h : Cardinal.lift.{w} (Module.rank L M) = Cardinal.lift.{v} (Module.rank L N)) :
    ∃ e : M ≃ₗ[L] N, ∀ g m, e (s.operator g m) = t.operator g (e m) := by
  have hsimple := simple_of_injective_action hc
  let := s.module
  let := t.module
  have := s.isScalarTower
  have := t.isScalarTower
  let := Fintype.ofFinite G
  have : Module.Finite L (Algebra c) := Module.Finite.of_basis (Algebra.basis c)
  have : Module.Finite k (Algebra c) := Module.Finite.trans L (Algebra c)
  have hk : Cardinal.lift.{w} (Module.rank k M) = Cardinal.lift.{v} (Module.rank k N) := by
    have hm := congrArg (Cardinal.lift.{w}) (lift_rank_mul_lift_rank k L M)
    have hn := congrArg (Cardinal.lift.{v}) (lift_rank_mul_lift_rank k L N)
    simp only [Cardinal.lift_mul, Cardinal.lift_lift] at hm hn
    apply Cardinal.lift_umax_eq.{v, w, u}.mp
    rw [← hm, ← hn]
    simpa only [Cardinal.lift_lift] using
      congrArg (Cardinal.lift.{max v w} (Module.rank k L) * ·) (congrArg (Cardinal.lift.{u}) h)
  obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_lift_rank_eq (R := Algebra c) k hk
  refine ⟨{ e with map_smul' := fun d m ↦ ?_ }, fun g m ↦ ?_⟩
  · simpa using e.map_smul (Algebra.inc c d) m
  · simpa using e.map_smul (Algebra.basis c g) m

/-- Finite-dimensional actions of the same crossed system are isomorphic when their dimensions
over `L` agree. Here the spaces are finite-dimensional over `k` and the group acts faithfully. -/
theorem exists_linearEquiv_of_finrank_eq [FiniteDimensional k M] [FiniteDimensional k N]
    (hc : Function.Injective c.action) (s : SemilinearAction c M) (t : SemilinearAction c N)
    (h : finrank L M = finrank L N) :
    ∃ e : M ≃ₗ[L] N, ∀ g m, e (s.operator g m) = t.operator g (e m) := by
  have hsimple := simple_of_injective_action hc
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
