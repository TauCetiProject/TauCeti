/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Projection

/-!
# Linear maps that permute the summands of a decomposition

Let `P i` be projections of `M` onto submodules `A i` that sum to the identity, and let `Q j` be
projections of `N` onto submodules `B j` such that `Q j` vanishes on `B j'` for `j' ≠ j`. For an
embedding `σ : I ↪ J`, a linear map sends each `A i` into `B (σ i)` exactly when it intertwines the
projections: `f ∘ P i = Q (σ i) ∘ f`. The projections of two direct sum decompositions are a special
case.

## Main declarations

* `TauCeti.forall_mem_iff_comp_proj_eq`: the summand condition is equivalent to the
  projection intertwining condition.

## References

* None. The result is elementary linear algebra.
-/

public section

namespace TauCeti

variable {k M N I J : Type*} [Semiring k]
variable [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
variable [Fintype I]

/-- A linear map sends each summand `A i` into `B (σ i)` if and only if it intertwines the
projections `P i` and `Q (σ i)`. Here the projections `P i` onto `A i` sum to the identity, and the
projection `Q j` onto `B j` vanishes on the other submodules `B j'`. Both hold for the projections
of direct sum decompositions. -/
theorem forall_mem_iff_comp_proj_eq (A : I → Submodule k M) (B : J → Submodule k N)
    (P : I → M →ₗ[k] M) (Q : J → N →ₗ[k] N) (σ : I ↪ J) (f : M →ₗ[k] N)
    (hP : ∀ i, LinearMap.IsProj (A i) (P i))
    (hPsum : ∀ x, ∑ i, P i x = x)
    (hQ : ∀ j, LinearMap.IsProj (B j) (Q j))
    (hQzero : ∀ j j', j' ≠ j → ∀ x ∈ B j', Q j x = 0) :
    (∀ i, ∀ m ∈ A i, f m ∈ B (σ i)) ↔ ∀ i, f ∘ₗ P i = Q (σ i) ∘ₗ f := by
  constructor
  · intro h i
    ext m
    have hsum : Q (σ i) (f m) = ∑ j, Q (σ i) (f (P j m)) := by
      conv_lhs => rw [← hPsum m]
      rw [map_sum, map_sum]
    have hzero : ∀ j ∈ Finset.univ, j ≠ i → Q (σ i) (f (P j m)) = 0 := fun j _ hji =>
      hQzero (σ i) (σ j) (σ.injective.ne hji) _ (h j (P j m) ((hP j).map_mem m))
    simp only [LinearMap.comp_apply]
    rw [hsum, Finset.sum_eq_single i hzero (fun h' => absurd (Finset.mem_univ i) h'),
      (hQ (σ i)).map_id _ (h i (P i m) ((hP i).map_mem m))]
  · intro h i m hm
    have key := LinearMap.congr_fun (h i) m
    simp only [LinearMap.comp_apply, (hP i).map_id m hm] at key
    rw [key]
    exact (hQ (σ i)).map_mem (f m)

end TauCeti
