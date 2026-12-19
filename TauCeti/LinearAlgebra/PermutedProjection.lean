/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Linear maps that permute the summands of a decomposition

Let `M` and `N` carry decompositions into submodules indexed by `I` and `J`, with projections
`P i` and `Q j`. For a bijection `σ : I ≃ J`, a linear map sends each summand `A i` into the
summand `B (σ i)` exactly when it intertwines the projections: `f ∘ P i = Q (σ i) ∘ f`.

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
projections `P i` and `Q (σ i)`. The hypotheses say that `P` and `Q` are the projections of
decompositions into the submodules `A` and `B`. -/
theorem forall_mem_iff_comp_proj_eq (A : I → Submodule k M) (B : J → Submodule k N)
    (P : I → M →ₗ[k] M) (Q : J → N →ₗ[k] N) (σ : I ≃ J) (f : M →ₗ[k] N)
    (hPmem : ∀ i x, P i x ∈ A i) (hPid : ∀ i, ∀ x ∈ A i, P i x = x)
    (hPsum : ∀ x, ∑ i, P i x = x)
    (hQmem : ∀ j x, Q j x ∈ B j) (hQid : ∀ j, ∀ x ∈ B j, Q j x = x)
    (hQzero : ∀ j j', j' ≠ j → ∀ x ∈ B j', Q j x = 0) :
    (∀ i, ∀ m ∈ A i, f m ∈ B (σ i)) ↔ ∀ i, f ∘ₗ P i = Q (σ i) ∘ₗ f := by
  constructor
  · intro h i
    ext m
    have hsum : Q (σ i) (f m) = ∑ j, Q (σ i) (f (P j m)) := by
      conv_lhs => rw [← hPsum m]
      rw [map_sum, map_sum]
    have hzero : ∀ j ∈ Finset.univ, j ≠ i → Q (σ i) (f (P j m)) = 0 := fun j _ hji =>
      hQzero (σ i) (σ j) (σ.injective.ne hji) _ (h j (P j m) (hPmem j m))
    simp only [LinearMap.comp_apply]
    rw [hsum, Finset.sum_eq_single i hzero (fun h' => absurd (Finset.mem_univ i) h'),
      hQid (σ i) (f (P i m)) (h i (P i m) (hPmem i m))]
  · intro h i m hm
    have key := LinearMap.congr_fun (h i) m
    simp only [LinearMap.comp_apply, hPid i m hm] at key
    rw [key]
    exact hQmem (σ i) (f m)

end TauCeti
