/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
import TauCeti.RingTheory.Regular.LinearMap.Divisibility

/-!
# Divisibility of linear functionals

If a regular element `a` divides every value of a linear functional `f : M →ₗ[R] R`, then `f`
is `a` times a linear functional (`LinearMap.exists_smul_eq_of_forall_dvd`). The quotients
`f x / a` are unique because `a` is cancellable, and their uniqueness makes them linear. This is the
case of linear functionals of `IsSMulRegular.linearMap_mem_smul_top_iff`.

If a pairing `B : M × N → R` identifies `M` with the dual of `N`, this means that a vector `x : M`
is divisible by `a` exactly when all its pairings `B x y` are
(`LinearMap.forall_dvd_apply_iff_exists_smul_eq`).
-/

public section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {a : R}

/-- If `a` is a regular element dividing every value of a linear functional `f`, then `f` is `a`
times a linear functional. -/
theorem LinearMap.exists_smul_eq_of_forall_dvd {f : M →ₗ[R] R}
    (ha : IsLeftRegular a) (h : ∀ x, a ∣ f x) : ∃ g : M →ₗ[R] R, a • g = f := by
  refine Submodule.mem_smul_top_iff_exists.1 (ha.isSMulRegular.linearMap_mem_smul_top_iff.2 ?_)
  intro x
  obtain ⟨c, hc⟩ := h x
  exact Submodule.mem_smul_top_iff_exists.2 ⟨c, by rw [smul_eq_mul, hc]⟩

/-- Let `B` identify `M` with the dual of `N`. A vector of `M` all of whose pairings with `N` are
divisible by a regular element `a` is itself divisible by `a`. -/
theorem LinearMap.forall_dvd_apply_iff_exists_smul_eq {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (B : M →ₗ[R] N →ₗ[R] R)
    (hB : Function.Bijective B) {a : R} (ha : IsLeftRegular a) {x : M} :
    (∀ y, a ∣ B x y) ↔ ∃ x', a • x' = x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := LinearMap.exists_smul_eq_of_forall_dvd ha h
    obtain ⟨x', rfl⟩ := hB.2 g
    exact ⟨x', hB.1 (by rw [map_smul, hg])⟩
  · rintro ⟨x', rfl⟩ y
    exact ⟨B x' y, by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]⟩
