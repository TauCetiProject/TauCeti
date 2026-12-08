/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Rank and finrank lemmas for linear maps

* `LinearMap.rank_equiv_comp_comp`: composing a linear map `f : M →ₗ[R] N` with linear
  equivalences on either side does not change its rank.
* `LinearMap.exists_smul_mem_range_of_rank_eq`: over an integral domain `R`, a linear map
  `f : M →ₗ[R] N` into a finite-rank module `N` (`Module.rank R N < Cardinal.aleph0`) whose range
  has full rank (`Module.rank R (LinearMap.range f) = Module.rank R N`) has torsion cokernel, i.e.,
  every `n : N` has a nonzero `R`-multiple in `LinearMap.range f`.
* `LinearMap.lift_rank_quotient_ker_le`: the kernel of a linear map `f : M →ₗ[R] N` has
  codimension at most the rank of `N`.
* `Submodule.exists_linearMap_ker_eq_of_lift_rank_quotient_le`: over a division ring, a subspace
  of `M` whose codimension is at most the rank of `N` is the kernel of a linear map `M →ₗ[K] N`.
-/

public section

universe u v

namespace LinearMap

variable {R M M' : Type*} {N N' : Type v} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N']
  [Module R N']

/-- Composing a linear map with linear equivalences on both sides does not change its rank. -/
theorem rank_equiv_comp_comp (e₁ : M' ≃ₗ[R] M) (e₂ : N ≃ₗ[R] N') (f : M →ₗ[R] N) :
    (e₂.toLinearMap ∘ₗ f ∘ₗ e₁.toLinearMap).rank = f.rank := by
  rw [rank, rank, range_comp, range_comp_of_range_eq_top _ e₁.range]
  exact e₂.rank_map_eq _

/-- Over an integral domain `R`, if `f : M →ₗ[R] N` is a linear map into a finite-rank module `N`
(`Module.rank R N < Cardinal.aleph0`) with `Module.rank R (LinearMap.range f) = Module.rank R N`,
then every `n : N` has a nonzero `R`-multiple in `LinearMap.range f`. -/
theorem exists_smul_mem_range_of_rank_eq {R M N : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (h_lt : Module.rank R N < Cardinal.aleph0)
    (h : Module.rank R (LinearMap.range f) = Module.rank R N) (n : N) :
    ∃ t ≠ (0 : R), t • n ∈ LinearMap.range f := by
  have h_quot : Module.rank R (N ⧸ LinearMap.range f) = 0 := by
    have hadd := Submodule.rank_quotient_add_rank (LinearMap.range f)
    rw [h] at hadd
    exact Cardinal.eq_of_add_eq_add_right (hadd.trans (zero_add _).symm) h_lt
  obtain ⟨t, ht, hmem⟩ := rank_eq_zero_iff.mp h_quot ((LinearMap.range f).mkQ n)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  exact ⟨t, ht, hmem⟩

/-- The kernel of a linear map has codimension at most the rank of the codomain: the quotient by
the kernel is isomorphic to the range. No finiteness is assumed. -/
theorem lift_rank_quotient_ker_le {R : Type*} {M : Type u} {N : Type v} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Cardinal.lift.{v} (Module.rank R (M ⧸ LinearMap.ker f)) ≤
      Cardinal.lift.{u} (Module.rank R N) := by
  rw [f.quotKerEquivRange.lift_rank_eq]
  exact Cardinal.lift_le.mpr (Submodule.rank_le _)

end LinearMap

/-- Over a division ring, a subspace `p` of `M` whose codimension is at most the rank of `N` is
the kernel of a linear map `M →ₗ[K] N`: the quotient `M ⧸ p` embeds into `N`. No finiteness is
assumed. -/
theorem Submodule.exists_linearMap_ker_eq_of_lift_rank_quotient_le {K : Type*} {M : Type u}
    {N : Type v} [DivisionRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (p : Submodule K M)
    (h : Cardinal.lift.{v} (Module.rank K (M ⧸ p)) ≤ Cardinal.lift.{u} (Module.rank K N)) :
    ∃ f : M →ₗ[K] N, LinearMap.ker f = p := by
  obtain ⟨g, hg⟩ := lift_rank_le_iff_exists_linearMap.mp h
  exact ⟨g ∘ₗ p.mkQ,
    by rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hg), p.ker_mkQ]⟩
