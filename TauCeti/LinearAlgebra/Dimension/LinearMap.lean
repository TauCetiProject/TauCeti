/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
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
* `LinearMap.bijective_of_injective_of_injectiveₛ`: over a division ring `K`, an injective linear
  map `f : M →ₗ[K] N` from a finite-dimensional module `M` is bijective whenever there is an
  injective `σ`-semilinear map `g : N →ₛₗ[σ.toRingHom] M` for a ring automorphism `σ : K ≃+* K`.
-/

public section

universe v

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

/-- Over a division ring `K`, an injective linear map `f : M →ₗ[K] N` from a finite-dimensional
module `M` is bijective if there is an injective `σ`-semilinear map `g : N →ₛₗ[σ.toRingHom] M`
for a ring automorphism `σ : K ≃+* K`. -/
theorem bijective_of_injective_of_injectiveₛ {K M N : Type*} [DivisionRing K]
    [AddCommGroup M] [Module K M] [Module.Finite K M] [AddCommGroup N] [Module K N]
    (σ : K ≃+* K) (f : M →ₗ[K] N) (hf : Function.Injective f)
    (g : N →ₛₗ[σ.toRingHom] M) (hg : Function.Injective g) :
    Function.Bijective f := by
  have hrank := lift_rank_le_of_injective_injectiveₛ σ.symm g.toAddMonoidHom σ.symm.injective hg
    fun e x ↦ by rw [LinearMap.toAddMonoidHom_coe, map_smulₛₗ]; simp
  have hlt₀ : Cardinal.lift (Module.rank K M) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 K M)
  have : Module.Free K N := Module.Free.of_divisionRing K N
  have : Module.Finite K N :=
    Module.rank_lt_aleph0_iff.mp (Cardinal.lift_lt_aleph0.mp (hrank.trans_lt hlt₀))
  have hle₂ : Module.finrank K N ≤ Module.finrank K M :=
    Module.finrank_le_finrank_of_rank_le_rank hrank (Module.rank_lt_aleph0 K M)
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hf) hle₂)).mp hf⟩

end LinearMap
