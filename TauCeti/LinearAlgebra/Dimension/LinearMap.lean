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
* `LinearMap.exists_smul_mem_range_of_injective_of_finrank_eq`: over an integral domain `R`, an
  injective linear map `f : M →ₗ[R] N` into a finitely generated module `N` with
  `finrank R N = finrank R M` has torsion cokernel, i.e., every `n : N` has a nonzero `R`-multiple
  in `LinearMap.range f`.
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

/-- Over an integral domain `R`, if `f : M →ₗ[R] N` is an injective linear map into a finitely
generated module `N` with `finrank R N = finrank R M`, then every `n : N` has a nonzero
`R`-multiple in `LinearMap.range f`. -/
theorem exists_smul_mem_range_of_injective_of_finrank_eq {R M N : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f)
    (h : Module.finrank R N = Module.finrank R M) (n : N) :
    ∃ t ≠ (0 : R), t • n ∈ LinearMap.range f := by
  have h_quot : Module.finrank R (N ⧸ LinearMap.range f) = 0 := by
    have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
    rw [LinearMap.finrank_range_of_inj hf, h] at hadd
    omega
  obtain ⟨t, ht, hmem⟩ := Module.finrank_eq_zero_iff.mp h_quot ((LinearMap.range f).mkQ n)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  exact ⟨t, ht, hmem⟩

end LinearMap
