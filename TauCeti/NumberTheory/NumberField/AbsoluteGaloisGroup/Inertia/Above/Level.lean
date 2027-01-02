/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Subgroup

/-!
# The inertia prime to `N` and the decomposition above `N`

Let `K` be a number field, `Ω` a field over `K` and `N` a natural number. The sets
`TauCeti.GaloisRep.inertiaAbove` and `TauCeti.GaloisRep.decompositionAbove` are given by a set of
finite places of `K`. For the places of `K` prime to `N`, respectively dividing `N`, this file
describes them by the valuations of `N` at the places of `Ω`, without the places of `K`.

## Main results

* `TauCeti.GaloisRep.mem_inertiaAbove_natCast_notMem_iff`: for `Ω` algebraic over `K`, the inertia
  above the places of `K` prime to `N` is the union of the inertia groups at the places `A ≠ Ω` of
  `Ω` at which `N` is a unit.
* `TauCeti.GaloisRep.mem_decompositionAbove_natCast_mem_iff`: for `N ≠ 0`, the decomposition above
  the places of `K` dividing `N` is the union of the decomposition groups at the places of `Ω`
  above `N`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] {N : ℕ} {σ : Ω ≃ₐ[K] Ω}

/-- **The inertia prime to `N`.** For `Ω` algebraic over the number field `K`, `σ` lies in the
inertia above the places of `K` prime to `N` exactly when it lies in the inertia group of a place
`A ≠ Ω` of `Ω` at which `N` is a unit. -/
theorem mem_inertiaAbove_natCast_notMem_iff [Algebra.IsAlgebraic K Ω] :
    σ ∈ inertiaAbove K Ω {v | (N : 𝓞 K) ∉ v.asIdeal} ↔ ∃ A : ValuationSubring Ω, A ≠ ⊤ ∧
      A.valuation (N : Ω) = 1 ∧ σ ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω) := by
  simp only [mem_inertiaAbove_iff, ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup]
  constructor
  · rintro ⟨v, hv, A, hA, hσ⟩
    have hinj : Function.Injective (algebraMap (𝓞 K) Ω) := by
      rw [IsScalarTower.algebraMap_eq (𝓞 K) K Ω]
      exact (algebraMap K Ω).injective.comp RingOfIntegers.coe_injective
    exact ⟨A, hA.ne_top_of_ne_bot hinj v.ne_bot, (hA.valuation_natCast_eq_one_iff N).mpr hv, hσ⟩
  · rintro ⟨A, hA, hN, hσ⟩
    obtain ⟨v, hv⟩ := A.exists_liesOver_of_ne_top (K := K) hA
    exact ⟨v, (hv.valuation_natCast_eq_one_iff N).mp hN, A, hv, hσ⟩

/-- **The decomposition above `N`.** For `N ≠ 0`, `σ` lies in the decomposition above the places of
the number field `K` dividing `N` exactly when it lies in the decomposition group of a place of `Ω`
above `N`. -/
theorem mem_decompositionAbove_natCast_mem_iff (hN : N ≠ 0) :
    σ ∈ decompositionAbove K Ω {v | (N : 𝓞 K) ∈ v.asIdeal} ↔ ∃ A : ValuationSubring Ω,
      A.valuation (N : Ω) < 1 ∧ σ ∈ A.decompositionGroup (Ω ≃ₐ[K] Ω) := by
  simp only [mem_decompositionAbove_iff, ValuationSubring.mem_decompositionGroup_iff,
    MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨v, hv, A, hA, hσ⟩
    refine ⟨A, ?_, hσ⟩
    rw [← map_natCast (algebraMap (𝓞 K) Ω) N]
    exact (hA.valuation_algebraMap_lt_one_iff _).mpr hv
  · rintro ⟨A, hA, hσ⟩
    obtain ⟨v, hv, hNv⟩ := A.exists_liesOver_of_valuation_natCast_lt_one (K := K) hN hA
    exact ⟨v, hNv, A, hv, hσ⟩

end TauCeti.GaloisRep
