/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.RingTheory.Valuation.Discrete.WeightedValuationBall

/-!
# Generators of translated weighted balls over a local field

For a finite basis over a nonarchimedean local field, real weights, a field unit and an
irreducible element of the valuation ring,
`Module.Basis.smul_weightedValuationBall_eq_span_of_irreducible` computes generators of a
translated ball using the local field's normalized valuation.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, Bull. Soc. Math. France 112 (1984), 259–301, §§1.1, 1.3–1.5.
* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  §1.1.9.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField TauCeti
open scoped Pointwise

namespace Module.Basis

/-- For an irreducible `π` of the valuation ring, multiplying the weighted ball by `t` shifts
the ceiling exponents of its generators by the normalized valuation of `t`. -/
theorem smul_weightedValuationBall_eq_span_of_irreducible
    {K V ι : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [AddCommGroup V] [Module K V]
    [Module 𝒪[K] V] [IsScalarTower 𝒪[K] K V] [Fintype ι]
    (b : Basis ι K V) (w : ι → ℝ) (r : ℝ) (t : Kˣ) {π : 𝒪[K]} (hπ : Irreducible π) :
    t • b.weightedValuationBall (valuation K) w r =
      Submodule.span 𝒪[K] (Set.range fun i =>
        (π : K) ^ ⌈r + (normalizedValuation K t).toAdd - w i⌉ • b i) := by
  have hp := (Valuation.integer.integers (valuation K)).isUniformizer_algebraMap_of_irreducible hπ
  rw [Algebra.algebraMap_ofSubsemiring_apply] at hp
  rw [smul_weightedValuationBall, normalizedValuation_eq_normalizedValuation_valuation,
    weightedValuationBall_eq_span _ _ _ _ hp]

end Module.Basis
