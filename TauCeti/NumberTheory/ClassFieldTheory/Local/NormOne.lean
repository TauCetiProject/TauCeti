/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Norm.One
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.LocalH2Bound

/-!
# The first cohomology of the quadratic norm-one torus over a local field

Let `L/K` be a quadratic extension of a nonarchimedean local field with nontrivial automorphism
`σ`. The odd-degree cohomology of `C₂` acting on `Lˣ` by `x ↦ σ(x)⁻¹` is `Kˣ / N_{L/K}(Lˣ)`
(`AlgEquiv.unitsInvNormQuotientEquiv`). The local norm index
(`TauCeti.index_normGroup_of_isCyclic`) gives its order `[L : K] = 2`. This is `H¹(K, S)` for the
norm-one torus `S = R^1_{L/K} G_m`.

## Main results

* `AlgEquiv.natCard_groupCohomology_unitsInvRep`: this odd-degree cohomology has two elements.
-/

public section

open TauCeti

namespace AlgEquiv

/-- **`H¹` of the quadratic norm-one torus over a local field.** Let `L/K` be a quadratic
extension of a nonarchimedean local field with nontrivial automorphism `σ`. Then the odd-degree
cohomology of `C₂` acting on `Lˣ` by `x ↦ σ(x)⁻¹` has two elements: it is
`Kˣ / N_{L/K}(Lˣ)` (`AlgEquiv.unitsInvNormQuotientEquiv`), of order `[L : K] = 2`. -/
theorem natCard_groupCohomology_unitsInvRep {K L : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) (i : ℕ) (hi : Odd i) :
    Nat.card (groupCohomology σ.unitsInvRep i) = 2 := by
  let _ := algebraicExtensionValuativeRel K L
  let _ := algebraicExtensionNormedFieldTopology K L
  have := finiteExtension_isNonarchimedeanLocalField K L
  have := algebraicExtension_valuativeExtension K L
  have := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one K L hσ
  have : IsCyclic (L ≃ₐ[K] L) :=
    isCyclic_of_prime_card (p := 2) (Algebra.IsQuadraticExtension.card_algEquiv_eq_two K L)
  rw [← Nat.card_congr (Additive.ofMul.trans (σ.unitsInvNormQuotientEquiv hσ i hi).toEquiv),
    ← Subgroup.index, index_normGroup_of_isCyclic, Algebra.IsQuadraticExtension.finrank_eq_two]

end AlgEquiv
