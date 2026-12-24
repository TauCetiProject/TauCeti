/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.CompleteTorsionFree.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.CompletedBaseChange

/-!
# Completing the coefficients on `p`-complete `p`-torsion-free algebras

Let `S` be a `p`-adically complete discrete valuation ring, `Λ` a flat `p`-adically complete
`S`-algebra, and `N` a functor with flat base change on `p`-complete `p`-torsion-free
`S`-algebras `D`. Then the map `Λ ⊗[S] D → (Λ ⊗[S] D)^` to the completion induces bijections
`Extⁿ(N, Λ ⊗[S] D) → Extⁿ(N, (Λ ⊗[S] D)^)`, provided `Extⁿ(N, D)` has finite rank over `S`
whenever the kernel of this map is `p`-divisible
(`TauCeti.CompleteTorsionFreeAlg.isExtComparisonBijective_toCompletedExtendScalars`). This is
`CategoryTheory.Functor.HasFlatBaseChange.isExtComparisonBijective_of_isSMulReductionMod` for
these coefficients.

## Provenance

Adapted from the completion step of `New.Variety.bijective_pullₗ_toCrysBaseChange` in
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), with the rank hypothesis kept explicit.
-/

public section

open CategoryTheory MonoidalCategory Limits Abelian
open CategoryTheory.Functor TauCeti.Abelian

universe t u

namespace TauCeti.CompleteTorsionFreeAlg

variable (p : ℕ) (S Λ : Type u) [CommRing S] [CommRing Λ] [Algebra S Λ] [Module.Flat S Λ]

/-- **Completing the coefficients.** Let `S` be a `p`-adically complete discrete valuation ring
and `Λ` a flat `p`-adically complete `S`-algebra. For a functor `N` with flat base change on
`p`-complete `p`-torsion-free `S`-algebras, the map `Λ ⊗[S] D → (Λ ⊗[S] D)^` induces bijections
`Extⁿ(N, Λ ⊗[S] D) → Extⁿ(N, (Λ ⊗[S] D)^)` in every degree, provided `Extⁿ(N, D)` has finite rank
over `S` whenever the kernel of the map is `p`-divisible. -/
theorem isExtComparisonBijective_toCompletedExtendScalars
    [HasExt.{t} (CompleteTorsionFreeAlg p S ⥤ AddCommGrpCat.{u})]
    [HasColimitsOfShape (Discrete (CompleteTorsionFreeAlg p S)) AddCommGrpCat.{u}]
    [∀ a b : CompleteTorsionFreeAlg p S, HasCoproductsOfShape (a ⟶ b) AddCommGrpCat.{u}]
    [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (Ideal.span {(p : S)}) S]
    [IsAdicComplete (Ideal.span {(p : Λ)}) Λ]
    {N : CompleteTorsionFreeAlg p S ⥤ AddCommGrpCat.{u}} (hN : HasFlatBaseChange.{t} N)
    (hrank : ∀ n, IsSMulDivisible (p : S) (LinearMap.ker
        (extComparisonLinearMap (toCompletedExtendScalars p S Λ) (𝟙 N) n)) →
      Module.rank S (ExtWithAction (moduleScalarAction (toModuleCat p S)) N n) <
        Cardinal.aleph0) :
    IsExtComparisonBijective.{t, t} (𝟭 _)
      (moduleCoeffMap (toCompletedExtendScalars p S Λ)) (𝟙 N) := by
  have hS : IsDerivedComplete (Ideal.span {algebraMap S Λ (p : S)}) Λ := by
    rw [map_natCast]
    exact IsDerivedComplete.of_isAdicComplete
  exact hN.isExtComparisonBijective_of_isSMulReductionMod (Φ := toModuleCat p S)
    (Ψ := completedExtendScalars p S Λ ⋙ restrictScalars p S Λ ⋙ toModuleCat p S)
    IsDerivedComplete.of_isAdicComplete hS
    (isDerivedComplete_toModuleCat_obj p S) (fun D ↦ isDerivedComplete_toModuleCat_obj p S _)
    (isSMulRegular_toModuleCat_obj p S) (fun D ↦ isSMulRegular_toModuleCat_obj p S _)
    (toCompletedExtendScalars p S Λ) hrank (isSMulReductionMod_toCompletedExtendScalars p S Λ)

end TauCeti.CompleteTorsionFreeAlg
