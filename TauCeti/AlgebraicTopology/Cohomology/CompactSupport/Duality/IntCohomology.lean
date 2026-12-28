/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.CupPairing
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift

/-!
# Poincaré duality for cohomology with coefficients `ModuleCat.of ℤ ℤ`

The transition classes of circle bundles (`TauCeti.circleBundleTransitionClass`), which act on
`Spinᶜ` structures and on classes of vector fields, are in a third presentation of integral
cohomology, besides those of fundamental classes and of the cup pairing: chain coefficients and
cochain values `ℤ`, with the `ℤ`-linear structure found by instance search. This file transports
the Poincaré duality isomorphism `TauCeti.HomologicalOrientation.poincareDualEquiv` of a closed
manifold with a homological orientation to this presentation.

## Main definitions

* `TauCeti.HomologicalOrientation.intCohomologyPoincareDualEquiv`: the Poincaré duality isomorphism
  `Hᵖ(M; ℤ) ≃ H_q(M; ℤ)` on the cohomology with coefficients `ModuleCat.of ℤ ℤ`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TauCeti.HomologicalOrientation

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

/-- **Poincaré duality for cohomology with coefficients `ModuleCat.of ℤ ℤ`**: the isomorphism
`Hᵖ(M; ℤ) ≃ H_q(M; ℤ)`, `p + q = n`, of a closed oriented manifold, on the presentation of integral
cohomology in which transition classes of circle bundles are formed. It reads a class with
coefficients `ULift ℤ` (`TopCat.uliftIntCohomologyIso`), as Chern classes are formed, then in unit
coefficients (`TopCat.uliftIntegralCohomologyEquiv`), and applies
`TauCeti.HomologicalOrientation.poincareDualEquiv`. -/
def intCohomologyPoincareDualEquiv {p q : ℕ} (h : p + q = n) :
    (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) p ≃ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of M) :=
  ((TopCat.of M).uliftIntCohomologyIso p).symm.toLinearEquiv ≪≫ₗ
    (TopCat.of M).uliftIntegralCohomologyEquiv p ≪≫ₗ o.poincareDualEquiv hn h

/-- The Poincaré dual of a class is that of its reading in unit coefficients. -/
theorem intCohomologyPoincareDualEquiv_apply {p q : ℕ} (h : p + q = n)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) p) :
    o.intCohomologyPoincareDualEquiv hn h α =
      o.poincareDualEquiv hn h ((TopCat.of M).uliftIntegralCohomologyEquiv p
        (((TopCat.of M).uliftIntCohomologyIso p).inv α)) :=
  (rfl)

end TauCeti.HomologicalOrientation
