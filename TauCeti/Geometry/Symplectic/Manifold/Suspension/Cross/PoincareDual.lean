/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.IntersectionForm
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Period
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.EmbeddedTorus

/-!
# Poincaré duals of pulled-back classes in a symplectic suspension

Let `φ` be a diffeomorphism of a compact smooth manifold `M` whose smooth mapping torus `Y_φ` is a
closed three-manifold with a homological orientation `o_Y`, for instance the one of the smooth
orientation of `Y_φ` descended from an orientation of a surface `M` preserved by `φ`
(`TauCeti.SmoothMappingTorus.orientation`, `Manifold.Orientation.toHomologicalOrientation`). Give
`X_φ = (ℝ / ℤ) × Y_φ` the product of the orientation of the circle whose fundamental class is the
circuit class `[ℝ / ℤ]` with `o_Y`. For this orientation the Poincaré dual in `X_φ` of a class
`pr₂^* ψ` pulled back from `Y_φ` is, read with chain coefficients `ℤ`, the cross product
`[ℝ / ℤ] × PD_Y(ψ)`
(`TauCeti.HomologicalOrientation.`
`uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod`), and
the cross summand `[ℝ / ℤ] × H₁(Y_φ; ℤ)` is isotropic for the intersection form
(`TauCeti.HomologicalOrientation.`
`intersectionForm_eq_zero_of_eq_singularHomologyCrossBilinear_addCircle_prod`).
This file applies these facts to the classes that the count of pseudoholomorphic curves of `X_φ`
uses.

* **Vertical periods.** The fiber form `ω_v` has zero period on the Poincaré dual of every class
  pulled back from `Y_φ`
  (`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_secondPoincareDualEquiv`),
  since it has zero period on the cross summand
  (`TauCeti.SmoothMappingTorus.`
  `closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero`).
  This is the hypothesis under which the configurations of embedded curves in a class consist of
  orbit tori (`TauCeti.SmoothMappingTorus.configurationCount_orbitTorus_eq`).
* **Orbit tori.** The embedded orbit tori `(ℝ / ℤ) × γ` over closed orbits of the suspension flow
  have classes `[ℝ / ℤ] × (-[γ])` in the cross summand, so any two of them, equal or not, have
  intersection number zero
  (`TauCeti.SmoothMappingTorus.intersectionForm_embeddedCurveClass_range_orbitTorus_eq_zero`). In
  particular they are square-zero tori, on which Taubes's count admits multiplicities above one.

The canonical class `κ` of the suspension vanishes on the whole cross summand
(`TauCeti.SmoothMappingTorus.`
`singularKronecker_suspensionCanonicalClass_eq_zero_of_eq_singularHomologyCrossBilinear`), so a
class `A = PD_X(pr₂^* ψ)`, and the class of an orbit torus, has index `A · A - κ · A = 0`: the
count in such a class carries no point constraints.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (square-zero tori and their multiplicities).
* Eleny-Nicoleta Ionel and Thomas H. Parker, *Gromov invariants and symplectic maps*,
  Mathematische Annalen 314 (1999), 127–158 (pseudoholomorphic tori over periodic orbits in
  `S¹ × Y_φ`).
* A. Hatcher, *Algebraic Topology*, Section 3.3 (Poincaré duality and cap products).
-/

public section

noncomputable section

open Function Module Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

/-! ### The vertical period of a Poincaré dual -/

section Vertical

-- The cap product is developed over a commutative ring `k`, with the linear structure of
-- `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [CompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F (SmoothMappingTorus φ)]
  [ChartedSpace (ℝ × F) (UnitAddCircle × SmoothMappingTorus φ)]
  (oN : HomologicalOrientation (SmoothMappingTorus φ) F 3) (hN : finrank ℝ F = 3)

/-- **`ω_v` has zero period on the Poincaré dual of a pulled-back class.** For a homological
orientation of the closed three-manifold `Y_φ` and the product orientation of `X_φ = (ℝ / ℤ) × Y_φ`,
the fiber form `ω_v` has zero period on the Poincaré dual `PD_X(pr₂^* ψ)` of every class
`ψ ∈ H²(Y_φ; ℤ)`. -/
theorem closedFormHomologyPeriod_verticalForm_secondPoincareDualEquiv (hσc : σ.IsClosed)
    (ψ : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom
        ((HomologicalOrientation.prod (by simp)
          ((-AddCircle.orientation 1).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
            oN).secondPoincareDualEquiv (by rw [finrank_prod, hN]; simp) rfl
          (TopCat.singularCohomologyMap (TopCat.ofHom
            (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)))
              2 ψ))) = 0 := by
  rw [oN.uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod
    hN]
  exact closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero hσc rfl
    one_ne_zero _ _

end Vertical

/-! ### Orbit tori are isotropic -/

section OrbitTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [CompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F (SmoothMappingTorus φ)]
  [ChartedSpace (ℝ × F) (UnitAddCircle × SmoothMappingTorus φ)]
  (oN : HomologicalOrientation (SmoothMappingTorus φ) F 3) (hN : finrank ℝ F = 3)

/-- **Orbit tori are isotropic.** For a homological orientation of the closed three-manifold
`Y_φ` and the product orientation of `X_φ = (ℝ / ℤ) × Y_φ`, let `x` and `x'` be periodic points
of `φ` of least periods `d, d' > 0`, and let `J` be an almost complex structure on `X_φ` sending
`∂_s` to the suspension vector field `T` along both orbit tori. Then the classes of the embedded
`J`-holomorphic orbit tori `(ℝ / ℤ) × γ` and `(ℝ / ℤ) × γ'` have intersection number zero. For
`x = x'` this says that an orbit torus has square zero. -/
theorem intersectionForm_embeddedCurveClass_range_orbitTorus_eq_zero {d d' : ℕ} {x x' : M}
    (hx : IsPeriodicPt φ d x) (hx' : IsPeriodicPt φ d' x') [Fact (0 < (d : ℝ))]
    [Fact (0 < (d' : ℝ))] (hmin : minimalPeriod φ x = d) (hmin' : minimalPeriod φ x' = d')
    {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)}
    (hJ : ∀ y ∈ range (orbitTorus φ hx) ∪ range (orbitTorus φ hx'),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    (HomologicalOrientation.prod (by simp)
      ((-AddCircle.orientation 1).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
        oN).intersectionForm (by rw [finrank_prod, hN]; simp) rfl
      (embeddedCurveClass J (range (orbitTorus φ hx)))
      (embeddedCurveClass J (range (orbitTorus φ hx'))) = 0 :=
  -- Read with chain coefficients `ℤ`, the class of each orbit torus is `[ℝ / ℤ] × (-[γ])`.
  HomologicalOrientation.intersectionForm_eq_zero_of_eq_singularHomologyCrossBilinear_addCircle_prod
    oN hN (c := -closedOrbitHomologyClass hx) (c' := -closedOrbitHomologyClass hx')
    ((uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus hx hmin
      fun y hy ↦ hJ y (Or.inl hy)).trans (by rw [orbitTorusHomologyClass_def, map_neg]))
    ((uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus hx' hmin'
      fun y hy ↦ hJ y (Or.inr hy)).trans (by rw [orbitTorusHomologyClass_def, map_neg]))

end OrbitTorus

end TauCeti.SmoothMappingTorus
