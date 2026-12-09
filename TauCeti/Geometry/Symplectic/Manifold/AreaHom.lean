/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MinimalGenus
public import TauCeti.Geometry.Symplectic.Manifold.ComassBound

/-!
# The area homomorphism of a closed two-form

For a closed two-form `σ` on a manifold `X` the **area homomorphism**
`TauCeti.areaHom σ : H₂(X; ℤ) → ℝ` takes a class to the integral of `σ` over it, for the
fundamental classes of complex curves with their complex orientation: on the class `u_*[C]` of a
smooth map from a compact connected Riemann surface it is `∫_C u^* σ`. In Tau Ceti's conventions
this is minus the period `TauCeti.closedFormHomologyPeriod σ` of the de Rham class of `σ`, because
that period is minus the integral on the complex fundamental class
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`).
Its image need not be discrete.

If `σ` tames a smooth almost complex structure `J`, a nonconstant `J`-holomorphic map from a
compact connected Riemann surface has positive area (`TauCeti.areaHom_mapFundamentalClass_pos`),
by the pointwise positivity of `σ(v, J v)`.

## Main definitions

* `TauCeti.areaHom σ`: the area homomorphism of a closed two-form on `H₂(X; ℤ)`.

## Main results

* `TauCeti.areaHom_mapFundamentalClass_eq_integralTopForm`: the area of a curve class `u_*[C]` is
  `∫_C u^* σ`.
* `TauCeti.areaHom_mapFundamentalClass_pos`: nonconstant pseudoholomorphic curves have positive
  area.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Lemma 2.2.1 (energy and area).
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]

/-- The **area homomorphism** of a closed two-form `σ` on `H₂(X; ℤ)`, read with integer
coefficients: minus the period `⟨[σ], A⟩` of `σ`. The sign makes it the integral of `σ` over the
fundamental classes of complex curves, `areaHom σ (u_*[C]) = ∫_C u^* σ`, since Tau Ceti's period of
a closed form on the complex fundamental class is minus that integral
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`).
-/
def areaHom (σ : closedForms I X 2) : secondHomology X →+ ℝ :=
  -((closedFormHomologyPeriod σ).comp (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom)

/-- The area of a class is minus the period of `σ` on the class read with coefficients `ℤ`. -/
theorem areaHom_apply (σ : closedForms I X 2) (A : secondHomology X) :
    areaHom σ A = -closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A) :=
  (rfl)

/-- **The area of a curve class is the integral of the form.** For a smooth map `u` from a compact
connected Riemann surface `C`, the area of the class `u_*[C]` of the complex orientation is
`∫_C u^* σ`, over `C` with its complex orientation. -/
theorem areaHom_mapFundamentalClass_eq_integralTopForm (σ : closedForms I X 2) {C : Type}
    [TopologicalSpace C] [T2Space C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C]
    [ConnectedSpace C] {u : C → X} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u) :
    areaHom σ ((complexHomologicalOrientation C).mapFundamentalClass
      Complex.finrank_real_complex ⟨u, hu.continuous⟩) =
      integralTopForm ((complexManifoldOrientation ℂ C).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (mpullback 𝓘(ℝ, ℂ) I u σ.val.val) := by
  rw [areaHom_apply, ← neg_neg (integralTopForm _ _),
    ← closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm
      Complex.finrank_real_complex _ hu σ, uliftIntHomologyIso_hom,
    complexHomologicalOrientation_def,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact congrArg _
    (congrArg _ (HomologicalOrientation.map_uliftIntIso_mapFundamentalClass _ _ _))

open SmoothAlmostComplexStructure in
/-- **Nonconstant pseudoholomorphic curves have positive area.** If the closed two-form `σ` tames
`J`, then for every nonconstant smooth `J`-holomorphic map `u` from a compact connected Riemann
surface `C`, the area of the class `u_*[C]` of the complex orientation is positive. -/
theorem areaHom_mapFundamentalClass_pos {σ : closedForms I X 2}
    {J : SmoothAlmostComplexStructure I X} (hσ : SmoothTwoForm.Tames σ.val J) {C : Type}
    [TopologicalSpace C] [T2Space C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C]
    [ConnectedSpace C] {u : C → X} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ C) J u) (hnc : ∃ c c', u c ≠ u c') :
    0 < areaHom σ ((complexHomologicalOrientation C).mapFundamentalClass
      Complex.finrank_real_complex ⟨u, hu.continuous⟩) := by
  have h := (isCurveClass_neg_mapFundamentalClass hu hhol hnc).closedFormHomologyPeriod_pos hσ
  -- The curve class is minus the class of `u`, and the period of `σ` on it is the area.
  rw [areaHom_apply]
  exact h.trans_eq (map_neg (closedFormHomologyPeriod σ) _)

end TauCeti
