/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CanonicalClass
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.IntersectionForm
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern.StiefelWhitney
import TauCeti.Topology.VectorBundle.Riemannian.Existence

/-!
# The canonical class is characteristic

Let `X` be a closed four-manifold oriented by an almost complex structure `J`, with canonical class
`κ`. For every class `x ∈ H₂(X; ℤ)` the integer `x · x - κ · x` is even
(`TauCeti.SmoothAlmostComplexStructure.even_intersectionForm_self_sub_canonicalClass`). When `x` is
the class of an embedded `J`-holomorphic curve, the integer is the index of its deformation problem,
and the parity also follows from the adjunction formula `x · x + κ · x = 2 g - 2`; it holds for
every class. In cohomology, with `K` the canonical line
of `(X, J)`, so that `c₁(K) = -c₁(TX, J)`, it says that `⟨e² - c₁(K) e, [X]⟩` is an even integer for
every `e ∈ H²(X; ℤ)`
(`TauCeti.SmoothAlmostComplexStructure.even_singularCupPairing_self_sub_neg_firstChernClass`). That
integer is the expected dimension of the Seiberg–Witten moduli space of the canonical `Spinᶜ`
structure twisted by a line with first Chern class `e`; it can be negative.

The proof is that `c₁(TX, J)` reduces modulo two to the second Stiefel–Whitney class of `X`
(`TauCeti.ContMDiffAlmostComplexStructure.`
`tangentStiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass`), whose
integral lifts are characteristic for the intersection form
(`TauCeti.even_intersectionForm_self_add_singularKronecker`).

## References

* C. H. Taubes, *`SW ⇒ Gr`: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 1.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, AMS, 1999, Sections 1.4 and 2.4.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module
open scoped Manifold ContDiff EuclideanSpace

namespace TauCeti.SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] (J : SmoothAlmostComplexStructure I X)
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')] (hE : finrank ℝ E = 4)

/-- **The canonical class is characteristic**: on a closed four-manifold oriented by its almost
complex structure, `x · x - κ · x` is even for every class `x ∈ H₂(X; ℤ)`. -/
theorem even_intersectionForm_self_sub_canonicalClass (x : secondHomology X) :
    Even (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl x x -
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        (J.canonicalClass G' hE) x) := by
  have : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  obtain ⟨g⟩ := nonempty_continuousRiemannianMetric (F := E)
    (E := (TangentSpace I : X → Type))
  have hw := (J.toContMDiff ⊤)
    |>.tangentStiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass G' g
  rw [intersectionForm_canonicalClass_left, sub_neg_eq_add]
  exact even_intersectionForm_self_add_singularKronecker _ hE g hw.symm x

/-- **The integer `⟨e² - c₁(K) e, [X]⟩` is even** for every `e ∈ H²(X; ℤ)`, where `X` is a closed
four-manifold oriented by its almost complex structure `J` and `K` is the canonical line of
`(X, J)`, whose first Chern class is `-c₁(TX, J)`. -/
theorem even_singularCupPairing_self_sub_neg_firstChernClass
    (e : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    -- The cup pairing uses the `ℤ`-linear structure of `ModuleCat ℤ` as a category of modules.
    letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
    let B := (TopCat.of X).singularCupPairing ℤ (rfl : 2 + 2 = 4)
      (((J.orientation hE).toHomologicalOrientation hE).intFundamentalClass hE)
    Even (B ((TopCat.of X).uliftIntegralCohomologyEquiv 2 e)
        ((TopCat.of X).uliftIntegralCohomologyEquiv 2 e) -
      B ((TopCat.of X).uliftIntegralCohomologyEquiv 2
          (-firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber))
        ((TopCat.of X).uliftIntegralCohomologyEquiv 2 e)) := by
  intro _
  have h := J.even_intersectionForm_self_sub_canonicalClass G' hE
    (((J.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
      ((TopCat.of X).uliftIntegralCohomologyEquiv 2 e))
  rwa [canonicalClass_def, ← map_neg, ← map_neg,
    HomologicalOrientation.intersectionForm_secondPoincareDualEquiv,
    HomologicalOrientation.intersectionForm_secondPoincareDualEquiv] at h

end TauCeti.SmoothAlmostComplexStructure
