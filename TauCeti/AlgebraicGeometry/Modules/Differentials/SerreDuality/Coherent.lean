/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.SerreDuality.Basic
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-!
# Serre duality through the residue trace for coherent sheaves

On an integral proper curve with exact constants, discrete valuation rings at its codimension-one
points, and invertible relative differentials, the residue trace induces a map from
`Hom(F, Ω)` to the dual of `H¹(X, F)`. The map is bijective
for finite direct sums of line bundles. An ample line bundle supplies a presentation of a
coherent sheaf by two such sums. Right exactness of first cohomology shows that the functional
descending through the presentation agrees with the one induced by the descended morphism.

## References

* [The Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2).
* R. Hartshorne, *Algebraic Geometry*, Chapter III, Section 7.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Order
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)]
  (hk : IsIntegrallyClosedIn k X.functionField)

private theorem bijective_residueTraceDualityHom_of_isFinitePresentation_of_isAmple (F : X.Modules)
    [F.IsFinitePresentation] (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) :
    Function.Bijective (residueTraceDualityHomOfIsCurveOver hk F) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  obtain ⟨n, m, p, hp⟩ :=
    (F.eventually_exists_epi_biproduct_tensorPow_dual_of_isAmple L hL).exists
  have hP : (⨁ fun _ : Fin m ↦ (TauCeti.tensorPow L n).dual.obj).IsFinitePresentation :=
    isFinitePresentation_biproduct _
  have hker : (kernel p).IsFinitePresentation := isFinitePresentation_kernel p
  obtain ⟨n', m', q, hq⟩ :=
    ((kernel p).eventually_exists_epi_biproduct_tensorPow_dual_of_isAmple L hL).exists
  refine bijective_cohomologyFunctionalHom_of_presentation _ p q
    (bijective_cohomologyFunctionalHom_biproduct _ _ fun _ ↦
      (TauCeti.tensorPow L n).dual.bijective_residueTraceDualityHom _ hk _ _)
    (bijective_cohomologyFunctionalHom_biproduct _ _ fun _ ↦
      (TauCeti.tensorPow L n').dual.bijective_residueTraceDualityHom _ hk _ _).injective
    (by
      simpa only [Scheme.Modules.coe_cohomologyMapBaseLinear] using
        cohomologyMap_one_surjective_of_epi_of_topologicalKrullDim_le_one
          (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le p)

/-- For a coherent sheaf on a proper integral curve with exact constants, codimension-one DVR
stalks, and invertible relative differentials, the residue pairing is bijective. -/
theorem bijective_residueTraceDualityHom_of_isFinitePresentation (F : X.Modules)
    [F.IsFinitePresentation] : Function.Bijective (residueTraceDualityHomOfIsCurveOver hk F) := by
  obtain ⟨L, hL⟩ := Scheme.IsProjectiveOver.exists_isAmple k X
  exact bijective_residueTraceDualityHom_of_isFinitePresentation_of_isAmple hk F L hL

end

end TauCeti.AlgebraicGeometry
