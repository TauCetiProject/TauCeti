/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Period
public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass

/-!
# Integration is the pairing with the real fundamental class

Let `C` be a compact Hausdorff boundaryless smooth manifold of dimension `m ≥ 1` with an
orientation `o`, not necessarily connected. The homological orientation of `o` has a real
fundamental class `[C]_ℝ ∈ Hₘ(C; ℝ)`, the image of the integral fundamental class under the change
of coefficients `ℤ → ℝ`, taken in the homology of singular chains over `ℝ`
(`TauCeti.HomologicalOrientation.fundamentalClassOver`). This file proves that for every closed
top form `η` on `C`, the real singular class `deRhamHom [η]` of `η` takes the value `∫_C η` on it:

`⟨deRhamHom [η], [C]_ℝ⟩ = ∫_C η`

(`TauCeti.singularKronecker_deRhamHom_mk_fundamentalClassOver_eq_integralTopForm`). Here
`⟨·, ·⟩` is the Kronecker pairing `TopCat.singularKronecker` of real singular cohomology with
real singular homology. So integration of top forms is the evaluation on the fundamental class,
through the de Rham homomorphism into singular cohomology.

The pairing with the real image of an integral class is the period of the form on that class
(`TauCeti.singularKronecker_deRhamHom_mk_restrictScalarsHomologyMap`), and the period of `η` on
the integral fundamental class is its integral
(`TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm`).

## Main results

* `TauCeti.singularKronecker_deRhamHom_mk_fundamentalClassOver_eq_integralTopForm`: the de Rham
  class of a closed top form takes the value `∫_C η` on the real fundamental class.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, Springer, 1982, §5
  (integration and the fundamental class).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 18 (the de Rham theorem and integration over smooth chains).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Module
open scoped Manifold ContDiff

namespace TauCeti

variable {W H C : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C] [T2Space C] [CompactSpace C]
  {n : ℕ}

/-- **Integration is the pairing with the real fundamental class.** For a compact boundaryless
manifold `C` of dimension `m = n + 1` with an orientation `o`, not necessarily connected, and a
closed top form `η` on `C`, the real singular class `deRhamHom [η]` takes the value `∫_C η` on the
real fundamental class `[C]_ℝ` of the homological orientation of `o`:

`⟨deRhamHom [η], [C]_ℝ⟩ = ∫_C η`. -/
theorem singularKronecker_deRhamHom_mk_fundamentalClassOver_eq_integralTopForm [ChartedSpace W C]
    (hW : finrank ℝ W = n + 1) (o : Manifold.Orientation I C (Fin (n + 1)))
    (η : closedForms I C (n + 1)) :
    ((TopCat.of C).singularKronecker ℝ (n + 1)
        (deRhamHom I C (n + 1) (deRhamCohomology.mk I (n + 1) η))).hom
      ((o.toHomologicalOrientation hW).fundamentalClassOver hW ℝ) =
      integralTopForm o η.val.val := by
  rw [HomologicalOrientation.fundamentalClassOver_eq_restrictScalarsHomologyMap_intFundamentalClass]
  -- `exact` matches the unit `𝟙_ (ModuleCat ℤ)` in the type of `intFundamentalClass` with the
  -- coefficient module `ModuleCat.of ℤ ℤ` of the period; the two agree definitionally.
  exact (singularKronecker_deRhamHom_mk_restrictScalarsHomologyMap η _).trans
    (closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm hW o η)

end TauCeti
