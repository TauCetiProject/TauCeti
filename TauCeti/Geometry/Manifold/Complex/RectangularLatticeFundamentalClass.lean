/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice
public import TauCeti.Geometry.Manifold.Orientation.AddCircle

/-!
# The fundamental class of the complex torus `ℂ ⧸ (pℤ + qiℤ)`

For positive periods `p` and `q`, the complex torus `ℂ ⧸ Λ` of the rectangular lattice
`Λ = pℤ + qiℤ` is identified with the torus `ℝ / pℤ × ℝ / qℤ` by `[z] ↦ ([Re z], [Im z])`
(`TauCeti.rectangularLatticeQuotientAddEquiv`). This file computes the image of the fundamental
class of `ℂ ⧸ Λ` for its complex orientation (`TauCeti.complexHomologicalOrientation`) in terms of
the class `[ℝ / pℤ] × [ℝ / qℤ]` of the torus (`TauCeti.addCircleProdFundamentalClass`), the cross
product of the circuit classes of the loops `t ↦ [t p]` and `t ↦ [t q]`.

The identification is orientation preserving: its differential is `z ↦ (Re z, Im z)`
(`TauCeti.mfderiv_rectangularLatticeQuotientAddEquiv`), which carries the basis `(1, i)` of `ℂ`
to the standard basis of `ℝ × ℝ`, so it carries the complex orientation to the product of the
positive orientations of the two circles, on which `ds ∧ dt` is positive
(`TauCeti.isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv`). It therefore carries the
fundamental class of the complex orientation to that of the product orientation
(`Diffeomorph.mapFundamentalClass_toHomologicalOrientation`).

**The sign.** The fundamental class of the product orientation is
`-[ℝ / pℤ] × [ℝ / qℤ]` (`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod`
for a circle factor of dimension one): the positive orientation of a circle has fundamental class
minus its circuit class (`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`), and
the product of the homological orientations of two circles is the reversal of the homological
orientation of their product orientation (the Koszul sign `(-1) ^ (1 * 1)`,
`TauCeti.Manifold.Orientation.toHomologicalOrientation_prod_of_odd`). Hence

`[z] ↦ ([Re z], [Im z])` sends `[ℂ ⧸ Λ]` to `-[ℝ / pℤ] × [ℝ / qℤ]`

(`TauCeti.singularHomologyMap_rectangularLatticeQuotientAddEquiv_intFundamentalClass`). Both
signs come from the convention fixing the local orientations of `ℝ`, under which the positive
orientation of `ℝ` selects minus the class of an increasing path
(`TauCeti.coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom`).

## Main results

* `TauCeti.isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv`: the identification
  `ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ` carries the complex orientation to the product of the positive
  orientations of the circles.
* `TauCeti.singularHomologyMap_rectangularLatticeQuotientAddEquiv_intFundamentalClass`: it sends
  the integral fundamental class of the complex orientation to `-[ℝ / pℤ] × [ℝ / qℤ]`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (local
  orientations and fundamental classes) and Section 3.B (the cross product).
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (tori `ℂ ⧸ Λ` as Riemann surfaces).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff

namespace TauCeti

variable (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)]

/-- **The complex orientation of `ℂ ⧸ (pℤ + qiℤ)` is the product orientation.** At every point, the
identification `[z] ↦ ([Re z], [Im z])` of `ℂ ⧸ (pℤ + qiℤ)` with `ℝ / pℤ × ℝ / qℤ` carries the
complex orientation, reindexed to `Fin 2` as in `TauCeti.complexHomologicalOrientation`, to the
product of the positive orientations of the two circles. -/
theorem isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv
    (x : ℂ ⧸ rectangularLattice p q) :
    Manifold.Orientation.IsOrientationPreservingAt
      ((complexManifoldOrientation ℂ (ℂ ⧸ rectangularLattice p q)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((AddCircle.orientation p).prod (AddCircle.orientation q))
      (rectangularLatticeQuotientAddEquiv p q) x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- The differential is `z ↦ (Re z, Im z)`, which carries `(1, i)` to the standard basis.
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ _ _
    Complex.equivRealProdCLM (mfderiv_rectangularLatticeQuotientAddEquiv p q z).symm).2 ?_
  rw [orientationAt_reindex_complexManifoldOrientation_complex,
    AddCircle.orientationAt_orientation_prod_orientation]
  -- `Complex.equivRealProdCLM` is built from `Complex.equivRealProdLm`, its underlying linear
  -- equivalence.
  exact Complex.map_equivRealProdLm_orientation

/-- **The fundamental class of the complex torus `ℂ ⧸ (pℤ + qiℤ)`.** The identification
`[z] ↦ ([Re z], [Im z])` of `ℂ ⧸ (pℤ + qiℤ)` with `ℝ / pℤ × ℝ / qℤ` sends the integral fundamental
class of the complex orientation to minus the class `[ℝ / pℤ] × [ℝ / qℤ]` of the torus, the cross
product of the circuit classes. -/
theorem singularHomologyMap_rectangularLatticeQuotientAddEquiv_intFundamentalClass :
    ContinuousMap.singularHomologyMap ℤ 2
        ⟨rectangularLatticeQuotientAddEquiv p q, continuous_rectangularLatticeQuotientAddEquiv p q⟩
        ((complexHomologicalOrientation (ℂ ⧸ rectangularLattice p q)).intFundamentalClass
          Complex.finrank_real_complex) =
      -addCircleProdFundamentalClass p q := by
  -- The torus charted in `ℝ × ℝ`, as the homological orientations of its smooth orientations need.
  let : ChartedSpace (ℝ × ℝ) (AddCircle p × AddCircle q) :=
    prodChartedSpace ℝ (AddCircle p) ℝ (AddCircle q)
  -- The orientation-preserving diffeomorphism carries fundamental class to fundamental class.
  have hmap := Diffeomorph.mapFundamentalClass_toHomologicalOrientation (n := 1)
    Complex.finrank_real_complex (by simp : finrank ℝ (ℝ × ℝ) = 1 + 1) _
    ((AddCircle.orientation p).prod (AddCircle.orientation q))
    (rectangularLatticeQuotientDiffeomorph p q 1) one_ne_zero fun x ↦ by
      rw [coe_rectangularLatticeQuotientDiffeomorph]
      exact isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv p q x
  have hΦ : (rectangularLatticeQuotientDiffeomorph p q 1).toHomeomorph.toContinuousMap =
      ⟨rectangularLatticeQuotientAddEquiv p q, continuous_rectangularLatticeQuotientAddEquiv p q⟩ :=
    ContinuousMap.ext fun x ↦ by simp
  rw [hΦ, ← complexHomologicalOrientation_def] at hmap
  -- Changing the coefficients from `ULift ℤ` to `ℤ`, the image of the fundamental class is the
  -- integral fundamental class of the product orientation.
  have hint := (complexHomologicalOrientation (ℂ ⧸ rectangularLattice p q)
    ).map_uliftIntIso_mapFundamentalClass Complex.finrank_real_complex
      ⟨rectangularLatticeQuotientAddEquiv p q, continuous_rectangularLatticeQuotientAddEquiv p q⟩
  rw [hmap, ← HomologicalOrientation.intFundamentalClass_def] at hint
  -- The fundamental class of the product orientation is `[ℝ / pℤ] × (-[ℝ / qℤ])`.
  have hprod := AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod p (n := 0)
    (by simp) (AddCircle.orientation q) (by simp)
  rw [AddCircle.intFundamentalClass_toHomologicalOrientation_orientation, pow_zero, one_smul,
    map_neg] at hprod
  exact hint.symm.trans
    (hprod.trans (congrArg Neg.neg (addCircleProdFundamentalClass_def p q).symm))

end TauCeti
