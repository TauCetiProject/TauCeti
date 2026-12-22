/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.Basic
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import TauCeti.Geometry.Manifold.Degree.Homological

/-!
# The fundamental class of the Riemann surface `ℂ ⧸ (pℤ + qiℤ)`

For positive periods `p` and `q`, the torus `ℝ / pℤ × ℝ / qℤ` is the Riemann surface `ℂ ⧸ Λ`,
`Λ = pℤ + qiℤ`, through `[z] ↦ ([Re z], [Im z])` (`TauCeti.rectangularLatticeQuotientAddEquiv`).
The integral second homology of the torus carries two classes of interest: the fundamental class
`[ℂ ⧸ Λ]` of the complex orientation, and the ordered cross product `[ℝ / pℤ] × [ℝ / qℤ]` of the
circuit classes of the two circles (`TauCeti.addCircleProdFundamentalClass`). This file compares
them: the first is minus the second
(`TauCeti.singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass`).

* **Orientations.** The derivative of `ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ` is `z ↦ (Re z, Im z)`
  (`TauCeti.hasMFDerivAt_rectangularLatticeQuotientAddEquiv`), which sends the basis `(1, i)` of
  `ℂ` to the standard frame `((1, 0), (0, 1))` of `ℝ × ℝ`. So the isomorphism carries the complex
  orientation of `ℂ ⧸ Λ` to the product `(∂_s, ∂_t)` of the positive orientations of the circles,
  those on which their time forms are positive
  (`TauCeti.isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv`), and it carries
  fundamental class to fundamental class
  (`Diffeomorph.mapFundamentalClass_toHomologicalOrientation`).
* **The sign.** The positive orientation of a circle has fundamental class minus its circuit
  class (`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`), and the product of
  the orientations of a circle and a compact `(n + 1)`-manifold `Y` has fundamental class
  `(-1) ^ n [ℝ / pℤ] × [Y]`
  (`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod`). For `Y` the circle
  `ℝ / qℤ`, `n = 0` and `[Y] = -[ℝ / qℤ]`, so the orientation `(∂_s, ∂_t)` has fundamental class
  `-([ℝ / pℤ] × [ℝ / qℤ])`. The sign is that of the two odd-dimensional factors, the Koszul sign
  relating the cross product of local orientations to the ordered product of orientations.

## Main results

* `TauCeti.isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv`: the isomorphism
  `ℂ ⧸ Λ ≃ ℝ / pℤ × ℝ / qℤ` preserves the complex orientation and the product of the positive
  orientations of the circles.
* `TauCeti.singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass`: it
  sends the fundamental class `[ℂ ⧸ Λ]` to `-([ℝ / pℤ] × [ℝ / qℤ])`.
* `TauCeti.`
  `singularHomologyMap_prodMap_comp_rectangularLatticeQuotientDiffeomorph_neg_intFundamentalClass`:
  so the torus `(s, t) ↦ (s, γ t)` over a loop `γ`, parametrized by `ℂ ⧸ Λ` with the reversed
  complex orientation, has class `[ℝ / pℤ] × γ_*[ℝ / qℤ]`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (orientations and fundamental classes) and Section 3.B (the cross product).
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (tori `ℂ ⧸ Λ` as Riemann surfaces).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)]

/-- **The identification `ℂ ⧸ (pℤ + qiℤ) ≃ ℝ / pℤ × ℝ / qℤ` preserves orientation.** At every
point it carries the complex orientation of `ℂ ⧸ Λ`, that of the real basis `(1, i)`, to the
product of the positive orientations of the two circles, that of the frame `(∂_s, ∂_t)`. -/
theorem isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv
    (x : ℂ ⧸ rectangularLattice p q) :
    Manifold.Orientation.IsOrientationPreservingAt
      ((complexManifoldOrientation ℂ (ℂ ⧸ rectangularLattice p q)).reindex
        (finCongr (by simp)))
      ((AddCircle.orientation p).prod (AddCircle.orientation q))
      (rectangularLatticeQuotientAddEquiv p q) x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- The derivative `z ↦ (Re z, Im z)` sends the basis `(1, i)` to the standard frame of `ℝ × ℝ`.
  have hb (i : Fin 2) : (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) (Complex.basisOneI i) =
      Module.Basis.finTwoProd ℝ i := by
    fin_cases i <;> simp [Complex.coe_basisOneI]
  rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_basis
    (Complex.basisOneI :
      Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) (z : ℂ ⧸ rectangularLattice p q)))
    (Module.Basis.finTwoProd ℝ)
    fun i ↦ (hasMFDerivAt_rectangularLatticeQuotientAddEquiv p q z).mfderiv ▸ hb i,
    orientationAt_reindex_complexManifoldOrientation_complex,
    AddCircle.orientationAt_orientation_prod_orientation]
  -- Both frames are positive: `Complex.orientation` is the orientation of `(1, i)`.
  exact iff_of_true rfl rfl

/-- **The fundamental class of `ℂ ⧸ (pℤ + qiℤ)` is minus the class of the parameter torus.** The
identification `[z] ↦ ([Re z], [Im z])` of `ℂ ⧸ Λ` with `ℝ / pℤ × ℝ / qℤ` sends the integral
fundamental class of the complex orientation to `-([ℝ / pℤ] × [ℝ / qℤ])`, minus the ordered cross
product of the circuit classes of the two circles. -/
theorem singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass
    (n : ℕ∞ω) :
    ContinuousMap.singularHomologyMap ℤ 2
        (rectangularLatticeQuotientDiffeomorph p q n).toHomeomorph.toContinuousMap
        ((complexHomologicalOrientation (ℂ ⧸ rectangularLattice p q)).intFundamentalClass
          Complex.finrank_real_complex) =
      -addCircleProdFundamentalClass p q := by
  -- The orientation of the torus is read in the charts of the product of the circle charts.
  let := chartedSpaceProd ℝ ℝ (AddCircle p) (AddCircle q)
  -- The diffeomorphism preserves orientation, so it carries `[ℂ ⧸ Λ]` to the fundamental class of
  -- the product of the positive orientations of the circles.
  have key :=
    (rectangularLatticeQuotientDiffeomorph p q 1).mapFundamentalClass_toHomologicalOrientation
    (n := 1) Complex.finrank_real_complex (by simp)
    ((complexManifoldOrientation ℂ (ℂ ⧸ rectangularLattice p q)).reindex (finCongr (by simp)))
    ((AddCircle.orientation p).prod (AddCircle.orientation q)) one_ne_zero fun x ↦ by
      rw [coe_rectangularLatticeQuotientDiffeomorph]
      exact isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv p q x
  rw [← complexHomologicalOrientation_def] at key
  -- That class is `-([ℝ / pℤ] × [ℝ / qℤ])`.
  have h :=
    AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod_orientation p q
      (by simp)
  rw [HomologicalOrientation.intFundamentalClass_def, ← key,
    HomologicalOrientation.map_uliftIntIso_mapFundamentalClass] at h
  have hΦ : (rectangularLatticeQuotientDiffeomorph p q n).toHomeomorph.toContinuousMap =
      (rectangularLatticeQuotientDiffeomorph p q 1).toHomeomorph.toContinuousMap :=
    ContinuousMap.ext fun _ ↦ by simp
  rw [hΦ, ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact h

/-- **The class of a torus over a loop.** For a continuous loop `γ : ℝ / qℤ → Y`, the torus
`(s, t) ↦ (s, γ t)` in `(ℝ / pℤ) × Y`, parametrized by `ℂ ⧸ (pℤ + qiℤ)` through
`[z] ↦ ([Re z], [Im z])` and oriented opposite to the complex orientation, has class
`[ℝ / pℤ] × γ_*[ℝ / qℤ]`, the cross product of the circuit class of the first circle with the image
of the circuit class of the second. -/
theorem
    singularHomologyMap_prodMap_comp_rectangularLatticeQuotientDiffeomorph_neg_intFundamentalClass
    {Y : Type} [TopologicalSpace Y] (γ : C(AddCircle q, Y)) (n : ℕ∞ω) :
    ContinuousMap.singularHomologyMap ℤ 2 (((ContinuousMap.id (AddCircle p)).prodMap γ).comp
        (rectangularLatticeQuotientDiffeomorph p q n).toHomeomorph.toContinuousMap)
        ((-complexHomologicalOrientation (ℂ ⧸ rectangularLattice p q)).intFundamentalClass
          Complex.finrank_real_complex) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of Y) 1 1 2 rfl
        (AddCircle.fundamentalClass p)
        (ContinuousMap.singularHomologyMap ℤ 1 γ (AddCircle.fundamentalClass q)) := by
  have h := congrArg
    (ContinuousMap.singularHomologyMap ℤ 2 ((ContinuousMap.id (AddCircle p)).prodMap γ))
    (singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass p q n)
  rw [map_neg, addCircleProdFundamentalClass_def,
    TopCat.singularHomologyCrossBilinear_naturality_right] at h
  rw [HomologicalOrientation.intFundamentalClass_neg]
  -- Term mode: the class `[ℂ ⧸ Λ]` is read in `H₂` through `singularHomologyFunctor`, the map
  -- `singularHomologyMap` through `singularChains`, and the two agree only after unfolding.
  exact (map_neg _ _).trans
    (neg_eq_iff_eq_neg.2 ((ContinuousMap.singularHomologyMap_comp _ _ _).trans h))

end TauCeti
