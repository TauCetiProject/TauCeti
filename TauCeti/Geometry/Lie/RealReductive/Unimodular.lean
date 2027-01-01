/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
import TauCeti.Geometry.Lie.Haar.Exponential
import TauCeti.Geometry.Lie.RealReductive.Polar
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Determinant

/-!
# Real reductive groups are unimodular

Let `G` be a real Lie group with a reductive Cartan datum (`TauCeti.Lie.ReductiveCartanDatum`). The
adjoint action preserves the compatible form `B` of the datum, and `B` is nondegenerate. Hence
`det Ad g = ± 1` for every `g`, and the left Haar measures on `G` are right invariant. The group
need not be connected.

## Main results

* `TauCeti.Lie.ReductiveCartanDatum.abs_det_Ad`,
  `TauCeti.Lie.ReductiveCartanDatum.abs_det_tangentAd_eq_one`: `|det Ad g| = 1`, on left-invariant
  derivations and on the tangent space at the identity.
* `TauCeti.Lie.ReductiveCartanDatum.isMulRightInvariant`: a left Haar measure is right invariant.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, second edition (2002), Corollary 8.31.
-/

public section

open MeasureTheory
open scoped ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Lie.ReductiveCartanDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (C : ReductiveCartanDatum I G)
include C

/-- The adjoint action of a real reductive group on left-invariant derivations has determinant of
absolute value `1`, since it preserves the nondegenerate form `B`. -/
theorem abs_det_Ad (g : G) : |LinearMap.det (Ad (I := I) g).toLinearEquiv.toLinearMap| = 1 := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  exact (TauCeti.BilinForm.isIsometry_iff.2 (C.form_Ad g)).abs_det_eq_one
    C.nondegenerate_form.1

/-- The adjoint action of a real reductive group on its tangent space at the identity has
determinant of absolute value `1`. -/
theorem abs_det_tangentAd_eq_one (g : G) :
    |LinearMap.det (tangentAd (I := I) g).toLinearEquiv.toLinearMap| = 1 := by
  rw [det_tangentAd, C.abs_det_Ad]

/-- **Real reductive groups are unimodular**: a left Haar measure is right invariant. -/
theorem isMulRightInvariant [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  have := C.secondCountableTopology
  (isMulRightInvariant_iff_abs_det_tangentAd_eq_one I μ).2 C.abs_det_tangentAd_eq_one

end TauCeti.Lie.ReductiveCartanDatum
