/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
import TauCeti.Geometry.Lie.Haar.Exponential
import TauCeti.Geometry.Lie.RealReductive.Polar
import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# Real reductive groups are unimodular

Let `G` be a real Lie group with a reductive Cartan datum (`TauCeti.Lie.ReductiveCartanDatum`). The
adjoint action preserves the compatible form `B` of the datum, and `B` is nondegenerate. Hence
`det Ad g = ± 1` for every `g`, and the left Haar measures on `G` are right invariant. The group
need not be connected.

## Main results

* `TauCeti.Lie.ReductiveCartanDatum.abs_det_tangentAd_eq_one`: `|det Ad g| = 1`.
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

/-- The adjoint action of a real reductive group has determinant of absolute value `1`. -/
theorem abs_det_tangentAd_eq_one (g : G) :
    |LinearMap.det (tangentAd (I := I) g).toLinearEquiv.toLinearMap| = 1 := by
  classical
  have := I.t2Space_of_lieGroup (G := G) ∞
  have hi := ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G)
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) hi
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation hi
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  -- `Ad g` is an isometry of the nondegenerate form `B`, so its determinant has square `1`.
  have hsq : LinearMap.det (Ad (I := I) g).toLinearEquiv.toLinearMap ^ 2 = 1 :=
    TauCeti.BilinForm.IsIsometry.det_sq_eq_one b
      (mem_nonZeroDivisors_of_ne_zero
        ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 C.nondegenerate_form))
      (TauCeti.BilinForm.isIsometry_iff.2 (C.form_Ad g))
  have hconj : (tangentAd (I := I) g).toLinearEquiv.toLinearMap =
      e.toLinearEquiv.toLinearMap ∘ₗ (Ad (I := I) g).toLinearEquiv.toLinearMap ∘ₗ
        e.toLinearEquiv.symm.toLinearMap := by
    refine LinearMap.ext fun X ↦ ?_
    obtain ⟨Y, rfl⟩ := e.toLinearEquiv.surjective X
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact (leftInvariantDerivationLieEquivGroupLieAlgebra_Ad g Y).symm
  rw [hconj, LinearMap.det_conj]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 ((sq_abs _).trans hsq)

/-- **Real reductive groups are unimodular**: a left Haar measure is right invariant. -/
theorem isMulRightInvariant [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  have := C.sigmaCompactSpace
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H G
  (isMulRightInvariant_iff_abs_det_tangentAd_eq_one I μ).2 C.abs_det_tangentAd_eq_one

end TauCeti.Lie.ReductiveCartanDatum
