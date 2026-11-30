/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean coordinates on a finite-dimensional space

A finite-dimensional real normed space `E` carries no preferred inner product, but a finite
basis `b : Module.Basis ι ℝ E` identifies it with `EuclideanSpace ℝ ι` through
`Module.Basis.euclideanEquiv`. This identification sends the vectors of the basis to the
standard basis, and carries the Haar measure of the basis to Lebesgue measure.

In particular, choosing `b := Module.finBasis ℝ E` hands a function on the model space of a
manifold, such as a function read in a chart, to the analysis on Euclidean domains.

## Main declarations

* `Module.Basis.euclideanEquiv`: the coordinates in a finite basis, as a continuous linear
  equivalence with `EuclideanSpace ℝ ι`.
* `Module.Basis.measurePreserving_euclideanEquiv_symm`: its inverse carries Lebesgue measure to
  the Haar measure of the basis.
-/

public section

open Module MeasureTheory

noncomputable section

namespace Module.Basis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E)

/-- The coordinates in a finite basis `b`, as a continuous linear equivalence with Euclidean
space on the same index type. -/
def euclideanEquiv : E ≃L[ℝ] EuclideanSpace ℝ ι :=
  b.equivFunL.trans (EuclideanSpace.equiv ι ℝ).symm

/-- The Euclidean coordinates of a point are its coefficients in the basis. -/
@[simp]
theorem euclideanEquiv_apply (x : E) (i : ι) :
    b.euclideanEquiv x i = b.repr x i := by
  simp [euclideanEquiv]

section

variable [DecidableEq ι]

/-- The inverse Euclidean coordinates send the standard basis to the vectors of `b`. -/
@[simp]
theorem euclideanEquiv_symm_single (i : ι) :
    b.euclideanEquiv.symm (EuclideanSpace.single i 1) = b i := by
  classical
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext j
  simp [Finsupp.single_apply, eq_comm]

/-- The Euclidean coordinates send the vectors of `b` to the standard basis. -/
@[simp]
theorem euclideanEquiv_basis (i : ι) :
    b.euclideanEquiv (b i) = EuclideanSpace.single i 1 := by
  rw [← euclideanEquiv_symm_single b i, ContinuousLinearEquiv.apply_symm_apply]

/-- The derivative of a function read in Euclidean coordinates, along the `i`-th standard basis
vector, is the derivative of the function along the `i`-th vector of `b`. -/
theorem fderiv_comp_euclideanEquiv_symm_single {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (z : EuclideanSpace ℝ ι) (i : ι) :
    fderiv ℝ (f ∘ b.euclideanEquiv.symm) z (EuclideanSpace.single i 1) =
      fderiv ℝ f (b.euclideanEquiv.symm z) (b i) := by
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, euclideanEquiv_symm_single]

end

variable [MeasurableSpace E] [BorelSpace E]

/-- The Euclidean coordinates carry the Haar measure of `b` to Lebesgue measure. -/
theorem map_euclideanEquiv_addHaar :
    b.addHaar.map b.euclideanEquiv = volume := by
  classical
  rw [Module.Basis.map_addHaar]
  have hb : b.map b.euclideanEquiv.toLinearEquiv =
      (EuclideanSpace.basisFun ι ℝ).toBasis := by
    ext i
    simp [EuclideanSpace.basisFun_apply]
  rw [hb, OrthonormalBasis.addHaar_eq_volume]

/-- The inverse Euclidean coordinates carry Lebesgue measure to the Haar measure of `b`. -/
theorem measurePreserving_euclideanEquiv_symm :
    MeasurePreserving b.euclideanEquiv.symm volume b.addHaar := by
  refine ⟨b.euclideanEquiv.symm.continuous.measurable, ?_⟩
  rw [← map_euclideanEquiv_addHaar b, Measure.map_map
    b.euclideanEquiv.symm.continuous.measurable b.euclideanEquiv.continuous.measurable]
  simp

end Module.Basis
