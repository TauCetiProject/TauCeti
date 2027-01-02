/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Euclidean coordinates in a finite basis

A finite basis `b : Module.Basis ι 𝕜 E` identifies a Hausdorff topological vector space `E`
over `ℝ` or `ℂ` with `EuclideanSpace 𝕜 ι`. This identification sends the basis vectors to
the standard basis and reads directional derivatives along `b` as partial derivatives.
Over `ℝ`, it carries the Haar measure of the basis to Lebesgue measure.

For a finite-dimensional real normed space, take `b = Module.finBasis ℝ E` to hand a function
on the model space of a manifold, such as a function read in a chart, to the analysis on
Euclidean domains.

## Main declarations

* `Module.Basis.euclideanEquivL`: the coordinates in a finite basis, as a continuous linear
  equivalence with Euclidean space.
* `Module.Basis.fderiv_comp_euclideanEquivL_symm_single`: derivatives in Euclidean coordinates
  along standard basis vectors are directional derivatives along the given basis; so are
  derivatives in the coordinates `Module.Basis.equivFunL` with values in `ι → 𝕜`, over any
  complete nontrivially normed field (`Module.Basis.fderiv_comp_equivFunL_symm_single`).
* `Module.Basis.measurePreserving_euclideanEquivL` and
  `Module.Basis.measurePreserving_euclideanEquivL_symm`: transport between the Haar measure
  of a real basis and Lebesgue measure; so do the coordinates `Module.Basis.equivFunL`
  (`Module.Basis.measurePreserving_equivFunL`), and for an orthonormal basis of an inner product
  space they carry Lebesgue measure to its volume
  (`OrthonormalBasis.measurePreserving_toBasis_equivFunL_symm`).
* `Module.Basis.map_equivFunL_symm_withDensity_comp`: Lebesgue measure on `ι → ℝ` with a density
  read in the coordinates of a real basis is carried to a multiple of any additive Haar measure
  with that density.
-/

public section

open MeasureTheory

noncomputable section

namespace Module.Basis

variable {ι 𝕜 E : Type*} [RCLike 𝕜]

section Topological

variable [Finite ι] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] (b : Basis ι 𝕜 E)

/-- Coordinates in a finite basis, as a continuous linear equivalence with Euclidean space. -/
def euclideanEquivL : E ≃L[𝕜] EuclideanSpace 𝕜 ι :=
  b.equivFunL.trans (EuclideanSpace.equiv ι 𝕜).symm

/-- The Euclidean coordinate equivalence is the basis coordinate map followed by the inverse
of the identification of Euclidean space with the space of coordinate functions. -/
theorem euclideanEquivL_def :
    b.euclideanEquivL = b.equivFunL.trans (EuclideanSpace.equiv ι 𝕜).symm := (rfl)

/-- Evaluation of Euclidean coordinates agrees with the basis representation. -/
@[simp]
theorem euclideanEquivL_apply (v : E) (i : ι) :
    b.euclideanEquivL v i = b.repr v i := (rfl)

/-- The inverse coordinate map expands a vector in the given basis. -/
theorem euclideanEquivL_symm_apply [Fintype ι] (z : EuclideanSpace 𝕜 ι) :
    b.euclideanEquivL.symm z = ∑ i, z i • b i :=
  b.equivFun_symm_apply z

/-- The inverse coordinate map sends a standard basis vector to the corresponding vector of
the given basis. -/
@[simp]
theorem euclideanEquivL_symm_single [DecidableEq ι] (i : ι) :
    b.euclideanEquivL.symm (EuclideanSpace.single i 1) = b i :=
  _root_.Basis.equivFun_symm_single b i

/-- The coordinate map sends a vector of the given basis to the corresponding standard basis
vector. -/
@[simp]
theorem euclideanEquivL_basis [DecidableEq ι] (i : ι) :
    b.euclideanEquivL (b i) = EuclideanSpace.single i 1 := by
  rw [← b.euclideanEquivL_symm_single i, ContinuousLinearEquiv.apply_symm_apply]

/-- The coordinate map carries the given basis to the standard Euclidean basis. -/
theorem map_euclideanEquivL [Fintype ι] :
    b.map b.euclideanEquivL.toLinearEquiv = (EuclideanSpace.basisFun ι 𝕜).toBasis := by
  classical
  ext i
  simp

end Topological

section Derivative

variable [Finite ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (b : Basis ι 𝕜 E)

/-- The derivative of a function read in Euclidean coordinates, along a standard basis vector,
is the derivative of the function along the corresponding vector of the given basis. -/
theorem fderiv_comp_euclideanEquivL_symm_single {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (f : E → F) (z : EuclideanSpace 𝕜 ι) (i : ι) :
    fderiv 𝕜 (f ∘ b.euclideanEquivL.symm) z (EuclideanSpace.single i 1) =
      fderiv 𝕜 f (b.euclideanEquivL.symm z) (b i) := by
  let := Fintype.ofFinite ι
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, euclideanEquivL_symm_single]

end Derivative

section Measure

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (b : Basis ι ℝ E)

/-- Euclidean coordinates carry the Haar measure of the given basis to Lebesgue measure. -/
@[simp]
theorem map_euclideanEquivL_addHaar :
    b.addHaar.map b.euclideanEquivL = volume := by
  rw [Module.Basis.map_addHaar, b.map_euclideanEquivL, OrthonormalBasis.addHaar_eq_volume]

/-- The coordinate map preserves the Haar measure of the given basis and Lebesgue measure. -/
theorem measurePreserving_euclideanEquivL :
    MeasurePreserving b.euclideanEquivL b.addHaar volume :=
  ⟨b.euclideanEquivL.continuous.measurable, b.map_euclideanEquivL_addHaar⟩

/-- The inverse coordinate map preserves Lebesgue measure and the Haar measure of the basis. -/
theorem measurePreserving_euclideanEquivL_symm :
    MeasurePreserving b.euclideanEquivL.symm volume b.addHaar :=
  MeasurePreserving.symm b.euclideanEquivL.toHomeomorph.toMeasurableEquiv
    b.measurePreserving_euclideanEquivL

/-- Inverse Euclidean coordinates carry Lebesgue measure to the Haar measure of the basis. -/
@[simp]
theorem map_euclideanEquivL_symm_volume :
    (volume : Measure (EuclideanSpace ℝ ι)).map b.euclideanEquivL.symm = b.addHaar :=
  b.measurePreserving_euclideanEquivL_symm.map_eq

/-- The inverse of the coordinate map `Module.Basis.equivFunL` to `ι → ℝ` preserves Lebesgue
measure and the Haar measure of the basis. -/
theorem measurePreserving_equivFunL_symm :
    MeasurePreserving b.equivFunL.symm volume b.addHaar :=
  b.measurePreserving_euclideanEquivL_symm.comp (PiLp.volume_preserving_toLp ι)

/-- The coordinate map `Module.Basis.equivFunL` to `ι → ℝ` preserves the Haar measure of the basis
and Lebesgue measure. -/
theorem measurePreserving_equivFunL :
    MeasurePreserving b.equivFunL b.addHaar volume :=
  MeasurePreserving.symm b.equivFunL.symm.toHomeomorph.toMeasurableEquiv
    b.measurePreserving_equivFunL_symm

/-- Let `ν` be an additive Haar measure and `f` a density on `E`. The inverse of the coordinate map
`Module.Basis.equivFunL` carries Lebesgue measure on `ι → ℝ` with density `f`, read in the
coordinates of the basis, to `ν` with density `f`, multiplied by the factor relating the Haar
measure of the basis to `ν`. This factor is positive
(`MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure`), and `f` need not be
measurable. -/
theorem map_equivFunL_symm_withDensity_comp (ν : Measure E) [ν.IsAddHaarMeasure] (f : E → ENNReal) :
    (volume.withDensity (f ∘ b.equivFunL.symm)).map b.equivFunL.symm =
      b.addHaar.addHaarScalarFactor ν • ν.withDensity f := by
  have := b.finiteDimensional_of_finite
  rw [(b.measurePreserving_equivFunL_symm.withDensity_comp_of_measurableEmbedding
    b.equivFunL.symm.toHomeomorph.measurableEmbedding f).map_eq]
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul b.addHaar ν]
  exact withDensity_smul_measure _ _

end Measure

end Module.Basis

namespace OrthonormalBasis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : OrthonormalBasis ι ℝ E)

/-- The linear coordinates `y ↦ ∑ᵢ yᵢ bᵢ` of an orthonormal basis carry Lebesgue measure on `ι → ℝ`
to the volume of `E`. -/
theorem measurePreserving_toBasis_equivFunL_symm :
    MeasurePreserving b.toBasis.equivFunL.symm volume volume := by
  simpa only [b.addHaar_eq_volume] using b.toBasis.measurePreserving_equivFunL_symm

end OrthonormalBasis

namespace Module.Basis

variable {ι 𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Finite ι]
  [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (b : Basis ι 𝕜 E)

/-- The derivative of a function read in the coordinates `ι → 𝕜` of a finite basis, along a
standard basis vector, is the derivative of the function along the corresponding vector of the
basis. -/
theorem fderiv_comp_equivFunL_symm_single (f : E → F) (x : ι → 𝕜) (i : ι) :
    fderiv 𝕜 (fun y ↦ f (b.equivFunL.symm y)) x (Pi.single i 1) =
      fderiv 𝕜 f (b.equivFunL.symm x) (b i) := by
  let := Fintype.ofFinite ι
  have hi : b.equivFunL.symm (Pi.single i 1) = b i :=
    b.equivFunL.symm_apply_eq.mpr <| by ext j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [← Function.comp_def f b.equivFunL.symm, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hi]

end Module.Basis
