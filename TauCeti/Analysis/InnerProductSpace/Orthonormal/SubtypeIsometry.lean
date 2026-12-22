/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# The isometry onto a subspace given by an orthonormal basis

An orthonormal basis `b` of a subspace `U` of an inner product space `E`, indexed by a finite type
`ι`, gives a linear isometry `V : 𝕜^ι → E`, `x ↦ ∑ xᵢ bᵢ`, with range `U`. In a Hilbert space
`V V†` is the orthogonal projection onto `U`. So the compression of an operator on `E` to `U` is a
matrix: it factors through the operators on `𝕜^ι`.

## Main declarations

* `OrthonormalBasis.subtypeIsometry`: the isometry `V : 𝕜^ι → E`.
* `OrthonormalBasis.range_subtypeIsometry`: its range is `U`.
* `OrthonormalBasis.subtypeIsometry_comp_adjoint`: `V V†` is the orthogonal projection onto `U`.
-/

public section

open ContinuousLinearMap

namespace OrthonormalBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
  {U : Submodule 𝕜 E}

/-- The linear isometry `𝕜^ι → E`, `x ↦ ∑ xᵢ bᵢ`, with range `U`, given by an orthonormal basis `b`
of a subspace `U` of `E`. -/
noncomputable def subtypeIsometry (b : OrthonormalBasis ι 𝕜 U) : EuclideanSpace 𝕜 ι →ₗᵢ[𝕜] E :=
  U.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry

/-- The isometry of an orthonormal basis of `U` is the inverse of the coordinate map, followed by
the inclusion of `U`. -/
@[simp]
theorem subtypeIsometry_apply (b : OrthonormalBasis ι 𝕜 U) (x : EuclideanSpace 𝕜 ι) :
    b.subtypeIsometry x = b.repr.symm x :=
  (rfl)

/-- The isometry of an orthonormal basis `b` of `U` sends the `i`-th standard basis vector
to `b i`. -/
theorem subtypeIsometry_single [DecidableEq ι] (b : OrthonormalBasis ι 𝕜 U) (i : ι) :
    b.subtypeIsometry (EuclideanSpace.single i 1) = b i := by
  simp

/-- The isometry of an orthonormal basis of `U` has range `U`. -/
@[simp]
theorem range_subtypeIsometry (b : OrthonormalBasis ι 𝕜 U) :
    b.subtypeIsometry.toLinearMap.range = U := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨b.repr ⟨x, hx⟩, by simp⟩⟩
  rintro ⟨y, rfl⟩
  exact (b.repr.symm y).property

/-- For the isometry `V` of an orthonormal basis of `U`, the operator `V V†` is the orthogonal
projection onto `U`. -/
@[simp]
theorem subtypeIsometry_comp_adjoint [CompleteSpace E] [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι 𝕜 U) :
    b.subtypeIsometry.toContinuousLinearMap ∘L b.subtypeIsometry.toContinuousLinearMap.adjoint =
      U.starProjection := by
  rw [comp_adjoint_eq_starProjection_range b.subtypeIsometry.isometry, Submodule.starProjection_inj]
  simp

end OrthonormalBasis
