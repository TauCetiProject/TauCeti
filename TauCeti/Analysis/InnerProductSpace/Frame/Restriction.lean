/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Frame.Function
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Restriction of frame functions

The restriction of a frame function to a subspace is a frame function. Its weight is the
ambient weight minus the sum over any orthonormal basis of the orthogonal complement.
This lets three-dimensional frame-function results apply on subspaces of a larger
finite-dimensional space.

## References

* A. M. Gleason, Measures on the Closed Subspaces of a Hilbert Space,
  Journal of Mathematics and Mechanics 6 (1957), §1.
-/

public section

open scoped InnerProductSpace

namespace Submodule

variable {𝕜 E α : Type*} [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Restrict a function on the ambient unit sphere to the unit sphere of a submodule. -/
def restrictUnitSphere (K : Submodule 𝕜 E) (f : {x : E // ‖x‖ = 1} → α)
    (v : {x : K // ‖x‖ = 1}) : α :=
  f ⟨(v.val : E), (Submodule.norm_coe v.val).trans v.property⟩

/-- Evaluate a restricted unit-sphere function at the corresponding ambient unit vector. -/
@[simp] theorem restrictUnitSphere_apply (K : Submodule 𝕜 E) (f : {x : E // ‖x‖ = 1} → α)
    (v : {x : K // ‖x‖ = 1}) :
    K.restrictUnitSphere f v = f ⟨(v.val : E), (Submodule.norm_coe v.val).trans v.property⟩ := by
  rw [restrictUnitSphere]

end Submodule

namespace TauCeti

/-- The sums of a frame function over orthonormal bases of `K` and `Kᗮ` add to its weight. -/
theorem IsFrameFunction.sum_orthonormalBasis_add_sum_orthonormalBasis_orthogonalComplement_eq_weight
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] [Fintype κ] {K : Submodule ℂ E}
    {f : {x : E // ‖x‖ = 1} → ℝ} {w : ℝ} (hf : IsFrameFunction f w)
    (b : OrthonormalBasis ι ℂ K) (c : OrthonormalBasis κ ℂ Kᗮ) :
    (∑ i, f ⟨(b i : E), (Submodule.norm_coe (b i)).trans (b.norm_eq_one i)⟩) +
      (∑ j, f ⟨(c j : E), (Submodule.norm_coe (c j)).trans (c.norm_eq_one j)⟩) = w := by
  let := hf.finiteDimensional
  let d := (b.prod c).map K.orthogonalDecomposition.symm
  have hinl (i : ι) : d (Sum.inl i) = (b i : E) := by simp [d]
  have hinr (j : κ) : d (Sum.inr j) = (c j : E) := by simp [d]
  simpa only [Fintype.sum_sum_type, hinl, hinr] using hf.sum_eq d

/-- Restriction to `K` subtracts the basis sum on its orthogonal complement from the weight. -/
theorem IsFrameFunction.restrict_of_orthonormalBasis
    {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype κ] {f : {x : E // ‖x‖ = 1} → ℝ} {w : ℝ} (hf : IsFrameFunction f w)
    (K : Submodule ℂ E) (c : OrthonormalBasis κ ℂ Kᗮ) :
    IsFrameFunction (K.restrictUnitSphere f)
      (w - ∑ j, f ⟨(c j : E), (Submodule.norm_coe (c j)).trans (c.norm_eq_one j)⟩) := by
  let := hf.finiteDimensional
  refine (isFrameFunction_iff _ _).mpr fun b => ?_
  simpa only [Submodule.restrictUnitSphere_apply] using eq_sub_iff_add_eq.mpr
    (hf.sum_orthonormalBasis_add_sum_orthonormalBasis_orthogonalComplement_eq_weight b c)

/-- The restriction of a frame function to any subspace is a frame function of some weight. -/
theorem IsFrameFunction.restrict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : {x : E // ‖x‖ = 1} → ℝ} {w : ℝ} (hf : IsFrameFunction f w)
    (K : Submodule ℂ E) :
    ∃ wK, IsFrameFunction (K.restrictUnitSphere f) wK := by
  let := hf.finiteDimensional
  exact ⟨_, hf.restrict_of_orthonormalBasis K (stdOrthonormalBasis ℂ Kᗮ)⟩

end TauCeti
