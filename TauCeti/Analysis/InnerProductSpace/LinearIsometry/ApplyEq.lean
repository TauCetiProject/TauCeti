/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Linear isometries sending a vector to a vector of the same norm

Two finite-dimensional real inner product spaces of the same dimension are linearly isometric,
through `OrthonormalBasis.equiv` applied to their standard orthonormal bases. Composing with the
reflection in the hyperplane orthogonal to a difference of two vectors of the same norm
(`Submodule.reflection_sub`), such an isometry can be chosen to send any prescribed vector to any
prescribed vector of the same norm (`TauCeti.exists_linearIsometryEquiv_apply_eq`). For instance,
a two-dimensional real inner product space is identified with `ℂ` by a linear isometry sending a
given vector to the negative real axis. A nonzero real continuous linear functional can likewise
be made positive on a prescribed nonzero direction after changing coordinates by a linear isometry
(`ContinuousLinearMap.exists_linearIsometryEquiv_pos_symm_apply`).
-/

public section

namespace TauCeti

open Module

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Between finite-dimensional real inner product spaces of the same dimension, there is a linear
isometry equivalence sending a given vector `v` to any given vector `w` of the same norm. -/
theorem exists_linearIsometryEquiv_apply_eq (h : finrank ℝ E = finrank ℝ F) {v : E} {w : F}
    (hvw : ‖v‖ = ‖w‖) : ∃ L : E ≃ₗᵢ[ℝ] F, L v = w := by
  let l : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr h)
  exact ⟨l.trans (ℝ ∙ (l v - w))ᗮ.reflection,
    Submodule.reflection_sub (by rw [l.norm_map, hvw])⟩

end TauCeti

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonzero real continuous linear functional becomes positive on any prescribed nonzero
vector after a linear isometry of the coordinates. -/
theorem exists_linearIsometryEquiv_pos_symm_apply (f : E →L[ℝ] ℝ) (hf : f ≠ 0)
    {v : E} (hv : v ≠ 0) : ∃ R : E ≃ₗᵢ[ℝ] E, 0 < f (R.symm v) := by
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ : ∃ w, 0 < f w := by
    rcases hq.lt_or_gt with h | h
    · exact ⟨-q, by simpa using h⟩
    · exact ⟨q, h⟩
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  set w' := (‖v‖ / ‖w‖) • w with hw'
  have hwn : ‖w'‖ = ‖v‖ := by
    rw [hw', norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp [norm_ne_zero_iff.mpr hw0]
  have hwpos : 0 < f w' := by
    rw [hw', map_smul, smul_eq_mul]
    exact mul_pos (div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw0)) hw
  obtain ⟨R, hR⟩ := TauCeti.exists_linearIsometryEquiv_apply_eq rfl hwn
  exact ⟨R, by rwa [R.symm_apply_eq.mpr hR.symm]⟩

end ContinuousLinearMap
