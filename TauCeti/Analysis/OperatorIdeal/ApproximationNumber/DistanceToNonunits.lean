/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.DistanceToNonunits
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# The last approximation number of an operator in finite dimension

On a nonzero finite-dimensional space `E` of dimension `d`, a bounded operator of rank at most
`d - 1`, that is of rank less than `d`, is exactly a non-invertible one
(`ContinuousLinearMap.rank_lt_finrank_iff_not_isUnit`). The approximation number
`a_{d-1}(A)`, the distance from `A` to the maps of rank at most `d - 1`, is therefore the distance
from `A` to the non-invertible operators. Over `ℝ` or `ℂ` that distance is `‖A⁻¹‖⁻¹` by the
theorem of Gastinel and Kahan (`ContinuousLinearMap.isLeast_norm_of_not_isUnit_add`), so
`a_{d-1}(A) = ‖A⁻¹‖⁻¹` for every norm on `E` (`ContinuousLinearMap.singularValue_finrank_sub_one`).
For `A` not invertible, `Ring.inverse A = 0` and both sides vanish, and on the zero space both
sides vanish too.

For a Euclidean norm `a_{d-1}(A)` is the smallest singular value of `A`
(`ContinuousLinearMap.singularValue_eq_linearMap_singularValues`), and the identity is the classical
formula `σ_min(A) = ‖A⁻¹‖⁻¹`; the statement here holds for every norm.

## Main declarations

* `ContinuousLinearMap.singularValue_finrank_sub_one`: `a_{d-1}(A) = ‖A⁻¹‖⁻¹`.

## References

* J. W. Demmel, *On condition numbers and the distance to the nearest ill-posed problem*,
  Numer. Math. 51 (1987), 251–289, Theorem 1.
* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge Studies in Advanced Mathematics 13,
  Cambridge University Press (1987), §2.3.
-/

public section

open Module

namespace ContinuousLinearMap

/-- **The last approximation number is the distance to singularity.** On a finite-dimensional
space `E` over `ℝ` or `ℂ`, with any norm, the approximation number of index `finrank E - 1` of an
operator `A` is `‖A⁻¹‖⁻¹`. For `A` not invertible, `Ring.inverse A = 0` and both sides are `0`; on
the zero space both sides are `0` as well. -/
theorem singularValue_finrank_sub_one {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (A : E →L[𝕜] E) :
    A.singularValue (finrank 𝕜 E - 1) = ‖Ring.inverse A‖₊⁻¹ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton, Subsingleton.elim A 0]
  -- A map has rank at most `d - 1` exactly when it is not invertible.
  have hrank (R : E →L[𝕜] E) : R.rank ≤ (finrank 𝕜 E - 1 : ℕ) ↔ ¬IsUnit R := by
    rw [← rank_lt_finrank_iff_not_isUnit, ← Nat.sub_add_cancel (finrank_pos (R := 𝕜) (M := E)),
      Nat.add_sub_cancel, Nat.cast_add_one, ← not_le, Cardinal.natCast_add_one_le_iff, not_lt]
  -- A nearest non-invertible operator `A + Δ₀` is a best approximant of rank at most `d - 1`.
  obtain ⟨⟨Δ₀, hΔ₀, hnorm⟩, hmin⟩ := A.isLeast_norm_of_not_isUnit_add
  have hsub : ‖A - (A + Δ₀)‖₊ = ‖Ring.inverse A‖₊⁻¹ := by
    ext
    simpa using hnorm
  rw [← hsub, singularValue_eq_nnnorm_sub_iff ((hrank _).2 hΔ₀), hsub]
  intro R hR
  have hle : ‖Ring.inverse A‖⁻¹ ≤ ‖R - A‖ :=
    hmin ⟨R - A, by simpa using (hrank R).1 hR, rfl⟩
  rw [norm_sub_rev] at hle
  exact_mod_cast hle

end ContinuousLinearMap
