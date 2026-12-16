/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The chart derivative on the chart-local frame

The chart-local frame `Fⱼ` at `α` (`Riemannian.Tensor.chartLocalFrame`) is the inverse tangent
trivialization at `α` applied to the basis vectors `bⱼ` of the model space, and that
trivialization is the derivative of the extended chart at `α`. So the derivative of the extended
chart reads the frame as the basis: `de_x (Fⱼ(x)) = bⱼ` at every point `x` of the chart source
(`Riemannian.Tensor.mvfderiv_extChartAt_chartLocalFrame`). This is the forward twin of
`Riemannian.Tensor.mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame`, which
reads the inverse chart.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 3
  (coordinate frames).
-/

public section

open Bundle
open scoped Manifold

namespace Riemannian
namespace Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **The chart reads the chart-local frame as the basis of the model space.** At every point `x`
of the source of the chart at `α`, the derivative of the extended chart at `α` sends the
chart-local frame at `α` to the `Module.finBasis` basis of the model space. -/
theorem mvfderiv_extChartAt_chartLocalFrame (α : M) {x : M} (hx : x ∈ (chartAt H α).source)
    (j : Fin (Module.finrank ℝ E)) :
    mvfderiv I (extChartAt I α) x (chartLocalFrame (I := I) α j x) =
      Module.finBasis ℝ E j := by
  have h := (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_symmL (R := ℝ)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx) (Module.finBasis ℝ E j)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hx, ← chartLocalFrame_eq_symmL] at h
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact h

end Tensor
end Riemannian
