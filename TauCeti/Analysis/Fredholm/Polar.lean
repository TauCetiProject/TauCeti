/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# The polar decomposition of a Fredholm operator

Let `T = U |T|` be the polar decomposition of a bounded operator between Hilbert spaces. The polar
factor `U` has the same kernel as `T`, and its range is the closure of the range of `T`. The range
of a Fredholm operator is closed, so if `T` is Fredholm then so is `U`.

## Main results

* `ContinuousLinearMap.IsFredholm.polarFactor`: the polar factor of a Fredholm operator is
  Fredholm.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The polar factor of a Fredholm operator between Hilbert spaces is Fredholm: it has the same
kernel and, since the range of a Fredholm operator is closed, the same range. -/
theorem IsFredholm.polarFactor {T : E →L[𝕜] F} (hT : T.IsFredholm) :
    T.polarFactor.IsFredholm := by
  rw [TauCeti.isFredholm_iff_finite_ker_coker, T.ker_polarFactor, T.range_polarFactor,
    hT.isClosed_range.submodule_topologicalClosure_eq]
  exact ⟨hT.finite_ker, hT.finite_coker⟩

end ContinuousLinearMap
