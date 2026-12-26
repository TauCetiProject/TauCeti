/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-dimensional inner product spaces of equal dimension are isometric

Two finite-dimensional inner product spaces over `𝕜` of the same dimension are linearly isometric
(`LinearIsometryEquiv.ofFinrankEq`): match their standard orthonormal bases. This is the isometric
counterpart of Mathlib's `ContinuousLinearEquiv.ofFinrankEq`. For instance, an inner product space
of dimension one over `ℝ` is linearly isometric to the line `ℝ`.
-/

public section

open Module

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- A linear isometry equivalence between two finite-dimensional inner product spaces of the same
dimension, matching their standard orthonormal bases. -/
noncomputable def ofFinrankEq (h : finrank 𝕜 E = finrank 𝕜 F) : E ≃ₗᵢ[𝕜] F :=
  (stdOrthonormalBasis 𝕜 E).equiv (stdOrthonormalBasis 𝕜 F) (finCongr h)

end LinearIsometryEquiv
