/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion

/-!
# The inclusion of `U(X₀)` in the split unitary group preserves the operator norm

Let `𝕜` be `ℝ` or `ℂ` (any `RCLike` field). The embedding `ι = TauCeti.splitInclusion ϱ N` of the
unitary group `U(κ)` of `X₀ = 𝕜^κ` into the unitary group of the split form of `diag(1_κ, -N)`
takes values in matrices that are unitary for the standard hermitian form
(`TauCeti.coe_splitInclusion_mem_unitaryGroup`). Hence left multiplication by `ι(h)` preserves the
`ℓ²` operator norm of `Matrix.Norms.L2Operator`.

## Main results

* `TauCeti.norm_splitInclusion_mul`: `‖ι(h) * u‖ = ‖u‖` for the `ℓ²` operator norm.

## References

* The statement follows the Lean project grh-lean (https://github.com/lsernau/grh-lean,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/DiscreteSeries/Bessel/Basic.lean`,
  declaration `New.RealPlace.norm_embedH_mul`, there over `ℂ` with `N = 1`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The inclusion of `U(X₀)` preserves the operator norm.** Left multiplication by the matrix of
`ι(h)` preserves the `ℓ²` operator norm, since that matrix is unitary for the standard hermitian
form. -/
theorem norm_splitInclusion_mul (N : 𝕜) (h : unitaryGroup κ 𝕜)
    (u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) :
    ‖((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) 𝕜) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) * u‖ = ‖u‖ :=
  CStarRing.norm_mem_unitary_mul u (coe_splitInclusion_mem_unitaryGroup h)

end TauCeti
