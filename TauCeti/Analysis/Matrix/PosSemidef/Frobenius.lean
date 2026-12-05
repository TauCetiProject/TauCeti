/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Frobenius-norm bounds for positive-semidefinite matrices

A positive-semidefinite matrix `z : Matrix n n 𝕜` over an `RCLike` field `𝕜` is at least as close
to the identity `1` as its square `z * z` in Frobenius norm (`‖z - 1‖ ≤ ‖z * z - 1‖`). The
difference `(z * z - 1)ᴴ * (z * z - 1) - (z - 1)ᴴ * (z - 1)` factors as
`(z - 1)ᴴ * (zᴴ * z + (z + z)) * (z - 1)`, which is positive semidefinite and therefore has
nonnegative real trace.

## Main results

* `TauCeti.norm_sub_one_le_norm_mul_self_sub_one_of_posSemidef`:
  `z.PosSemidef → ‖z - 1‖ ≤ ‖z * z - 1‖` in Frobenius norm.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.norm_sub_one_le_norm_mul_self_sub_one` in
  `src/New/Appendix/DiscreteSeries/Localization.lean`, generalized from `ℂ` to any `[RCLike 𝕜]`.
-/

public section

open Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius

namespace TauCeti

/-- A positive-semidefinite matrix `z` over an `RCLike` field is at least as close to `1` as
`z * z` in Frobenius norm: `‖z - 1‖ ≤ ‖z * z - 1‖`. -/
theorem norm_sub_one_le_norm_mul_self_sub_one_of_posSemidef {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {z : Matrix n n 𝕜} (hz : z.PosSemidef) :
    ‖z - 1‖ ≤ ‖z * z - 1‖ := by
  have h_pos : ((z - 1)ᴴ * (zᴴ * z + (z + z)) * (z - 1)).PosSemidef :=
    ((Matrix.posSemidef_conjTranspose_mul_self z).add (hz.add hz)).conjTranspose_mul_mul_same _
  have h_diff : (z - 1)ᴴ * (zᴴ * z + (z + z)) * (z - 1) =
      (z * z - 1)ᴴ * (z * z - 1) - (z - 1)ᴴ * (z - 1) := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_one, hz.isHermitian.eq]
    noncomm_ring
  have h_trace : 0 ≤ ‖z * z - 1‖ ^ 2 - ‖z - 1‖ ^ 2 := by
    rw [← Matrix.re_trace_conjTranspose_mul_self (z * z - 1),
      ← Matrix.re_trace_conjTranspose_mul_self (z - 1), ← map_sub, ← trace_sub, ← h_diff]
    exact (RCLike.nonneg_iff.mp h_pos.trace_nonneg).1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp h_trace)

end TauCeti
