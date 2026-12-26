/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup

/-!
# The inclusion of `U(X₀)` in the split unitary group is continuous and preserves the operator norm

Let `𝕜` be `ℝ` or `ℂ` (any `RCLike` field). The embedding `ι = TauCeti.splitInclusion ϱ N` of the
unitary group `U(κ)` of `X₀ = 𝕜^κ` into the unitary group of the split form of `diag(1_κ, -N)`
takes values in matrices that are unitary for the standard hermitian form
(`TauCeti.coe_splitInclusion_mem_unitaryGroup`). Hence left multiplication by `ι(h)` preserves the
`ℓ²` operator norm of `Matrix.Norms.L2Operator`. The matrix of `ι(h)` is a block matrix with
the blocks `h`, `1` and `0`, so `ι` is continuous.

## Main results

* `TauCeti.norm_splitInclusion_mul`: `‖ι(h) * u‖ = ‖u‖` for the `ℓ²` operator norm.
* `TauCeti.norm_inv_mul_splitInclusion`: `‖(u ι(h))⁻¹‖ = ‖u‖` in the unitary group of the split
  form of `diag(1_κ, -1)`.
* `TauCeti.continuous_splitInclusion`: `ι` is continuous.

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

/-- In the unitary group of the split form of `diag(1_κ, -1)`, the inverse of `u ι(h)` has the
`ℓ²` operator norm of `u`, since that form is unitary for the standard hermitian form. -/
theorem norm_inv_mul_splitInclusion (u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : 𝕜))))
    (h : unitaryGroup κ 𝕜) :
    ‖((((u * splitInclusion ϱ 1 h)⁻¹ : unitaryGroupOf _) : GL (BesselIndex ϱ κ) 𝕜) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜)‖ =
      ‖((u : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜)‖ := by
  rw [Subgroup.coe_inv,
    norm_val_inv_of_mem_unitaryGroupOf splitGram_middleGram_one_mem_unitary (u * _).property,
    Subgroup.coe_mul, Units.val_mul,
    CStarRing.norm_mul_mem_unitary _ (coe_splitInclusion_mem_unitaryGroup h)]

variable (ϱ) in
/-- **The inclusion of `U(X₀)` is continuous**, for the topology of the unitary group of the split
form as a subgroup of the general linear group: the matrix of `ι(h)` is a block matrix with the
blocks `h`, `1` and `0`, and `ι(h)⁻¹ = ι(h⁻¹)`. -/
@[fun_prop]
theorem continuous_splitInclusion (N : 𝕜) : Continuous (splitInclusion (κ := κ) ϱ N) := by
  have h_mat : Continuous fun h : unitaryGroup κ 𝕜 ↦
      ((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) 𝕜) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) := by
    simp only [coe_splitInclusion]
    fun_prop
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (Units.continuous_iff.2 ⟨h_mat, ?_⟩)
  refine (h_mat.comp continuous_inv).congr fun h ↦ ?_
  simp only [Function.comp_apply, map_inv, Subgroup.coe_inv]

end TauCeti
