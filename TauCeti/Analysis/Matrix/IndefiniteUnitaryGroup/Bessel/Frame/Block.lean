/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.OpenCell
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Block

/-!
# Bounds for the frame block of an element of the unipotent Bessel group

Let `J` be the split form of `T` over `ℝ` or `ℂ`, and let `B(u)` be the block on the Bessel frame of
an element `u` of the unipotent Bessel group `U` (`TauCeti.besselU`). The frame Gram matrices
(`Matrix.frameGram`) of `g` and of `u g` are related by `B(u)ᴴ Z(u g) = Z(g)`. If `Z(u g)` is
invertible, this bounds `B(u)` by the size of `Z(g)` and of `Z(u g)⁻¹`: an element of `U` that
connects two points with frame Gram matrices bounded in the open cell has a bounded frame block.

## Main results

* `TauCeti.norm_submatrix_besselFrame_le`: `‖B(u)‖ ≤ ‖Z(g)‖ ‖Z(u g)⁻¹‖`.
* `TauCeti.norm_submatrix_besselFrame_le_sq`: `‖B(u)‖ ≤ P ^ 2` if `Z(g)` and `Z(u g)` are bounded in
  the cell by `P`.

## References

* `TauCeti.norm_submatrix_besselFrame_le_sq` is ported from the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  file `src/New/Spanning/Bessel/SobolevBound.lean`, declaration
  `New.RealPlace.norm_frameMatrix_le_of_isBoundedInCell`; that
  project descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC).
  There `T` is `diag(1, -1)` over `ℂ` and the entries of `B(u)` are bounded; here `T` is any matrix,
  over `ℝ` or `ℂ`, and the operator norm of `B(u)` is bounded.
-/

public section

open Matrix Matrix.unitaryGroupOf TauCeti.Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) _)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The frame block of an element of the unipotent Bessel group** is bounded by the frame Gram
matrices of two points that it connects: if `Z(u g)` is invertible, the block of `u` on the frame
has operator norm at most `‖Z(g)‖ ‖Z(u g)⁻¹‖`. -/
theorem norm_submatrix_besselFrame_le {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜}
    {u : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T)
    (g : unitaryGroupOf (splitGram ϱ T)) (hug : IsUnit (frameGram T mat(u * g))) :
    ‖mat(u).submatrix besselFrame besselFrame‖ ≤
      ‖frameGram T mat(g)‖ * ‖(frameGram T mat(u * g))⁻¹‖ := by
  have h : (mat(u).submatrix besselFrame besselFrame)ᴴ =
      frameGram T mat(g) * (frameGram T mat(u * g))⁻¹ := by
    rw [← conjTranspose_submatrix_mul_frameGram_mul
        (besselU_le_partialUnitriangularSubgroup (ϱ + 1) hu) mat(g), ← Units.val_mul,
      ← Subgroup.coe_mul,
      mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hug)]
  rw [← l2_opNorm_conjTranspose, h]
  exact l2_opNorm_mul _ _

/-- If the frame Gram matrices of `g` and `u g` are bounded in the open cell by `P`, for `u` in the
unipotent Bessel group, then the block of `u` on the frame has operator norm at most `P ^ 2`. -/
theorem norm_submatrix_besselFrame_le_sq {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜} {P : ℝ}
    {u : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T)
    {g : unitaryGroupOf (splitGram ϱ T)} (hg : (frameGram T mat(g)).IsBoundedInCell P)
    (hug : (frameGram T mat(u * g)).IsBoundedInCell P) :
    ‖mat(u).submatrix besselFrame besselFrame‖ ≤ P ^ 2 := by
  obtain ⟨-, hg, -⟩ := isBoundedInCell_iff.1 hg
  obtain ⟨hcell, -, hug, -⟩ := isBoundedInCell_iff.1 hug
  have hP : 0 ≤ P := (norm_nonneg _).trans hg
  grw [norm_submatrix_besselFrame_le hu g (mem_besselOpenCell_iff.1 hcell).1, hg, hug, sq]

end TauCeti
