/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.OpenCell
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Block

/-!
# Bounds for the frame block of an element of the Bessel subgroup

Let `J` be the split form of `T` over `ℝ` or `ℂ`, and let `B(s)` be the block on the Bessel frame of
an element `s` of the Bessel subgroup `S` (`TauCeti.besselS`), which contains the unipotent Bessel
group (`TauCeti.besselU`). The frame Gram matrices (`Matrix.frameGram`) of a matrix `γ` and of
`s γ` are related by `B(s)ᴴ Z(s γ) = Z(γ)`. If `Z(s γ)` is invertible, this bounds `B(s)` by the
size of `Z(γ)` and of `Z(s γ)⁻¹`: if both frame Gram matrices are bounded in the open cell, then
`s` has a bounded frame block.

## Main results

* `TauCeti.norm_submatrix_besselFrame_le`: `‖B(s)‖ ≤ ‖Z(γ)‖ ‖Z(s γ)⁻¹‖`.
* `TauCeti.norm_submatrix_besselFrame_le_sq`: `‖B(s)‖ ≤ P ^ 2` if `Z(γ)` and `Z(s γ)` are bounded in
  the cell by `P`.

## References

* `TauCeti.norm_submatrix_besselFrame_le_sq` is ported from the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  file `src/New/Spanning/Bessel/SobolevBound.lean`, declaration
  `New.RealPlace.norm_frameMatrix_le_of_isBoundedInCell`; that
  project descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC).
  There `T` is `diag(1, -1)` over `ℂ`, the element is in the unipotent Bessel group and the entries
  of its frame block are bounded; here `T` is any matrix, over `ℝ` or `ℂ`, the element is in the
  Bessel subgroup and the operator norm of its frame block is bounded.
-/

public section

open Matrix Matrix.unitaryGroupOf TauCeti.Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) _)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The frame block of an element `s` of the Bessel subgroup** is bounded by the frame Gram
matrices of `γ` and `s γ`, for any matrix `γ`: if `Z(s γ)` is invertible, the block of `s` on the
frame has operator norm at most `‖Z(γ)‖ ‖Z(s γ)⁻¹‖`. -/
theorem norm_submatrix_besselFrame_le {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ besselS ϱ T)
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) (hsγ : IsUnit (frameGram T (mat(s) * γ))) :
    ‖mat(s).submatrix besselFrame besselFrame‖ ≤
      ‖frameGram T γ‖ * ‖(frameGram T (mat(s) * γ))⁻¹‖ := by
  have h : (mat(s).submatrix besselFrame besselFrame)ᴴ =
      frameGram T γ * (frameGram T (mat(s) * γ))⁻¹ := by
    rw [← conjTranspose_submatrix_mul_frameGram_mul hs γ,
      mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hsγ)]
  rw [← l2_opNorm_conjTranspose, h]
  exact l2_opNorm_mul _ _

/-- If the frame Gram matrices of `γ` and `s γ` are bounded in the open cell by `P`, for `s` in the
Bessel subgroup, then the block of `s` on the frame has operator norm at most `P ^ 2`. -/
theorem norm_submatrix_besselFrame_le_sq {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜} {P : ℝ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ besselS ϱ T)
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜} (hγ : (frameGram T γ).IsBoundedInCell P)
    (hsγ : (frameGram T (mat(s) * γ)).IsBoundedInCell P) :
    ‖mat(s).submatrix besselFrame besselFrame‖ ≤ P ^ 2 := by
  obtain ⟨-, hγ, -⟩ := isBoundedInCell_iff.1 hγ
  obtain ⟨hcell, -, hsγ, -⟩ := isBoundedInCell_iff.1 hsγ
  have hP : 0 ≤ P := (norm_nonneg _).trans hγ
  grw [norm_submatrix_besselFrame_le hs γ (mem_besselOpenCell_iff.1 hcell).1, hγ, hsγ, sq]

end TauCeti
