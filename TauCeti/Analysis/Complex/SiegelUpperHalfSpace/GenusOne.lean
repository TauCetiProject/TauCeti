/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
import TauCeti.LinearAlgebra.Matrix.Reindex

/-!
# The Siegel upper half space of genus one and the Möbius action

In genus one a period matrix is a `1 × 1` matrix `(τ)`, and the Siegel space `H_1` is the upper
half plane through `TauCeti.siegelUpperHalfSpaceOneEquiv`. A real block matrix
`M = [[a, b], [c, d]]`, indexed by `Fin 1 ⊕ Fin 1`, is read as a `2 × 2` matrix through
`finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2`. Under these identifications the automorphy factor
`C Ω + D` of the Siegel action is Mathlib's `UpperHalfPlane.denom`, `c τ + d`, and the fractional
linear action `(A Ω + B) (C Ω + D)⁻¹` is `(a τ + b) / (c τ + d)`. So the action of
`GSp⁺_2(ℝ)` on `H_1` is Mathlib's Möbius action of `GL (Fin 2) ℝ` on the upper half plane
(`TauCeti.siegelUpperHalfSpaceOneEquiv_symm_smul`): every genus-one statement about the Siegel
action, the automorphy factor or the slash operators built from them can be compared with its
classical counterpart through these lemmas.

## Main results

* `TauCeti.GSpPos.multiplier_eq_det_reindex` and `TauCeti.GSpPos.det_reindex_pos`: in genus one
  the multiplier of `γ ∈ GSp⁺_2(ℝ)` is the determinant of `γ` read as a `2 × 2` matrix, which is
  therefore positive.
* `TauCeti.det_siegelFactor_eq_denom`: in genus one, `det (C Ω + D)` is `c τ + d`.
* `TauCeti.siegelAction_apply_eq_num_div_denom`: in genus one, the entry of `M · Ω` is
  `(a τ + b) / (c τ + d)`.
* `TauCeti.siegelUpperHalfSpaceOneEquiv_symm_smul` and
  `TauCeti.smul_siegelUpperHalfSpaceOneEquiv`: the action of `GSp⁺_2(ℝ)` on `H_1` is the Möbius
  action on the upper half plane.
-/

public section

open Matrix UpperHalfPlane

namespace TauCeti

/-- **In genus one the multiplier is the determinant**: the multiplier `μ(γ)` of
`γ ∈ GSp⁺_2(ℝ)` is the determinant of `γ` read as a `2 × 2` matrix. -/
theorem GSpPos.multiplier_eq_det_reindex (γ : GSpPos (Fin 1) ℝ) :
    (GSpPos.multiplier (Fin 1) ℝ γ : ℝ) =
      (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv (γ : GL (Fin 1 ⊕ Fin 1) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [GSpPos.multiplier_apply, GSp.multiplier_eq_det, GeneralLinearGroup.val_det_apply]
  simp

/-- **In genus one a positive similitude has positive determinant**, read as a `2 × 2` matrix. -/
theorem GSpPos.det_reindex_pos (γ : GSpPos (Fin 1) ℝ) :
    0 < (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv (γ : GL (Fin 1 ⊕ Fin 1) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det :=
  GSpPos.multiplier_eq_det_reindex γ ▸ GSpPos.multiplier_pos γ

/-- **The genus-one automorphy factor is `c τ + d`**: for a real block matrix
`M = [[a, b], [c, d]]`, `det (C Ω + D) = c Ω₀₀ + d`, Mathlib's `UpperHalfPlane.denom` of `M` read
as a `2 × 2` matrix. -/
theorem det_siegelFactor_eq_denom (M : GL (Fin 1 ⊕ Fin 1) ℝ) (Ω : Matrix (Fin 1) (Fin 1) ℂ) :
    (siegelFactor (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) Ω).det =
      denom (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv M) (Ω 0 0) := by
  simp [-reindex_apply, denom, reindex_finSumFinEquiv_fin_one, det_unique, siegelFactor_def,
    Matrix.mul_apply, toBlocks₂₁, toBlocks₂₂]

/-- **The genus-one action is `(a τ + b) / (c τ + d)`**: for a real block matrix
`M = [[a, b], [c, d]]`, the entry of `M · Ω` is `(a Ω₀₀ + b) / (c Ω₀₀ + d)`, Mathlib's
`UpperHalfPlane.num` over `UpperHalfPlane.denom` of `M` read as a `2 × 2` matrix. -/
theorem siegelAction_apply_eq_num_div_denom (M : GL (Fin 1 ⊕ Fin 1) ℝ)
    (Ω : Matrix (Fin 1) (Fin 1) ℂ) (i j : Fin 1) :
    siegelAction (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) Ω i j =
      num (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv M) (Ω 0 0) /
        denom (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv M) (Ω 0 0) := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← det_siegelFactor_eq_denom]
  simp [-reindex_apply, num, reindex_finSumFinEquiv_fin_one, det_unique, siegelAction_def,
    siegelNumerator_def, Matrix.mul_apply, div_eq_mul_inv, toBlocks₁₁, toBlocks₁₂]

/-- **The action of `GSp⁺_2(ℝ)` on `H_1` is the Möbius action**: under
`TauCeti.siegelUpperHalfSpaceOneEquiv`, `γ · Ω` is Mathlib's action on the upper half plane of `γ`
read as a `2 × 2` matrix. -/
theorem siegelUpperHalfSpaceOneEquiv_symm_smul (γ : GSpPos (Fin 1) ℝ)
    (Ω : SiegelUpperHalfSpace 1) :
    siegelUpperHalfSpaceOneEquiv.symm (γ • Ω) =
      GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv (γ : GL (Fin 1 ⊕ Fin 1) ℝ) •
        siegelUpperHalfSpaceOneEquiv.symm Ω := by
  ext
  rw [coe_smul_of_det_pos <| by
    simpa only [GeneralLinearGroup.val_det_apply] using GSpPos.det_reindex_pos γ]
  simp [SiegelUpperHalfSpace.coe_smul, siegelAction_apply_eq_num_div_denom]

/-- **The Möbius action is the action of `GSp⁺_2(ℝ)` on `H_1`**: the form of
`TauCeti.siegelUpperHalfSpaceOneEquiv_symm_smul` read in the other direction. -/
theorem smul_siegelUpperHalfSpaceOneEquiv (γ : GSpPos (Fin 1) ℝ) (τ : UpperHalfPlane) :
    γ • siegelUpperHalfSpaceOneEquiv τ =
      siegelUpperHalfSpaceOneEquiv
        (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv (γ : GL (Fin 1 ⊕ Fin 1) ℝ) •
          τ) := by
  rw [← Equiv.symm_apply_eq, siegelUpperHalfSpaceOneEquiv_symm_smul, Equiv.symm_apply_apply]

end TauCeti
