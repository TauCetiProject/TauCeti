/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace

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

private theorem finSumFinEquiv_symm_zero :
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 :=
  finSumFinEquiv_symm_apply_castAdd (n := 1) (0 : Fin 1)

private theorem finSumFinEquiv_symm_one :
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 :=
  finSumFinEquiv_symm_apply_natAdd (m := 1) (0 : Fin 1)

/-- **The genus-one automorphy factor is `c τ + d`**: for a real block matrix
`M = [[a, b], [c, d]]`, `det (C Ω + D) = c Ω₀₀ + d`, Mathlib's `UpperHalfPlane.denom` of `M` read
as a `2 × 2` matrix. -/
theorem det_siegelFactor_eq_denom (M : GL (Fin 1 ⊕ Fin 1) ℝ) (Ω : Matrix (Fin 1) (Fin 1) ℂ) :
    (siegelFactor (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) Ω).det =
      denom (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv M) (Ω 0 0) := by
  simp [det_unique, siegelFactor_def, denom, finSumFinEquiv_symm_zero, finSumFinEquiv_symm_one,
    Matrix.mul_apply, toBlocks₂₁, toBlocks₂₂]

/-- **The genus-one action is `(a τ + b) / (c τ + d)`**: for a real block matrix
`M = [[a, b], [c, d]]`, the entry of `M · Ω` is `(a Ω₀₀ + b) / (c Ω₀₀ + d)`, Mathlib's
`UpperHalfPlane.num` over `UpperHalfPlane.denom` of `M` read as a `2 × 2` matrix. -/
theorem siegelAction_apply_eq_num_div_denom (M : GL (Fin 1 ⊕ Fin 1) ℝ)
    (Ω : Matrix (Fin 1) (Fin 1) ℂ) (i j : Fin 1) :
    siegelAction (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) Ω i j =
      num (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv M) (Ω 0 0) /
        denom (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv M) (Ω 0 0) := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← det_siegelFactor_eq_denom, det_unique,
    siegelAction_def, Matrix.mul_apply, Fin.sum_univ_one, div_eq_mul_inv]
  simp [siegelNumerator_def, num, finSumFinEquiv_symm_zero, finSumFinEquiv_symm_one,
    Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂]

/-- **The action of `GSp⁺_2(ℝ)` on `H_1` is the Möbius action**: under
`TauCeti.siegelUpperHalfSpaceOneEquiv`, `γ · Ω` is Mathlib's action on the upper half plane of `γ`
read as a `2 × 2` matrix. -/
theorem siegelUpperHalfSpaceOneEquiv_symm_smul (γ : GSpPos (Fin 1) ℝ)
    (Ω : SiegelUpperHalfSpace 1) :
    siegelUpperHalfSpaceOneEquiv.symm (γ • Ω) =
      GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv (γ : GL (Fin 1 ⊕ Fin 1) ℝ) •
        siegelUpperHalfSpaceOneEquiv.symm Ω := by
  have hdet : 0 < (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv
      (γ : GL (Fin 1 ⊕ Fin 1) ℝ)).det.val := by
    have hγ := (mem_glpos _).1 (GSpPos.eq_GLPos.le γ.property)
    simpa [GeneralLinearGroup.val_det_apply, det_reindex_self] using hγ
  ext
  rw [coe_siegelUpperHalfSpaceOneEquiv_symm_apply, coe_smul_of_det_pos hdet,
    SiegelUpperHalfSpace.coe_smul, siegelAction_apply_eq_num_div_denom,
    coe_siegelUpperHalfSpaceOneEquiv_symm_apply]

/-- **The Möbius action is the action of `GSp⁺_2(ℝ)` on `H_1`**: the form of
`TauCeti.siegelUpperHalfSpaceOneEquiv_symm_smul` read in the other direction. -/
theorem smul_siegelUpperHalfSpaceOneEquiv (γ : GSpPos (Fin 1) ℝ) (τ : UpperHalfPlane) :
    γ • siegelUpperHalfSpaceOneEquiv τ =
      siegelUpperHalfSpaceOneEquiv
        (GeneralLinearGroup.reindex (n := Fin 2) ℝ finSumFinEquiv (γ : GL (Fin 1 ⊕ Fin 1) ℝ) •
          τ) := by
  rw [← Equiv.symm_apply_eq, siegelUpperHalfSpaceOneEquiv_symm_smul, Equiv.symm_apply_apply]

end TauCeti
