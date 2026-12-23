/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct

/-!
# Full columns and the coordinate spaces of Weyl modules

Let `Φ` be a finite index type (of places) and `N : Φ → ℕ`. Let `μ`, `ν` be families of Young
diagrams with at most `N τ` rows at the place `τ`, such that `ν τ` is `μ τ` with `d τ` columns of
the full height `N τ` prepended. Deleting these columns (`TauCeti.BoundedSSYT.fullColumnsEquiv`)
matches the tableaux of the two shapes, and the Gram matrices of the two contravariant forms agree
(`TauCeti.DualWeylModule.prodGramMatrix_eq_submatrix`). So the coordinate spaces of the two Weyl
modules over `ℂ` are isometric.

## Main definitions

* `TauCeti.DualWeylModule.WeylCoord.fullColumnsEquiv`: deleting the full columns, as a linear
  isometry between the coordinate spaces `WeylCoord N ν` and `WeylCoord N μ`.

## Main results

* `TauCeti.DualWeylModule.WeylCoord.coords_fullColumnsEquiv` and
  `TauCeti.DualWeylModule.WeylCoord.coords_fullColumnsEquiv_symm`: the isometry in coordinates.
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {Φ : Type*} [Fintype Φ] {N d : Φ → ℕ} {μ ν : Φ → YoungDiagram}

namespace WeylCoord

variable [DecidableEq Φ] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
  (h : ∀ τ, ∀ i < N τ, (ν τ).rowLen i = (μ τ).rowLen i + d τ)

/-- **Deleting full columns** as a linear isometry between coordinate spaces of Weyl modules. If
each `ν τ` is `μ τ` with `d τ` columns of the full height `N τ` prepended, both with at most `N τ`
rows, the coordinate of the image at a family of tableaux of the shapes `μ τ` is the coordinate at
the tableaux with the full columns put back. -/
noncomputable def fullColumnsEquiv : WeylCoord N ν ≃ₗᵢ[ℂ] WeylCoord N μ :=
  ((toCoords N ν).trans <| (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.piCongrRight fun τ ↦
      BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm).trans
    (toCoords N μ).symm).isometryOfInner fun x y ↦ by
    rw [inner_eq, inner_eq, prodGramMatrix_eq_submatrix hμ hν h, submatrix_mulVec_equiv,
      ← comp_equiv_symm_dotProduct]
    -- The underlying linear map is composition with the inverse matching of the tableaux.
    have hf (v : (∀ τ, BoundedSSYT (N τ) (ν τ)) → ℂ) : LinearMap.funLeft ℂ ℂ (Equiv.piCongrRight
        fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm v =
          v ∘ (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm :=
      funext fun _ ↦ LinearMap.funLeft_apply ..
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.funCongrLeft_apply, hf, Function.comp_def, Pi.star_def]

/-- The coordinates of the image of `x` under `fullColumnsEquiv` are those of `x` at the tableaux
with the full columns put back. -/
@[simp]
theorem coords_fullColumnsEquiv (x : WeylCoord N ν) :
    (fullColumnsEquiv hμ hν h x).coords = x.coords ∘ (Equiv.piCongrRight fun τ ↦
      BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm := by
  simp [fullColumnsEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft]

/-- The coordinates of the image of `x` under the inverse of `fullColumnsEquiv` are those of `x` at
the tableaux with the full columns deleted. -/
@[simp]
theorem coords_fullColumnsEquiv_symm (x : WeylCoord N μ) :
    ((fullColumnsEquiv hμ hν h).symm x).coords = x.coords ∘ (Equiv.piCongrRight fun τ ↦
      BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)) := by
  obtain ⟨y, rfl⟩ := (fullColumnsEquiv hμ hν h).surjective x
  rw [LinearIsometryEquiv.symm_apply_apply, coords_fullColumnsEquiv, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]

end WeylCoord

end TauCeti.DualWeylModule
