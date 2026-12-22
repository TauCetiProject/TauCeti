/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep

/-!
# Full columns and powers of the determinant at several places

Let `Φ` be a finite index type (of places) and `N : Φ → ℕ`. Let `μ`, `ν` be families of Young
diagrams with at most `N τ` rows at the place `τ`, such that `ν τ` is `μ τ` with `d τ` columns of
the full height `N τ` prepended. Deleting these columns (`TauCeti.BoundedSSYT.fullColumnsEquiv`)
matches the tableaux of the two shapes. Under this matching the representation of
`∏ τ, GL (Fin (N τ)) R` for `ν` and the exponents `e` of the determinants is the one for `μ` and the
exponents `e + d`, and the Gram matrices of the two contravariant forms agree. So over `ℂ` the
coordinate spaces of the two Weyl modules are isometric, compatibly with the two actions.

## Main definitions

* `TauCeti.DualWeylModule.WeylCoord.fullColumnsEquiv`: deleting the full columns, as a linear
  isometry between the coordinate spaces `WeylCoord N ν` and `WeylCoord N μ`.

## Main results

* `TauCeti.DualWeylModule.prodSchurMatrix_eq_prod_det_pow_smul_submatrix`: the multi-place Schur
  matrix for `ν` is `∏ τ, det (g τ) ^ d τ` times that for `μ`.
* `TauCeti.DualWeylModule.coe_prodSchurRep_eq_submatrix`: `prodSchurRep ν e` is
  `prodSchurRep μ (e + d)`.
* `TauCeti.DualWeylModule.prodGramMatrix_eq_submatrix`: the Gram matrices agree.

## Attribution

This is the several-place form of `TauCeti.DualWeylModule.schurMatrix_eq_det_pow_smul_submatrix` and
`TauCeti.DualWeylModule.gramMatrix_eq_submatrix`. In
`src/Lib/Weil/CompactLift/ThetaKernelDefs.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), the same change of exponent is part of the definition `New.IsLiftWeight`.
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {Φ : Type*} [Fintype Φ] {N d : Φ → ℕ} {μ ν : Φ → YoungDiagram}

section CommRing

variable {R : Type*} [CommRing R] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
  (h : ∀ τ, ∀ i < N τ, (ν τ).rowLen i = (μ τ).rowLen i + d τ)

/-- **Full columns of a multi-place Schur matrix.** If each `ν τ` is `μ τ` with `d τ` columns of the
full height `N τ` prepended, both with at most `N τ` rows, then the Schur matrix of a family `g` of
square matrices for `ν` is `∏ τ, det (g τ) ^ d τ` times that for `μ`, the tableaux being matched by
deleting the full columns. -/
theorem prodSchurMatrix_eq_prod_det_pow_smul_submatrix
    (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R) :
    prodSchurMatrix ν g = (∏ τ, (g τ).det ^ d τ) • (prodSchurMatrix μ g).submatrix
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ))
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)) := by
  ext T U
  simp only [prodSchurMatrix_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [schurMatrix_eq_det_pow_smul_submatrix (hμ τ) (hν τ) (h τ)]
  simp

/-- **Full columns of the multi-place Gram matrix.** If each `ν τ` is `μ τ` with `d τ` columns of
the full height `N τ` prepended, both with at most `N τ` rows, then the Gram matrix for `ν` is that
for `μ`, the tableaux being matched by deleting the full columns. -/
theorem prodGramMatrix_eq_submatrix :
    prodGramMatrix R N ν = (prodGramMatrix R N μ).submatrix
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ))
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)) := by
  ext T U
  simp only [prodGramMatrix_apply, submatrix_apply]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [gramMatrix_eq_submatrix (hμ τ) (hν τ) (h τ)]
  simp

/-- **Full columns are powers of the determinant.** If each `ν τ` is `μ τ` with `d τ` columns of the
full height `N τ` prepended, both with at most `N τ` rows, then `prodSchurRep ν e` is
`prodSchurRep μ (e + d)`, the tableaux being matched by deleting the full columns. -/
theorem coe_prodSchurRep_eq_submatrix [DecidableEq Φ] [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (ν τ))] (e : Φ → ℤ) (g : ∀ τ, GL (Fin (N τ)) R) :
    (prodSchurRep ν e g).val = (prodSchurRep μ (fun τ ↦ e τ + d τ) g).val.submatrix
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ))
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)) := by
  rw [coe_prodSchurRep_apply, coe_prodSchurRep_apply,
    prodSchurMatrix_eq_prod_det_pow_smul_submatrix hμ hν h, smul_smul, submatrix_smul,
    ← Finset.prod_mul_distrib]
  simp only [_root_.zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
    GeneralLinearGroup.val_det_apply, Pi.smul_apply]

end CommRing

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
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl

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
