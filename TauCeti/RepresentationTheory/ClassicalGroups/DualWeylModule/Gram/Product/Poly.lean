/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion

/-!
# The multi-place Gram polynomial map

For a finite set of places `Φ`, numbers of letters `N τ` and of columns `n τ`, and Young diagrams
`μ τ` with `(μ τ).colLen 0 ≤ n τ`, the multi-place Gram matrix `G = prodGramMatrix R N μ` defines
the `R`-linear map `TauCeti.DualWeylModule.prodGramPoly R N μ hμ` sending a vector `ξ` of the
multi-place Weyl module, indexed by families of semistandard tableaux, to its polynomial
`P(ξ) = ∑ T, (G *ᵥ ξ) T • ∏ τ, b_{T τ}` in the variables `Σ τ, Fin (N τ) × Fin (n τ)`, where
`b_{T τ}` is the standard bideterminant of `T τ` in the variables of the place `τ`. It is
multiplication by `G` followed by the map sending coordinates in the standard basis
`TauCeti.DualWeylModule.multiStandardBasis` of the multi-place dual Weyl module to the polynomial
with these coordinates. On a product vector `T ↦ ∏ τ, ξ τ (T τ)` it is the product over the places
of the one-place Gram polynomials `TauCeti.DualWeylModule.gramPoly` of the `ξ τ`.

## Main definitions

* `TauCeti.DualWeylModule.prodGramPoly`: the multi-place Gram polynomial map, with defining
  equation `TauCeti.DualWeylModule.prodGramPoly_def`, membership lemma
  `TauCeti.DualWeylModule.prodGramPoly_mem_multiDualWeylModule`, and expansion
  `TauCeti.DualWeylModule.prodGramPoly_apply`.

## Main results

* `TauCeti.DualWeylModule.prodGramPoly_prod`: `prodGramPoly` sends a product vector
  `T ↦ ∏ τ, ξ τ (T τ)` to `∏ τ, rename (Sigma.mk τ) (gramPoly R (N τ) (μ τ) (hμ τ) (ξ τ))`.
* `TauCeti.DualWeylModule.prodGramPoly_kroneckerPi_schurMatrix_mulVec`: `prodGramPoly` turns the
  Schur action `ξ ↦ kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ)) *ᵥ ξ` of rectangular matrices
  `z τ` into the substitution `prodMvPolynomialMulLeft (fun τ ↦ (z τ)ᵀ)`.
* `TauCeti.DualWeylModule.range_prodGramPoly_of_isUnit` and
  `TauCeti.DualWeylModule.range_prodGramPoly`: when `prodGramMatrix R N μ` is invertible, for
  instance over any commutative `ℚ`-algebra, the range of `prodGramPoly` is the multi-place dual
  Weyl module.

## Provenance

The multi-place form of `New.toPoly` in `src/Lib/GLn/SchurModule/Basic.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open MvPolynomial Matrix

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ}

variable (R N) in
/-- The multi-place Gram polynomial map: the `R`-linear map sending a vector `ξ` of the
multi-place Weyl module of shapes `μ` to the element of the multi-place dual Weyl module with
coordinates `prodGramMatrix R N μ *ᵥ ξ` in the standard basis `multiStandardBasis R N hμ`, that is
`∑ T, (prodGramMatrix R N μ *ᵥ ξ) T • ∏ τ, rename (Sigma.mk τ) (b_{T τ})`
(`prodGramPoly_apply`). -/
noncomputable def prodGramPoly (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    ((∀ τ, BoundedSSYT (N τ) (μ τ)) → R) →ₗ[R] MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R :=
  (multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s).subtype ∘ₗ
    (multiStandardBasis R N hμ).equivFun.symm.toLinearMap ∘ₗ (prodGramMatrix R N μ).mulVecLin

/-- `prodGramPoly` is multiplication by `prodGramMatrix` followed by the inverse of the coordinate
map `equivFun` of `multiStandardBasis`. -/
theorem prodGramPoly_def (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    prodGramPoly R N μ hμ =
      (multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s).subtype ∘ₗ
        (multiStandardBasis R N hμ).equivFun.symm.toLinearMap ∘ₗ
          (prodGramMatrix R N μ).mulVecLin :=
  (rfl)

/-- Every polynomial in the image of `prodGramPoly` belongs to the multi-place dual Weyl module. -/
theorem prodGramPoly_mem_multiDualWeylModule (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    prodGramPoly R N μ hμ ξ ∈ multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s := by
  simp only [prodGramPoly_def, LinearMap.comp_apply, Submodule.subtype_apply, SetLike.coe_mem]

/-- Expansion of `prodGramPoly` in the products of standard bideterminants. -/
theorem prodGramPoly_apply (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    prodGramPoly R N μ hμ ξ = ∑ T, (prodGramMatrix R N μ *ᵥ ξ) T •
      ∏ τ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))) := by
  simp only [prodGramPoly_def, LinearMap.comp_apply, mulVecLin_apply, LinearEquiv.coe_toLinearMap,
    Module.Basis.equivFun_symm_apply, Submodule.subtype_apply, Submodule.coe_sum,
    Submodule.coe_smul, coe_multiStandardBasis]

/-- **`prodGramPoly` on product vectors.** The polynomial of the pure tensor `T ↦ ∏ τ, ξ τ (T τ)` is
the product over the places of the one-place Gram polynomials of the `ξ τ`, each in the variables of
its place. -/
theorem prodGramPoly_prod (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (ξ : ∀ τ, BoundedSSYT (N τ) (μ τ) → R) :
    prodGramPoly R N μ hμ (fun T ↦ ∏ τ, ξ τ (T τ)) =
      ∏ τ, rename (Sigma.mk τ) (gramPoly R (N τ) (μ τ) (hμ τ) (ξ τ)) := by
  rw [prodGramPoly_apply, prodGramMatrix_def, kroneckerPi_mulVec_prod]
  simp only [gramPoly_apply, map_sum, map_smul, Fintype.prod_sum, Finset.prod_smul]

/-- **Equivariance of `prodGramPoly`.** For rectangular matrices `z τ` with `N' τ` rows and `N τ`
columns, `prodGramPoly` turns the Schur action `ξ ↦ kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ))
*ᵥ ξ` into the substitution `prodMvPolynomialMulLeft (fun τ ↦ (z τ)ᵀ)`, by
`prodGramMatrix_mul_kroneckerPi_schurMatrix`. -/
theorem prodGramPoly_kroneckerPi_schurMatrix_mulVec {N' : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    prodGramPoly R N' μ hμ (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ)) *ᵥ ξ) =
      prodMvPolynomialMulLeft (fun τ ↦ (z τ)ᵀ) (prodGramPoly R N μ hμ ξ) := by
  simp only [prodGramPoly_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    mulVecLin_apply, Submodule.coe_subtype]
  rw [prodMvPolynomialMulLeft_multiStandardBasis_equivFun_symm, mulVec_mulVec,
    prodGramMatrix_mul_kroneckerPi_schurMatrix, ← mulVec_mulVec, mulVec_transpose,
    prodSchurMatrix_def]

/-- If the multi-place Gram matrix is invertible, the range of `prodGramPoly` is the multi-place
dual Weyl module. -/
theorem range_prodGramPoly_of_isUnit (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (hG : IsUnit (prodGramMatrix R N μ)) :
    LinearMap.range (prodGramPoly R N μ hμ) =
      multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨ξ, rfl⟩
    exact prodGramPoly_mem_multiDualWeylModule μ hμ ξ
  · obtain ⟨ξ, hξ⟩ :=
      mulVec_surjective_iff_isUnit.mpr hG ((multiStandardBasis R N hμ).equivFun ⟨x, hx⟩)
    exact ⟨ξ, by simp [prodGramPoly_def, hξ]⟩

/-- Over any commutative `ℚ`-algebra, in particular over any field of characteristic zero, the range
of `prodGramPoly` is the multi-place dual Weyl module, since the rational multi-place Gram matrix is
positive definite, hence invertible. -/
theorem range_prodGramPoly [Algebra ℚ R] (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    LinearMap.range (prodGramPoly R N μ hμ) =
      multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s := by
  classical
  have hG : IsUnit (prodGramMatrix ℚ N μ) :=
    (posDef_prodGramMatrix μ fun _ hx ↦ mul_self_pos.mpr hx).isUnit
  exact range_prodGramPoly_of_isUnit μ hμ
    (by simpa using hG.map (algebraMap ℚ R).mapMatrix)

end TauCeti.DualWeylModule
