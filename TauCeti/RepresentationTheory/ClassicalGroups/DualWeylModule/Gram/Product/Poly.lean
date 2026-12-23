/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace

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
with these coordinates. For one place it is `TauCeti.DualWeylModule.gramPoly`.

## Main definitions

* `TauCeti.DualWeylModule.prodGramPoly`: the multi-place Gram polynomial map, with defining
  equation `TauCeti.DualWeylModule.prodGramPoly_def`, membership lemma
  `TauCeti.DualWeylModule.prodGramPoly_mem_multiDualWeylModule`, and expansion
  `TauCeti.DualWeylModule.prodGramPoly_apply`.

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

end TauCeti.DualWeylModule
