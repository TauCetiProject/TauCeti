/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic

/-!
# The multi-place Gram polynomial map

For a finite set of places `Φ`, numbers of letters `N τ` and of columns `n τ`, and Young diagrams
`μ τ` with `(μ τ).colLen 0 ≤ n τ`, the multi-place Gram matrix `G = prodGramMatrix R N μ` defines
the `R`-linear map `TauCeti.DualWeylModule.prodGramPoly R N μ hμ` sending a vector `ξ` of the
multi-place Weyl module, indexed by families of semistandard tableaux, to its polynomial
`P(ξ) = ∑ T, (G *ᵥ ξ) T • ∏ τ, b_{T τ}` in the variables `Σ τ, Fin (N τ) × Fin (n τ)`, where
`b_{T τ}` is the standard bideterminant of `T τ` in the variables of the place `τ`. For one
place it is `TauCeti.DualWeylModule.gramPoly`.

## Main definitions

* `TauCeti.DualWeylModule.prodGramPoly`: the multi-place Gram polynomial map, with expansion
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
multi-place Weyl module of shapes `μ` to
`∑ T, (prodGramMatrix R N μ *ᵥ ξ) T • ∏ τ, rename (Sigma.mk τ) (b_{T τ})`. -/
noncomputable def prodGramPoly (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    ((∀ τ, BoundedSSYT (N τ) (μ τ)) → R) →ₗ[R] MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) R :=
  (Fintype.linearCombination R fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
    ∏ τ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))).comp
    (prodGramMatrix R N μ).mulVecLin

/-- Expansion of `prodGramPoly` in the products of standard bideterminants. -/
theorem prodGramPoly_apply (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    prodGramPoly R N μ hμ ξ = ∑ T, (prodGramMatrix R N μ *ᵥ ξ) T •
      ∏ τ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))) := by
  simp only [prodGramPoly, LinearMap.comp_apply, mulVecLin_apply,
    Fintype.linearCombination_apply]

end TauCeti.DualWeylModule
