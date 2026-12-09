/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.RepresentationTheory.Coinduced.Pairing
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# An invariant inner product on algebraic modular forms

Let `V` be a definite space over a CM field (all signs `1`), and `ρ` a representation of `G_∞` on
`W` whose coefficient representation `γ ↦ ρ((x⁻¹ γ x)_∞)` preserves a positive definite hermitian
form `B`. Then the algebraic modular forms of coefficients `ρ` carry a positive definite hermitian
form invariant under right translation by `G_f`: the class integral
`⟨φ, φ'⟩ = I_{Γ_{V,f}, K₀}(g ↦ B(φ(g), φ'(g)))` at the level `K₀` of integral points.

## Main results

* `TauCeti.FramedHermitianSpace.exists_isInvariantSesqForm_algebraicModularForms`: the invariant
  positive definite hermitian form.

## Provenance

Adapted from `New.Space.exists_isUnitary_formTranslation` in
[grh-lean’s Hecke eigenform file at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC), for an arbitrary coefficient representation with an
invariant positive definite form.
-/

public section

open NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {𝕜 W : Type*} [RCLike 𝕜] [AddCommGroup W] [Module 𝕜 W]

/-- **An invariant inner product on algebraic modular forms.** Let `V` be a definite space and
`B` a hermitian form on `W`, positive definite and invariant under the coefficient representation
of `ρ`. Then the algebraic modular forms of coefficients `ρ` carry a hermitian form, positive
definite and invariant under right translation by `G_f`. -/
theorem exists_isInvariantSesqForm_algebraicModularForms
    (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (ρ : Representation 𝕜 (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)) W)
    {B : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜} (hB : IsInvariantSesqForm (V.coefficientRep ρ) B)
    (hBs : B.IsSymm) (hBpos : ∀ w, w ≠ 0 → 0 < RCLike.re (B w w)) :
    ∃ B' : (V.algebraicModularForms ρ).toSubmodule →ₗ⋆[𝕜]
        (V.algebraicModularForms ρ).toSubmodule →ₗ[𝕜] 𝕜,
      IsInvariantSesqForm (V.algebraicModularForms ρ).toRepresentation B' ∧ B'.IsSymm ∧
        ∀ f, f ≠ 0 → 0 < RCLike.re (B' f f) := by
  -- The class integral at the level `K₀`, for which `(Γ_{V,f}, K₀)` has finite type.
  have hK : HasFiniteType V.finiteRationalEmbedding.range (integralAdelicUnitaryGroup E ι) := by
    rw [← finiteRationalPoints_def]
    exact (isUnitaryLevel_integralAdelicUnitaryGroup E ι).hasFiniteType_finiteRationalPoints V
  have hS := (V.algebraicModularForms_def ρ).le
  exact ⟨coindPairing B _ hS hK hB, isInvariantSesqForm_coindPairing _ hS hK hB,
    isSymm_coindPairing _ hS hK hB hBs, fun f hf ↦ re_coindPairing_self_pos _ hS hK hB hBpos hf⟩

end TauCeti.FramedHermitianSpace
