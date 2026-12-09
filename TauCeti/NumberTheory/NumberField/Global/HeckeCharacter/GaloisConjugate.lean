/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic

/-!
# Galois conjugates of algebraic Hecke characters

Let `θ` be a character of the finite ideles of a number field `K` with open kernel, equal on
principal finite ideles to the embedding monomial `a ↦ ∏ τ, τ(a) ^ (-n τ)`. For an automorphism
`σ` of `ℂ`, the conjugate character `σ ∘ θ` again has open kernel and is the embedding monomial
with exponents `τ ↦ n (σ⁻¹ ∘ τ)` on principal finite ideles. The automorphism need not be
continuous.

## Main results

* `MonoidHom.coe_mapEquiv_comp_apply_unitEmbedding`: the value of `σ ∘ θ` at a principal finite
  idele.
* `MonoidHom.isOpen_ker_mapEquiv_comp_and_coe_apply_unitEmbedding`: `σ ∘ θ` is again an algebraic
  Hecke character, with exponents `τ ↦ n (σ⁻¹ ∘ τ)`.

## Provenance

Adapted from `New.AlgHeckeChar.conjugateBy` in
`grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC). See A. Weil, *On a certain type of characters of the idèle-class group of an
algebraic number-field* (1956).
-/

public section

open IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields

namespace MonoidHom

variable {K : Type*} [Field K] [NumberField K]

local notation "F" => (FiniteAdeleRing (𝓞 K) K)ˣ
local notation "ιf" => FiniteAdeleRing.unitEmbedding (𝓞 K) K

/-- If `θ` is the embedding monomial with exponents `-n` on principal finite ideles, then for an
automorphism `σ` of `ℂ`, so is `σ ∘ θ`, with the exponents `τ ↦ n (σ⁻¹ ∘ τ)`. -/
theorem coe_mapEquiv_comp_apply_unitEmbedding (θ : F →* ℂˣ) {n : (K →+* ℂ) → ℤ}
    (hθ : ∀ a : Kˣ, (θ (ιf a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ)) (σ : ℂ ≃+* ℂ)
    (a : Kˣ) :
    (((Units.mapEquiv (σ : ℂ ≃* ℂ) : ℂˣ →* ℂˣ).comp θ (ιf a) : ℂˣ) : ℂ) =
      ∏ τ : K →+* ℂ, τ (a : K) ^ (-n ((σ.symm : ℂ →+* ℂ).comp τ)) := by
  have h := AlgebraicInfinityType.map_coe_embeddingCharacter_apply (-n) σ a
  simp only [AlgebraicInfinityType.coe_embeddingCharacter_apply, Pi.neg_apply] at h
  rw [← h, ← hθ, MonoidHom.comp_apply, MonoidHom.coe_ofClass, Units.coe_mapEquiv,
    RingEquiv.coe_toMulEquiv]

/-- **Galois conjugates of algebraic Hecke characters.** If `θ` has open kernel and is the
embedding monomial with exponents `-n` on principal finite ideles, then for every automorphism
`σ` of `ℂ`, the character `σ ∘ θ` has open kernel and is the embedding monomial with exponents
`τ ↦ -n (σ⁻¹ ∘ τ)` on principal finite ideles. -/
theorem isOpen_ker_mapEquiv_comp_and_coe_apply_unitEmbedding (θ : F →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set F)) {n : (K →+* ℂ) → ℤ}
    (hθ : ∀ a : Kˣ, (θ (ιf a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ)) (σ : ℂ ≃+* ℂ) :
    IsOpen (((Units.mapEquiv (σ : ℂ ≃* ℂ) : ℂˣ →* ℂˣ).comp θ).ker : Set F) ∧
      ∀ a : Kˣ, (((Units.mapEquiv (σ : ℂ ≃* ℂ) : ℂˣ →* ℂˣ).comp θ (ιf a) : ℂˣ) : ℂ) =
        ∏ τ : K →+* ℂ, τ (a : K) ^ (-n ((σ.symm : ℂ →+* ℂ).comp τ)) :=
  ⟨by rwa [ker_mulEquiv_comp], coe_mapEquiv_comp_apply_unitEmbedding θ hθ σ⟩

end MonoidHom
