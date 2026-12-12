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

Let `θ` be a character of the finite ideles of a number field `K` of infinity type `n`: on
principal finite ideles, `θ(a) = ∏ τ, τ(a) ^ (-n τ)`. For an automorphism `σ` of `ℂ`, the
conjugate character `σ ∘ θ` has infinity type `τ ↦ n (σ⁻¹ ∘ τ)`. Its kernel is that of `θ`
(`MonoidHom.ker_comp_of_injective`), so it is open when that of `θ` is, and `σ ∘ θ` is again an
algebraic Hecke character. The automorphism need not be continuous.

## Main results

* `MonoidHom.coe_unitsMap_comp_apply_unitEmbedding`: the value of `σ ∘ θ` at a principal finite
  idele.
* `MonoidHom.isOpen_ker_unitsMap_comp_and_coe_apply_unitEmbedding`: `σ ∘ θ` has open kernel and
  the conjugated infinity type.

## Provenance

Adapted from `New.AlgHeckeChar.conjugateBy` in
[grh-lean’s algebraic-value theory at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC). See A. Weil, *On a certain type of characters of
the idèle-class group of an algebraic number-field* (1956).
-/

public section

open IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields

namespace MonoidHom

variable {K : Type*} [Field K] [NumberField K]

local notation "F" => (FiniteAdeleRing (𝓞 K) K)ˣ
local notation "ιf" => FiniteAdeleRing.unitEmbedding (𝓞 K) K

/-- **Galois conjugates of algebraic Hecke characters.** If `θ` has infinity type `n`, that is
`θ(a) = ∏ τ, τ(a) ^ (-n τ)` on principal finite ideles, then for every automorphism `σ` of `ℂ`
the character `σ ∘ θ` has infinity type `τ ↦ n (σ⁻¹ ∘ τ)`. -/
theorem coe_unitsMap_comp_apply_unitEmbedding (θ : F →* ℂˣ) {n : (K →+* ℂ) → ℤ}
    (hθ : ∀ a : Kˣ, (θ (ιf a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ)) (σ : ℂ ≃+* ℂ)
    (a : Kˣ) :
    ((Units.map (σ : ℂ →* ℂ)).comp θ (ιf a) : ℂ) =
      ∏ τ : K →+* ℂ, τ (a : K) ^ (-n ((σ.symm : ℂ →+* ℂ).comp τ)) := by
  have h := congrArg Units.val (DFunLike.congr_fun
    (AlgebraicInfinityType.unitsMap_comp_embeddingCharacter (-n) σ) a)
  simpa only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_ofClass,
    AlgebraicInfinityType.coe_embeddingCharacter_apply, Pi.neg_apply, ← hθ] using h

/-- **Galois conjugates of algebraic Hecke characters**, in the form used by
`MonoidHom.norm_map_eq_ideleNorm_rpow`: if `θ` has open kernel and infinity type `n`, then for
every automorphism `σ` of `ℂ` the character `σ ∘ θ` has open kernel and infinity type
`τ ↦ n (σ⁻¹ ∘ τ)`. -/
theorem isOpen_ker_unitsMap_comp_and_coe_apply_unitEmbedding (θ : F →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set F)) {n : (K →+* ℂ) → ℤ}
    (hθ : ∀ a : Kˣ, (θ (ιf a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ)) (σ : ℂ ≃+* ℂ) :
    IsOpen (((Units.map (σ : ℂ →* ℂ)).comp θ).ker : Set F) ∧
      ∀ a : Kˣ, ((Units.map (σ : ℂ →* ℂ)).comp θ (ιf a) : ℂ) =
        ∏ τ : K →+* ℂ, τ (a : K) ^ (-n ((σ.symm : ℂ →+* ℂ).comp τ)) :=
  ⟨by rwa [MonoidHom.ker_comp_of_injective θ _ (Units.map_injective σ.injective)],
    θ.coe_unitsMap_comp_apply_unitEmbedding hθ σ⟩

end MonoidHom
