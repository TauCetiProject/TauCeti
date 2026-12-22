/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.PrincipalPower

/-!
# Powers of algebraic Hecke character values

Let `θ` be a character of the finite ideles of a number field `K` with open kernel whose values
on principal finite ideles are `θ(γ) = ∏_τ τ(γ)^{-n_τ}`. Then one exponent `N ≥ 1` works for
every finite idele `y`: some `γ ∈ Kˣ` has `y ^ N / γ` a unit at every finite place and
`θ(y) ^ N = ∏_τ τ(γ)^{-n_τ}`. In particular `θ` takes algebraic values. This is the power
formula for characters of Weil type `A₀` (A. Weil, *Basic Number Theory*, Chapter VII, §3).

The hypotheses on `θ` have the form used in `MonoidHom.norm_map_eq_ideleNorm_rpow`.

## Main results

* `MonoidHom.exists_pow_eq_prod_of_isOpen_ker`: the power formula.
* `MonoidHom.isAlgebraic_apply_of_isOpen_ker`: algebraic values on principal ideles give
  algebraic values everywhere.
* `MonoidHom.isAlgebraic_apply_of_apply_unitEmbedding_eq_prod`: an algebraic Hecke character
  takes algebraic values.

## Provenance

Adapted from `New.AlgHeckeChar.exists_pow_eq_prod` in
`grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC). This file ports TauCetiProject/TauCeti#47233 by sqrt-of-2.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField

namespace MonoidHom

variable {K : Type*} [Field K] [NumberField K]

/-- **Powers of algebraic Hecke character values.** Let `θ` be a character of the finite ideles
with open kernel and values `θ(γ) = ∏_τ τ(γ)^{-n_τ}` on principal finite ideles. Then one
`N ≥ 1` has, for every finite idele `y`, some `γ ∈ Kˣ` with `y ^ N / γ` a unit at every finite
place and `θ(y) ^ N = ∏_τ τ(γ)^{-n_τ}`. -/
theorem exists_pow_eq_prod_of_isOpen_ker (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) {n : AlgebraicInfinityType K}
    (hθ : ∀ a : Kˣ, (θ (unitEmbedding (𝓞 K) K a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ y : (FiniteAdeleRing (𝓞 K) K)ˣ,
      ∃ γ : Kˣ, y ^ N / unitEmbedding (𝓞 K) K γ ∈ integralUnits (𝓞 K) K ∧
        (θ y : ℂ) ^ N = ∏ τ : K →+* ℂ, τ (γ : K) ^ (-n τ) := by
  obtain ⟨N, hN, h⟩ := θ.exists_pow_eq_apply_unitEmbedding_of_isOpen_ker hopen
  refine ⟨N, hN, fun y ↦ ?_⟩
  obtain ⟨γ, hval, he⟩ := h y
  refine ⟨γ, hval, ?_⟩
  rw [← hθ γ, ← Units.val_pow_eq_pow_val, he]

/-- A character of the finite ideles with open kernel takes algebraic values if it does so on
principal finite ideles. -/
theorem isAlgebraic_apply_of_isOpen_ker (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hθ : ∀ a : Kˣ, IsAlgebraic ℚ (θ (unitEmbedding (𝓞 K) K a) : ℂ))
    (y : (FiniteAdeleRing (𝓞 K) K)ˣ) : IsAlgebraic ℚ (θ y : ℂ) := by
  obtain ⟨N, hN, h⟩ := θ.exists_pow_eq_apply_unitEmbedding_of_isOpen_ker hopen
  obtain ⟨γ, -, hγ⟩ := h y
  have he : (θ y : ℂ) ^ N = (θ (unitEmbedding (𝓞 K) K γ) : ℂ) := by
    rw [← Units.val_pow_eq_pow_val, hγ]
  exact IsAlgebraic.of_pow hN (he ▸ hθ γ)

/-- **Algebraic Hecke characters take algebraic values.** A character of the finite ideles with
open kernel and values `θ(γ) = ∏_τ τ(γ)^{-n_τ}` on principal finite ideles takes algebraic values
at every finite idele. -/
theorem isAlgebraic_apply_of_apply_unitEmbedding_eq_prod (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) {n : AlgebraicInfinityType K}
    (hθ : ∀ a : Kˣ, (θ (unitEmbedding (𝓞 K) K a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ))
    (y : (FiniteAdeleRing (𝓞 K) K)ˣ) : IsAlgebraic ℚ (θ y : ℂ) :=
  θ.isAlgebraic_apply_of_isOpen_ker hopen (fun a ↦ by
    simpa only [hθ, AlgebraicInfinityType.coe_embeddingCharacter_apply, Pi.neg_apply] using
      (-n).isAlgebraic_embeddingCharacter_apply a) y

end MonoidHom
