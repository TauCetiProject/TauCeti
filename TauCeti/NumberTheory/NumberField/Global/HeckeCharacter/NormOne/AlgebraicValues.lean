/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ConjugateNorm
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PadicNorm
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FinitePart

/-!
# Values of base changes of characters of the CM norm-one torus

Let `E` be a CM field and `μ` a character of the norm-one ideles `U(1)(𝔸_E)`, trivial on the
rational points, of weight `e`: `μ(u) = ∏_w Φ_w(u_w)^{e(w)}` when the finite part of `u` is `1`,
where `Φ_w = w.embedding`. Its base change `y ↦ μ(y / conj y)`, restricted to the finite ideles, is
an algebraic Hecke character in the sense of `MonoidHom.exists_pow_eq_prod_of_isOpen_ker`: it has
open kernel, and on principal finite ideles it is `a ↦ ∏_τ τ(a)^{-n_τ}` with `n` the exponent `e(w)`
at `Φ_w` and `-e(w)` at its conjugate (`HeckeCharacter.normOneInfinityType`). The exponents at
conjugate embeddings add up to `0`, so every conjugate `σ(μ(y / conj y))` has absolute value `1`,
and its `p`-adic absolute values are given by `MonoidHom.norm_map_apply_eq_prod_of_isOpen_ker`.

The first statement follows from `HeckeCharacter.isOpen_ker_finitePart` and
`HeckeCharacter.coe_finitePart_unitEmbedding_of_infinityType_eq`, which hold for every Hecke
character.

## Main results

* `HeckeCharacter.isOpen_ker_finitePart_ofNormOne_and_coe_apply_unitEmbedding`: the base change of
  `μ` is algebraic on finite ideles, with infinity type `normOneInfinityType e`.
* `HeckeCharacter.exists_pow_finitePart_ofNormOne_eq_prod`: a power of each value is the monomial
  of an element of `E`.
* `HeckeCharacter.norm_map_finitePart_ofNormOne_eq_one`: `|σ(μ(y / conj y))| = 1` for every ring
  endomorphism `σ` of `ℂ`.
* `HeckeCharacter.norm_map_finitePart_ofNormOne_eq_prod`: the `p`-adic absolute values.

## Provenance

Adapted from `New.AutChar.HasWeight.baseChangeAlgebraic`, `baseChangeAlgebraic_exponent`,
`New.AutChar.HasWeight.norm_map_eq_one` and `New.AutChar.HasWeight.norm_padic_eq_prod` in
`grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC). See A. Weil, *On a certain type of characters of the idèle-class group of an
algebraic number-field* (1956).
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.IsCMField
open TauCeti.GlobalNumberFields

namespace TauCeti.GlobalNumberFields.HeckeCharacter

section NormOne

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

variable {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ}
variable (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
  x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1)
variable {e : InfinitePlace E → ℤ}
variable (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
  IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
  (χ x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ e w)

include he in
/-- **The base change of a character of the norm-one torus is algebraic.** If `μ` has
weight `e`, then `y ↦ μ(y / conj y)` on finite ideles has open kernel, and at the principal finite
idele of `a ∈ Eˣ` it is `∏_τ τ(a)^{-n_τ}`, with exponent `n_τ = e(w)` at `τ = w.embedding` and
`n_τ = -e(w)` at its conjugate. -/
theorem isOpen_ker_finitePart_ofNormOne_and_coe_apply_unitEmbedding :
    IsOpen (((ofNormOne χ hχ).finitePart : (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ).ker :
        Set (FiniteAdeleRing (𝓞 E) E)ˣ) ∧
      ∀ a : Eˣ, ((ofNormOne χ hχ).finitePart (FiniteAdeleRing.unitEmbedding (𝓞 E) E a) : ℂ) =
        ∏ τ : E →+* ℂ, τ (a : E) ^ (-normOneInfinityType e τ) :=
  ⟨isOpen_ker_finitePart _, coe_finitePart_unitEmbedding_of_infinityType_eq _
    (infinityType_ofNormOne_eq_toContinuous hχ he)⟩

include he in
/-- **A power of a value of the base change is a monomial.** There is `N > 0` such that for every
finite idele `y` some `γ ∈ Eˣ` has `y^N / γ` a unit at every finite place and
`μ(y / conj y)^N = ∏_τ τ(γ)^{-n_τ}`, with `n = normOneInfinityType e`. -/
theorem exists_pow_finitePart_ofNormOne_eq_prod :
    ∃ N : ℕ, 0 < N ∧ ∀ y : (FiniteAdeleRing (𝓞 E) E)ˣ,
      ∃ γ : Eˣ, y ^ N / FiniteAdeleRing.unitEmbedding (𝓞 E) E γ ∈
          FiniteAdeleRing.integralUnits (𝓞 E) E ∧
        ((ofNormOne χ hχ).finitePart y : ℂ) ^ N =
          ∏ τ : E →+* ℂ, τ (γ : E) ^ (-normOneInfinityType e τ) :=
  let h := isOpen_ker_finitePart_ofNormOne_and_coe_apply_unitEmbedding hχ he
  MonoidHom.exists_pow_eq_prod_of_isOpen_ker _ h.1 h.2

include he in
/-- **The conjugates of the values of the base change have absolute value one**: for
every ring endomorphism `σ` of `ℂ` and every finite idele `y`, `|σ(μ(y / conj y))| = 1`. -/
theorem norm_map_finitePart_ofNormOne_eq_one (σ : ℂ →+* ℂ) (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ‖σ ((ofNormOne χ hχ).finitePart y : ℂ)‖ = 1 := by
  obtain ⟨hopen, hθ⟩ := isOpen_ker_finitePart_ofNormOne_and_coe_apply_unitEmbedding hχ he
  have h := MonoidHom.norm_map_eq_ideleNorm_rpow _ hopen hθ
    (normOneInfinityType_add_conjugate e) σ y
  simpa using h

include he in
/-- **The `p`-adic absolute values of the base change.** For a ring homomorphism
`ι : ℂ →+* F` into a normed division ring that is a normed `ℚ_[p]`-algebra, `|ι(μ(y / conj y))|` is
the product over `τ` of `|(ι ∘ τ)(y)|^{-n_τ}`, with `ι ∘ τ` extended to the finite adeles and
`n = normOneInfinityType e`. -/
theorem norm_map_finitePart_ofNormOne_eq_prod {F : Type*} [NormedDivisionRing F] (p : ℕ)
    [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F) (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ‖ι ((ofNormOne χ hχ).finitePart y : ℂ)‖ = ∏ τ : E →+* ℂ,
      ‖(ι.comp τ).finiteAdeleRingExtension p (y : FiniteAdeleRing (𝓞 E) E)‖ ^
        (-normOneInfinityType e τ) := by
  obtain ⟨hopen, hθ⟩ := isOpen_ker_finitePart_ofNormOne_and_coe_apply_unitEmbedding hχ he
  exact MonoidHom.norm_map_apply_eq_prod_of_isOpen_ker p _ hopen hθ ι y

end NormOne

end TauCeti.GlobalNumberFields.HeckeCharacter
