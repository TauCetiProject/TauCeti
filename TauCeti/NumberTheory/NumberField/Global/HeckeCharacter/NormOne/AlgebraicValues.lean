/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.ContinuousMonoidHom
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ConjugateNorm
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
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
* `TauCeti.CMType.HasWeightTamePart.finitePart_ofNormOne_unitsOfAdicCompletion_ne_one`: for a
  weight supported at one infinite place, the base change is not `1` at a non-unit of a split
  finite place.

## Provenance

Adapted from `New.AutChar.HasWeight.baseChangeAlgebraic`, `baseChangeAlgebraic_exponent`,
`New.AutChar.HasWeight.norm_map_eq_one` and `New.AutChar.HasWeight.norm_padic_eq_prod` in
`grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC). See A. Weil, *On a certain type of characters of the idèle-class group of an
algebraic number-field* (1956).

`TauCeti.CMType.HasWeightTamePart.finitePart_ofNormOne_unitsOfAdicCompletion_ne_one` is adapted
from the valuation step of the proof of `New.AutChar.exists_pair_heckeCoeff_ne` in
`grh/src/Lib/GaloisRep/Main/AllRanks.lean` of grh-lean at
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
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

section Weight

open NumberField.IsCMField IsDedekindDomain.FiniteAdeleRing

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- **The base change of a character of weight supported at one place is nontrivial at split
non-units.** Let `ν` be a character of the norm-one ideles, trivial on the principal ones, of
weight `d` (read in `Φ`) and some tame part, with `d` supported at one infinite place `v₀` and
nonzero there. At a finite place `w` with `conj w ≠ w` and a non-unit `ϖ` of `E_w`, the base change
`y ↦ ν(y / conj y)` is not `1` at the finite idele `ϖ` concentrated at `w`. A power of `ϖ` is, up
to an integral unit, an element `γ ∈ E` with `(conj γ / γ) ^ d(v₀) = 1`; but `γ` has nonzero
valuation at `w` and valuation zero at `conj w`. -/
theorem _root_.TauCeti.CMType.HasWeightTamePart.finitePart_ofNormOne_unitsOfAdicCompletion_ne_one
    {Φ : CMType E}
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {d : InfinitePlace E → ℤ}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : U →ₜ* Circle} (hν : Φ.HasWeightTamePart d ψ ν)
    (hνp : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      Circle.toUnitsHom.comp ν x = 1)
    {v₀ : InfinitePlace E} (hsupp : ∀ v, v ≠ v₀ → Φ.weightToDefault d v = 0)
    (hd : Φ.weightToDefault d v₀ ≠ 0) {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : Valued.v (ϖ : w.adicCompletion E) ≠ 1) :
    (ofNormOne (Circle.toUnitsHom.comp ν) hνp).finitePart (unitsOfAdicCompletion E w ϖ) ≠ 1 := by
  intro hνy
  obtain ⟨N, hN, hpow⟩ := exists_pow_finitePart_ofNormOne_eq_prod hνp fun x hx ↦ by
    rw [ContinuousMonoidHom.comp_toFun, Circle.coe_toUnitsHom_apply]
    exact hν.coe_apply_of_toFiniteIdele_eq_one x hx
  obtain ⟨γ, hγ, hγpow⟩ := hpow (unitsOfAdicCompletion E w ϖ)
  rw [hνy, Units.val_one, one_pow, prod_zpow_neg_normOneInfinityType_of_support hsupp,
    ← map_zpow₀] at hγpow
  have hγ' : (complexConj E (γ : E) / γ) ^ Φ.weightToDefault d v₀ = 1 :=
    v₀.embedding.injective (by rw [hγpow.symm, map_one])
  -- The valuations of `γ` at `w` and at `conj w`.
  have hcomp (v : HeightOneSpectrum (𝓞 E)) :
      Valued.v ((unitsProj E v (unitsOfAdicCompletion E w ϖ) : v.adicCompletion E)) ^ N =
        v.valuation E (γ : E) := by
    have h := (mem_integralUnits_iff.mp hγ) v
    rw [← coe_unitsProj_apply, map_div, map_pow, unitsProj_unitEmbedding, Units.val_div_eq_div_val,
      Units.val_pow_eq_pow_val, map_div₀, map_pow] at h
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (div_eq_one_iff_eq (by simp)).mp h
  have h1 := hcomp w
  rw [unitsProj_unitsOfAdicCompletion] at h1
  have h2 := hcomp w.conjPlace
  rw [unitsProj_unitsOfAdicCompletion_of_ne hw, Units.val_one, map_one, one_pow] at h2
  have hconj : w.valuation E (complexConj E (γ : E)) = 1 := by
    rw [h2, ← HeightOneSpectrum.valuation_complexConj]
    -- `(complexConj E).toRingEquiv γ` is `complexConj E γ` by definition.
    rfl
  have h3 := congrArg (w.valuation E) hγ'
  rw [map_zpow₀, map_div₀, hconj, map_one, ← h1, one_div, inv_zpow, inv_eq_one, ← zpow_natCast,
    ← zpow_mul] at h3
  -- `Valued.v ϖ ≠ 1` has no nonzero power equal to `1`.
  rw [zpow_eq_one_iff_right₀ zero_le hϖ] at h3
  exact mul_ne_zero (by exact_mod_cast hN.ne') hd h3

end Weight

end TauCeti.GlobalNumberFields.HeckeCharacter
