/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms

/-!
# Integral algebraic modular forms at a level with a character

Let `j : ℂ → F` be an embedding into an ultrametric normed field over `ℚ_[p]`, and let
`𝒪 ⊆ ℂ` be the valuation ring `{z | ‖j z‖ ≤ 1}`. On the standard definite hermitian space of a CM
field `E`, the module `TauCeti.CMType.integralFormsOfLevel` of forms of gauge at most `1`
(`TauCeti.CMType.integralFormsAt`) is built over the forms of a level with *trivial* character.

This file lifts that construction to a level `(K, χ)` with an arbitrary character `χ : K →* ℂ`:
`TauCeti.CMType.integralFormsOfLevelChar` is the `𝒪`-module of forms of level `(K, χ)` whose
`p`-adic coordinates have Weyl gauge at most `1` at every finite adelic point. The trivial
character recovers the existing module (`integralFormsOfLevel_eq_integralFormsOfLevelChar_one`).

The representative criterion `mem_integralFormsOfLevelChar_iff_forall_rep` reads integrality off
the coordinates of the values at integral representatives of the classes, exactly as in the
trivial case, under the extra hypothesis that `χ` takes values of absolute value `1` under `j`:
the character factor on each class block then leaves the gauge unchanged.

This is the gauge-integrality structure for the chain target forms, which carry the twist
character (`TauCeti.OneSidedBound.AdmissibleData.chainLevelChar`).

## Main definitions

* `TauCeti.CMType.integralFormsOfLevelChar`: the `𝒪`-module of forms of level `(K, χ)` of gauge at
  most `1` at the base point `1`.

## Main results

* `TauCeti.CMType.mem_integralFormsOfLevelChar`: membership through the gauge of the values.
* `TauCeti.CMType.integralFormsOfLevel_eq_integralFormsOfLevelChar_one`: the trivial character
  recovers `TauCeti.CMType.integralFormsOfLevel`.
* `TauCeti.CMType.mem_integralFormsOfLevelChar_iff_forall_rep`: integrality is tested on the
  coordinates of the values at integral representatives when `‖j (χ k)‖ = 1` for all `k`.

## Provenance

This follows `New.LevelPlaces.LevelForm.integralForms` of
`grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean`, the integral forms of a level form carrying
a character, in [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`. The trivial-character case
`TauCeti.CMType.mem_integralFormsOfLevel_iff_forall_rep`, whose proof shape this file follows,
lives in `TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms`.
-/

public section

open Matrix NumberField Representation TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e

variable {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)

local notation "𝒪" => RingHom.integralScalarSubring j
local notation "σ" => fun τ : InfinitePlace E ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))
-- The primes of `E` induced by the embeddings `σ τ`.
local notation "𝔓" => Set.range fun τ : InfinitePlace E ↦
  RingHom.padicPrime (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ))) p

variable (K : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))

/-- The `𝒪`-module of the **integral forms** of weight `(μ, e)`, level `K` and character `χ`:
those of gauge at most `1` at the base point `1`. The trivial character recovers
`TauCeti.CMType.integralFormsOfLevel`
(`TauCeti.CMType.integralFormsOfLevel_eq_integralFormsOfLevelChar_one`). -/
noncomputable def integralFormsOfLevelChar (χ : K →* ℂ) :
    Submodule 𝒪 ((X).algebraicModularFormsOfLevel ρ K χ) :=
  (Φ.integralFormsAt μ e p j 1).comap
    (((X).algebraicModularFormsOfLevel ρ K χ).subtype.restrictScalars 𝒪)

variable {K}

/-- A form of level `(K, χ)` is integral exactly when its value at every finite adelic point `g`
has gauge at most `1` at `g`. -/
@[simp]
theorem mem_integralFormsOfLevelChar {χ : K →* ℂ}
    {φ : (X).algebraicModularFormsOfLevel ρ K χ} :
    φ ∈ Φ.integralFormsOfLevelChar μ e p j K χ ↔
      ∀ g, weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g (φ.val.val g).coords ≤ 1 := by
  simp [integralFormsOfLevelChar]

/-- The forms of a level with the trivial character are the forms of
`TauCeti.CMType.integralFormsOfLevel`. -/
theorem integralFormsOfLevel_eq_integralFormsOfLevelChar_one :
    Φ.integralFormsOfLevel μ e p j K = Φ.integralFormsOfLevelChar μ e p j K 1 :=
  Submodule.ext fun _ ↦ by rw [mem_integralFormsOfLevel, mem_integralFormsOfLevelChar]

local notation "Classes" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X : Set (finiteAdelicUnitaryGroup E (Fin n))) K

/-- Let the level `K` be integral at the primes that the embeddings induce, and let the character
`χ` take values of absolute value `1` under `j`. Then a form of level `(K, χ)` is integral exactly
when its values at representatives integral at these primes have coordinates in `𝒪`: the character
factor on each class block leaves the gauge unchanged. -/
theorem mem_integralFormsOfLevelChar_iff_forall_rep {χ : K →* ℂ}
    {c : Classes → finiteAdelicUnitaryGroup E (Fin n)}
    (hKp : K ≤ integralOn E (Fin n) 𝔓)
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints K (c q) = q)
    (hcp : ∀ q, c q ∈ integralOn E (Fin n) 𝔓)
    (hχ : ∀ k : K, ‖j (χ k)‖ = 1)
    {φ : (X).algebraicModularFormsOfLevel ρ K χ} :
    φ ∈ Φ.integralFormsOfLevelChar μ e p j K χ ↔ ∀ q A, (φ.val.val (c q)).coords A ∈ 𝒪 := by
  simp only [RingHom.mem_integralScalarSubring]
  have hrep (q : Classes) := weylGauge_padicComponents_le_one_iff p σ (j := j) (μ := μ) (e := e)
    (hcp q) (φ.val.val (c q)).coords
  rw [mem_integralFormsOfLevelChar]
  refine ⟨fun h q ↦ (hrep q).1 (h (c q)), fun h g ↦ ?_⟩
  -- The gauge of the value is constant on the class `Γ c(q) K` of `g`; the character factor from
  -- the level part has absolute value `1` under `j`, so it drops out.
  rw [← (X).finiteRationalEmbedding_classRationalPart_mul_rep_mul K hc g,
    (((X).mem_algebraicModularFormsOfLevel_iff ρ).1 φ.property).2, WeylCoord.coords_smul,
    weylGauge_smul, hχ, one_mul, mem_coindV.1 φ.val.property,
    coords_coefficientRep_schurWeightRep_standard,
    weylGauge_padicComponents_mul p σ _ (hKp (Subtype.property _)),
    weylGauge_padicComponents_finiteRationalEmbedding_mul]
  exact (hrep _).2 (h _)

end TauCeti.CMType
