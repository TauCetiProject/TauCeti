/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.InducedPrime
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Localization
public import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime

import Mathlib.Algebra.CharP.Quotient
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.SignedFrobenius
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
import TauCeti.NumberTheory.Padics.Basic

/-!
# Directed and localized letter embeddings

Fix a prime `p`, an embedding `ι : ℂ →+* F` into an ultrametric normed field over `ℚ_[p]` and
the induced integral scalars `𝒪 = ι.integralScalarSubring`, the subring `{z : ℂ | ‖ι z‖ ≤ 1}` of
complex numbers carried into the valuation ring of `F`, a level `s` of the cyclotomic host tower
`E = P.hostField s`, and a finite prime `l` of `𝓞 E`. For every cyclotomic place label `σ` that
induces `l` or its complex conjugate `l.conjPlace`, the *directed embedding*
`Parameters.embeddingToward` is `P.hostEmbedding s σ` if `σ` induces `l` and its complex
conjugate otherwise, so that it always induces `l` (`Parameters.padicPrime_comp_embeddingToward`).
It therefore extends to a ring homomorphism `Parameters.letterEmbedding` from the local ring
`Localization.AtPrime l.asIdeal` to `𝒪`.

When `p` is inert in the quadratic base `K = ℚ(√-d)`, `l` is split (`l.conjPlace ≠ l`), and `e`
is odd, advancing `σ` by the signed label `u(-p ^ e)` swaps `l` and `l.conjPlace` and changes
`letterEmbedding` to its `p ^ e`-th power modulo `p`
(`Parameters.natCast_dvd_letterEmbedding_sub_pow`).

## Main definitions

* `TauCeti.OneSidedBound.Parameters.embeddingToward`: the complex embedding at a label `σ`,
  conjugated when `σ` does not induce `l`.
* `TauCeti.OneSidedBound.Parameters.letterEmbedding`: its extension from
  `Localization.AtPrime l.asIdeal` to `ι.integralScalarSubring`.

## Main results

* `TauCeti.OneSidedBound.Parameters.coe_letterEmbedding`: `letterEmbedding` is the restriction of
  `embeddingToward` to the local ring at `l`.
* `TauCeti.OneSidedBound.Parameters.padicPrime_comp_embeddingToward`: if `σ` induces `l` or its
  conjugate, then `embeddingToward` induces `l`.
* `TauCeti.OneSidedBound.Parameters.natCast_dvd_letterEmbedding_sub_pow`: the Frobenius congruence
  modulo `p` between consecutive letter embeddings along a signed step `u(-p ^ e)` for odd `e`.

## Provenance

Adapted from `New/UpperBound/Divisibility/MarkOperator.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, declarations `New.Data.embeddingToward`,
`New.Data.letterEmbedding`, and `New.Data.dvd_letterEmbedding_sub_pow`.
-/

public noncomputable section

open IsCyclotomicExtension IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.IsCMField
open scoped NumberField

namespace TauCeti.OneSidedBound.Parameters

section DirectedEmbedding

variable {F : Type*} [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

open Classical in
/-- The complex embedding of `P.hostField s` at the label `σ`, conjugated when `σ` does not induce
the prime `l`. -/
def embeddingToward (P : Parameters) (s p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) (l : HeightOneSpectrum (𝓞 (P.hostField s)))
    (σ : (ZMod (P.q₁ s))ˣ) : P.hostField s →+* ℂ :=
  if P.hostPadicPrime s p ι σ = l then (P.hostEmbedding s σ).toRingHom
  else ComplexEmbedding.conjugate (P.hostEmbedding s σ).toRingHom

/-- When `σ` induces `l`, `embeddingToward` is the host embedding at `σ`. -/
@[simp]
theorem embeddingToward_of_eq (P : Parameters) (s : ℕ) {ι : ℂ →+* F}
    {l : HeightOneSpectrum (𝓞 (P.hostField s))} {σ : (ZMod (P.q₁ s))ˣ}
    (h : P.hostPadicPrime s p ι σ = l) :
    P.embeddingToward s p ι l σ = (P.hostEmbedding s σ).toRingHom := by
  classical
  simp [embeddingToward, h]

/-- When `σ` does not induce `l`, `embeddingToward` is the conjugate of the host embedding
at `σ`. -/
@[simp]
theorem embeddingToward_of_ne (P : Parameters) (s : ℕ) {ι : ℂ →+* F}
    {l : HeightOneSpectrum (𝓞 (P.hostField s))} {σ : (ZMod (P.q₁ s))ˣ}
    (h : P.hostPadicPrime s p ι σ ≠ l) :
    P.embeddingToward s p ι l σ = ComplexEmbedding.conjugate (P.hostEmbedding s σ).toRingHom := by
  classical
  simp [embeddingToward, h]

/-- If `σ` induces `l` or its complex conjugate, then `embeddingToward` induces `l`. -/
theorem padicPrime_comp_embeddingToward (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    {l : HeightOneSpectrum (𝓞 (P.hostField s))} {σ : (ZMod (P.q₁ s))ˣ}
    (hσ : P.hostPadicPrime s p ι σ = l ∨ P.hostPadicPrime s p ι σ = l.conjPlace) :
    (ι.comp (P.embeddingToward s p ι l σ)).padicPrime p = l := by
  by_cases h : P.hostPadicPrime s p ι σ = l
  · rw [P.embeddingToward_of_eq s h, ← P.hostPadicPrime_def, h]
  · have h' : P.hostPadicPrime s p ι σ = l.conjPlace := hσ.resolve_left h
    let : FiniteDimensional ℚ (P.hostField s) := (P.instNumberFieldHostField s).to_finiteDimensional
    let : Algebra.IsIntegral ℚ (P.hostField s) := Algebra.IsIntegral.of_finite ℚ (P.hostField s)
    rw [P.embeddingToward_of_ne s h]
    have hstar :
        (ι.comp (ComplexEmbedding.conjugate (P.hostEmbedding s σ).toRingHom)).padicPrime p =
        ((ι.comp (P.hostEmbedding s σ).toRingHom).padicPrime p).conjPlace :=
      RingHom.padicPrime_comp_star p ι (P.hostEmbedding s σ).toRingHom
    rw [hstar, ← P.hostPadicPrime_def, h', conjPlace_conjPlace]

private theorem embeddingToward_shift_eq (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    {l : HeightOneSpectrum (𝓞 (P.hostField s))} (hp : legendreSym P.d p = -1)
    (hl : l.conjPlace ≠ l) {e : ℕ} (he : Odd e) {σ σ' : (ZMod (P.q₁ s))ˣ}
    (hnext : σ' = P.placeOfInt s (-((p : ℤ) ^ e)) * σ)
    (hσ : P.hostPadicPrime s p ι σ = l ∨ P.hostPadicPrime s p ι σ = l.conjPlace)
    (z : 𝓞 (P.hostField s)) :
    let g := (autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm
      (P.placeOfInt s (-((p : ℤ) ^ e)))
    P.embeddingToward s p ι l σ' (algebraMap (𝓞 (P.hostField s)) (P.hostField s) z) =
      P.embeddingToward s p ι l σ
        (algebraMap (𝓞 (P.hostField s)) (P.hostField s)
          ((g.restrictScalars ℚ * (complexConj (P.hostField s)).restrictScalars ℚ) • z)) := by
  intro g
  have hconj : P.hostPadicPrime s p ι σ' = (P.hostPadicPrime s p ι σ).conjPlace := by
    rw [hnext, P.hostPadicPrime_placeOfInt_neg_pow_mul_eq_conjPlace s ι σ hp he]
  have hemb (x : P.hostField s) : P.hostEmbedding s σ (g x) = P.hostEmbedding s σ' x := by
    simp only [P.hostEmbedding_apply, g, hnext, mul_comm _ σ, map_mul, AlgEquiv.mul_apply]
  have hcm (u : (ZMod (P.q₁ s))ˣ) (x : P.hostField s) :
      P.hostEmbedding s u (complexConj (P.hostField s) x) = star (P.hostEmbedding s u x) :=
    complexEmbedding_complexConj (P.hostField s) (P.hostEmbedding s u).toRingHom x
  have hact : (algebraMap (𝓞 (P.hostField s)) (P.hostField s)
      ((g.restrictScalars ℚ * (complexConj (P.hostField s)).restrictScalars ℚ) • z)) =
      g (complexConj (P.hostField s) (algebraMap (𝓞 (P.hostField s)) (P.hostField s) z)) := by
    rw [NumberField.algebraMap_smul_eq_apply, AlgEquiv.mul_apply,
      AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply]
  rw [hact]
  rcases hσ with h | h
  · rw [P.embeddingToward_of_ne s (by rw [hconj, h]; exact hl), P.embeddingToward_of_eq s h]
    simp [ComplexEmbedding.conjugate_coe_eq, hemb, hcm]
  · rw [P.embeddingToward_of_eq s (by rw [hconj, h, conjPlace_conjPlace]),
      P.embeddingToward_of_ne s (by rw [h]; exact hl)]
    simp [ComplexEmbedding.conjugate_coe_eq, hemb, hcm]

end DirectedEmbedding

section LetterEmbedding

variable {F : Type*} [NormedField F] [IsUltrametricDist F] {p : ℕ} [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F]

/-- For a label `σ` inducing `l` or its conjugate, the ring homomorphism from
`Localization.AtPrime l.asIdeal` to `ι.integralScalarSubring` extending `embeddingToward`. -/
def letterEmbedding (P : Parameters) (s p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) (l : HeightOneSpectrum (𝓞 (P.hostField s)))
    (σ : (ZMod (P.q₁ s))ˣ)
    (hσ : P.hostPadicPrime s p ι σ = l ∨ P.hostPadicPrime s p ι σ = l.conjPlace) :
    Localization.AtPrime l.asIdeal →+* ι.integralScalarSubring :=
  (RingHom.localizationToIntegralScalars (P.embeddingToward s p ι l σ) ι p).comp
    (Localization.localRingHom l.asIdeal
      ((ι.comp (P.embeddingToward s p ι l σ)).padicPrime p).asIdeal
      (RingHom.id (𝓞 (P.hostField s)))
      (by rw [Ideal.comap_id, P.padicPrime_comp_embeddingToward s ι hσ]))

/-- On algebraic integers, `letterEmbedding` agrees with `embeddingToward`. -/
@[simp]
theorem coe_letterEmbedding_algebraMap (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    {l : HeightOneSpectrum (𝓞 (P.hostField s))} {σ : (ZMod (P.q₁ s))ˣ}
    (hσ : P.hostPadicPrime s p ι σ = l ∨ P.hostPadicPrime s p ι σ = l.conjPlace)
    (z : 𝓞 (P.hostField s)) :
    (P.letterEmbedding s p ι l σ hσ (algebraMap (𝓞 (P.hostField s)) _ z) : ℂ) =
      P.embeddingToward s p ι l σ (algebraMap (𝓞 (P.hostField s)) (P.hostField s) z) := by
  simp only [letterEmbedding, RingHom.comp_apply, Localization.localRingHom_to_map,
    RingHom.id_apply, RingHom.coe_localizationToIntegralScalars_algebraMap]

/-- On all of `Localization.AtPrime l.asIdeal`, `letterEmbedding` agrees with `embeddingToward`. -/
theorem coe_letterEmbedding (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    {l : HeightOneSpectrum (𝓞 (P.hostField s))} {σ : (ZMod (P.q₁ s))ˣ}
    (hσ : P.hostPadicPrime s p ι σ = l ∨ P.hostPadicPrime s p ι σ = l.conjPlace)
    (y : Localization.AtPrime l.asIdeal) :
    (P.letterEmbedding s p ι l σ hσ y : ℂ) =
      P.embeddingToward s p ι l σ (algebraMap (Localization.AtPrime l.asIdeal) _ y) := by
  have hhom : ι.integralScalarSubring.subtype.comp (P.letterEmbedding s p ι l σ hσ) =
      (P.embeddingToward s p ι l σ).comp
        (algebraMap (Localization.AtPrime l.asIdeal) (P.hostField s)) :=
    IsLocalization.ringHom_ext l.asIdeal.primeCompl <| RingHom.ext fun z ↦ by
      simp only [RingHom.comp_apply, Subring.coe_subtype, P.coe_letterEmbedding_algebraMap,
        ← IsScalarTower.algebraMap_apply]
  exact RingHom.congr_fun hhom y

/-- On fractions `z / t`, `letterEmbedding` sends `z / t` to
`embeddingToward z / embeddingToward t`. -/
@[simp]
theorem coe_letterEmbedding_mk' (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    {l : HeightOneSpectrum (𝓞 (P.hostField s))} {σ : (ZMod (P.q₁ s))ˣ}
    (hσ : P.hostPadicPrime s p ι σ = l ∨ P.hostPadicPrime s p ι σ = l.conjPlace)
    (z : 𝓞 (P.hostField s)) (t : l.asIdeal.primeCompl) :
    (P.letterEmbedding s p ι l σ hσ
        (IsLocalization.mk' (Localization.AtPrime l.asIdeal) z t) : ℂ) =
      P.embeddingToward s p ι l σ (algebraMap (𝓞 (P.hostField s)) (P.hostField s) z) /
        P.embeddingToward s p ι l σ (algebraMap (𝓞 (P.hostField s)) (P.hostField s) t) := by
  simp only [letterEmbedding, RingHom.comp_apply, Localization.localRingHom_mk',
    RingHom.id_apply, RingHom.coe_localizationToIntegralScalars_mk']

/-- **Frobenius congruence between consecutive letter embeddings.** Let `p` be inert in the
quadratic base, `l` a split prime of `P.hostField s`, and `e` odd. If `σ' = u(-p ^ e) * σ` and
both `σ` and `σ'` induce `l` or its conjugate, then `letterEmbedding σ' y` is congruent modulo `p`
to `(letterEmbedding σ y) ^ (p ^ e)` for every `y` in `Localization.AtPrime l.asIdeal`. -/
theorem natCast_dvd_letterEmbedding_sub_pow (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    {l : HeightOneSpectrum (𝓞 (P.hostField s))} (hp : legendreSym P.d p = -1)
    (hl : l.conjPlace ≠ l) {e : ℕ} (he : Odd e) {σ σ' : (ZMod (P.q₁ s))ˣ}
    (hnext : σ' = P.placeOfInt s (-((p : ℤ) ^ e)) * σ)
    (hσ : P.hostPadicPrime s p ι σ = l ∨ P.hostPadicPrime s p ι σ = l.conjPlace)
    (hσ' : P.hostPadicPrime s p ι σ' = l ∨ P.hostPadicPrime s p ι σ' = l.conjPlace)
    (y : Localization.AtPrime l.asIdeal) :
    (p : ι.integralScalarSubring) ∣
      P.letterEmbedding s p ι l σ' hσ' y - P.letterEmbedding s p ι l σ hσ y ^ p ^ e := by
  let 𝒪 := ι.integralScalarSubring
  let I : Ideal 𝒪 := Ideal.span {(p : 𝒪)}
  let red : 𝒪 →+* 𝒪 ⧸ I := Ideal.Quotient.mk I
  have hp_not_unit : (p : 𝒪) ∈ nonunits 𝒪 := by
    rw [mem_nonunits_iff, ι.isUnit_integralScalarSubring_iff]
    simp only [Subring.coe_natCast, map_natCast]
    exact TauCeti.norm_natCast_p_lt_one.ne
  have : CharP (𝒪 ⧸ I) p := CharP.quotient 𝒪 p hp_not_unit
  let g := (autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm
    (P.placeOfInt s (-((p : ℤ) ^ e)))
  have hhom : red.comp (P.letterEmbedding s p ι l σ' hσ') =
      (iterateFrobenius (𝒪 ⧸ I) p e).comp (red.comp (P.letterEmbedding s p ι l σ hσ)) := by
    refine IsLocalization.ringHom_ext l.asIdeal.primeCompl (RingHom.ext fun z ↦ ?_)
    simp only [RingHom.comp_apply, iterateFrobenius_def]
    have hdiv := P.natCast_dvd_pow_sub_smul_placeOfInt_neg_pow_mul_complexConj s hp he z
    have hshift : P.letterEmbedding s p ι l σ' hσ' (algebraMap _ _ z) =
        P.letterEmbedding s p ι l σ hσ
          (algebraMap _ _ ((g.restrictScalars ℚ *
            (complexConj (P.hostField s)).restrictScalars ℚ) • z)) := by
      apply Subtype.ext
      rw [P.coe_letterEmbedding_algebraMap, P.coe_letterEmbedding_algebraMap]
      exact P.embeddingToward_shift_eq s ι hp hl he hnext hσ z
    rw [hshift]
    have hmapped := map_dvd ((P.letterEmbedding s p ι l σ hσ).comp (algebraMap _ _)) hdiv
    simp only [RingHom.comp_apply, map_natCast, map_sub, map_pow] at hmapped
    rw [← map_pow red]
    exact (Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mpr hmapped).symm
  have hy := RingHom.congr_fun hhom y
  simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow red] at hy
  exact Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mp hy

end LetterEmbedding

end TauCeti.OneSidedBound.Parameters
