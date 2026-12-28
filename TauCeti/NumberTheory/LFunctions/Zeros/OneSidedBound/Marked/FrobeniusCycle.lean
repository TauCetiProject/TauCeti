/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.ScalingExponent
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Localization
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DivisorConstant
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.LargeDegree

import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.ResidueField
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.CycleScales
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FrobeniusOrbit
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Galois
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
import TauCeti.NumberTheory.NumberField.Cyclotomic.InertCongruence
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.Basic

/-!
# The Frobenius cycle of a marked prime

Let `p` be a prime inert in the quadratic base `K = ℚ(√-d)` and `ι : ℂ →+* F` an embedding into an
ultrametric normed field over `ℚ_[p]`, with valuation ring `𝒪 = ι.integralScalarSubring`. Fix a
level `s` of the cyclotomic host tower `E = P.hostField s` and a finite prime `l` of `𝓞 E`.
For every cyclotomic place label `σ` that induces `l` or its complex conjugate `l.conjPlace`, the
*directed embedding* `Parameters.embeddingToward` is `P.hostEmbedding s σ` if `σ` induces `l` and
its complex conjugate otherwise, so that it always induces `l`. It therefore extends to a ring
homomorphism `Parameters.letterEmbedding` from the local ring `Localization.AtPrime l.asIdeal` to
`𝒪`. When `l` is split (`l.conjPlace ≠ l`) and `e` is odd, advancing `σ` by the signed label
`u(-p ^ e)` swaps `l` and `l.conjPlace` and changes `letterEmbedding` to its `p ^ e`-th power
modulo `p` (`Parameters.natCast_dvd_letterEmbedding_sub_pow`).

For admissible data `D`, an exceptional prime `p`, and a split prime `l` above `p`, any orbit `t`
of length `N = orderOf (u(-p)) / o₀(p)` under multiplication by `u(-p ^ o₀(p))` inside the labels
inducing `l` or `l.conjPlace` therefore yields a `TauCeti.FrobeniusCycle` over
`Localization.AtPrime l.asIdeal` and `𝒪` with prime `p`, exponent `o₀(p)`, and alternating parities
given by whether `t i` induces `l` (`AdmissibleData.IsExceptional.exists_frobeniusCycle`).
At a small exceptional prime (`p ≤ D.x₁`) this cycle satisfies the large-degree condition
(`AdmissibleData.IsExceptional.isLargeDegree_of_frobeniusCycle`), and its divisor constant is
bounded by the Hecke scaling exponent
(`AdmissibleData.three_mul_divisorConstant_le_of_heckeScalingExponent`).

## Main definitions

* `TauCeti.OneSidedBound.Parameters.embeddingToward`: the complex embedding at a label `σ`,
  conjugated when `σ` does not induce `l`.
* `TauCeti.OneSidedBound.Parameters.letterEmbedding`: its extension from
  `Localization.AtPrime l.asIdeal` to `ι.integralScalarSubring`.

## Main results

* `TauCeti.OneSidedBound.Parameters.natCast_dvd_letterEmbedding_sub_pow`: the Frobenius congruence
  modulo `p` between consecutive letter embeddings along a signed step `u(-p ^ e)` for odd `e`.
* `TauCeti.OneSidedBound.AdmissibleData.exists_aPlaces_orbit`: the a-places inducing `w_τ` or its
  conjugate form one orbit under `u(-p) ^ o₀(p)`.
* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional.exists_frobeniusCycle`: construction of the
  `FrobeniusCycle` over `Localization.AtPrime l.asIdeal` and `ι.integralScalarSubring`.
* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional.isLargeDegree_of_frobeniusCycle`: the
  large-degree condition for the Frobenius cycle of an exceptional prime `p ≤ D.x₁`.
* `TauCeti.OneSidedBound.AdmissibleData.three_mul_divisorConstant_le_of_heckeScalingExponent`: the
  divisor-constant bound in terms of `D.heckeScalingExponent`.

## Provenance

Adapted from `New/UpperBound/Divisibility/MarkOperator.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, declarations `New.Data.embeddingToward`,
`New.Data.letterEmbedding`, `New.Data.dvd_letterEmbedding_sub_pow`,
`New.Data.exists_orbit_of_mem_aPlaces`, `New.Data.IsMarked.exists_frobeniusCycle`,
`New.Data.isLargeDegree_of_le_card`, and `New.Data.three_mul_divisorConstant_le`.
-/

public noncomputable section

open Finset IsCyclotomicExtension IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.IsCMField Real
open scoped NumberField NNReal Pointwise

namespace TauCeti.OneSidedBound

namespace Parameters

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
    simp [ComplexEmbedding.conjugate, hemb, hcm]
  · rw [P.embeddingToward_of_eq s (by rw [hconj, h, conjPlace_conjPlace]),
      P.embeddingToward_of_ne s (by rw [h]; exact hl)]
    simp [ComplexEmbedding.conjugate, hemb, hcm]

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
    (IsLocalization.map (M := l.asIdeal.primeCompl)
      (T := ((ι.comp (P.embeddingToward s p ι l σ)).padicPrime p).asIdeal.primeCompl)
      (Localization.AtPrime ((ι.comp (P.embeddingToward s p ι l σ)).padicPrime p).asIdeal)
      (RingHom.id (𝓞 (P.hostField s)))
      (by rw [P.padicPrime_comp_embeddingToward s ι hσ]; exact le_rfl))

/-- On algebraic integers, `letterEmbedding` agrees with `embeddingToward`. -/
@[simp]
theorem coe_letterEmbedding_algebraMap (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    {l : HeightOneSpectrum (𝓞 (P.hostField s))} {σ : (ZMod (P.q₁ s))ˣ}
    (hσ : P.hostPadicPrime s p ι σ = l ∨ P.hostPadicPrime s p ι σ = l.conjPlace)
    (z : 𝓞 (P.hostField s)) :
    (P.letterEmbedding s p ι l σ hσ (algebraMap (𝓞 (P.hostField s)) _ z) : ℂ) =
      P.embeddingToward s p ι l σ (algebraMap (𝓞 (P.hostField s)) (P.hostField s) z) := by
  simp only [letterEmbedding, RingHom.comp_apply, IsLocalization.map_eq, RingHom.id_apply,
    RingHom.coe_localizationToIntegralScalars_algebraMap]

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
  simp only [letterEmbedding, RingHom.comp_apply, IsLocalization.map_mk', RingHom.id_apply,
    RingHom.coe_localizationToIntegralScalars_mk']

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
  have hp_not_unit : ¬ IsUnit (p : 𝒪) := by
    rw [ι.isUnit_integralScalarSubring_iff]
    simp only [Subring.coe_natCast, map_natCast, TauCeti.norm_natCast_p]
    exact (inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)).ne
  have hI_ne_top : I ≠ ⊤ := by
    rwa [Ideal.ne_top_iff_one, Ideal.mem_span_singleton, ← isUnit_iff_dvd_one]
  have : Nontrivial (𝒪 ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  have hrc : ringChar (𝒪 ⧸ I) = p := CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) <| by
    rw [← map_natCast red, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have : CharP (𝒪 ⧸ I) p := hrc ▸ ringChar.charP (𝒪 ⧸ I)
  let g := (autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm
    (P.placeOfInt s (-((p : ℤ) ^ e)))
  have hcop : p.Coprime (P.q₁ s) := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h ↦ by
    have hsplit := P.legendreSym_eq_one_of_dvd_q₁ h
    rw [hp] at hsplit
    omega
  have hunit : IsUnit ((-((p ^ e : ℕ) : ℤ) : ℤ) : ZMod P.q₀) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using
      ((ZMod.isUnit_iff_coprime (p ^ e) P.q₀).mpr
        ((hcop.coprime_dvd_right (P.q₀_dvd_q₁ s)).pow_left e)).neg
  have hroot : g (P.hostRoot s) = (P.hostRoot s ^ (p ^ e))⁻¹ := by
    have hcast : (-((p : ℤ) ^ e)) = -((p ^ e : ℕ) : ℤ) := by push_cast; ring
    simpa only [g, hcast, ite_eq_left hunit, zpow_neg, zpow_natCast] using
      P.autEquivPow_symm_placeOfInt_apply s (P.irreducible_cyclotomic_baseField s)
        (a := -((p ^ e : ℕ) : ℤ)) (P.isPrimitiveRoot_hostRoot s).pow_eq_one
  have hhom : red.comp (P.letterEmbedding s p ι l σ' hσ') =
      (iterateFrobenius (𝒪 ⧸ I) p e).comp (red.comp (P.letterEmbedding s p ι l σ hσ)) := by
    refine IsLocalization.ringHom_ext l.asIdeal.primeCompl (RingHom.ext fun z ↦ ?_)
    simp only [RingHom.comp_apply, iterateFrobenius_def]
    have hdiv : (p : 𝓞 (P.hostField s)) ∣ z ^ p ^ e -
        ((g.restrictScalars ℚ * (complexConj (P.hostField s)).restrictScalars ℚ) • z) :=
      (P.isPrimitiveRoot_hostRoot s).natCast_dvd_pow_sub_smul_complexConj_of_inert
        (P.inertiaDeg_span_natCast_baseField_of_legendreSym_eq_neg_one hp) he g hroot z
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
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hmapped)).symm
  have hy := RingHom.congr_fun hhom y
  simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow red] at hy
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy)

end LetterEmbedding

end Parameters

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} {D : AdmissibleData P vacuumBound x}

local notation "E" => P.hostField (22 * D.e)

/-- **Orbit of a-places above an inert prime.** Let `p` be inert in `K` with `o₀(p)` odd, and let
`τ ∈ D.aPlaces`. Let `N` be the order of `u(-p) ^ o₀(p)`. Then there is an injective map
`t : ZMod N → (ZMod (P.q₁ (22 * D.e)))ˣ` starting at `τ`, advancing by `u(-p ^ o₀(p))`, whose
range consists precisely of the a-places inducing `w_τ` or its conjugate. -/
theorem exists_aPlaces_orbit {F : Type*} [NormedDivisionRing F] {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F) (hp : legendreSym P.d p = -1) (ho₀ : Odd (P.o₀ p))
    {τ : (ZMod (P.q₁ (22 * D.e)))ˣ} (hτ : τ ∈ D.aPlaces) :
    let N := orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ)) ^ P.o₀ p)
    ∃ t : ZMod N → (ZMod (P.q₁ (22 * D.e)))ˣ,
      t 0 = τ ∧ Function.Injective t ∧
      (∀ i : ZMod N, t (i + 1) = P.placeOfInt (22 * D.e) (-((p : ℤ) ^ P.o₀ p)) * t i) ∧
      ∀ σ : (ZMod (P.q₁ (22 * D.e)))ˣ,
        σ ∈ Set.range t ↔
          σ ∈ D.aPlaces ∧
            (P.hostPadicPrime (22 * D.e) p ι σ = P.hostPadicPrime (22 * D.e) p ι τ ∨
              P.hostPadicPrime (22 * D.e) p ι σ =
                (P.hostPadicPrime (22 * D.e) p ι τ).conjPlace) := by
  let Q := (P.hostPadicPrime (22 * D.e) p ι τ).asIdeal
  let w := InfinitePlace.mk (P.hostField (22 * D.e)).val.toRingHom
  have hw : w.IsRamified ℚ := InfinitePlace.isRamified_of_isTotallyComplex ℚ w
  have hord := P.exists_signedFrobenius_fiber_cycle (s := 22 * D.e) Q hp τ w hw
  dsimp only at hord
  rw [← P.o₀_eq_orderOf_unitsMap_placeOfInt (22 * D.e) p] at hord
  obtain ⟨t, ht0, htinj, htsucc, htrange⟩ := hord
  refine ⟨t, ht0, htinj, ?_, ?_⟩
  · intro i
    rw [htsucc i, P.placeOfInt_neg_pow (22 * D.e) (p : ℤ) ho₀]
  · intro σ
    rw [htrange, Set.mem_ofPred_eq, D.mem_aPlaces, D.mem_aPlaces.mp hτ]
    have hconj : (P.hostPadicPrime (22 * D.e) p ι τ).conjPlace.asIdeal =
        TauCeti.NumberField.complexConjugationAt ℚ w hw • Q := by
      rw [(P.hostPadicPrime (22 * D.e) p ι τ).conjPlace_eq_complexConjugationAt_smul w hw,
        asIdeal_smul]
    have hshift : (P.hostPadicPrime (22 * D.e) p ι σ).asIdeal =
        (autEquivPow E (P.irreducible_cyclotomic_baseField (22 * D.e))).symm (τ / σ) • Q := by
      rw [← inv_div σ τ, map_inv, ← P.asIdeal_hostPadicPrime_mul, mul_div_cancel]
    constructor
    · rintro ⟨hred, hor⟩
      exact ⟨hred, hor.imp (fun h ↦ asIdeal_injective (hshift.trans h))
        (fun h ↦ asIdeal_injective (hshift.trans (h.trans hconj.symm)))⟩
    · rintro ⟨hred, hor⟩
      exact ⟨hred, hor.imp (fun h ↦ hshift.symm.trans (congrArg asIdeal h))
        (fun h ↦ hshift.symm.trans ((congrArg asIdeal h).trans hconj))⟩

/-- **The Frobenius cycle of an exceptional prime.** Let `p` be exceptional, `l` a split prime of
the host `E`, `orderOf (u(-p)) = o₀(p) * N`, and `t : ZMod N → (ZMod (P.q₁ (22 * D.e)))ˣ` a cycle
advancing by `u(-p ^ o₀(p))` whose members all induce `l` or `l.conjPlace`. Then the letter
embeddings `P.letterEmbedding (22 * D.e) p ι l (t i)` form a `FrobeniusCycle` over
`Localization.AtPrime l.asIdeal` and `ι.integralScalarSubring` with prime `p`, exponent `o₀(p)`,
and parity `isEven i = true ↔ w_{t i} = l`. -/
theorem IsExceptional.exists_frobeniusCycle {F : Type*} [NormedField F] [IsUltrametricDist F]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (h : D.IsExceptional p) {l : HeightOneSpectrum (𝓞 E)} (hl : l.conjPlace ≠ l)
    {N : ℕ} (h_order : orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) = P.o₀ p * N)
    {t : ZMod N → (ZMod (P.q₁ (22 * D.e)))ˣ}
    (ht_succ : ∀ i : ZMod N, t (i + 1) = P.placeOfInt (22 * D.e) (-((p : ℤ) ^ P.o₀ p)) * t i)
    (ht_ind : ∀ i : ZMod N,
      P.hostPadicPrime (22 * D.e) p ι (t i) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (t i) = l.conjPlace) :
    ∃ T : FrobeniusCycle (Localization.AtPrime l.asIdeal) ι.integralScalarSubring N,
      T.p = p ∧ T.e = P.o₀ p ∧
      (∀ i : ZMod N, T.isEven i = true ↔ P.hostPadicPrime (22 * D.e) p ι (t i) = l) ∧
      ∀ i : ZMod N, T.ι i = P.letterEmbedding (22 * D.e) p ι l (t i) (ht_ind i) := by
  classical
  have h11 : 11 ≤ p := P.eleven_le_of_legendreSym_ne_one (Fact.out : p.Prime).ne_zero
    h.legendreSym_ne_one
  have hw_sq : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg p)
  have hw_mem : ((Real.sqrt p : ℝ) : ℂ) ∈ ι.integralScalarSubring := by
    rw [RingHom.mem_integralScalarSubring]
    have hsq : ‖ι ((Real.sqrt p : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, ← map_pow, hw_sq, map_natCast, TauCeti.norm_natCast_p]
      exact (inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)).le
    nlinarith [norm_nonneg (ι ((Real.sqrt p : ℝ) : ℂ))]
  have : l.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    rcases ht_ind 0 with h0 | h0
    · rw [← h0]; infer_instance
    · refine (TauCeti.NumberField.liesOver_span_natCast_iff l.isPrime.ne_top).mpr ?_
      rw [← HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff l p, ← h0]
      exact P.natCast_mem_hostPadicPrime (22 * D.e) ι (t 0)
  refine ⟨{
    p := p
    prime := Fact.out
    e := P.o₀ p
    five_le_pow := (by omega : 5 ≤ p).trans (Nat.le_self_pow h.odd_o₀.pos.ne' p)
    ι := fun i ↦ P.letterEmbedding (22 * D.e) p ι l (t i) (ht_ind i)
    isEven := fun i ↦ decide (P.hostPadicPrime (22 * D.e) p ι (t i) = l)
    isEven_add_one := fun i ↦ ?_
    w := ⟨((Real.sqrt p : ℝ) : ℂ), hw_mem⟩
    w_sq := Subtype.ext hw_sq
    card_residueField := ?_
    dvd_ι_add_one_sub_pow := fun i y ↦
      P.natCast_dvd_letterEmbedding_sub_pow (22 * D.e) ι h.legendreSym_eq_neg_one hl
        h.odd_o₀ (ht_succ i) (ht_ind i) (ht_ind (i + 1)) y },
    rfl, rfl, fun i ↦ decide_eq_true_iff, fun _ ↦ rfl⟩
  · rw [ht_succ, P.hostPadicPrime_placeOfInt_neg_pow_mul_eq_conjPlace (22 * D.e) ι (t i)
      h.legendreSym_eq_neg_one h.odd_o₀]
    rcases ht_ind i with hi | hi <;> simp [hi, hl]
  · rw [h.natCard_residueField l.asIdeal, h_order, pow_mul]

/-- **Large-degree condition at an exceptional prime.** If `p ≤ D.x₁` is exceptional and `T` is a
Frobenius cycle with `T.p = p`, `T.e = o₀(p)`, and `orderOf (u(-p)) = o₀(p) * N`, then `T`
satisfies `IsLargeDegree` for the source rank `3 ^ D.e' + 1 - 2 ^ D.e`, degree `x * D.b`, block
size `D.ceilLogLifts p`, and proportion `1 / ((2 ^ D.e) ^ 2 * f)`. -/
theorem IsExceptional.isLargeDegree_of_frobeniusCycle {W R : Type*} [CommRing W] [IsLocalRing W]
    [CommRing R] {p N : ℕ} (h : D.IsExceptional p) (hp₁ : p ≤ D.x₁)
    (T : FrobeniusCycle W R N) (hTp : T.p = p) (hTe : T.e = P.o₀ p)
    (h_order : orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) = P.o₀ p * N) :
    T.IsLargeDegree (3 ^ D.e' + 1 - 2 ^ D.e) (x * D.b) (D.ceilLogLifts p)
      (1 / ((2 ^ D.e : ℝ) ^ 2 * Fintype.card (InfinitePlace E))) := by
  have hp : p.Prime := hTp ▸ T.prime
  have hp3 : 3 ≤ p := (by decide : 3 ≤ 11).trans
    (P.eleven_le_of_legendreSym_ne_one hp.ne_zero h.legendreSym_ne_one)
  have hlen : 2 ^ D.e ≤ P.o₀ p * N := by
    rw [← h_order]
    exact Nat.le_of_dvd (orderOf_pos _) (h.two_pow_dvd_orderOf_placeOfInt hp)
  have hN_le : N ≤ Fintype.card (InfinitePlace E) := by
    have hle : N ≤ orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ))) := by
      rw [h_order]
      exact Nat.le_mul_of_pos_left N h.odd_o₀.pos
    have hcard : Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ = Fintype.card (InfinitePlace E) :=
      (Fintype.card_congr (P.hostPlaceEquiv (22 * D.e))).symm
    exact hle.trans (orderOf_le_card_univ.trans_eq hcard)
  have ho₀_le : P.o₀ p ≤ Nat.clog p (2 ^ D.e) := by
    rw [← D.ceilLogLifts_def]
    exact h.o₀_le_ceilLogLifts
  obtain ⟨hr, hrk, hθ, hq, hbound⟩ := D.frobenius_cycle_degree_bounds hp3 hp₁ ho₀_le hlen hN_le
  have hqT : (T.q : ℝ) = (p : ℝ) ^ (P.o₀ p * N) := by
    rw [T.q_def, T.P_def, hTp, hTe, ← pow_mul, Nat.cast_pow]
  have hPT : (T.P : ℝ) = (p : ℝ) ^ P.o₀ p := by
    rw [T.P_def, hTp, hTe, Nat.cast_pow]
  rw [D.ceilLogLifts_def]
  refine ⟨hr, hrk, by simpa using hθ.1, by simpa using hθ.2, ?_, ?_⟩
  · exact_mod_cast (by simpa only [Nat.cast_mul, ← hqT] using hq :
      ((x * D.b : ℕ) : ℝ) ^ 4 ≤ (T.q : ℝ))
  · simpa only [hqT, hPT, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hbound

/-- **Divisor-constant bound at a marked prime.** For any Frobenius cycle `T` with `T.p = p` whose
even letters count the a-places inducing `l`, three times the divisor constant at the source rank
and degree `x * D.b` is at most `12 * D.heckeScalingExponent p ι l / (2 ^ D.e * p)`. -/
theorem three_mul_divisorConstant_le_of_heckeScalingExponent {W R F : Type*} [CommRing W]
    [IsLocalRing W] [CommRing R] [NormedDivisionRing F] {p N : ℕ} [NeZero N] [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F) {l : HeightOneSpectrum (𝓞 E)}
    (T : FrobeniusCycle W R N) (hTp : T.p = p)
    (h_exp : D.heckeScalingExponent p ι l =
      x * D.b * (Finset.univ.filter fun i : ZMod N ↦ T.isEven i = true).card) :
    3 * T.divisorConstant (3 ^ D.e' + 1 - 2 ^ D.e) (x * D.b) (D.ceilLogLifts p) ≤
      12 * (D.heckeScalingExponent p ι l : ℝ) / ((2 ^ D.e : ℝ) * p) := by
  have hx2 : 2 ≤ x := (by decide : 2 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
  have hm : 1 < 2 ^ D.e := Nat.one_lt_two_pow D.e_pos.ne'
  have hbound := T.three_mul_divisorConstant_le_of_rank_bounds (x * D.b) hx2 hm
    D.chainLength_sq_mem.2 D.rank_mem.1
  rw [hTp, ← D.ceilLogLifts_def] at hbound
  refine hbound.trans_eq ?_
  have hN : (N : ℝ) = 2 * ((Finset.univ.filter fun i : ZMod N ↦ T.isEven i = true).card : ℝ) := by
    exact_mod_cast T.two_mul_card_filter_isEven.symm
  rw [hN, h_exp]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

end AdmissibleData

end TauCeti.OneSidedBound
