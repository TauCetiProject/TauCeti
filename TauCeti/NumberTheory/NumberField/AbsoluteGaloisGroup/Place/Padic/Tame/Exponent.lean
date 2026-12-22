/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# Tame exponents of inertia at a `p`-adic place of `Ω`

Let `K` be a number field, `Ω` a normal algebraically closed extension of `K`,
`e : Ω →+* PadicAlgCl p` an embedding, `v` the finite place of `K` induced by `e`,
`K_v = v.adicCompletion K`, and `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` the place of `Ω` induced by `e`. Let `I_A` be
the inertia group of `A` in `Gal(Ω/K)`.

For `m` prime to `p`, the Kummer character `σ ↦ σ(α)/α`, `α ^ m = a`, of the inertia group of `K_v`
is carried by `e` to a character `I_A →* μ_m(Ω)`. For `a` the image of `b ∈ K` it is
`s ↦ s(z)/z` for every `z ∈ Ω` with `z ^ m = b`, so it can be computed without completing `K`.

The character of a uniformizer measures the action of tame inertia at level `m`. Its values reduce
to `m`-th roots of unity in an algebraically closed field `F` over the residue field of `v`, and a
character `T` of the multiplicative group of `F` turns them into powers of `exp (2πi/m)`. The *tame
exponent* of `s ∈ I_A` at level `m` is the exponent of that power. The usual levels are
`m = N(v) ^ h - 1`, for which `μ_m` is the multiplicative group of the extension of degree `h` of
the residue field; they are prime to `p`
(`IsDedekindDomain.HeightOneSpectrum.coprime_absNorm_pow_sub_one`).

A reduction `φ : integralClosure (𝓞 K) Ω →ₐ[𝓞 K] F` at `A` is not unique, and the tame exponent
depends on it. So `TauCeti.PadicAlgCl.IsTameExponentAt` says that `a` is a tame exponent of `s` for
some reduction. The algebra structure of `F` over `𝓞 K` stands for the embedding of the residue
field of `v` in `F`: a homomorphism that vanishes on the maximal ideal of `A` vanishes on `v`.

## Main definitions

* `TauCeti.PadicAlgCl.inertiaKummerCharacterAt`: the Kummer character `I_A →* μ_m(Ω)` of an element
  of `K_vˣ`.
* `TauCeti.PadicAlgCl.IsTameExponentAt`: `a` is a tame exponent of `s ∈ Gal(Ω/K)` at level `m`.

## Main results

* `TauCeti.PadicAlgCl.coe_inertiaKummerCharacterAt_apply`: the value at `s` is `s(z)/z` for every
  `m`-th root `z ∈ Ω`.
* `TauCeti.PadicAlgCl.inertiaKummerCharacterAt_surjective`: the character of a uniformizer is
  surjective.
* `TauCeti.PadicAlgCl.inertiaKummerCharacterAt_congr`: the character of a uniformizer depends only
  on the place `A`, not on the embedding `e` or the uniformizer.
* `TauCeti.PadicAlgCl.isTameExponentAt_iff_of_isUniformizer`: tame exponents in terms of the Kummer
  character of any uniformizer of `K_v`.
* `TauCeti.PadicAlgCl.isTameExponentAt_iff`: tame exponents in terms of `s(z)/z`, for `z ^ m` a
  uniformizer in `K`.
* `TauCeti.PadicAlgCl.isTameExponentAt_congr`: tame exponents depend only on the place `A`, not on
  the embedding `e` that induces it.
* `TauCeti.PadicAlgCl.exists_isTameExponentAt`: every element of `I_A` has a tame exponent.
* `TauCeti.PadicAlgCl.exists_isTameExponentAt_one`: if `T` is faithful, some element has tame
  exponent `1`.

## References

Adapted from `New.GaloisRep.IsTameExponent` and `New.GaloisRep.exists_isTameExponent` in
`src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
exponent is defined by `s(z)/z`; here it is defined by the Kummer character of `K_v`, and the
formula is a theorem.

* J.-P. Serre, *Local Fields*, Chapter IV, §2 (tame inertia).
-/

public section

noncomputable section

open IsDedekindDomain NumberField PadicAlgCl ValuationSubring
open scoped ValuativeRel

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

section KummerCharacter

omit [Normal K Ω] [IsAlgClosed Ω] in
/-- A number prime to `p` is prime to the residue characteristic of `K_v`. -/
theorem coprime_ringChar_residueField {m : ℕ} (hm : m.Coprime p) :
    m.Coprime (ringChar 𝓀[Kᵥ]) := by
  have := TauCeti.charP_residueField Kᵥ p
  rwa [ringChar.eq 𝓀[Kᵥ] p]

omit [Normal K Ω] [IsAlgClosed Ω] in
/-- The embedding `ι⁻¹ ∘ e` of `Ω` in the algebraic closure of `K_v`. -/
private abbrev toAlgebraicClosure : Ω →+* AlgebraicClosure Kᵥ :=
  ((algebraicClosureEquiv K e).symm : PadicAlgCl p →+* AlgebraicClosure Kᵥ).comp e

/-- The embedding `ι⁻¹ ∘ e` identifies the `m`-th roots of unity of `Ω` with those of the algebraic
closure of `K_v`. -/
private def rootsOfUnityEquiv {m : ℕ} (hm : m ≠ 0) :
    rootsOfUnity m Ω ≃* rootsOfUnity m (AlgebraicClosure Kᵥ) :=
  haveI : NeZero m := ⟨hm⟩
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rootsOfUnityEquivOfPrimitiveRoots
    (toAlgebraicClosure K e).injective (HasEnoughRootsOfUnity.primitiveRoots_nonempty Ω m)

/-- The homomorphism from `I_A` to the inertia group of `K_v` given by the inverse of
`absoluteGaloisGroupEquivDecompositionSubgroup K e`. -/
private def inertiaHom : ((integerValuationSubring p).comap e).inertiaSubgroup K →*
    inertiaSubgroup Kᵥ :=
  ((absoluteGaloisGroupEquivDecompositionSubgroup K e).symm.toMonoidHom.comp
    (Subgroup.subtype _)).codRestrict _ fun s ↦
      (mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e _).mpr <| by
        simp

/-- **The Kummer character of inertia at a place of `Ω`.** For `m` prime to `p` and `a ∈ K_vˣ`, the
homomorphism `I_A →* μ_m(Ω)` that `e` identifies with the Kummer character
`TauCeti.inertiaKummerCharacter` of `a` on the inertia group of `K_v`
(`TauCeti.PadicAlgCl.apply_inertiaKummerCharacterAt`). -/
def inertiaKummerCharacterAt (m : ℕ) (hm : m.Coprime p) (a : (Kᵥ)ˣ) :
    ((integerValuationSubring p).comap e).inertiaSubgroup K →* rootsOfUnity m Ω :=
  ((rootsOfUnityEquiv K e
      (ne_zero_of_coprime_ringChar (coprime_ringChar_residueField K e hm))).symm :
      rootsOfUnity m (AlgebraicClosure Kᵥ) →* rootsOfUnity m Ω).comp
    ((inertiaKummerCharacter Kᵥ m (coprime_ringChar_residueField K e hm) a).comp (inertiaHom K e))

variable {K e} {m : ℕ} {hm : m.Coprime p}

/-- `e` carries the value of `inertiaKummerCharacterAt K e m hm a` at the image in `I_A` of an
inertial element `τ` of `G_{K_v}` to the value at `τ` of the Kummer character of `a`. -/
theorem apply_inertiaKummerCharacterAt {a : (Kᵥ)ˣ} {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : τ ∈ inertiaSubgroup Kᵥ) :
    e ((inertiaKummerCharacterAt K e m hm a ⟨absoluteGaloisGroupEquivDecompositionSubgroup K e τ,
        absoluteGaloisGroupEquivDecompositionSubgroup_mem_inertiaSubgroup K e hτ⟩ : Ωˣ) : Ω) =
      algebraicClosureEquiv K e
        ((inertiaKummerCharacter Kᵥ m (coprime_ringChar_residueField K e hm) a ⟨τ, hτ⟩ :
          (AlgebraicClosure Kᵥ)ˣ) : AlgebraicClosure Kᵥ) := by
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar (coprime_ringChar_residueField K e hm)⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hinv : inertiaHom K e ⟨absoluteGaloisGroupEquivDecompositionSubgroup K e τ,
      absoluteGaloisGroupEquivDecompositionSubgroup_mem_inertiaSubgroup K e hτ⟩ = ⟨τ, hτ⟩ :=
    Subtype.ext ((absoluteGaloisGroupEquivDecompositionSubgroup K e).symm_apply_apply τ)
  apply (algebraicClosureEquiv K e).symm.injective
  rw [AlgEquiv.symm_apply_apply, inertiaKummerCharacterAt, MonoidHom.comp_apply,
    MonoidHom.comp_apply, hinv]
  exact rootsOfUnityEquivOfPrimitiveRoots_symm_apply (toAlgebraicClosure K e).injective
    (HasEnoughRootsOfUnity.primitiveRoots_nonempty Ω m) _

/-- **The Kummer character at a place of `Ω` is `s(z)/z`.** If `a ∈ K_vˣ` is the image of `b ∈ K`,
the value at `s ∈ I_A` is `s(z)/z` for every `z ∈ Ω` with `z ^ m = b`. In particular it depends on
`e` only through `A`. -/
theorem coe_inertiaKummerCharacterAt_apply {a : (Kᵥ)ˣ} {b : K} (hab : (a : Kᵥ) = algebraMap K Kᵥ b)
    {z : Ω} (hz : z ^ m = algebraMap K Ω b)
    (s : ((integerValuationSubring p).comap e).inertiaSubgroup K) :
    ((inertiaKummerCharacterAt K e m hm a s : Ωˣ) : Ω) = ((s : _) : Ω ≃ₐ[K] Ω) z / z := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨τ, rfl⟩ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).surjective s
  have hτ : τ ∈ inertiaSubgroup Kᵥ :=
    (mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e τ).mpr hs
  apply e.injective
  rw [apply_inertiaKummerCharacterAt hτ,
    algebraicClosureEquiv_coe_inertiaKummerCharacter_apply K e _ hab hz hτ]

/-- The Kummer character of a uniformizer of `K_v` maps `I_A` onto the `m`-th roots of unity
of `Ω`. -/
theorem inertiaKummerCharacterAt_surjective {π : (Kᵥ)ˣ} (hπ : IsUniformizer Kᵥ π) :
    Function.Surjective (inertiaKummerCharacterAt K e m hm π) := by
  have hm0 := ne_zero_of_coprime_ringChar (coprime_ringChar_residueField K e hm)
  refine (rootsOfUnityEquiv K e hm0).symm.surjective.comp
    ((inertiaKummerCharacter_surjective hπ m _).comp ?_)
  rintro ⟨τ, hτ⟩
  exact ⟨⟨absoluteGaloisGroupEquivDecompositionSubgroup K e τ,
    absoluteGaloisGroupEquivDecompositionSubgroup_mem_inertiaSubgroup K e hτ⟩,
    Subtype.ext ((absoluteGaloisGroupEquivDecompositionSubgroup K e).symm_apply_apply τ)⟩

/-- All uniformizers of `K_v` have the same Kummer character on `I_A`. -/
theorem inertiaKummerCharacterAt_eq_of_isUniformizer {π π' : (Kᵥ)ˣ} (hπ : IsUniformizer Kᵥ π)
    (hπ' : IsUniformizer Kᵥ π') :
    inertiaKummerCharacterAt K e m hm π = inertiaKummerCharacterAt K e m hm π' := by
  rw [inertiaKummerCharacterAt, inertiaKummerCharacterAt,
    inertiaKummerCharacter_eq_of_isUniformizer hπ hπ']

/-- **The Kummer character of a uniformizer depends only on `A`.** For two embeddings of `Ω` in
`ℚ_pᵃˡᵍ` that induce the same place, the Kummer characters of any uniformizers of the two
completions agree on elements of `I_A` with the same underlying automorphism. -/
theorem inertiaKummerCharacterAt_congr {e' : Ω →+* PadicAlgCl p}
    (h : (integerValuationSubring p).comap e = (integerValuationSubring p).comap e')
    {π : (Kᵥ)ˣ} (hπ : IsUniformizer Kᵥ π)
    {π' : (HeightOneSpectrum.adicCompletion K ((e'.comp (algebraMap K Ω)).padicPrime p))ˣ}
    (hπ' : IsUniformizer _ π') {s : ((integerValuationSubring p).comap e).inertiaSubgroup K}
    {s' : ((integerValuationSubring p).comap e').inertiaSubgroup K}
    (hs : ((s : _) : Ω ≃ₐ[K] Ω) = ((s' : _) : Ω ≃ₐ[K] Ω)) :
    inertiaKummerCharacterAt K e m hm π s = inertiaKummerCharacterAt K e' m hm π' s' := by
  have hv : (e.comp (algebraMap K Ω)).padicPrime p = (e'.comp (algebraMap K Ω)).padicPrime p :=
    (liesOver_comap_integerValuationSubring p e rfl).unique _
      (h ▸ liesOver_comap_integerValuationSubring p e' rfl)
  obtain ⟨ϖ, hϖ⟩ := ((e.comp (algebraMap K Ω)).padicPrime p).valuation_exists_uniformizer K
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω ϖ) <| Nat.pos_of_ne_zero <|
    ne_zero_of_coprime_ringChar (coprime_ringChar_residueField K e hm)
  obtain ⟨ϖ₁, hϖ₁, hϖ₁u⟩ :=
    ((e.comp (algebraMap K Ω)).padicPrime p).exists_isUniformizer_coe_eq_algebraMap hϖ
  obtain ⟨ϖ₂, hϖ₂, hϖ₂u⟩ :=
    ((e'.comp (algebraMap K Ω)).padicPrime p).exists_isUniformizer_coe_eq_algebraMap (hv ▸ hϖ)
  rw [inertiaKummerCharacterAt_eq_of_isUniformizer hπ hϖ₁u,
    inertiaKummerCharacterAt_eq_of_isUniformizer hπ' hϖ₂u]
  ext
  rw [coe_inertiaKummerCharacterAt_apply hϖ₁ hz, coe_inertiaKummerCharacterAt_apply hϖ₂ hz, hs]

end KummerCharacter

section TameExponent

variable {F : Type*} [Field F] [Algebra (𝓞 K) F]

/-- **Tame exponents.** Let `T` be a multiplicative character of a field `F` over `𝓞 K`. The number
`a` is a *tame exponent* at level `m` of `s ∈ Gal(Ω/K)`, for the place `A` induced by `e`, if
`s ∈ I_A` and `T (φ ζ) = exp (2πi/m) ^ a`, where `ζ ∈ μ_m(Ω)` is the value at `s` of the Kummer
character of a uniformizer of `K_v` and `φ` is some homomorphism over `𝓞 K` from the integers of `Ω`
to `F` that vanishes on the maximal ideal of `A`. -/
def IsTameExponentAt {m : ℕ} (hm : m.Coprime p) (T : MulChar F ℂ) (a : ℕ) (s : Ω ≃ₐ[K] Ω) : Prop :=
  ∃ (i : ((integerValuationSubring p).comap e).inertiaSubgroup K) (π : (Kᵥ)ˣ)
    (φ : integralClosure (𝓞 K) Ω →ₐ[𝓞 K] F) (t : integralClosure (𝓞 K) Ω),
    ((i : _) : Ω ≃ₐ[K] Ω) = s ∧ IsUniformizer Kᵥ π ∧
    (∀ u : integralClosure (𝓞 K) Ω,
      ((integerValuationSubring p).comap e).valuation (u : Ω) < 1 → φ u = 0) ∧
    (t : Ω) = ((inertiaKummerCharacterAt K e m hm π i : Ωˣ) : Ω) ∧
    T (φ t) = Complex.exp (2 * Real.pi * Complex.I / m) ^ a

variable {K e} {m : ℕ} {hm : m.Coprime p} {T : MulChar F ℂ} {a : ℕ} {s : Ω ≃ₐ[K] Ω}

/-- The defining condition of `TauCeti.PadicAlgCl.IsTameExponentAt`: `s` comes from some
`i ∈ I_A`, and `T (φ ζ) = exp (2πi/m) ^ a` for `ζ` the value at `i` of the Kummer character of some
uniformizer of `K_v` and some reduction `φ` at `A`. -/
theorem isTameExponentAt_def :
    IsTameExponentAt K e hm T a s ↔
      ∃ (i : ((integerValuationSubring p).comap e).inertiaSubgroup K) (π : (Kᵥ)ˣ)
        (φ : integralClosure (𝓞 K) Ω →ₐ[𝓞 K] F) (t : integralClosure (𝓞 K) Ω),
        ((i : _) : Ω ≃ₐ[K] Ω) = s ∧ IsUniformizer Kᵥ π ∧
        (∀ u : integralClosure (𝓞 K) Ω,
          ((integerValuationSubring p).comap e).valuation (u : Ω) < 1 → φ u = 0) ∧
        (t : Ω) = ((inertiaKummerCharacterAt K e m hm π i : Ωˣ) : Ω) ∧
        T (φ t) = Complex.exp (2 * Real.pi * Complex.I / m) ^ a :=
  Iff.rfl

/-- An element with a tame exponent lies in `I_A`. -/
theorem IsTameExponentAt.mem_inertiaSubgroup (h : IsTameExponentAt K e hm T a s) :
    s ∈ (((integerValuationSubring p).comap e).inertiaSubgroup K).map (Subgroup.subtype _) := by
  obtain ⟨i, -, -, -, rfl, -⟩ := h
  exact ⟨i, i.property, by simp⟩

/-- **Tame exponents for a fixed uniformizer.** For any uniformizer `π` of `K_v`, `a` is a tame
exponent of `s` exactly when `T (φ ζ) = exp (2πi/m) ^ a` for `ζ` the value at `s` of the Kummer
character of `π` and some reduction `φ` at `A`. -/
theorem isTameExponentAt_iff_of_isUniformizer {π : (Kᵥ)ˣ} (hπ : IsUniformizer Kᵥ π) :
    IsTameExponentAt K e hm T a s ↔
      ∃ (i : ((integerValuationSubring p).comap e).inertiaSubgroup K)
        (φ : integralClosure (𝓞 K) Ω →ₐ[𝓞 K] F) (t : integralClosure (𝓞 K) Ω),
        ((i : _) : Ω ≃ₐ[K] Ω) = s ∧
        (∀ u : integralClosure (𝓞 K) Ω,
          ((integerValuationSubring p).comap e).valuation (u : Ω) < 1 → φ u = 0) ∧
        (t : Ω) = ((inertiaKummerCharacterAt K e m hm π i : Ωˣ) : Ω) ∧
        T (φ t) = Complex.exp (2 * Real.pi * Complex.I / m) ^ a := by
  constructor
  · rintro ⟨i, π', φ, t, hs, hπ', hφ, ht, hT⟩
    exact ⟨i, φ, t, hs, hφ, by rw [ht, inertiaKummerCharacterAt_eq_of_isUniformizer hπ' hπ], hT⟩
  · rintro ⟨i, φ, t, hs, hφ, ht, hT⟩
    exact ⟨i, π, φ, t, hs, hπ, hφ, ht, hT⟩

/-- **Tame exponents in terms of a root of a uniformizer.** Let `ϖ ∈ K` be a uniformizer at `v` and
`z ∈ Ω` with `z ^ m = ϖ`. Then `a` is a tame exponent of `s` exactly when `s ∈ I_A` and `T` takes
the value `exp (2πi/m) ^ a` at a reduction of `s(z)/z`. -/
theorem isTameExponentAt_iff {ϖ : K}
    (hϖ : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K ϖ = WithZero.exp (-1))
    {z : Ω} (hz : z ^ m = algebraMap K Ω ϖ) :
    IsTameExponentAt K e hm T a s ↔
      s ∈ (((integerValuationSubring p).comap e).inertiaSubgroup K).map (Subgroup.subtype _) ∧
      ∃ (φ : integralClosure (𝓞 K) Ω →ₐ[𝓞 K] F) (t : integralClosure (𝓞 K) Ω),
        (∀ u : integralClosure (𝓞 K) Ω,
          ((integerValuationSubring p).comap e).valuation (u : Ω) < 1 → φ u = 0) ∧
        (t : Ω) = s z / z ∧ T (φ t) = Complex.exp (2 * Real.pi * Complex.I / m) ^ a := by
  obtain ⟨π, hπϖ, hπ⟩ :=
    ((e.comp (algebraMap K Ω)).padicPrime p).exists_isUniformizer_coe_eq_algebraMap hϖ
  constructor
  · intro h
    obtain ⟨i, φ, t, rfl, hφ, ht, hT⟩ := (isTameExponentAt_iff_of_isUniformizer hπ).mp h
    refine ⟨h.mem_inertiaSubgroup, φ, t, hφ, ?_, hT⟩
    rw [ht, coe_inertiaKummerCharacterAt_apply hπϖ hz]
  · rintro ⟨⟨i, hi, rfl⟩, φ, t, hφ, ht, hT⟩
    refine (isTameExponentAt_iff_of_isUniformizer hπ).mpr ⟨⟨i, hi⟩, φ, t, by simp, hφ, ?_, hT⟩
    rw [ht, coe_inertiaKummerCharacterAt_apply hπϖ hz, Subgroup.coe_subtype]

/-- Tame exponents depend only on the place `A`: two embeddings of `Ω` in `ℚ_pᵃˡᵍ` that induce the
same place give the same tame exponents. -/
theorem isTameExponentAt_congr {e' : Ω →+* PadicAlgCl p}
    (h : (integerValuationSubring p).comap e = (integerValuationSubring p).comap e') :
    IsTameExponentAt K e hm T a s ↔ IsTameExponentAt K e' hm T a s := by
  have hv : (e.comp (algebraMap K Ω)).padicPrime p = (e'.comp (algebraMap K Ω)).padicPrime p :=
    (liesOver_comap_integerValuationSubring p e rfl).unique _
      (h ▸ liesOver_comap_integerValuationSubring p e' rfl)
  obtain ⟨ϖ, hϖ⟩ := ((e.comp (algebraMap K Ω)).padicPrime p).valuation_exists_uniformizer K
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω ϖ) <| Nat.pos_of_ne_zero <|
    ne_zero_of_coprime_ringChar (coprime_ringChar_residueField K e hm)
  rw [isTameExponentAt_iff hϖ hz, isTameExponentAt_iff (hv ▸ hϖ) hz, h]

variable [IsAlgClosed F]

/-- **Every element of `I_A` has a tame exponent** at every level `m` prime to `p`, for every
character `T` of an algebraically closed field `F` over the residue field of `v`. -/
theorem exists_isTameExponentAt
    (hF : ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal ≤ RingHom.ker (algebraMap (𝓞 K) F))
    (hm : m.Coprime p) (T : MulChar F ℂ)
    (hs : s ∈ (((integerValuationSubring p).comap e).inertiaSubgroup K).map
      (Subgroup.subtype _)) :
    ∃ a < m, IsTameExponentAt K e hm T a s := by
  obtain ⟨i, hi, rfl⟩ := hs
  have hm0 : m ≠ 0 := ne_zero_of_coprime_ringChar (coprime_ringChar_residueField K e hm)
  have : NeZero m := ⟨hm0⟩
  obtain ⟨φ, hφ⟩ :=
    LiesOver.exists_algHom_apply_eq_zero _ (liesOver_comap_integerValuationSubring p e rfl) hF
  obtain ⟨π, hπ⟩ := exists_isUniformizer Kᵥ
  set ζ := inertiaKummerCharacterAt K e m hm π ⟨i, hi⟩
  have hζ : ((ζ : Ωˣ) : Ω) ^ m = 1 := (mem_rootsOfUnity' m _).mp ζ.property
  let t : integralClosure (𝓞 K) Ω := ⟨((ζ : Ωˣ) : Ω), .of_pow (NeZero.pos m) (hζ ▸ isIntegral_one)⟩
  have ht : t ^ m = 1 := Subtype.ext hζ
  obtain ⟨a, ha, haT⟩ := (Complex.isPrimitiveRoot_exp m hm0).eq_pow_of_pow_eq_one
    (ξ := T (φ t)) (by rw [← map_pow, ← map_pow, ht, map_one, map_one])
  exact ⟨a, ha, ⟨i, hi⟩, π, φ, t, rfl, hπ, hφ, rfl, haT.symm⟩

/-- **Some element has tame exponent `1`** at every level `m` prime to `p`, if `T` is faithful: `T`
maps the reductions of the `m`-th roots of unity onto the `m`-th roots of unity of `ℂ`, and the
Kummer character of a uniformizer is surjective. -/
theorem exists_isTameExponentAt_one
    (hF : ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal ≤ RingHom.ker (algebraMap (𝓞 K) F))
    (hm : m.Coprime p) (hT : Function.Injective T) :
    ∃ s : Ω ≃ₐ[K] Ω, IsTameExponentAt K e hm T 1 s := by
  have hm0 : m ≠ 0 := ne_zero_of_coprime_ringChar (coprime_ringChar_residueField K e hm)
  have : NeZero m := ⟨hm0⟩
  obtain ⟨φ, hφ⟩ :=
    LiesOver.exists_algHom_apply_eq_zero _ (liesOver_comap_integerValuationSubring p e rfl) hF
  obtain ⟨π, hπ⟩ := exists_isUniformizer Kᵥ
  -- `m` is invertible in `F`, whose characteristic is `p`
  have hpF : (p : F) = 0 := by
    simpa using hF ((e.comp (algebraMap K Ω)).natCast_p_mem_padicPrime (p := p))
  have : NeZero (m : F) :=
    ⟨(ne_zero_or_ne_zero_of_nat_coprime (A := F) hm).resolve_right (not_not.mpr hpF)⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω m
  let t : integralClosure (𝓞 K) Ω := ⟨ζ, hζ.isIntegral (NeZero.pos m)⟩
  have ht : IsPrimitiveRoot t m := .of_map_of_injective (f := (integralClosure (𝓞 K) Ω).subtype) hζ
    Subtype.val_injective
  have htF : IsPrimitiveRoot (φ t) m :=
    Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic (ht.isRoot_cyclotomic (NeZero.pos m))
      (φ : integralClosure (𝓞 K) Ω →+* F)
  obtain ⟨j, -, -, hj⟩ := ((htF.map_of_injective hT).isPrimitiveRoot_iff).mp
    (Complex.isPrimitiveRoot_exp m hm0)
  obtain ⟨i, hi⟩ := inertiaKummerCharacterAt_surjective (hm := hm) hπ (hζ.toRootsOfUnity ^ j)
  refine ⟨_, i, π, φ, t ^ j, rfl, hπ, hφ, ?_, ?_⟩
  · rw [hi]; simp [t]
  · rw [map_pow, map_pow, hj, pow_one]

end TameExponent

end TauCeti.PadicAlgCl
