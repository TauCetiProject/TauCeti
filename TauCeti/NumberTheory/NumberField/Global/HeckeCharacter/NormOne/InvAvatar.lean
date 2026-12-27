/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.GaloisCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AutomorphicOfTame
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType

/-!
# The `p`-adic avatar of the inverse of a norm-one tame character

Let `E` be a CM field, `ϑ` a weight-zero tame character of its norm-one ideles
(`TauCeti.GlobalNumberFields.NormOneTameCharacter`) and `ι : ℂ →+* ℚ_pᵃˡᵍ`. Its base change to
`E` (`HeckeCharacter.ofNormOneHom ϑ.automorphicCharacter`, the Hecke character `x ↦ ν(x / conj x)`)
is a
finite-order Hecke character, so it has a `p`-adic Galois character
(`HeckeCharacter.galoisCharacter`). This file packages the Galois character of its inverse,
`TauCeti.GlobalNumberFields.NormOneTameCharacter.invAvatar`: a continuous character of the
absolute Galois group of `E` whose value at an Artin symbol is the inverse of `ι` applied to the
base change, and whose value at an unramified Frobenius is the inverse of `ι` of the local
component.

This is the avatar attached to twists of `U(1)` that supplies the twisting characters of the
Stickelberger systems of the `L`-values and the characters recovered from the ideles in the
anticyclotomic twisting argument.

## Main definitions

* `TauCeti.GlobalNumberFields.NormOneTameCharacter.invAvatar`: the `p`-adic Galois character
  attached to the inverse of the base change of `ϑ`.

## Main results

* `TauCeti.GlobalNumberFields.NormOneTameCharacter.infinityType_ofNormOneHom_automorphicCharacter`:
  the base change of `ϑ` has the zero algebraic infinity type.
* `TauCeti.GlobalNumberFields.NormOneTameCharacter.coe_invAvatar_apply_of_mk_eq`: the value of
  `invAvatar` at an Artin symbol.
* `TauCeti.GlobalNumberFields.NormOneTameCharacter.coe_invAvatar_frob`: the value of `invAvatar`
  at a Frobenius element where the base change is unramified.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0; descends
from lsernau/grh-lean, Copyright 2026 Anthropic, PBC): the definition `New.Data.TameChar.invAvatar`
in `src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean` and the value lemma
`New.Selmer.invAvatar_eq_of_artinMap_eq` in `src/New/Congruences/Selmer/ClassSums.lean`. There the
avatar is built through an `AlgHeckeChar` and its `avatar`; here it is built from Tau Ceti's
`HeckeCharacter.galoisCharacter` applied to the base change `HeckeCharacter.ofNormOneHom`.
-/

public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GaloisRep
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.GlobalNumberFields.NormOneTameCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {p : ℕ} [Fact p.Prime] {T : Finset (HeightOneSpectrum (𝓞 E))}

/-- The base change to `E` of a weight-zero tame character of the norm-one ideles is a
finite-order Hecke character: its infinity type is the zero algebraic infinity type. -/
theorem infinityType_ofNormOneHom_automorphicCharacter
    (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    (ofNormOneHom ϑ.automorphicCharacter).infinityType =
      (0 : AlgebraicInfinityType E).toContinuous := by
  have h0 : normOneInfinityType (0 : InfinitePlace E → ℤ) = (0 : AlgebraicInfinityType E) := by
    funext τ
    rcases InfinitePlace.embedding_mk_eq τ with h | h
    · rw [← h, normOneInfinityType_embedding]; rfl
    · rw [show τ = ComplexEmbedding.conjugate ((InfinitePlace.mk τ).embedding) by rw [h]; simp,
        normOneInfinityType_conjugate]
      simp
  rw [ofNormOneHom_apply,
    infinityType_ofNormOne_eq_toContinuous (e := 0)
      (mem_normOneAutomorphicCharacters_iff.mp ϑ.automorphicCharacter.property)
      (fun x hx ↦ by
        rw [coe_automorphicCharacter_apply, ϑ.apply_eq_one_of_toFiniteIdele_eq_one x hx]
        simp),
    h0]

/-- The `p`-adic Galois character attached to the inverse of the base change of a weight-zero
tame character `ϑ` of the norm-one ideles of `E`, through `ι : ℂ →+* ℚ_pᵃˡᵍ`: the inverse of the
`p`-adic Galois character of the finite-order Hecke character `HeckeCharacter.ofNormOneHom
ϑ.automorphicCharacter`. -/
def invAvatar (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) (ι : ℂ →+* PadicAlgCl p) :
    Field.absoluteGaloisGroup E →ₜ* (PadicAlgCl p)ˣ :=
  (galoisCharacter (ofNormOneHom ϑ.automorphicCharacter)
    (infinityType_ofNormOneHom_automorphicCharacter ϑ) ι)⁻¹

/-- The value of `invAvatar` at an element `g` of the absolute Galois group whose class is the
Artin symbol of the finite idele `x`: the inverse of `ι` of the finite part of the base change
at `x`. -/
theorem coe_invAvatar_apply_of_mk_eq (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (ι : ℂ →+* PadicAlgCl p) {g : Field.absoluteGaloisGroup E}
    {x : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hg : (QuotientGroup.mk g : Field.absoluteGaloisGroupAbelianization E) =
      finiteIdeleArtinMap E x) :
    (ϑ.invAvatar ι g : PadicAlgCl p) =
      (ι ((ofNormOneHom ϑ.automorphicCharacter).finitePart x))⁻¹ := by
  rw [invAvatar, inv_apply, Units.val_inv_eq_inv_val,
    galoisCharacter_apply_of_mk_eq _ _ ι hg]
  congr 1
  simp [coe_padicFinitePart_apply]

/-- The avatar of the trivial tame character is trivial. -/
@[simp]
theorem invAvatar_one (ι : ℂ →+* PadicAlgCl p) :
    (1 : NormOneTameCharacter (maximalRealSubfield E) E T).invAvatar ι = 1 := by
  refine ContinuousMonoidHom.ext fun g ↦ Units.ext ?_
  obtain ⟨x, hx⟩ := surjective_finiteIdeleArtinMap E (QuotientGroup.mk g)
  rw [coe_invAvatar_apply_of_mk_eq _ ι hx.symm]
  simp

/-- The avatar of a product of tame characters is the product of the avatars. -/
theorem invAvatar_mul (ϑ ψ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (ι : ℂ →+* PadicAlgCl p) :
    (ϑ * ψ).invAvatar ι = ϑ.invAvatar ι * ψ.invAvatar ι := by
  refine ContinuousMonoidHom.ext fun g ↦ Units.ext ?_
  obtain ⟨x, hx⟩ := surjective_finiteIdeleArtinMap E (QuotientGroup.mk g)
  rw [_root_.mul_apply, Units.val_mul, coe_invAvatar_apply_of_mk_eq _ ι hx.symm,
    coe_invAvatar_apply_of_mk_eq _ ι hx.symm, coe_invAvatar_apply_of_mk_eq _ ι hx.symm,
    automorphicCharacter_mul, map_mul, map_mul, _root_.mul_apply, Units.val_mul, map_mul, mul_inv]

/-- The avatar of a power of a tame character is the power of the avatar. -/
theorem invAvatar_pow (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) (n : ℕ)
    (ι : ℂ →+* PadicAlgCl p) : (ϑ ^ n).invAvatar ι = ϑ.invAvatar ι ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, invAvatar_one]
  | succ n ih => rw [pow_succ, pow_succ, invAvatar_mul, ih]

/-- The value of `invAvatar` at a Frobenius datum `y` with place not above `p` at which the base
change of `ϑ` is unramified: the inverse of `ι` of the local component at a uniformizer. -/
theorem coe_invAvatar_frob (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (ι : ℂ →+* PadicAlgCl p) {y : FrobeniusDatum E} (hp : (p : 𝓞 E) ∉ y.place.asIdeal)
    (hχ : (ofNormOneHom ϑ.automorphicCharacter).conductorExponent y.place = 0)
    {ϖ : (y.place.adicCompletion E)ˣ}
    (hϖ : Valued.v (ϖ : y.place.adicCompletion E) = WithZero.exp (-1)) :
    (ϑ.invAvatar ι y.frob : PadicAlgCl p) =
      (ι ((ofNormOneHom ϑ.automorphicCharacter).finiteComponent y.place ϖ))⁻¹ := by
  rw [invAvatar, inv_apply, Units.val_inv_eq_inv_val,
    coe_galoisCharacter_frob_of_notMem _ _ ι hp hχ hϖ]

end TauCeti.GlobalNumberFields.NormOneTameCharacter
