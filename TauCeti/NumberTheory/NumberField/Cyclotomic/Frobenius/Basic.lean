/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The arithmetic Frobenius on roots of unity

Let `K` be a number field, `F` an extension field of `K`, `𝔭` a height-one prime of `𝓞 K`, and
`Q` an ideal of `𝓞 F` lying over `𝔭`. An *arithmetic Frobenius* at `Q` is a `σ` with
`σ x ≡ x ^ 𝔑𝔭 (mod Q)` for every `x : 𝓞 F` (Mathlib's `IsArithFrobAt`). This file records what
such a `σ` does to a root of unity: if `ζ` is an `m`-th root of unity in `F` and `𝔭` does not
divide `m`, then

`σ ζ = ζ ^ 𝔑𝔭`.

Over `ℚ` this reads `ζ_m ↦ ζ_m ^ p`, so the cyclotomic character sends the Frobenius at `p` to
`p mod m`. The exponent is `𝔑𝔭` itself and not `𝔑𝔭⁻¹`: the inverse describes the *geometric*
Frobenius, and using it would reverse the arithmetic progression a character reads off.

Some hypothesis relating `m` to `𝔭` is genuinely necessary rather than an artifact of the proof.
In the intended setting `F = K(μ_m)`, taking `μ_m ⊆ K` collapses `F` to `K`, making every `σ` the
identity; the formula would then force `𝔑𝔭 ≡ 1 (mod m)` for every prime. Here the hypothesis is
`(m : 𝓞 K) ∉ 𝔭.asIdeal`, that is `𝔭 ∤ m`, imposed at the base prime where a caller can check
it rather than at `Q`.

## Main results

* `AlgHom.IsArithFrobAt.apply_eq_pow_absNorm_of_pow_eq_one`: an arithmetic Frobenius at an ideal
  of `𝓞 F` over `𝔭` raises an `m`-th root of unity to the power `𝔑𝔭`, when `𝔭 ∤ m`.
* `AlgHom.IsArithFrobAt.autToPow_eq_absNorm`: equivalently, the cyclotomic character
  `IsPrimitiveRoot.autToPow` sends such a Frobenius to `𝔑𝔭 mod m`.
* `TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime`: over `ℚ`, an
  automorphism is an arithmetic Frobenius at a prime above `p` exactly when `galEquivZMod`
  sends it to `p mod n`.
* `TauCeti.NumberField.galEquivZMod_arithFrobAt_eq_unitOfCoprime`: the corresponding formula
  for Mathlib's chosen arithmetic Frobenius.

## Implementation notes

The statement takes an element `σ` together with `IsArithFrobAt (𝓞 K) σ Q` rather than a chosen
Frobenius. It therefore applies to every arithmetic Frobenius at `Q`, needs no finiteness of the
residue ring `𝓞 F ⧸ Q` (which a chosen Frobenius needs in order to exist), and lets a consumer
supply whichever representative it holds.

`ζ` is asked only for `ζ ^ m = 1`, not for `IsPrimitiveRoot ζ m`. Primitivity plays no part: the
underlying `IsArithFrobAt.apply_of_pow_eq_one` is itself stated for any root of unity, and a
caller holding `hζ : IsPrimitiveRoot ζ m` passes `hζ.pow_eq_one`. Nor is `[NeZero m]` assumed —
`hm` already forces `m ≠ 0`, since every ideal contains `0`. Being a root of unity is also what
makes `ζ` an algebraic integer here (`IsIntegral.of_pow`), so no cyclotomic structure is needed to
package it into `𝓞 F`.

The statement uses the monoid-action `IsArithFrobAt`, whose head symbol unfolds to
`AlgHom.IsArithFrobAt`; the theorem lives in that namespace so a caller can write
`hσ.apply_eq_pow_absNorm_of_pow_eq_one`, matching Mathlib's own `apply_of_pow_eq_one`. Inside
that namespace the bare name `IsArithFrobAt` would resolve to the two-argument `AlgHom` form,
so the hypothesis names the monoid-action abbrev as `_root_.IsArithFrobAt`.

There is likewise no cyclotomic hypothesis on `F / K`. `IsCyclotomicExtension {m} K F` is the
ambient setting in which the result gets used, but the proof never looks at it, so assuming it
would leave an unused hypothesis on the statement. For the same reason `F` is not assumed to be a
number field: only `K` has to be one, so that `𝔭` has an absolute norm. And `Q`, which in use is a
prime above `𝔭`, is only required to lie over it: `IsArithFrobAt` reads as a congruence modulo `Q`
for any ideal, and nothing below needs `Q` to be prime.

## References

Adapted from `cyclotomic_frobenius_acts_as_norm_power` in
`CebotarevDensity/CyclotomicNormResidue.lean` of
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
Birkbeck--Brasca) at commit `8575c9df1ae0a61120ab5c964c7911414254bec7`, where the result is stated
over a source-local unramifiedness predicate and a chosen Frobenius. The mathematics is Sharifi,
*Algebraic Number Theory*, Proposition 7.2.1 step (i), p. 142.
-/

public section

open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

namespace AlgHom.IsArithFrobAt

open NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- An arithmetic Frobenius raises an `m`th root of unity to the absolute norm of the contraction
of `Q` to the base, provided `m` avoids `Q`. -/
theorem apply_eq_pow_absNorm_under_of_pow_eq_one {m : ℕ} {ζ : F} (hζ : ζ ^ m = 1)
    (Q : Ideal (𝓞 F)) (hm : (m : 𝓞 F) ∉ Q)
    {σ : F ≃ₐ[K] F} (hσ : _root_.IsArithFrobAt (𝓞 K) σ Q) :
    σ ζ = ζ ^ Ideal.absNorm (Q.under (𝓞 K)) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ hm (by simp [h])
  -- A root of unity is an algebraic integer: `ζ ^ m` is `1`, which is integral, and `m > 0`.
  have hζmem : ζ ∈ integralClosure ℤ F :=
    IsIntegral.of_pow hm0 (by rw [hζ]; exact isIntegral_one)
  -- Name the algebraic integer carrying `ζ`, so the rewrites below see an opaque element.
  obtain ⟨z, hval⟩ : ∃ z : 𝓞 F, algebraMap (𝓞 F) F z = ζ :=
    ⟨⟨ζ, hζmem⟩, RingOfIntegers.map_mk ζ hζmem⟩
  have hpow : z ^ m = 1 := RingOfIntegers.ext (by simp only [map_pow, hval, map_one]; exact hζ)
  -- Compute in `𝓞 F` on that integer, then push the identity down to `F`.
  have key := hσ.apply_of_pow_eq_one hpow hm
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at key
  have hact : algebraMap (𝓞 F) F (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 F) σ z) = σ ζ := by
    rw [MulSemiringAction.toAlgHom_apply, algebraMap_smul_eq_apply, hval]
  -- The two sides of `key` map to the two sides of the goal.
  have hmap := congrArg (algebraMap (𝓞 F) F) key
  rwa [map_pow, hval, hact] at hmap

/-- **An arithmetic Frobenius raises a root of unity to the norm of the prime below it.** Let `ζ`
be an `m`-th root of unity in an extension field `F` of a number field `K`, let `𝔭` be a
height-one prime of `𝓞 K` not dividing `m`, and let `σ` be an arithmetic Frobenius at an ideal
`Q` of `𝓞 F` lying over `𝔭`.
Then `σ ζ = ζ ^ 𝔑𝔭`.

The exponent is the absolute norm of `𝔭`, not its inverse: over `ℚ` this is `ζ_m ↦ ζ_m ^ p`. -/
theorem apply_eq_pow_absNorm_of_pow_eq_one {m : ℕ} {ζ : F} (hζ : ζ ^ m = 1)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.LiesOver 𝔭.asIdeal]
    {σ : F ≃ₐ[K] F} (hσ : _root_.IsArithFrobAt (𝓞 K) σ Q) :
    σ ζ = ζ ^ Ideal.absNorm 𝔭.asIdeal := by
  have hmQ : (m : 𝓞 F) ∉ Q := fun hmem ↦
    hm ((Ideal.mem_of_liesOver Q 𝔭.asIdeal (m : 𝓞 K)).mpr (by rwa [map_natCast]))
  simpa only [← Q.over_def 𝔭.asIdeal] using hσ.apply_eq_pow_absNorm_under_of_pow_eq_one hζ Q hmQ

/-- Over `ℤ`, arithmetic Frobenius at an ideal lying over `(p)` sends an `m`th root of unity
to its `p`th power when `p` does not divide `m`. -/
theorem apply_eq_pow_of_pow_eq_one_of_liesOver_int {E : Type*} [Field E] [CharZero E]
    {m p : ℕ} {ζ : E} (hζ : ζ ^ m = 1) (hm : ¬ p ∣ m)
    (Q : Ideal (𝓞 E)) [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : E ≃ₐ[ℚ] E} (hσ : _root_.IsArithFrobAt ℤ σ Q) : σ ζ = ζ ^ p := by
  have hmQ : (m : 𝓞 E) ∉ Q := (Q.natCast_mem_iff_dvd_of_liesOver).not.mpr hm
  have h := (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).mpr hσ
  rw [h.apply_eq_pow_absNorm_under_of_pow_eq_one hζ Q hmQ,
    Ideal.absNorm_under_ringOfIntegers_rat, ← Q.over_def (Ideal.span {(p : ℤ)}),
    Ideal.absNorm_span_singleton]
  simp

/-- **The cyclotomic character of an arithmetic Frobenius is the norm.** Let `ζ` be a primitive
`m`-th root of unity in an extension field `F` of a number field `K`, let `𝔭` be a height-one
prime of `𝓞 K` not dividing `m`, and let `σ` be an arithmetic Frobenius at an ideal `Q` of `𝓞 F`
lying over `𝔭`. Then the cyclotomic character `IsPrimitiveRoot.autToPow` sends `σ` to the residue
of `𝔑𝔭` modulo `m`.

This is `apply_eq_pow_absNorm_of_pow_eq_one` read through the character: over `ℚ` it says that
the Frobenius at `p` corresponds to `p mod m`, not to its inverse. -/
theorem autToPow_eq_absNorm {m : ℕ} [NeZero m] {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.LiesOver 𝔭.asIdeal]
    {σ : F ≃ₐ[K] F} (hσ : _root_.IsArithFrobAt (𝓞 K) σ Q) :
    (hζ.autToPow K σ : ZMod m) = Ideal.absNorm 𝔭.asIdeal := by
  -- Both exponents send `ζ` to `σ ζ`, so they agree modulo the order `m` of `ζ`.
  have h := hσ.apply_eq_pow_absNorm_of_pow_eq_one hζ.pow_eq_one 𝔭 hm Q
  rw [← hζ.autToPow_spec K σ, (hζ.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq,
    ← hζ.eq_orderOf] at h
  rw [← ZMod.natCast_zmod_val (hζ.autToPow K σ : ZMod m)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

end AlgHom.IsArithFrobAt

namespace TauCeti.NumberField

open Ideal IsCyclotomicExtension
open scoped _root_.NumberField

/-- In a cyclotomic extension, an automorphism is an arithmetic Frobenius exactly when its
cyclotomic exponent is the norm of the prime below. -/
theorem isArithFrobAt_iff_autToPow_eq_absNorm
    {m : ℕ} [NeZero m] {K F : Type*} [Field K] [NumberField K]
    [Field F] [Algebra K F] [IsCyclotomicExtension {m} K F]
    {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal]
    (σ : F ≃ₐ[K] F) :
    IsArithFrobAt (𝓞 K) σ Q ↔
      (hζ.autToPow K σ : ZMod m) = Ideal.absNorm 𝔭.asIdeal := by
  have : NumberField F := IsCyclotomicExtension.numberField {m} K F
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q
  let _ : Finite (𝓞 F ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ
  let _ : IsGalois K F := IsCyclotomicExtension.isGalois {m} K F
  constructor
  · intro hσ
    exact hσ.autToPow_eq_absNorm hζ 𝔭 hm Q
  · intro hσ
    let τ := arithFrobAt (𝓞 K) (F ≃ₐ[K] F) Q
    have hτ : IsArithFrobAt (𝓞 K) τ Q := IsArithFrobAt.arithFrobAt _ _ _
    have heq : σ = τ := hζ.autToPow_injective K
      (Units.ext (hσ.trans (hτ.autToPow_eq_absNorm hζ 𝔭 hm Q).symm))
    exact heq ▸ hτ

end TauCeti.NumberField

namespace IsArithFrobAt

open Ideal NumberField

/-- For a proper ideal over `(p)` with `p` coprime to `n`, an arithmetic Frobenius acts on
`n`-th roots of unity by the unit `p mod n`. The roots need not generate the extension. -/
theorem autToPow_eq_unitOfCoprime {F : Type*} [Field F] [CharZero F] {p : ℕ}
    {Q : Ideal (𝓞 F)} [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : F ≃ₐ[ℚ] F} (hσ : IsArithFrobAt ℤ σ Q) (hQ : Q ≠ ⊤)
    {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) (hn : p.Coprime n) :
    hζ.autToPow ℚ σ = ZMod.unitOfCoprime p hn := by
  have hm : ¬ p ∣ n := by
    intro hdvd
    have hp1 := hn.eq_one_of_dvd hdvd
    have hover := Q.over_def (Ideal.span {(p : ℤ)})
    rw [hp1, Nat.cast_one, Ideal.span_singleton_one] at hover
    exact hQ (Ideal.comap_eq_top_iff.mp hover.symm)
  have hpow := hσ.apply_eq_pow_of_pow_eq_one_of_liesOver_int hζ.pow_eq_one hm Q
  exact Units.ext ((hζ.coe_autToPow_eq_natCast_iff.2 hpow).trans (ZMod.coe_unitOfCoprime p hn).symm)

end IsArithFrobAt

namespace TauCeti.NumberField

open Ideal IsCyclotomicExtension

variable {n : ℕ} [NeZero n] {F : Type*} [Field F] [NumberField F]
  [IsCyclotomicExtension {n} ℚ F]

/-- In a rational cyclotomic extension, the cyclotomic exponent identifies the arithmetic
Frobenius at an unramified prime with the norm of the prime below it. -/
theorem isArithFrobAt_iff_galEquivZMod_eq_absNorm
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hm : (n : 𝓞 ℚ) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal]
    (σ : F ≃ₐ[ℚ] F) :
    IsArithFrobAt (𝓞 ℚ) σ Q ↔
      ((Rat.galEquivZMod n F σ : (ZMod n)ˣ) : ZMod n) =
        Ideal.absNorm 𝔭.asIdeal := by
  rw [isArithFrobAt_iff_autToPow_eq_absNorm (zeta_spec n ℚ F) 𝔭 hm Q σ,
    (zeta_spec n ℚ F).autToPow_eq_unitsMap_galEquivZMod dvd_rfl,
    ZMod.unitsMap_self, MonoidHom.id_apply]

variable {p : ℕ} [Fact p.Prime]

/-- **Cyclotomic Frobenius is the residue class of the rational prime.** In a rational
cyclotomic extension of conductor `n`, an automorphism is an arithmetic Frobenius at a prime
above `p`, for `p` coprime to `n`, exactly when `galEquivZMod` sends it to the unit represented
by `p` modulo `n`.

This is the rational-prime form of `isArithFrobAt_iff_galEquivZMod_eq_absNorm`. -/
theorem isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime
    (hp : p.Coprime n) (Q : Ideal (𝓞 F)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (σ : F ≃ₐ[ℚ] F) :
    IsArithFrobAt ℤ σ Q ↔
      Rat.galEquivZMod n F σ = ZMod.unitOfCoprime p hp := by
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := Ideal.span {(p : ℤ)}) (by simpa using (Fact.out : p.Prime).ne_zero) Q
  let _ : Finite (𝓞 F ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {n} ℚ F
  let τ := arithFrobAt ℤ (F ≃ₐ[ℚ] F) Q
  have hτ : IsArithFrobAt ℤ τ Q := IsArithFrobAt.arithFrobAt _ _ _
  have hcoord (g : F ≃ₐ[ℚ] F) : (zeta_spec n ℚ F).autToPow ℚ g = Rat.galEquivZMod n F g := by
    rw [(zeta_spec n ℚ F).autToPow_eq_unitsMap_galEquivZMod dvd_rfl, ZMod.unitsMap_self,
      MonoidHom.id_apply]
  have hval : Rat.galEquivZMod n F τ = ZMod.unitOfCoprime p hp :=
    hcoord τ ▸ hτ.autToPow_eq_unitOfCoprime Ideal.IsPrime.ne_top' (zeta_spec n ℚ F) hp
  refine ⟨fun h ↦ hcoord σ ▸ h.autToPow_eq_unitOfCoprime Ideal.IsPrime.ne_top' (zeta_spec n ℚ F) hp,
    ?_⟩
  intro h
  exact ((Rat.galEquivZMod n F).injective (h.trans hval.symm)).symm ▸ hτ

/-- Mathlib's chosen arithmetic Frobenius at a prime above `p` in a rational cyclotomic
extension corresponds to the unit `p mod n`. -/
theorem galEquivZMod_arithFrobAt_eq_unitOfCoprime
    [IsGalois ℚ F] (hp : p.Coprime n) (Q : Ideal (𝓞 F)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] [Finite (𝓞 F ⧸ Q)] :
    Rat.galEquivZMod n F (arithFrobAt ℤ (F ≃ₐ[ℚ] F) Q) =
      ZMod.unitOfCoprime p hp :=
  (isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime hp Q _).mp
    (IsArithFrobAt.arithFrobAt ℤ (F ≃ₐ[ℚ] F) Q)

end TauCeti.NumberField
