/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.WittVector.Domain
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.RingTheory.WittVector.PadicInt

/-!
# Injective multiplicative characters on algebraic extensions of finite fields

Every element `x` of a field `K` that is algebraic over a finite field satisfies `x ^ q = x` for
some `q > 1`, so its Teichmüller lift `WittVector.teichmuller p x` satisfies `X ^ q - X = 0` and
is therefore integral over `ℤ`. The ring of `ℤ`-integral Witt vectors over `K` is a domain of
characteristic zero that is integral over `ℤ`, hence embeds into any algebraically closed field `L`
of characteristic zero. Composing this embedding with the Teichmüller lift yields an injective
multiplicative character `K → L`.

## Main results

* `WittVector.isIntegral_teichmuller_of_pow_eq_self`: if `x ^ m = x` with `1 < m` in a commutative
  ring `R`, then `WittVector.teichmuller p x` is integral over `ℤ`.
* `WittVector.isIntegral_teichmuller_of_isAlgebraic`: every Teichmüller lift over an algebraic
  extension of a finite field is integral over `ℤ`.
* `MulChar.injective_iff_injective_toUnitHom`: on a commutative group with zero, a multiplicative
  character into a nontrivial commutative monoid with zero is injective if and only if its
  restriction `toUnitHom` to units is injective.
* `MulChar.exists_injective_of_isAlgebraic`: every algebraic extension of a finite field admits an
  injective multiplicative character into any algebraically closed field of characteristic zero.
* `MulChar.exists_injective_algebraicClosure`: specialization to `AlgebraicClosure k`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file `src/Lib/LocalGL/Green/FaithfulCharacter.lean` (`New.exists_injective_mulChar`),
  generalized from `AlgebraicClosure k` and `ℂ` to arbitrary algebraic extensions of finite fields
  and arbitrary algebraically closed fields of characteristic zero.
-/

public section

namespace WittVector

/-- If `x ^ m = x` with `1 < m` in a commutative ring `R`, then the Teichmüller lift
`WittVector.teichmuller p x` is integral over `ℤ`. -/
theorem isIntegral_teichmuller_of_pow_eq_self {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    {x : R} {m : ℕ} (hm : 1 < m) (hx : x ^ m = x) : IsIntegral ℤ (teichmuller p x) :=
  ⟨Polynomial.X ^ m - Polynomial.X, Polynomial.monic_X_pow_sub (by simpa using hm), by
    simp [← map_pow, hx]⟩

/-- Every Teichmüller lift of an element of an algebraic extension of a finite field is integral
over `ℤ`. -/
theorem isIntegral_teichmuller_of_isAlgebraic (k : Type*) {K : Type*} [Field k] [Finite k]
    [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] (p : ℕ) [Fact p.Prime] (x : K) :
    IsIntegral ℤ (teichmuller p x) := by
  let F := IntermediateField.adjoin k ({x} : Set K)
  have : Finite F :=
    Module.finite_iff_finite.mp (IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral x))
  let x' : F := ⟨x, IntermediateField.subset_adjoin k {x} (Set.mem_singleton x)⟩
  have hx : x ^ Nat.card F = x := by
    simpa only [IntermediateField.coe_pow] using
      congrArg (fun a : F ↦ (a : K)) (TauCeti.pow_natCard x')
  exact isIntegral_teichmuller_of_pow_eq_self p Finite.one_lt_card hx

end WittVector

namespace MulChar

/-- On a commutative group with zero, a multiplicative character into a nontrivial commutative
monoid with zero is injective if and only if its restriction `toUnitHom` to units is injective. -/
theorem injective_iff_injective_toUnitHom {K R : Type*} [CommGroupWithZero K]
    [CommMonoidWithZero R] [Nontrivial R] {χ : MulChar K R} :
    Function.Injective χ ↔ Function.Injective χ.toUnitHom := by
  refine ⟨fun h u v huv ↦ Units.ext <| h <| by simpa using congrArg Units.val huv,
    fun h x y hxy ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    by_contra hy
    have h0 : χ 0 = 0 := χ.map_nonunit not_isUnit_zero
    have hu : IsUnit (χ y) := (χ.toUnitHom (Units.mk0 y (Ne.symm hy))).isUnit
    rw [← hxy, h0] at hu
    exact not_isUnit_zero hu
  · by_cases hy : y = 0
    · subst hy
      have h0 : χ 0 = 0 := χ.map_nonunit not_isUnit_zero
      have hu : IsUnit (χ x) := (χ.toUnitHom (Units.mk0 x hx)).isUnit
      rw [hxy, h0] at hu
      exact (not_isUnit_zero hu).elim
    · have huv : χ.toUnitHom (Units.mk0 x hx) = χ.toUnitHom (Units.mk0 y hy) :=
        Units.ext (by simpa using hxy)
      exact congrArg Units.val (h huv)

/-- Every algebraic extension `K` of a finite field `k` admits an injective multiplicative character
into any algebraically closed field `L` of characteristic zero. -/
theorem exists_injective_of_isAlgebraic (k K L : Type*) [Field k] [Finite k]
    [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [Field L] [CharZero L] [IsAlgClosed L] :
    ∃ T : MulChar K L, Function.Injective T := by
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let R := integralClosure ℤ (WittVector p K)
  have hint (x : K) : WittVector.teichmuller p x ∈ R :=
    WittVector.isIntegral_teichmuller_of_isAlgebraic k p x
  let lift : MulChar K R :=
    { (WittVector.teichmuller p).codRestrict R hint with
      map_nonunit' := by simp [Subtype.ext_iff] }
  let emb : R →ₐ[ℤ] L := IsAlgClosed.lift
  have hemb : Function.Injective emb :=
    (RingHom.injective_iff_ker_eq_bot emb).mpr
      (Ideal.eq_bot_of_liesOver_bot ℤ (Ideal.comap emb ⊥))
  refine ⟨lift.ringHomComp emb.toRingHom, fun x y h ↦ ?_⟩
  have hlift : lift x = lift y := hemb h
  have hcoeff :
      (WittVector.teichmuller p x).coeff 0 = (WittVector.teichmuller p y).coeff 0 :=
    congrArg (fun w : R ↦ (w : WittVector p K).coeff 0) hlift
  simpa only [WittVector.teichmuller_coeff_zero] using hcoeff

/-- The algebraic closure of a finite field admits an injective multiplicative character into any
algebraically closed field of characteristic zero. -/
theorem exists_injective_algebraicClosure (k L : Type*) [Field k] [Finite k]
    [Field L] [CharZero L] [IsAlgClosed L] :
    ∃ T : MulChar (AlgebraicClosure k) L, Function.Injective T :=
  exists_injective_of_isAlgebraic k (AlgebraicClosure k) L

end MulChar
