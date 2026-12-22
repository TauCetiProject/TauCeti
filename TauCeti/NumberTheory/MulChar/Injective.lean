/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.RingTheory.WittVector.PadicInt
import TauCeti.RingTheory.WittVector.Teichmuller.Integral

/-!
# Injective multiplicative characters on algebraic extensions of finite fields

Every element `x` of a field `K` that is algebraic over a finite field has a `ℤ`-integral
Teichmüller lift `WittVector.teichmuller p x` (`WittVector.isIntegral_teichmuller_of_isIntegral`).
The ring of `ℤ`-integral Witt vectors over `K` is a domain of characteristic zero that is integral
over `ℤ`, hence embeds into any algebraically closed field `L` of characteristic zero. Composing
this embedding with the Teichmüller lift yields an injective multiplicative character `K → L`.

## Main results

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

namespace MulChar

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
    WittVector.isIntegral_teichmuller_of_isIntegral p (Algebra.IsIntegral.isIntegral (R := k) x)
  let lift : MulChar K R :=
    { (WittVector.teichmuller p).codRestrict R hint with
      map_nonunit' := by simp [Subtype.ext_iff] }
  let emb : R →ₐ[ℤ] L := IsAlgClosed.lift
  have hemb : Function.Injective emb :=
    (RingHom.injective_iff_ker_eq_bot (emb : R →+* L)).mpr <|
      (RingHom.ker_eq_comap_bot (emb : R →+* L)).trans (Ideal.eq_bot_of_liesOver_bot ℤ _)
  refine ⟨lift.ringHomComp emb.toRingHom, fun x y h ↦ ?_⟩
  have hlift : lift x = lift y :=
    hemb (by simpa only [MulChar.ringHomComp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] using h)
  -- By construction of `lift`, its underlying Witt vector is the Teichmüller lift.
  have lift_coe : ∀ z, ((lift z : R) : WittVector p K) = WittVector.teichmuller p z := fun _ ↦ rfl
  have hcoeff := congrArg (fun w : R ↦ (w : WittVector p K).coeff 0) hlift
  simpa only [lift_coe, WittVector.teichmuller_coeff_zero] using hcoeff

/-- The algebraic closure of a finite field admits an injective multiplicative character into any
algebraically closed field of characteristic zero. -/
theorem exists_injective_algebraicClosure (k L : Type*) [Field k] [Finite k]
    [Field L] [CharZero L] [IsAlgClosed L] :
    ∃ T : MulChar (AlgebraicClosure k) L, Function.Injective T :=
  exists_injective_of_isAlgebraic k (AlgebraicClosure k) L

end MulChar
