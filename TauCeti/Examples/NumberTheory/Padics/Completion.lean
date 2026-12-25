/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Completion
public import TauCeti.RingTheory.AdicCompletion.Finsupp
import TauCeti.NumberTheory.Padics.PruferQuotient
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Examples distinguishing three p-adic completions

The quotient tower in Rubin, *Euler Systems* (1999 draft), I, Example 2.1 can vanish
while the character double dual of I, Definition 6.2 is nonzero, as for `ℚ_p/ℤ_p`.
The tensor comparison can fail in either direction outside finite generation.
-/

public section

open scoped TensorProduct Pointwise

namespace TauCeti.PadicCompletion

example : Subsingleton (PadicCompletion 3 (ZMod 2)) :=
  subsingleton_of_coprime (by rw [Nat.card_eq_fintype_card, ZMod.card]; decide)

variable (p : ℕ) [Fact p.Prime]

example : Function.Bijective (PadicInt.tensorAdicCompletionEquiv p ℤ) :=
  (PadicInt.tensorAdicCompletionEquiv p ℤ).bijective

example : Subsingleton (PadicCompletion p ℚ) :=
  subsingleton_iff_surjective_nsmul.mpr fun x ↦
    IsDivisibleBy.exists_div x (Fact.out : p.Prime).ne_zero

local notation "D" => ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

/-- Every reduction of the Prüfer group is trivial. -/
theorem subsingleton_padicQuotient_mod (n : ℕ) :
    Subsingleton (D ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ D)) := by
  rw [Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.eq_top_iff']
  intro x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, hb⟩ := IsDivisibleBy.exists_div a (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  refine (Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨Submodule.Quotient.mk b,
    Submodule.mem_top, ?_⟩
  rw [← Int.natCast_pow, natCast_zsmul, ← Submodule.Quotient.mk_smul, hb]

/-- The Prüfer group has zero completion. -/
theorem subsingleton_padicQuotient : Subsingleton (PadicCompletion p D) := by
  have := subsingleton_padicQuotient_mod p 1
  rw [pow_one, Submodule.Quotient.subsingleton_iff] at this
  exact AdicCompletion.subsingleton_iff.mpr this

/-- Evaluation on the identity character detects a nonzero point of the Prüfer group. -/
theorem nontrivial_padicQuotient_bidual : Nontrivial ((D →+ D) →+ D) := by
  let e := ratCirclePrimaryEquivPadicQuotient p
  let x := e (ZMod.toRatCirclePrimaryComponent p 1)
  have hx : x ≠ 0 := by simp [x, ZMod.toRatCirclePrimaryComponent_eq_zero]
  exact ⟨AddMonoidHom.eval x, 0, fun h ↦ hx (DFunLike.congr_fun h (AddMonoidHom.id D))⟩

/-- At countable rank the tensor comparison misses the vector with coordinates `p ^ i`. -/
example : ¬ Function.Surjective
    (AdicCompletion.ofTensorProduct (Ideal.span {(p : ℤ)}) (ℕ →₀ ℤ)) :=
  AdicCompletion.not_surjective_ofTensorProduct_finsupp
    (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- At a different prime, the completion of the local integers vanishes. -/
theorem subsingleton_padicInt (h : ℓ ≠ p) : Subsingleton (PadicCompletion p ℤ_[ℓ]) := by
  have hp : IsUnit (p : ℤ_[ℓ]) :=
    PadicInt.isUnit_natCast_of_coprime ((Nat.coprime_primes Fact.out Fact.out).mpr h)
  apply subsingleton_iff_surjective_nsmul.mpr
  intro x
  obtain ⟨y, hy⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp hp).surjective x
  exact ⟨y, by simpa [nsmul_eq_mul] using hy⟩

example : Nontrivial (ℤ_[p] ⊗[ℤ] ℤ_[ℓ]) :=
  Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain ℤ ℤ_[p] ℤ_[ℓ]
    (algebraMap ℤ ℤ_[p]).injective_int (algebraMap ℤ ℤ_[ℓ]).injective_int

end TauCeti.PadicCompletion
