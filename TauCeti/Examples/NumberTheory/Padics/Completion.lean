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

private theorem surjective_nsmul_padicQuotient : Function.Surjective (fun x : D ↦ p • x) := by
  let : IsDivisibleBy D ℕ :=
    QuotientAddGroup.isDivisibleBy (1 : Submodule ℤ_[p] ℚ_[p]).toAddSubgroup
  exact fun x ↦ IsDivisibleBy.exists_div x (Fact.out : p.Prime).ne_zero

/-- The Prüfer group has zero completion. -/
theorem subsingleton_padicQuotient : Subsingleton (PadicCompletion p D) :=
  subsingleton_iff_surjective_nsmul.mpr (surjective_nsmul_padicQuotient p)

/-- Every reduction of the Prüfer group is trivial. -/
theorem subsingleton_padicQuotient_quotient_span_pow_smul_top (n : ℕ) :
    Subsingleton (D ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ D)) :=
  subsingleton_quotient_span_pow_smul_top_of_surjective_nsmul
    (surjective_nsmul_padicQuotient p) n

/-- The `ℚ_p/ℤ_p`-valued character double dual of the Prüfer group is nonzero,
although its completion vanishes (`subsingleton_padicQuotient`). -/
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
