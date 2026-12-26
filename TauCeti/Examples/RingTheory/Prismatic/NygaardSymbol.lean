/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGradedFree
public import TauCeti.RingTheory.Prismatic.NygaardSymbolExpand
public import TauCeti.RingTheory.Prismatic.NygaardSymbolOrientation
import Mathlib.Algebra.Polynomial.Div

/-!
# Polynomial examples of the graded comparison

The substitution `Y ↦ Y + Y²` in `ℤ[Y]` has no preimage of `Y`. Nevertheless its
Nygaard graded symbol for `(Y)` is an isomorphism. For the substitution `Y ↦ Y²`
the graded image skips all odd degrees.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal Polynomial

local notation "J" => span {(X : ℤ[X])}
local notation "φ" => eval₂RingHom (C : ℤ →+* ℤ[X]) (X + X ^ 2)

/-- Evaluation at `0` and `-1` distinguishes the variable from every image. -/
theorem X_notMem_range_add_sq : X ∉ (φ).range := by
  rintro ⟨f, hf⟩
  change f.comp (X + X ^ 2) = X at hf
  have h (a : ℤ) : eval (a + a ^ 2) f = a := by
    have h' := congrArg (eval a) hf
    simpa [eval_comp] using h'
  have hn := h (-1)
  norm_num at hn
  have hz := h 0
  norm_num at hz
  exact (by decide : (0 : ℤ) ≠ -1) (hz.symm.trans hn)

example : Function.Bijective (symbol φ isRegular_X) := by
  refine ⟨symbol_injective _ _, (symbol_surjective_iff _ _).mpr ⟨?_, ?_⟩⟩
  · intro a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨C (y.coeff 0), ?_⟩
    rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, Ideal.Quotient.eq,
      mem_span_singleton, X_dvd_iff]
    simp
  · refine ⟨X, ?_⟩
    rw [coe_eval₂RingHom, eval₂_X, add_sub_cancel_left, span_singleton_pow]
    exact mem_span_singleton_self _

example (m : ℕ) (a : ℤ[X] ⧸ J) :
    monomial (2 * m + 1) a ∈ (symbol (expand ℤ 2).toRingHom isRegular_X).range ↔ a = 0 := by
  rw [monomial_mem_range_symbol_expand_iff (by decide), or_iff_right]
  omega

/-- In the perfect case every step is faithfully flat over the first quotient. -/
example {B : Type*} [CommRing B] (ψ : B ≃+* B) {d : B} (hd : IsRegular d) (n : ℕ) :
    Module.FaithfullyFlat (B ⧸ fil ψ.toRingHom (span {d}) 1) (gr ψ.toRingHom (span {d}) n) :=
  faithfullyFlat_gr ψ.toRingHom n hd (Ideal.Quotient.mk_surjective.comp ψ.surjective)
    ⟨ψ.symm d, by simp⟩

end TauCeti.Prismatic.Nygaard
