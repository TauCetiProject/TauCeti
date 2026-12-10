/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Polynomial.Monic.Separation

/-!
# Checks for the Taylor rigidity of cyclotomic completions

The linear factors at `1` and `-1` are related over `ℤ`, which is separated at `1 - (-1) = 2`, but
those at `i` and `-i` are not related over `ℂ`, where `i - (-i) = 2i` is a unit. Over `ℤ`, every
Taylor expansion of the full cyclotomic completion at a complex root of a cyclotomic polynomial is
injective, and connected sets of positive orders, such as all positive orders or the divisors of
`12`, give domains. The order may vanish in the coefficient ring: over `𝔽₂` the expansion of the
completion at `Φ₄` at its root `1` is injective.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- *test_linear_factors_one_neg_one*: `X - 1 ⇒_ℤ X + 1`, as `ℤ` is separated at `2`. -/
example : RadicalRel (X - C 1 : ℤ[X]) (X - C (-1)) := by
  refine radicalRel_X_sub_C_iff.2 (isHausdorff_span_singleton_iff_not_isUnit.2 ?_)
  rw [sub_neg_eq_add, one_add_one_eq_two]
  exact Int.prime_two.not_isUnit

/-- *test_linear_factors_I_neg_I*: `X - i ⇒_ℂ X + i` fails, as `i - (-i) = 2i` is a unit. -/
example : ¬RadicalRel (X - C Complex.I) (X - C (-Complex.I)) := fun h ↦
  (radicalRel_X_sub_C_iff.1 h).not_isUnit_of_span_singleton
    (isUnit_iff_ne_zero.2 (by simp [Complex.I_ne_zero]))

/-- *test_taylor_int_injective*: the Taylor expansion of the full integral cyclotomic completion at
a complex root of `Φ_n` is injective. -/
example {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : aeval ζ (cyclotomic n ℤ) = 0) :
    Function.Injective (taylorAt (S := {m | 0 < m}) (NeZero.pos n) ζ hζ) :=
  taylorAt_injective isCycloAdjConnected_int_pos _ (fun _ hp _ _ ↦
    isHausdorff_span_singleton_iff_not_isUnit.2 (Nat.prime_iff_prime_int.1 hp).not_isUnit) hζ

/-- *test_cyclotomic_four_char_two*: over `𝔽₂` the order `4` is zero and `1` is a root of
`Φ₄ = (q + 1) ^ 2`. -/
example : aeval (1 : ZMod 2) (cyclotomic 4 (ZMod 2)) = 0 := by
  have h4 : (4 : ℕ) = 2 ^ (1 + 1) := by norm_num
  rw [h4, coe_aeval_eq_eval, eval_one_cyclotomic_prime_pow]
  exact ZMod.natCast_self 2

/-- *test_taylor_char_two*: the Taylor expansion of `𝔽₂[q]^{4}` at the root `1` of `Φ₄` is
injective. -/
example (h : aeval (1 : ZMod 2) (cyclotomic 4 (ZMod 2)) = 0) :
    Function.Injective (taylorAt (S := {4}) (Set.mem_singleton 4) (1 : ZMod 2) h) :=
  taylorAt_injective (Relation.isChainConnectedOn_singleton 4) _ (fun p hp hp4 _ ↦ by
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (n := 2) hp4)
    rw [ZMod.natCast_self, Ideal.span_singleton_eq_bot.2 rfl]
    infer_instance) h

/-- *test_int_pos_isDomain*: the full integral cyclotomic completion is a domain. -/
example : IsDomain (CycloCompletion ℤ {n | 0 < n}) :=
  isDomain_int_of_isCycloAdjConnected isCycloAdjConnected_int_pos (n := 1) Nat.one_pos Nat.one_pos

/-- *test_divisors_twelve_isDomain*: the integral cyclotomic completion at the divisors of `12` is a
domain. -/
example : IsDomain (CycloCompletion ℤ (Nat.divisors 12)) :=
  isDomain_int_of_isCycloAdjConnected
    ((isCycloAdjConnected_divisors_iff (by decide)).2 fun _ hp ↦
      isHausdorff_span_singleton_iff_not_isUnit.2
        (Nat.prime_iff_prime_int.1 (Nat.prime_of_mem_primeFactors hp)).not_isUnit)
    (n := 1) (by simp) Nat.one_pos

end TauCeti.Examples
