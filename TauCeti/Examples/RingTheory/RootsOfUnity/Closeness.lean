/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.RootsOfUnity.Closeness

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Huber.Padic.Basic

/-!
# Close and distant roots of unity

A primitive root of unity of `p`-power order is `p`-adically close to `1`. In `ℤ_[3]` the roots `1`
and `-1` are not close, although their ratio has prime power order.

Let `ω` be a cube root of unity with `ω ^ 2 + ω + 1 = 0` in a `2`-adically separated ring. The
sixth root `-ω ^ 2` is `2`-adically close to `ω ^ 2`, but it differs from `ω` by `1`. The orders
three and six have the same odd part, so closeness depends on the roots and not only on their
orders.

The remaining examples show what the hypotheses do. In `ℤ`, the non-units `3` and `-3` have equal
squares and are congruent modulo `3`, but no `3 ^ e`-th powers in common. A pair `(ζ, 1)` with `ζ`
of order six has order six without solving the sixth cyclotomic equation, and `1 - (ζ, 1)` is not
a unit. Finally `2` is a topologically nilpotent unit of `ℚ_[2]`; this topology is not adic for
the ideal `(2)`, which is the unit ideal and does not separate `ℚ_[2]`.
-/

public section

open Polynomial

namespace TauCeti.Examples

/-- A primitive root of unity of `p`-power order is close to `1` when `p` is topologically
nilpotent. -/
example {B : Type*} [CommRing B] [TopologicalSpace B] {I : Ideal B} (hI : IsAdic I) {p e : ℕ}
    (hpn : IsTopologicallyNilpotent (p : B)) (hp : p.Prime) {ζ : B}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) :
    IsTopologicallyNilpotent (ζ - 1) :=
  hI.isTopologicallyNilpotent_sub_of_pow_prime_pow_eq hpn hp (by rw [hζ.pow_eq_one, one_pow])

/-- The roots `1` and `-1` are not close in `ℤ_[3]`: their ratio has order two. -/
example : ¬IsTopologicallyNilpotent (1 - -1 : ℤ_[3]) := by
  rw [Huber.PadicInt.isAdic_maximalIdeal.isTopologicallyNilpotent_sub_iff_exists_pow_prime_pow_eq
    (p := 3) (Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr dvd_rfl) Nat.prime_three
    isUnit_one two_ne_zero (by norm_num)]
  rintro ⟨e, he⟩
  rw [one_pow, (Odd.pow (by decide : Odd 3)).neg_one_pow] at he
  norm_num at he

section CubeRoot

variable {B : Type*} [CommRing B] {ω : B}

/-- The sixth root `-ω ^ 2` is `2`-adically close to the cube root `ω ^ 2`. -/
example : -ω ^ 2 - ω ^ 2 ∈ (Ideal.span {((2 : ℕ) : B)}).radical :=
  sub_mem_radical_of_pow_prime_pow_eq (e := 1)
    (Ideal.le_radical (Ideal.mem_span_singleton_self _)) Nat.prime_two (by ring)

/-- The sixth root `-ω ^ 2` is not `2`-adically close to the cube root `ω`: they differ by `1`. -/
theorem neg_sq_sub_notMem_radical [Nontrivial B]
    [h : IsHausdorff (Ideal.span {((2 : ℕ) : B)}) B] (hω : ω ^ 2 + ω + 1 = 0) :
    -ω ^ 2 - ω ∉ (Ideal.span {((2 : ℕ) : B)}).radical := by
  rw [show -ω ^ 2 - ω = 1 by linear_combination -hω, ← Ideal.eq_top_iff_one,
    Ideal.radical_eq_top]
  exact h.ne_top

/-- Consequently no `2 ^ e`-th powers of `-ω ^ 2` and `ω` agree. -/
example [Nontrivial B] [IsHausdorff (Ideal.span {((2 : ℕ) : B)}) B] (hω : ω ^ 2 + ω + 1 = 0)
    (e : ℕ) : (-ω ^ 2) ^ 2 ^ e ≠ ω ^ 2 ^ e := fun he ↦
  neg_sq_sub_notMem_radical hω <|
    sub_mem_radical_of_pow_prime_pow_eq (Ideal.le_radical (Ideal.mem_span_singleton_self _))
      Nat.prime_two he

/-- The orders three and six have the same odd part. -/
example : ordCompl[2] 3 = ordCompl[2] 6 := by
  rw [show 6 = 2 ^ 1 * 3 by rfl, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]

end CubeRoot

/-- The unit hypothesis is needed: `3` and `-3` have equal squares and are congruent modulo `3`,
but no `3 ^ e`-th powers in common. -/
example : IsHausdorff (Ideal.span {(3 : ℤ)}) ℤ ∧ (3 : ℤ) ^ 2 = (-3) ^ 2 ∧
    3 - -3 ∈ (Ideal.span {(3 : ℤ)}).radical ∧ ¬∃ e, (3 : ℤ) ^ 3 ^ e = (-3) ^ 3 ^ e := by
  refine ⟨Nat.prime_three.isHausdorff_int_span_singleton, by norm_num,
    Ideal.le_radical (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩), ?_⟩
  rintro ⟨e, he⟩
  rw [(Odd.pow (by decide : Odd 3)).neg_pow] at he
  have : (0 : ℤ) < 3 ^ 3 ^ e := by positivity
  omega

section Product

variable {A : Type*} [CommRing A] {ζ : A}

/-- If `ζ` has order six, so does `(ζ, 1)`. -/
example (hζ : IsPrimitiveRoot ζ 6) : IsPrimitiveRoot ((ζ, 1) : A × ℤ) 6 :=
  ⟨Prod.ext hζ.pow_eq_one (one_pow _), fun _ h ↦ hζ.dvd_of_pow_eq_one _ (congrArg Prod.fst h)⟩

/-- The difference `1 - (ζ, 1)` is not a unit. -/
example : ¬IsUnit (1 - ((ζ, 1) : A × ℤ)) := fun h ↦ by
  simpa using h.map (RingHom.snd A ℤ)

/-- The element `(ζ, 1)` does not solve the sixth cyclotomic equation. -/
example : ¬(cyclotomic 6 (A × ℤ)).IsRoot (ζ, 1) := fun h ↦ by
  have := h.isUnit_one_sub_of_cyclotomic_of_not_isPrimePow (by norm_num) (by decide)
  simpa using this.map (RingHom.snd A ℤ)

end Product

/-- The unit `2` of `ℚ_[2]` is topologically nilpotent. -/
example : IsUnit (2 : ℚ_[2]) ∧ IsTopologicallyNilpotent (2 : ℚ_[2]) :=
  ⟨isUnit_iff_ne_zero.mpr two_ne_zero, tendsto_pow_atTop_nhds_zero_of_norm_lt_one <| by
    simpa using Padic.norm_p_lt_one (p := 2)⟩

/-- The field `ℚ_[2]` is not separated for the ideal `(2)`. -/
example : ¬IsHausdorff (Ideal.span {(2 : ℚ_[2])}) ℚ_[2] := fun h ↦
  h.not_isUnit_of_span_singleton (isUnit_iff_ne_zero.mpr two_ne_zero)

end TauCeti.Examples
