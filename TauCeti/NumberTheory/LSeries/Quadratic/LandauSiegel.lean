/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.DerivBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PrimeBias
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.InertPrimeSum.Basic
import TauCeti.NumberTheory.LSeries.Quadratic.RealZero

/-!
# Uniform exclusion of Landau–Siegel zeros

There is one absolute constant `c > 0` such that every real zero `β` of `L(s, χ)`, for every
primitive nonprincipal quadratic Dirichlet character `χ` of conductor `q`, satisfies
`(1 - β) log q ≥ c` (`TauCeti.landau_siegel_exclusion`). For an imprimitive nonprincipal
quadratic character the same holds with the level in place of the conductor
(`TauCeti.exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero`). In particular no quadratic
character has a Landau–Siegel zero, so an estimate whose error term allows for such an
exceptional zero holds without it.

Write `δ = (1 - β) log q` and weigh the primes `p ≤ X = q ^ C` by `log p / p`, a total weight of
`log X + O(1)` (Mertens). Two estimates bound the weight of the primes with `χ(p) = -1`:

* Landau's deduction
  (`exists_log_sub_le_sum_primesLE_filter_eq_neg_one_log_div_of_LFunction_eq_zero`, in namespace
  `DirichletCharacter`) shows that a zero `β > 0` leaves all of it but
  `A (log q + (1 - β) (log X) ^ 2)` to these primes, for an absolute `A`;
* the determinant method (`TauCeti.inert_prime_sum_le`) shows that they carry at most
  `(3 / 4) log X + K_C`, for every large enough `C` divisible by `3`.

At `X = q ^ C` with `C ≥ 8 A` this gives `(C / 4 - A - A C ^ 2 δ) log q ≤ K_C`, so
`δ ≥ 1 / (16 A C)` as soon as `log q > 16 K_C / C`. Below this threshold the conductor is
bounded, and the inverse-level gap `1 - β ≥ log φ / (512 q)`
(`DirichletCharacter.div_level_le_one_sub_of_LFunction_eq_zero`) bounds `δ` from below. A zero
`β ≤ 0` has `δ ≥ log q > 1`. So no conductor is set aside, and the constant is
`c = min (1 / (16 A C)) (min 1 (log φ / (512 exp (16 K_C / C))))`, an explicit expression in the
constants of the two estimates. The Lean statements are existential and do not record this.

## Main results

* `TauCeti.landau_siegel_exclusion`: `(1 - β) log q ≥ c` for every real zero `β` of every
  primitive nonprincipal quadratic character of conductor `q`.
* `TauCeti.exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero`: the same bound for every
  nonprincipal quadratic character, with its level in place of the conductor.

## References

* B. Green, *On Landau–Siegel zeros*, 2026, Theorem 1.1 (the inert-prime bound).
* OpenAI, *Uniform exclusion of Landau–Siegel zeros*, OpenAI mathematics release of
  1 October 2026, Theorem 1 and §§2, 6 (the deduction from the prime bias).
-/

public section

open DirichletCharacter

namespace TauCeti

/-- Above an explicit conductor threshold `exp T`, a real zero `β > 0` of a primitive
nonprincipal quadratic character of conductor `q` satisfies `(1 - β) log q ≥ c`: the prime bias
forced by the zero contradicts the inert-prime bound at `X = q ^ C`. -/
private theorem exists_pos_le_one_sub_mul_log_of_lt_log :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ.IsQuadratic → χ ≠ 1 → T < Real.log q →
      ∀ β : ℝ, 0 < β → χ.LFunction β = 0 → c ≤ (1 - β) * Real.log q := by
  obtain ⟨A, hA, hbias⟩ :=
    exists_log_sub_le_sum_primesLE_filter_eq_neg_one_log_div_of_LFunction_eq_zero
  obtain ⟨C₀, hinert⟩ := inert_prime_sum_le
  -- a multiple of `3` that is at least `C₀` and at least `8 A`
  set C : ℕ := 3 * (C₀ + ⌈8 * A⌉₊) with hC_def
  have hCA : 8 * A ≤ C := by
    have := Nat.le_ceil (8 * A)
    push_cast [hC_def]
    linarith [(Nat.cast_nonneg C₀ : (0 : ℝ) ≤ C₀)]
  have hC0 : (0 : ℝ) < C := by linarith
  obtain ⟨K, hK⟩ := hinert C (by omega) (Dvd.intro _ rfl)
  refine ⟨1 / (16 * A * C), by positivity, 16 * K / C,
    fun q _ χ hχ hquad hne hT β hβ hzero ↦ ?_⟩
  have hq3 : 3 ≤ q := χ.three_le_level_of_ne_one hne
  set L := Real.log q with hL_def
  have hL : 1 < L := one_lt_log_level_of_ne_one hne
  -- the prime bias and the inert-prime bound at `X = q ^ C`, where `log X = C L`
  have hX : Real.exp 1 ≤ ((q ^ C : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ≤ q ^ C :=
      (Nat.ofNat_le_cast.mpr hq3).trans (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
        (by positivity))
    push_cast
    linarith [Real.exp_one_lt_d9]
  have hlower := hbias q χ hχ hne hquad β hβ hzero _ hX
  have hupper := hK q χ hq3 hχ hquad hne
  rw [Nat.floor_natCast] at hlower
  push_cast at hlower
  rw [Real.log_pow] at hlower hupper
  rw [← hL_def] at hlower hupper
  -- a zero with `(1 - β) L < 1 / (16 A C)` would force `C L / 16 ≤ K`, i.e. `L ≤ 16 K / C`
  by_contra! hδ
  have hzero_term : A * ((1 - β) * (C * L) ^ 2) ≤ C * L / 16 := by
    have hAC : 0 ≤ A * C ^ 2 * L := by positivity
    calc A * ((1 - β) * (C * L) ^ 2) = A * C ^ 2 * L * ((1 - β) * L) := by ring
      _ ≤ A * C ^ 2 * L * (1 / (16 * A * C)) := mul_le_mul_of_nonneg_left hδ.le hAC
      _ = C * L / 16 := by field_simp
  have hAL : A * L ≤ C * L / 8 := by nlinarith
  rw [div_lt_iff₀ hC0] at hT
  linarith

/-- **Uniform exclusion of Landau–Siegel zeros.** There is an absolute constant `c > 0` such that
every real zero `β` of `L(s, χ)`, for every primitive nonprincipal quadratic Dirichlet character
`χ` of conductor `q`, satisfies `c ≤ (1 - β) log q`. -/
theorem landau_siegel_exclusion :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ.IsQuadratic → χ ≠ 1 →
      ∀ β : ℝ, χ.LFunction β = 0 → c ≤ (1 - β) * Real.log q := by
  obtain ⟨c₁, hc₁, T, hlarge⟩ := exists_pos_le_one_sub_mul_log_of_lt_log
  have hφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  refine ⟨min c₁ (min 1 (Real.log Real.goldenRatio / (512 * Real.exp T))), by positivity,
    fun q _ χ hχ hquad hne β hzero ↦ ?_⟩
  set L := Real.log q
  have hL : 1 < L := one_lt_log_level_of_ne_one hne
  rcases le_or_gt β 0 with hβ | hβ
  · -- a zero `β ≤ 0` has `(1 - β) L ≥ L > 1`
    exact (min_le_right _ _).trans <| (min_le_left _ _).trans <| by nlinarith
  rcases lt_or_ge T L with hT | hT
  · exact (min_le_left _ _).trans (hlarge q χ hχ hquad hne hT β hβ hzero)
  -- below the threshold, `q = exp L ≤ exp T` and the inverse-level gap bounds `1 - β`
  have hgap := χ.div_level_le_one_sub_of_LFunction_eq_zero hquad hne hzero
  have hq : (q : ℝ) ≤ Real.exp T := by
    rw [← Real.exp_log (Nat.cast_pos.mpr (NeZero.pos q))]
    exact Real.exp_le_exp.mpr hT
  have hgap' : Real.log Real.goldenRatio / (512 * Real.exp T) ≤ 1 - β :=
    (div_le_div_of_nonneg_left hφ.le (by have := NeZero.pos q; positivity) (by linarith)).trans
      hgap
  have h1β : 0 ≤ 1 - β := (by positivity : (0 : ℝ) ≤ _).trans hgap'
  exact (min_le_right _ _).trans <| (min_le_right _ _).trans <|
    hgap'.trans (le_mul_of_one_le_right h1β hL.le)

/-- **Uniform exclusion of Landau–Siegel zeros, at any level.** There is an absolute constant
`c > 0` such that every real zero `β` of `L(s, χ)`, for every nonprincipal quadratic Dirichlet
character `χ` of nonzero level `N`, primitive or not, satisfies `c ≤ (1 - β) log N`. -/
theorem exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsQuadratic → χ ≠ 1 →
      ∀ β : ℝ, χ.LFunction β = 0 → c ≤ (1 - β) * Real.log N := by
  obtain ⟨c, hc, hprim⟩ := landau_siegel_exclusion
  refine ⟨min c 1, by positivity, fun N _ χ hquad hne β hzero ↦ ?_⟩
  have hN : 1 < Real.log N := one_lt_log_level_of_ne_one hne
  rcases le_or_gt β 0 with hβ | hβ
  · -- a zero `β ≤ 0` has `(1 - β) log N ≥ log N > 1`
    exact (min_le_right _ _).trans (by nlinarith)
  -- otherwise `β` is a zero of the primitive character inducing `χ`, of conductor `q ≤ N`
  have hprim_ne : χ.primitiveCharacter ≠ 1 :=
    (primitiveCharacter_eq_one_iff χ).not.mpr hne
  have : NeZero χ.conductor := ⟨by have := χ.three_le_conductor_of_ne_one hne; omega⟩
  have hprim_zero : χ.primitiveCharacter.LFunction β = 0 :=
    (LFunction_changeLevel_eq_zero_iff χ.primitiveCharacter
      χ.conductor_dvd_level (by simpa using hβ.ne') (.inl hprim_ne)).mp
      (by rwa [χ.changeLevel_primitiveCharacter])
  have h := hprim χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    hquad.primitiveCharacter hprim_ne β hprim_zero
  have hq : 0 < Real.log χ.conductor :=
    zero_lt_one.trans (one_lt_log_level_of_ne_one hprim_ne)
  have h1β : 0 ≤ 1 - β := by
    by_contra! h'
    nlinarith
  have hlog : Real.log χ.conductor ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (mod_cast χ.conductor_le_level)
  exact (min_le_left _ _).trans (h.trans (mul_le_mul_of_nonneg_left hlog h1β))

end TauCeti
