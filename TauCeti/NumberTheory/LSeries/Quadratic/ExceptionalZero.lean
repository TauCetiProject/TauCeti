/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Modulus.Refinement
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ExceptionFree
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.LandauPage

/-!
# Exceptional conductors and their repulsion

For a width parameter `c`, `DirichletCharacter.IsExceptionalPair χ c β` records a real zero `β` of
a nonprincipal quadratic character `χ` of level `N` lying in `(1 - c / log N, 1)`. A natural
number `N` is a `c`-exceptional conductor (`TauCeti.IsExceptionalConductor c N`) when `N` is
nonzero and some primitive character of conductor `N` forms a `c`-exceptional pair `(χ, β)`.

Exceptional conductors are characterized by `TauCeti.isExceptionalConductor_iff`, are monotone in
`c`, require `3 ≤ N` and `0 < c`, and are unconditionally empty for `c ≤ c_LS`, because
`DirichletCharacter.IsExceptionalPair` is empty at every nonzero level there
(`TauCeti.LFunctions.exists_pos_forall_not_isExceptionalPair`).

From the Landau–Page two-real-zero inequality
(`TauCeti.LFunctions.exists_min_lt_one_sub_div_log_of_real_zeros`), any two `c`-exceptional
conductors `N₁ < N₂` at width `c ≤ c₀ / 3` satisfy `N₁ ^ 2 < N₂`.

## Main results

* `TauCeti.IsExceptionalConductor`, `TauCeti.isExceptionalConductor_iff`, and
  `DirichletCharacter.IsExceptionalPair.isExceptionalConductor`: the `c`-exceptional conductor
  predicate and its introduction/characterization API.
* `TauCeti.exists_pos_not_isExceptionalConductor`: unconditional emptiness of exceptional
  conductors below the Landau–Siegel exclusion constant.
* `TauCeti.sq_lt_of_isExceptionalConductor_of_two_real_zero` and
  `TauCeti.exists_pos_sq_lt_of_isExceptionalConductor`: Landau–Page repulsion `N₁ ^ 2 < N₂` of
  exceptional conductors.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. (2) 191 (2020), 355–392, §7, Proposition 7.1, (23)–(24), and the repulsion
  (25), pp. 373–374.
* OpenAI, *Uniform exclusion of Landau–Siegel zeros*, OpenAI mathematics release of
  1 October 2026, Theorem 1.
-/

public section

namespace TauCeti

open _root_.DirichletCharacter LFunctions

/-! ### Exceptional conductors -/

/-- A natural number `N` is a `c`-exceptional conductor if `N` is nonzero and some primitive
nonprincipal quadratic Dirichlet character of conductor `N` forms a `c`-exceptional pair
`(χ, β)`. -/
def IsExceptionalConductor (c : ℝ) (N : ℕ) : Prop :=
  ∃ (_ : NeZero N) (χ : DirichletCharacter ℂ N) (β : ℝ),
    χ.IsPrimitive ∧ χ.IsExceptionalPair c β

/-- A natural number `N` is a `c`-exceptional conductor if and only if `N` is nonzero and some
primitive Dirichlet character modulo `N` forms a `c`-exceptional pair. -/
theorem isExceptionalConductor_iff {c : ℝ} {N : ℕ} :
    IsExceptionalConductor c N ↔
      ∃ (_ : NeZero N) (χ : DirichletCharacter ℂ N) (β : ℝ),
        χ.IsPrimitive ∧ χ.IsExceptionalPair c β :=
  (Iff.rfl)

/-- A primitive `c`-exceptional pair at nonzero level `N` witnesses that `N` is a `c`-exceptional
conductor. -/
theorem _root_.DirichletCharacter.IsExceptionalPair.isExceptionalConductor {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {c β : ℝ} (h : χ.IsExceptionalPair c β)
    (hprim : χ.IsPrimitive) :
    IsExceptionalConductor c N :=
  ⟨inferInstance, χ, β, hprim, h⟩

namespace IsExceptionalConductor

/-- If `N` is a `c`-exceptional conductor and `c ≤ c'`, then `N` is a `c'`-exceptional
conductor. -/
theorem mono_width {c c' : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) (hc : c ≤ c') :
    IsExceptionalConductor c' N := by
  obtain ⟨hN, χ, β, hprim, hβ⟩ := h
  exact ⟨hN, χ, β, hprim, hβ.mono_width hc⟩

/-- Every `c`-exceptional conductor is at least `3`. -/
theorem three_le {c : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) : 3 ≤ N := by
  obtain ⟨_, _, _, _, hβ⟩ := h
  exact three_le_level_of_ne_one hβ.ne_one

/-- Every `c`-exceptional conductor has positive width `0 < c`. -/
theorem width_pos {c : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) : 0 < c := by
  obtain ⟨_, _, _, _, hβ⟩ := h
  exact hβ.width_pos

end IsExceptionalConductor

/-- No natural number `N ≤ 2` is a `c`-exceptional conductor. -/
theorem not_isExceptionalConductor_of_le_two {c : ℝ} {N : ℕ} (hN : N ≤ 2) :
    ¬ IsExceptionalConductor c N :=
  fun h ↦ by have := h.three_le; omega

/-! ### Unconditional emptiness from uniform Landau–Siegel exclusion -/

/-- **Unconditional emptiness of exceptional conductors.** There is an absolute constant
`c_LS > 0` such that for every `c ≤ c_LS`, no natural number is a `c`-exceptional conductor. -/
theorem exists_pos_not_isExceptionalConductor :
    ∃ c_LS : ℝ, 0 < c_LS ∧ ∀ {c : ℝ}, c ≤ c_LS → ∀ N : ℕ, ¬ IsExceptionalConductor c N := by
  obtain ⟨c_LS, hc_LS, hno⟩ := exists_pos_forall_not_isExceptionalPair
  exact ⟨c_LS, hc_LS, fun hc N ⟨_, χ, β, _, hβ⟩ ↦ hno _ hc N χ β hβ⟩

/-! ### Repulsion of exceptional conductors -/

/-- **Landau–Page repulsion of exceptional conductors (parametric form).** If `htwo` is the
Landau–Page two-real-zero inequality with constant `c₀` and `c ≤ c₀ / 3`, then any two
`c`-exceptional conductors `N₁ < N₂` satisfy `N₁ ^ 2 < N₂`. -/
theorem sq_lt_of_isExceptionalConductor_of_two_real_zero {c₀ c : ℝ} {N₁ N₂ : ℕ}
    (htwo : ∀ {χ ψ : PrimitiveDirichletCharacter}, χ ≠ ψ →
      ψ.character.IsQuadratic → ∀ {β γ : ℝ},
        0 < meromorphicOrderAt χ.character.LFunction (β : ℂ) →
        0 < meromorphicOrderAt ψ.character.LFunction (γ : ℂ) →
        min β γ < 1 - c₀ / Real.log ((χ.level : ℝ) * (ψ.level : ℝ)))
    (hc : c ≤ c₀ / 3) (h₁ : IsExceptionalConductor c N₁) (h₂ : IsExceptionalConductor c N₂)
    (hN : N₁ < N₂) : N₁ ^ 2 < N₂ := by
  obtain ⟨hN₁, χ₁, β₁, hprim₁, hβ₁⟩ := h₁
  obtain ⟨hN₂, χ₂, β₂, hprim₂, hβ₂⟩ := h₂
  by_contra! hle
  let p₁ : PrimitiveDirichletCharacter := ⟨⟨N₁, NeZero.pos N₁⟩, χ₁, hprim₁⟩
  let p₂ : PrimitiveDirichletCharacter := ⟨⟨N₂, NeZero.pos N₂⟩, χ₂, hprim₂⟩
  have hp_ne : p₁ ≠ p₂ := fun he ↦ by
    have : N₁ = N₂ := congrArg (fun p : PrimitiveDirichletCharacter ↦ (p.level : ℕ)) he
    omega
  have hord₁ : 0 < meromorphicOrderAt χ₁.LFunction (β₁ : ℂ) :=
    χ₁.meromorphicOrderAt_LFunction_pos_iff.mpr ⟨hβ₁.LFunction_eq_zero, .inr hβ₁.ne_one⟩
  have hord₂ : 0 < meromorphicOrderAt χ₂.LFunction (β₂ : ℂ) :=
    χ₂.meromorphicOrderAt_LFunction_pos_iff.mpr ⟨hβ₂.LFunction_eq_zero, .inr hβ₂.ne_one⟩
  have hmin := htwo hp_ne (MulChar.isQuadratic_iff_sq_eq_one.mpr hβ₂.sq_eq_one) hord₁ hord₂
  have h1 : (3 : ℝ) ≤ N₁ := by exact_mod_cast three_le_level_of_ne_one hβ₁.ne_one
  have h2 : (3 : ℝ) ≤ N₂ := by exact_mod_cast three_le_level_of_ne_one hβ₂.ne_one
  have h12 : (N₁ : ℝ) < N₂ := by exact_mod_cast hN
  have hle' : (N₂ : ℝ) ≤ (N₁ : ℝ) ^ 2 := by exact_mod_cast hle
  have hcube₁ : (N₁ : ℝ) * (N₂ : ℝ) ≤ (N₁ : ℝ) ^ 3 :=
    calc (N₁ : ℝ) * (N₂ : ℝ) ≤ (N₁ : ℝ) * (N₁ : ℝ) ^ 2 := by nlinarith
      _ = (N₁ : ℝ) ^ 3 := by ring
  have hcube₂ : (N₁ : ℝ) * (N₂ : ℝ) ≤ (N₂ : ℝ) ^ 3 :=
    calc (N₁ : ℝ) * (N₂ : ℝ) ≤ (N₂ : ℝ) * (N₂ : ℝ) ^ 2 := by nlinarith
      _ = (N₂ : ℝ) ^ 3 := by ring
  have hcut₁ : 1 - c₀ / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) < β₁ :=
    hβ₁.cutoff_lt_of_le_cube hc (by nlinarith) hcube₁
  have hcut₂ : 1 - c₀ / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) < β₂ :=
    hβ₂.cutoff_lt_of_le_cube hc (by nlinarith) hcube₂
  simp only [p₁, p₂, PNat.mk_coe] at hmin
  exact not_lt_of_ge (lt_min hcut₁ hcut₂).le hmin

/-- **Repulsion of exceptional conductors.** There is an absolute constant `c_star > 0` such that
at every width `c ≤ c_star`, any two `c`-exceptional conductors `N₁ < N₂` satisfy
`N₁ ^ 2 < N₂`. -/
theorem exists_pos_sq_lt_of_isExceptionalConductor :
    ∃ c_star : ℝ, 0 < c_star ∧ ∀ {c : ℝ}, c ≤ c_star →
      ∀ {N₁ N₂ : ℕ}, IsExceptionalConductor c N₁ → IsExceptionalConductor c N₂ →
        N₁ < N₂ → N₁ ^ 2 < N₂ := by
  obtain ⟨c₀, hc₀, htwo⟩ := exists_min_lt_one_sub_div_log_of_real_zeros
  exact ⟨c₀ / 3, by positivity, fun {_} hc {_ _} h₁ h₂ hN ↦
    sq_lt_of_isExceptionalConductor_of_two_real_zero htwo hc h₁ h₂ hN⟩

end TauCeti
