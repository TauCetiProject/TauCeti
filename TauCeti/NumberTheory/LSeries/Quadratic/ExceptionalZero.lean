/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
public import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Modulus.Refinement
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.DerivBound
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ExceptionFree
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.LandauPage
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Modulus.Split
import TauCeti.NumberTheory.LSeries.Quadratic.LandauSiegel
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Exceptional real zeros, conductor repulsion, and uniform quadratic zero gaps

For a width parameter `c`, `DirichletCharacter.IsExceptionalPair χ c β` records a real zero `β` of
a nonprincipal quadratic character `χ` of level `N` lying in `(1 - c / log N, 1)`. A natural
number `N` is a `c`-exceptional conductor (`TauCeti.IsExceptionalConductor c N`) when some
primitive character of conductor `N` forms a `c`-exceptional pair `(χ, β)`.

This file develops four families of results on top of `DirichletCharacter.IsExceptionalPair`:

* **Analytic-conductor comparison and completion simplicity**: at width `c ≤ c₁ / 3`, any
  `c`-exceptional pair at level `N` clears the cutoff `1 - c₁ / log X` for every `1 < X ≤ N ^ 3`
  (`DirichletCharacter.IsExceptionalPair.cutoff_lt_of_le_cube`), and in particular the
  analytic-conductor cutoff `1 - c₁ / log Q_an(χ, 0)` for primitive `χ`
  (`DirichletCharacter.IsExceptionalPair.analyticConductor_cutoff_lt`). Below the absolute width
  `c₀ ≤ log 3 / 2` supplied by `TauCeti.LFunctions.exists_exceptionalPair_split`, every primitive
  `c`-exceptional pair is a simple zero of the entire completion
  `(dirichletData χ hprim).entireCompletion`.
* **Exceptional conductors and unconditional emptiness**: `TauCeti.IsExceptionalConductor` is
  characterized by `TauCeti.isExceptionalConductor_iff`, is monotone in `c`, requires `3 ≤ N` and
  `0 < c`, and is unconditionally empty for `c ≤ c_LS` by
  `TauCeti.exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero` (together with emptiness of
  `DirichletCharacter.IsExceptionalPair` at every nonzero level).
* **Repulsion of exceptional conductors**: from the Landau–Page two-real-zero inequality
  (`TauCeti.LFunctions.exists_min_lt_one_sub_div_log_of_real_zeros`), any two distinct
  `c`-exceptional conductors `N₁ < N₂` at width `c ≤ c₀ / 3` satisfy `N₁ ^ 2 < N₂`
  (`TauCeti.sq_lt_of_isExceptionalConductor_of_two_real_zero` and
  `TauCeti.exists_pos_sq_lt_of_isExceptionalConductor`).
* **Uniform fundamental-discriminant real-zero gaps**: specializing
  `TauCeti.exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero` and
  `TauCeti.LFunctions.exists_pos_mul_rpow_neg_le_one_sub_of_LFunction_eq_zero` to
  `fundamentalDiscriminantCharCast` (together with `TauCeti.riemannZeta_lt_zero` and
  `riemannZeta_ne_zero_of_one_le_re` at `D = 1`) yields uniform `c / log |D| ≤ 1 - β` and
  `c_ε |D| ^ (-ε) ≤ 1 - β` separation for every fundamental discriminant `D`.

## Main results

* `DirichletCharacter.IsExceptionalPair.one_sub_mul_log_lt`,
  `DirichletCharacter.IsExceptionalPair.cutoff_lt_of_le_cube`, and
  `DirichletCharacter.IsExceptionalPair.analyticConductor_cutoff_lt`: logarithmic distance and
  analytic-conductor cutoff comparisons for `c`-exceptional pairs.
* `TauCeti.IsExceptionalConductor`, `TauCeti.isExceptionalConductor_iff`, and
  `DirichletCharacter.IsExceptionalPair.isExceptionalConductor`: the `c`-exceptional conductor
  predicate and its introduction/characterization API.
* `TauCeti.exists_pos_analyticOrderAt_dirichletData_entireCompletion_eq_one`: simplicity of
  primitive `c`-exceptional zeros for the entire completion below an absolute width
  `c₀ ≤ log 3 / 2`.
* `TauCeti.exists_pos_not_isExceptionalPair` and
  `TauCeti.exists_pos_not_isExceptionalConductor`: unconditional emptiness below the Landau–Siegel
  exclusion constant.
* `TauCeti.sq_lt_of_isExceptionalConductor_of_two_real_zero` and
  `TauCeti.exists_pos_sq_lt_of_isExceptionalConductor`: Landau–Page repulsion `N₁ ^ 2 < N₂` of
  distinct exceptional conductors.
* `TauCeti.exists_pos_div_log_le_one_sub_of_fundamentalDiscriminant_LFunction_eq_zero` and
  `TauCeti.exists_pos_mul_rpow_neg_le_one_sub_of_fundamentalDiscriminant_LFunction_eq_zero`:
  uniform logarithmic and `|D| ^ (-ε)` separation of real zeros of fundamental-discriminant
  `L`-functions.

## References

* E. Bombieri, *Le grand crible dans la théorie analytique des nombres*, Astérisque 18 (1974),
  Section 7, Proposition 7.1 and equation (25), pp. 373–374.
* D. Koukoulopoulos, *The Distribution of Prime Numbers*, Lemma 11.2 and (12.11)–(12.12).
* OpenAI, *Uniform exclusion of Landau–Siegel zeros*, OpenAI mathematics release of
  1 October 2026, Theorem 1.
-/

public section

open Complex Real

namespace DirichletCharacter.IsExceptionalPair

open TauCeti.LFunctions

/-! ### Cutoff and analytic-conductor comparisons for exceptional pairs -/

/-- Every `c`-exceptional pair `(χ, β)` at level `N` satisfies `(1 - β) log N < c`. -/
theorem one_sub_mul_log_lt {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {c β : ℝ}
    (h : χ.IsExceptionalPair c β) : (1 - β) * Real.log (N : ℝ) < c := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast three_le_level_of_ne_one h.ne_one
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  exact (lt_div_iff₀ hlog).mp (by linarith [h.cutoff_lt])

/-- At width `c ≤ c₁ / 3`, a `c`-exceptional pair at level `N` lies strictly above `1 - c₁ / log X`
for every `X` with `1 < X ≤ N ^ 3`. -/
theorem cutoff_lt_of_le_cube {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {c c₁ β X : ℝ}
    (h : χ.IsExceptionalPair c β) (hc : c ≤ c₁ / 3) (hX₁ : 1 < X) (hX : X ≤ (N : ℝ) ^ 3) :
    1 - c₁ / Real.log X < β := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast three_le_level_of_ne_one h.ne_one
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log X := Real.log_pos hX₁
  have hc₁ : 0 < c₁ := by linarith [h.width_pos]
  have hlog_le : Real.log X ≤ 3 * Real.log (N : ℝ) := by
    calc Real.log X ≤ Real.log ((N : ℝ) ^ 3) := Real.log_le_log (by linarith) hX
      _ = 3 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hdiv : c / Real.log (N : ℝ) ≤ c₁ / Real.log X :=
    calc c / Real.log (N : ℝ)
        ≤ (c₁ / 3) / Real.log (N : ℝ) := div_le_div_of_nonneg_right hc hlogN.le
      _ = c₁ / (3 * Real.log (N : ℝ)) := by ring
      _ ≤ c₁ / Real.log X := div_le_div_of_nonneg_left hc₁.le hlogX hlog_le
  linarith [h.cutoff_lt]

/-- At width `c ≤ c₁ / 3`, a primitive `c`-exceptional pair lies strictly above the
analytic-conductor cutoff `1 - c₁ / log Q_an(χ, 0)`. -/
theorem analyticConductor_cutoff_lt {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {c c₁ β : ℝ} (h : χ.IsExceptionalPair c β) (hprim : χ.IsPrimitive) (hc : c ≤ c₁ / 3) :
    1 - c₁ / Real.log ((dirichletData χ hprim).analyticConductorAt 0) < β := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast three_le_level_of_ne_one h.ne_one
  have hQ_gt : 1 < (dirichletData χ hprim).analyticConductorAt 0 := by
    have hdeg := (dirichletData χ hprim).conductor_mul_three_pow_degree_le 0
    simp only [dirichletData_conductor, dirichletData_degree, PNat.mk_coe, pow_one] at hdeg
    linarith
  have hQ_le : (dirichletData χ hprim).analyticConductorAt 0 ≤ (N : ℝ) ^ 3 :=
    calc (dirichletData χ hprim).analyticConductorAt 0
        ≤ 4 * (N : ℝ) := dirichletData_analyticConductorAt_zero_le χ hprim
      _ ≤ (N : ℝ) ^ 2 * N := by nlinarith
      _ = (N : ℝ) ^ 3 := by ring
  exact h.cutoff_lt_of_le_cube hc hQ_gt hQ_le

end DirichletCharacter.IsExceptionalPair

namespace TauCeti

open _root_.DirichletCharacter LFunctions

/-! ### Exceptional conductors -/

/-- A natural number `N` is a `c`-exceptional conductor if some primitive nonprincipal quadratic
Dirichlet character of conductor `N` forms a `c`-exceptional pair `(χ, β)`. -/
def IsExceptionalConductor (c : ℝ) (N : ℕ) : Prop :=
  ∃ (_ : NeZero N) (χ : DirichletCharacter ℂ N) (β : ℝ),
    χ.IsPrimitive ∧ χ.IsExceptionalPair c β

/-- Characterization of `IsExceptionalConductor` as existence of a primitive `c`-exceptional pair
at conductor `N`. -/
theorem isExceptionalConductor_iff {c : ℝ} {N : ℕ} :
    IsExceptionalConductor c N ↔
      ∃ (_ : NeZero N) (χ : DirichletCharacter ℂ N) (β : ℝ),
        χ.IsPrimitive ∧ χ.IsExceptionalPair c β :=
  (Iff.rfl)

/-- A primitive `c`-exceptional pair at level `N` witnesses that `N` is a `c`-exceptional
conductor. -/
theorem _root_.DirichletCharacter.IsExceptionalPair.isExceptionalConductor {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {c β : ℝ} (h : χ.IsExceptionalPair c β)
    (hprim : χ.IsPrimitive) :
    IsExceptionalConductor c N :=
  ⟨inferInstance, χ, β, hprim, h⟩

namespace IsExceptionalConductor

/-- Monotonicity of exceptional conductors in the width parameter `c`. -/
theorem mono_width {c c' : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) (hc : c ≤ c') :
    IsExceptionalConductor c' N := by
  obtain ⟨hN, χ, β, hprim, hβ⟩ := h
  exact ⟨hN, χ, β, hprim, hβ.mono_width hc⟩

/-- Every `c`-exceptional conductor is at least `3`. -/
theorem three_le {c : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) : 3 ≤ N := by
  obtain ⟨_, _, _, _, hβ⟩ := h
  exact three_le_level_of_ne_one hβ.ne_one

/-- A `c`-exceptional conductor can exist only at positive width `c > 0`. -/
theorem width_pos {c : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) : 0 < c := by
  obtain ⟨_, _, _, _, hβ⟩ := h
  exact hβ.width_pos

end IsExceptionalConductor

/-- Integers at most `2` are never `c`-exceptional conductors. -/
theorem not_isExceptionalConductor_of_le_two {c : ℝ} {N : ℕ} (hN : N ≤ 2) :
    ¬ IsExceptionalConductor c N :=
  fun h ↦ by have := h.three_le; omega

/-! ### Simplicity of the entire completion -/

/-- There is an absolute constant `c₀` with `0 < c₀ ≤ log 3 / 2` such that for every `c ≤ c₀`,
every primitive `c`-exceptional pair `(χ, β)` is a simple zero of the entire completion
`(dirichletData χ hprim).entireCompletion`. -/
theorem exists_pos_analyticOrderAt_dirichletData_entireCompletion_eq_one :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ Real.log 3 / 2 ∧
      ∀ {c : ℝ}, c ≤ c₀ → ∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
        (hprim : χ.IsPrimitive) {β : ℝ}, χ.IsExceptionalPair c β →
        analyticOrderAt (dirichletData χ hprim).entireCompletion (β : ℂ) = 1 := by
  obtain ⟨c₀, hc₀, hc₀_log3, hsplit⟩ := exists_exceptionalPair_split
  refine ⟨c₀, hc₀, hc₀_log3, fun {c} hc {N} _ {χ} hprim {β} h ↦ ?_⟩
  obtain ⟨e, he, hprop, -⟩ := hsplit N
  obtain ⟨⟨hhalf, -⟩, hnat⟩ := hprop χ β ((he χ β).mpr (h.mono_width hc))
  rw [analyticOrderAt_dirichletData_entireCompletion_eq_LFunction χ hprim
    (by simp only [ofReal_re]; linarith),
    ← Nat.cast_analyticOrderNatAt (χ.analyticOrderAt_LFunction_ne_top (β : ℂ)), hnat, Nat.cast_one]

/-! ### Unconditional emptiness from uniform Landau–Siegel exclusion -/

/-- **Unconditional emptiness of the `c`-exceptional pair predicate.** There is an absolute
constant `c_LS > 0` such that no Dirichlet character of any nonzero level has a `c`-exceptional
pair for any `c ≤ c_LS`. -/
theorem exists_pos_not_isExceptionalPair :
    ∃ c_LS : ℝ, 0 < c_LS ∧ ∀ {c : ℝ}, c ≤ c_LS →
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (β : ℝ),
        ¬ χ.IsExceptionalPair c β := by
  obtain ⟨c_LS, hc_LS, hexcl⟩ := exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero
  exact ⟨c_LS, hc_LS, fun hc N _ χ β h ↦ not_lt_of_ge
    (hc.trans (hexcl N χ (MulChar.isQuadratic_iff_sq_eq_one.mpr h.sq_eq_one)
      h.ne_one β h.LFunction_eq_zero))
    h.one_sub_mul_log_lt⟩

/-- **Unconditional emptiness of exceptional conductors.** There is an absolute constant
`c_LS > 0` such that no natural number is a `c`-exceptional conductor for any `c ≤ c_LS`. -/
theorem exists_pos_not_isExceptionalConductor :
    ∃ c_LS : ℝ, 0 < c_LS ∧ ∀ {c : ℝ}, c ≤ c_LS → ∀ N : ℕ, ¬ IsExceptionalConductor c N := by
  obtain ⟨c_LS, hc_LS, hno⟩ := exists_pos_not_isExceptionalPair
  exact ⟨c_LS, hc_LS, fun hc N ⟨_, χ, β, _, hβ⟩ ↦ hno hc N χ β hβ⟩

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
at every width `c ≤ c_star`, any two distinct `c`-exceptional conductors `N₁ < N₂` satisfy
`N₁ ^ 2 < N₂`. -/
theorem exists_pos_sq_lt_of_isExceptionalConductor :
    ∃ c_star : ℝ, 0 < c_star ∧ ∀ {c : ℝ}, c ≤ c_star →
      ∀ {N₁ N₂ : ℕ}, IsExceptionalConductor c N₁ → IsExceptionalConductor c N₂ →
        N₁ < N₂ → N₁ ^ 2 < N₂ := by
  obtain ⟨c₀, hc₀, htwo⟩ := exists_min_lt_one_sub_div_log_of_real_zeros
  exact ⟨c₀ / 3, by positivity, fun {_} hc {_ _} h₁ h₂ hN ↦
    sq_lt_of_isExceptionalConductor_of_two_real_zero htwo hc h₁ h₂ hN⟩

/-! ### Uniform fundamental-discriminant real-zero separation -/

/-- **Uniform logarithmic zero gap for fundamental-discriminant characters.** There is an absolute
constant `c > 0` such that for every fundamental discriminant `D`, every real zero `β` of
`L(s, χ_D)` satisfies `c / log |D| ≤ 1 - β` (holding at `D = 1` via `log 1 = 0`). -/
theorem exists_pos_div_log_le_one_sub_of_fundamentalDiscriminant_LFunction_eq_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ℤ) [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (β : ℝ),
      (Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction β = 0 →
        c / Real.log |(D : ℝ)| ≤ 1 - β := by
  obtain ⟨c, hc, hexcl⟩ := exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero
  refine ⟨c, hc, fun D _ hD β hzero ↦ ?_⟩
  rcases eq_or_ne D 1 with rfl | hD1
  · simp only [Int.cast_one, abs_one, Real.log_one, div_zero]
    by_contra! hβ
    have hζ : riemannZeta (β : ℂ) = 0 := by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero
    exact riemannZeta_ne_zero_of_one_le_re (by simp only [ofReal_re]; linarith) hζ
  · have hne : Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD ≠ 1 := by simp [hD1]
    have hlog : 0 < Real.log (D.natAbs : ℝ) := zero_lt_one.trans (one_lt_log_level_of_ne_one hne)
    have h := (div_le_iff₀ hlog).mpr
      (hexcl D.natAbs (Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD)
        (Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD) hne β hzero)
    rwa [Nat.cast_natAbs, Int.cast_abs] at h

/-- **Uniform `|D| ^ (-ε)` real-zero gap for fundamental-discriminant characters.** For every
`ε > 0`, there is a constant `c_ε > 0` such that for every fundamental discriminant `D`, every real
zero `β` of `L(s, χ_D)` satisfies `c_ε |D| ^ (-ε) ≤ 1 - β`. -/
theorem exists_pos_mul_rpow_neg_le_one_sub_of_fundamentalDiscriminant_LFunction_eq_zero
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ℤ) [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (β : ℝ),
      (Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction β = 0 →
        c * |(D : ℝ)| ^ (-ε) ≤ 1 - β := by
  obtain ⟨c, hc, hgap⟩ := exists_pos_mul_rpow_neg_le_one_sub_of_LFunction_eq_zero hε
  refine ⟨min c 1, lt_min hc one_pos, fun D _ hD β hzero ↦ ?_⟩
  rcases eq_or_ne D 1 with rfl | hD1
  · simp only [Int.cast_one, abs_one, Real.one_rpow, mul_one]
    have hζ : riemannZeta (β : ℂ) = 0 := by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero
    have hβ : β ≤ 0 := by
      by_contra! hβ0
      rcases lt_or_ge β 1 with hβ1 | hβ1
      · open scoped ComplexOrder in exact (riemannZeta_lt_zero hβ0 hβ1).ne hζ
      · exact riemannZeta_ne_zero_of_one_le_re (by simp only [ofReal_re]; exact hβ1) hζ
    exact (min_le_right _ _).trans (by linarith)
  · have h := hgap D.natAbs (Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD)
      (by simp [hD1]) β hzero
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h

end TauCeti
