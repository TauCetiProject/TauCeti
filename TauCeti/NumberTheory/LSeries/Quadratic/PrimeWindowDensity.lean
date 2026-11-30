/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.LegendreTwist
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.DirichletCharacter.Primitive.Finite

/-!
# Zero-density transfer for Legendre twists over prime windows

A prime exceeding the conductors of all base characters is the greatest prime factor of
any conductor obtained by twisting them by that prime. Consequently a bound for the number
of primitive characters with a zero in a box bounds the number of bad twist primes, without
multiplying the bound by the size of the family of base characters.

This is the conductor-counting step in Levent Alpöge's quadratic twist selection method;
see <https://github.com/leanprover-community/riemann-hypothesis>.
-/

public section

open Filter

namespace TauCeti

/-- The nontrivial primitive characters of conductor at most `Q` with a zero in the box
`σ ≤ Re s`, `|Im s| ≤ H`. A character is counted once even if it has several zeros there. -/
def primitiveCharactersWithBoxZero (Q σ H : ℝ) : Set PrimitiveDirichletCharacter :=
  {χ | (χ.level : ℝ) ≤ Q ∧ χ ≠ 1 ∧
    ∃ s : ℂ, σ ≤ s.re ∧ |s.im| ≤ H ∧ χ.character.LFunction s = 0}

/-- Membership in the conductor-bounded set of characters with a zero in the box. -/
@[simp] theorem mem_primitiveCharactersWithBoxZero_iff
    {Q σ H : ℝ} {χ : PrimitiveDirichletCharacter} :
    χ ∈ primitiveCharactersWithBoxZero Q σ H ↔ (χ.level : ℝ) ≤ Q ∧ χ ≠ 1 ∧
      ∃ s : ℂ, σ ≤ s.re ∧ |s.im| ≤ H ∧ χ.character.LFunction s = 0 := Iff.rfl

/-- A box contains zeros of only finitely many primitive characters of bounded conductor. -/
theorem finite_primitiveCharactersWithBoxZero (Q σ H : ℝ) :
    (primitiveCharactersWithBoxZero Q σ H).Finite :=
  (PrimitiveDirichletCharacter.finite_setOf_level_le ⌊Q⌋₊).subset fun _ hχ ↦
    Nat.le_floor (mem_primitiveCharactersWithBoxZero_iff.mp hχ).1

/-- Odd primes for which a coprime Legendre twist of some base character in `Ξ` has a zero
in the box `σ < Re s`, `|Im s| ≤ H`. -/
def legendreTwistBadPrimes (Ξ : Set PrimitiveDirichletCharacter) (σ H : ℝ) : Set ℕ :=
  {p | ∃ hp : p.Prime, ∃ hp₂ : p ≠ 2,
    letI : Fact p.Prime := ⟨hp⟩
    ∃ ξ ∈ Ξ, ∃ hc : (ξ.level : ℕ).Coprime p,
      ∃ s : ℂ, σ < s.re ∧ |s.im| ≤ H ∧ (ξ.legendreTwist p hp₂ hc).character.LFunction s = 0}

/-- Membership in the set of odd primes with a coprime twist having a zero in the box. -/
@[simp] theorem mem_legendreTwistBadPrimes_iff {Ξ : Set PrimitiveDirichletCharacter}
    {σ H : ℝ} {p : ℕ} : p ∈ legendreTwistBadPrimes Ξ σ H ↔
      ∃ hp : p.Prime, ∃ hp₂ : p ≠ 2,
        letI : Fact p.Prime := ⟨hp⟩
        ∃ ξ ∈ Ξ, ∃ hc : (ξ.level : ℕ).Coprime p,
          ∃ s : ℂ, σ < s.re ∧ |s.im| ≤ H ∧ (ξ.legendreTwist p hp₂ hc).character.LFunction s = 0 :=
  Iff.rfl

/-- For primes in a window between `F` and `U`, the number of bad primes for a family of
base conductors at most `F` is at most the number of nontrivial primitive characters of
conductor at most `F * U` having a zero in the corresponding closed box. -/
theorem ncard_legendreTwistBadPrimes_le {Ξ : Set PrimitiveDirichletCharacter}
    {P : Set ℕ} {F U σ H : ℝ} (hΞ : ∀ ξ ∈ Ξ, (ξ.level : ℝ) ≤ F)
    (hP : ∀ p ∈ P, F ≤ (p : ℝ) ∧ (p : ℝ) ≤ U) :
    (P ∩ legendreTwistBadPrimes Ξ σ H).ncard ≤
      (primitiveCharactersWithBoxZero (F * U) σ H).ncard := by
  let S := primitiveCharactersWithBoxZero (F * U) σ H
  let primeOf (χ : PrimitiveDirichletCharacter) := (χ.level : ℕ).maxPrimeFac
  have hsub : P ∩ legendreTwistBadPrimes Ξ σ H ⊆ primeOf '' S := by
    rintro p ⟨hmem, hbad⟩
    obtain ⟨hp, hp₂, ξ, hξ, hc, s, hs, him, hz⟩ := mem_legendreTwistBadPrimes_iff.mp hbad
    let : Fact p.Prime := ⟨hp⟩
    let ψ := ξ.legendreTwist p hp₂ hc
    have hF := hΞ ξ hξ
    obtain ⟨hFp, hpU⟩ := hP p hmem
    have hlevel : ((ψ.level : ℕ) : ℝ) ≤ F * U := by
      rw [ξ.level_legendreTwist, Nat.cast_mul]
      exact mul_le_mul hF hpU (Nat.cast_nonneg _) (Nat.cast_nonneg _ |>.trans hF)
    have hrecover : primeOf ψ = p :=
      ξ.maxPrimeFac_level_legendreTwist p hp₂ hc
        (Nat.maxPrimeFac_le.trans (Nat.cast_le.mp (hF.trans hFp)))
    have hne : ψ ≠ 1 := by
      intro he
      have : 1 = p := by simpa [primeOf, he] using hrecover
      exact hp.ne_one this.symm
    exact ⟨ψ, mem_primitiveCharactersWithBoxZero_iff.mpr ⟨hlevel, hne, s, hs.le, him, hz⟩,
      hrecover⟩
  have hfin : S.Finite := finite_primitiveCharactersWithBoxZero ..
  exact (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)

/-- Suppose the number of nontrivial primitive characters of conductor at most `Q` with a zero in
`σ ≤ Re s`, `|Im s| ≤ Q` (conductor bound and height both equal to `Q`) is eventually at most
`C * Q^a`. Take a window of primes in `[F, U]` with `1 ≤ F ≤ √U` containing at least `U^b`
primes, and base characters of conductor at most `F`. Call a window prime bad if some coprime
Legendre twist of a base character by it has a zero in `σ < Re s`, `|Im s| ≤ F * U`. If
`3a/2 < b`, then for large `U` the bad primes are at most an `η` fraction of the window,
uniformly in the family, the window and `F`. -/
theorem eventually_ncard_legendreTwistBadPrimes_le_mul {a b C η σ : ℝ}
    (ha : 0 ≤ a) (hab : 3 / 2 * a < b) (hη : 0 < η)
    (hdensity : ∀ᶠ Q : ℝ in atTop,
      ((primitiveCharactersWithBoxZero Q σ Q).ncard : ℝ) ≤ C * Q ^ a) :
    ∀ᶠ U : ℝ in atTop, ∀ (Ξ : Set PrimitiveDirichletCharacter) (P : Set ℕ) (F : ℝ),
      1 ≤ F → F ≤ U ^ (1 / 2 : ℝ) →
      (∀ ξ ∈ Ξ, (ξ.level : ℝ) ≤ F) → (∀ p ∈ P, F ≤ (p : ℝ) ∧ (p : ℝ) ≤ U) →
      U ^ b ≤ (P.ncard : ℝ) →
      ((P ∩ legendreTwistBadPrimes Ξ σ (F * U)).ncard : ℝ) ≤ η * (P.ncard : ℝ) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1 hdensity
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop Q₀,
    eventually_const_mul_rpow_le_rpow hab (C / η)] with U hU hQU hscale Ξ P F hF hFU hΞ hP hcard
  have hU₀ := zero_lt_one.trans_le hU
  have hFU₀ : 0 < F * U := mul_pos (zero_lt_one.trans_le hF) hU₀
  have hd := hQ₀ (F * U) (hQU.trans (le_mul_of_one_le_left hU₀.le hF))
  have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hFU₀ a)).1
    ((Nat.cast_nonneg _).trans hd)
  have hprod : F * U ≤ U ^ (3 / 2 : ℝ) := by
    calc
      F * U ≤ U ^ (1 / 2 : ℝ) * U := mul_le_mul_of_nonneg_right hFU (by linarith)
      _ = U ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hU₀.ne', show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
  calc
    ((P ∩ legendreTwistBadPrimes Ξ σ (F * U)).ncard : ℝ) ≤
        (primitiveCharactersWithBoxZero (F * U) σ (F * U)).ncard := by
      exact_mod_cast ncard_legendreTwistBadPrimes_le hΞ hP
    _ ≤ C * (F * U) ^ a := hd
    _ ≤ C * U ^ (3 / 2 * a) := by
      rw [Real.rpow_mul hU₀.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hprod ha) hC
    _ ≤ η * U ^ b := by
      rw [div_mul_eq_mul_div] at hscale
      simpa only [mul_comm (U ^ b) η] using (div_le_iff₀ hη).mp hscale
    _ ≤ η * (P.ncard : ℝ) := mul_le_mul_of_nonneg_left hcard hη.le

end TauCeti
