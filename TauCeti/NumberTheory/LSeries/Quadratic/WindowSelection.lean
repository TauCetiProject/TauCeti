/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz.Clipped
public import TauCeti.NumberTheory.LSeries.Quadratic.PrimeWindowDensity
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.ZeroFreeBox

/-!
# Selecting good Legendre twists on a power window

A zero-density count and a clipped-sum exceedance count control different exceptional sets of
primes. Outside their union, every twisted character in the given family has a zero-free box,
a bounded logarithmic derivative at one, and a small Riesz remainder on the whole window.
This is the combination step in Levent Alpöge's [quadratic twist selection argument][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis
-/

public section

open Filter Finset Real
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

open scoped Classical in
/-- Suppose at most `η₁ * #P` nontrivial primitive characters of conductor at most `F * U`
have zeros in the closed box of width `δ₀` and height `F * U`. Suppose also that at most
`η₂ * #P` primes `p ∈ P` have, for some member of `Ξ` and some `y` in the window `[Y, Y^K]`,
a clipped Mangoldt sum of its Jacobi twist by `p` (cutoff `⌊(Y^K)^(1/δ₀)⌋₊`) exceeding
`y^(1/2+τ)/2`.
Here `P` consists of odd primes in `(F, U]` and `Ξ` has conductors at most `F`.
For large `Y`, remove at most `(η₁ + η₂) * #P` primes to obtain a set on which every twist of a
member has the zero-free box with strict real boundary, the log-log bound on the logarithmic
derivative, and the bound `y^(1/2+τ)` on its Riesz remainder simultaneously throughout the
window. The threshold is independent of `P`, `Ξ`, `F` and `U`. -/
theorem exists_eventually_legendreTwist_bounds_on_window
    {δ₀ ε K b τ : ℝ} (hδ₀ : 0 < δ₀) (hwidth : δ₀ ≤ 1 / 2) (hε : 0 < ε)
    (hgap : 2 * b < 1 / 2 + τ) :
    ∃ C : ℝ, ∀ᶠ Y : ℝ in atTop,
      ∀ {P : Finset ℕ} {Ξ : Finset PrimitiveDirichletCharacter} {F U η₁ η₂ : ℝ},
        (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ F < (p : ℝ) ∧ (p : ℝ) ≤ U) →
        (∀ ξ ∈ Ξ, (ξ.level : ℝ) ≤ F) →
        (Y ^ K) ^ (1 / δ₀ + 3) ≤ F * U → log (F * U) ≤ Y ^ b →
        ((primitiveCharactersWithBoxZero (F * U) (1 - δ₀) (F * U)).ncard : ℝ) ≤ η₁ * P.card →
        ((P.filter fun p ↦ ∃ ξ ∈ Ξ, ∃ y ∈ Set.Icc Y (Y ^ K), y ^ (1 / 2 + τ : ℝ) / 2 <
          ‖clippedSum (Icc 1 ⌊(Y ^ K) ^ (1 / δ₀)⌋₊)
            (fun n ↦ (Λ n : ℂ) * ξ.character n * jacobiSym n p) y‖).card : ℝ) ≤ η₂ * P.card →
        ∃ G ⊆ P, ((P \ G).card : ℝ) ≤ (η₁ + η₂) * P.card ∧
          ∀ p ∈ G, ∃ hp : p.Prime, ∀ ξ ∈ Ξ,
            let χ := ξ.legendreTwist hp
            (∀ s : ℂ, 1 - δ₀ < s.re → |s.im| ≤ F * U → χ.character.LFunction s ≠ 0) ∧
            ‖logDeriv χ.character.LFunction 1‖ ≤ ((2 + ε) / δ₀) * log (log (F * U)) + C ∧
            ∀ y ∈ Set.Icc Y (Y ^ K), ‖χ.rieszRemainder y‖ ≤ y ^ (1 / 2 + τ) := by
  obtain ⟨C, hlogDeriv⟩ := exists_norm_logDeriv_one_le_log_log_of_zeroFree_box hδ₀ hwidth hε
  refine ⟨C, ?_⟩
  have htransfer :=
    PrimitiveDirichletCharacter.eventually_norm_rieszRemainder_le_of_zeroFree_box_of_clippedSum
      (K := K) hδ₀ hwidth hgap
  filter_upwards [htransfer] with Y htransfer P Ξ F U η₁ η₂ hP hΞ hheight hlog hcount hclip
  let B₁ := P.filter (· ∈ legendreTwistBadPrimes (↑Ξ) (1 - δ₀) (F * U))
  let B₂ := P.filter fun p ↦ ∃ ξ ∈ Ξ, ∃ y ∈ Set.Icc Y (Y ^ K), y ^ (1 / 2 + τ : ℝ) / 2 <
    ‖clippedSum (Icc 1 ⌊(Y ^ K) ^ (1 / δ₀)⌋₊)
      (fun n ↦ (Λ n : ℂ) * ξ.character n * jacobiSym n p) y‖
  have hB₁ : (B₁.card : ℝ) ≤ η₁ * P.card := by
    have h := ncard_legendreTwistBadPrimes_le (Ξ := ↑Ξ) (P := ↑P) hΞ
      (fun p hp ↦ ⟨(hP p hp).2.2.1.le, (hP p hp).2.2.2⟩) (σ := 1 - δ₀) (H := F * U)
    have he : (↑B₁ : Set ℕ) = (↑P : Set ℕ) ∩ legendreTwistBadPrimes (↑Ξ) (1 - δ₀) (F * U) :=
      coe_filter ..
    rw [← he, Set.ncard_coe_finset] at h
    exact (Nat.cast_le.mpr h).trans hcount
  refine ⟨P \ (B₁ ∪ B₂), sdiff_subset, ?_, ?_⟩
  · have hsub : P \ (P \ (B₁ ∪ B₂)) ⊆ B₁ ∪ B₂ := by simp
    have hcard : (↑(P \ (P \ (B₁ ∪ B₂))).card : ℝ) ≤ B₁.card + B₂.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
    rw [add_mul]
    exact hcard.trans (add_le_add hB₁ hclip)
  intro p hpG
  obtain ⟨hpP, hbad⟩ := mem_sdiff.mp hpG
  obtain ⟨hp, hp₂, hFp, hpU⟩ := hP p hpP
  refine ⟨hp, fun ξ hξ ↦ ?_⟩
  have hξF := hΞ ξ hξ
  have hcop := (Nat.coprime_of_lt_prime ξ.level.ne_zero
    (Nat.cast_lt.mp (hξF.trans_lt hFp)) hp).symm
  let χ := ξ.legendreTwist hp
  have hlevel : (χ.level : ℕ) = (ξ.level : ℕ) * p := ξ.level_legendreTwist hp hp₂ hcop
  have hlevelQ : (χ.level : ℝ) ≤ F * U := by
    rw [hlevel, Nat.cast_mul]
    exact mul_le_mul hξF hpU (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hξF)
  have hχ : χ ≠ 1 := by
    intro he
    have he' : 1 = (ξ.level : ℕ) * p := by simpa [he] using hlevel
    exact hp.not_dvd_one (he' ▸ dvd_mul_left _ _)
  have hbox (s : ℂ) (hs : 1 - δ₀ < s.re) (him : |s.im| ≤ F * U) :
      χ.character.LFunction s ≠ 0 := by
    intro hz
    exact hbad (mem_union_left _ (mem_filter.mpr ⟨hpP, mem_legendreTwistBadPrimes_iff.mpr
      ⟨hp, hp₂, ξ, hξ, hcop, s, hs, him, hz⟩⟩))
  refine ⟨hbox, hlogDeriv χ.character ((χ.character_eq_one_iff).not.mpr hχ) hlevelQ hbox, ?_⟩
  intro y hy
  apply htransfer hχ hlevelQ hheight hlog hbox y hy
  simp only [χ, ξ.legendreTwist_apply_natCast hp hp₂ hcop, ← mul_assoc]
  exact le_of_not_gt fun h ↦ hbad (mem_union_right _ (mem_filter.mpr ⟨hpP, ξ, hξ, y, hy, h⟩))

end TauCeti
