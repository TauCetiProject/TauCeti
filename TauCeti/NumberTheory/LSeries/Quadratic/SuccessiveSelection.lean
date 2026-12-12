/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Quadratic.WindowSelection

/-!
# Successive selection of Legendre twists

Two prime searches on a common power window give estimates for the first twist, the second
twist, and their composite. The second sample can depend on the first prime, and the second
box may use a conductor cutoff larger than the largest conductor after the first twist. This
permits a common second box height even when the second progression depends on the first prime.

The order of the two searches follows Levent Alpöge's `UpperTheory.Top.GChi` in
[`Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean`][supply].

[supply]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean
-/

public section

open Filter Finset Real
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

open scoped Classical in
/-- Given box-zero counts and clipped-sum exceedance counts for two prime samples, retain all but
an `η₁ + η₂` fraction at each stage. The first prime `q` tests the twists of `Ξ`; the second prime
`d` tests both the `d`-twists and the successive `q,d`-twists of `Ξ`. All remainder estimates hold
on the same power window. The box heights are `F₁ * U₁` and `F₂ q * U₂`, respectively. If the
samples are nonempty and the loss fraction is below one, the retained samples are nonempty.
The threshold is uniform in the samples, families, and conductor cutoffs. -/
theorem exists_eventually_two_stage_legendreTwist_bounds
    {δ ε K b τ : ℝ} (hδ : 0 < δ) (hwidth : δ ≤ 1 / 2) (hε : 0 < ε)
    (hgap : 2 * b < 1 / 2 + τ) :
    ∃ C : ℝ, ∀ᶠ Y : ℝ in atTop,
      let excess (P : Finset ℕ) (Ξ : Finset PrimitiveDirichletCharacter) :=
        P.filter fun p ↦ ∃ ξ ∈ Ξ, ∃ y ∈ Set.Icc Y (Y ^ K), y ^ (1 / 2 + τ : ℝ) / 2 <
          ‖clippedSum (Icc 1 ⌊(Y ^ K) ^ (1 / δ)⌋₊)
            (fun n ↦ (Λ n : ℂ) * ξ.character n * jacobiSym n p) y‖
      let Good (H : ℝ) (χ : PrimitiveDirichletCharacter) :=
        (∀ s : ℂ, 1 - δ < s.re → |s.im| ≤ H → χ.character.LFunction s ≠ 0) ∧
          ‖logDeriv χ.character.LFunction 1‖ ≤ ((2 + ε) / δ) * log (log H) + C ∧
          ∀ y ∈ Set.Icc Y (Y ^ K), ‖χ.rieszRemainder y‖ ≤ y ^ (1 / 2 + τ)
      ∀ {Ξ : Finset PrimitiveDirichletCharacter} {P₁ : Finset ℕ} {P₂ : ℕ → Finset ℕ}
        {N F₁ U₁ U₂ η₁ η₂ : ℝ} {F₂ : ℕ → ℝ},
        η₁ + η₂ < 1 →
        (∀ ξ ∈ Ξ, (ξ.level : ℝ) ≤ N) → N ≤ F₁ →
        P₁.Nonempty →
        (∀ p ∈ P₁, p.Prime ∧ p ≠ 2 ∧ F₁ < (p : ℝ) ∧ (p : ℝ) ≤ U₁) →
        (Y ^ K) ^ (1 / δ + 3) ≤ F₁ * U₁ → log (F₁ * U₁) ≤ Y ^ b →
        ((primitiveCharactersWithBoxZero (F₁ * U₁) (1 - δ) (F₁ * U₁)).ncard : ℝ) ≤ η₁ * P₁.card →
        ((excess P₁ Ξ).card : ℝ) ≤ η₂ * P₁.card →
        (∀ q ∈ P₁, ∀ hq : q.Prime,
          N * (q : ℝ) ≤ F₂ q ∧ (P₂ q).Nonempty ∧
          (∀ p ∈ P₂ q, p.Prime ∧ p ≠ 2 ∧ F₂ q < (p : ℝ) ∧ (p : ℝ) ≤ U₂) ∧
          (Y ^ K) ^ (1 / δ + 3) ≤ F₂ q * U₂ ∧ log (F₂ q * U₂) ≤ Y ^ b ∧
          ((primitiveCharactersWithBoxZero (F₂ q * U₂) (1 - δ) (F₂ q * U₂)).ncard : ℝ) ≤
            η₁ * (P₂ q).card ∧
          ((excess (P₂ q) (Ξ.adjoinLegendreTwists hq)).card : ℝ) ≤ η₂ * (P₂ q).card) →
        ∃ G₁ ⊆ P₁, G₁.Nonempty ∧ ((P₁ \ G₁).card : ℝ) ≤ (η₁ + η₂) * P₁.card ∧
          ∀ q ∈ G₁, ∃ hq : q.Prime, (∀ ξ ∈ Ξ, Good (F₁ * U₁) (ξ.legendreTwist hq)) ∧
            ∃ G₂ ⊆ P₂ q, G₂.Nonempty ∧ ((P₂ q \ G₂).card : ℝ) ≤ (η₁ + η₂) * (P₂ q).card ∧
              ∀ d ∈ G₂, ∃ hd : d.Prime, ∀ ξ ∈ Ξ,
                Good (F₂ q * U₂) (ξ.legendreTwist hd) ∧
                Good (F₂ q * U₂) ((ξ.legendreTwist hq).legendreTwist hd) := by
  obtain ⟨C, hstage⟩ :=
    exists_eventually_legendreTwist_bounds_on_window (K := K) hδ hwidth hε hgap
  refine ⟨C, ?_⟩
  filter_upwards [hstage] with Y hstage
  intro excess Good Ξ P₁ P₂ N F₁ U₁ U₂ η₁ η₂ F₂ hη hΞ hNF hP₁ne hP₁ hheight₁ hlog₁ hcount₁
    hclip₁ hnext
  have hnonempty {P G : Finset ℕ} (hP : P.Nonempty)
      (hloss : ((P \ G).card : ℝ) ≤ (η₁ + η₂) * P.card) : G.Nonempty := by
    by_contra! hG
    rw [hG, sdiff_empty] at hloss
    have hlt := mul_lt_mul_of_pos_right hη (Nat.cast_pos.mpr hP.card_pos : 0 < (P.card : ℝ))
    rw [one_mul] at hlt
    exact hlt.not_ge hloss
  -- The selection step counts bad primes; bound them by the box-zero count.
  have hbad {P : Finset ℕ} {Ξ' : Finset PrimitiveDirichletCharacter} {F U : ℝ}
      (hΞ' : ∀ ξ ∈ Ξ', (ξ.level : ℝ) ≤ F)
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ F < (p : ℝ) ∧ (p : ℝ) ≤ U)
      (hcount : ((primitiveCharactersWithBoxZero (F * U) (1 - δ) (F * U)).ncard : ℝ) ≤
        η₁ * P.card) :
      (((↑P : Set ℕ) ∩ legendreTwistBadPrimes ↑Ξ' (1 - δ) (F * U)).ncard : ℝ) ≤ η₁ * P.card :=
    (Nat.cast_le.mpr (ncard_legendreTwistBadPrimes_le (Ξ := ↑Ξ') (P := ↑P) hΞ'
      fun p hp ↦ ⟨(hP p hp).2.2.1.le, (hP p hp).2.2.2⟩)).trans hcount
  have hΞ₁ : ∀ ξ ∈ Ξ, (ξ.level : ℝ) ≤ F₁ := fun ξ hξ ↦ (hΞ ξ hξ).trans hNF
  obtain ⟨G₁, hG₁, hloss₁, hgood₁⟩ :=
    hstage hP₁ hΞ₁ hheight₁ hlog₁ (hbad hΞ₁ hP₁ hcount₁) hclip₁
  refine ⟨G₁, hG₁, hnonempty hP₁ne hloss₁, hloss₁, fun q hqG ↦ ?_⟩
  obtain ⟨hq, hqgood⟩ := hgood₁ q hqG
  obtain ⟨hNF₂, hP₂ne, hP₂, hheight₂, hlog₂, hcount₂, hclip₂⟩ := hnext q (hG₁ hqG) hq
  -- Test the enlarged family once; its two parts yield the two second-stage estimates.
  have hΞ₂ : ∀ ξ ∈ Ξ.adjoinLegendreTwists hq, (ξ.level : ℝ) ≤ F₂ q :=
    fun ξ hξ ↦ (level_le_mul_of_mem_adjoinLegendreTwists hq hΞ hξ).trans hNF₂
  obtain ⟨G₂, hG₂, hloss₂, hgood₂⟩ :=
    hstage hP₂ hΞ₂ hheight₂ hlog₂ (hbad hΞ₂ hP₂ hcount₂) hclip₂
  refine ⟨hq, hqgood, G₂, hG₂, hnonempty hP₂ne hloss₂, hloss₂, fun d hdG ↦ ?_⟩
  obtain ⟨hd, hdgood⟩ := hgood₂ d hdG
  exact ⟨hd, (forall_mem_adjoinLegendreTwists_iff hq hd (Good (F₂ q * U₂))).mp hdgood⟩

end TauCeti
