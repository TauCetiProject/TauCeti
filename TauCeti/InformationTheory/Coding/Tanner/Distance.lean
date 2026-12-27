/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.Combinatorics.Expanders.Bipartite.Basic
public import TauCeti.InformationTheory.Coding.Tanner
import TauCeti.Combinatorics.Expanders.Bipartite.Mixing
import TauCeti.InformationTheory.Hamming

/-!
# Distance of Tanner codes

Let a bijection `R : V × P → U × P` identify the right and left ports of a bipartite
multigraph of degree `D` with `n` left vertices. Suppose the second singular value of its
biadjacency matrix is at most `ε D`. If every nonzero word of the inner code has weight
at least `δ₀ D`, with `δ₀ ≥ 0`, then every nonzero Tanner word has weight at least
`δ₀ (δ₀ - ε) D n` (`TauCeti.mul_le_hammingNorm_of_mem_tannerCode`).

Spielman's argument counts edges between the two sets of vertices incident to the
support of the word. The bipartite mixing lemma counts parallel edges with multiplicity.
Multiplying the weight estimate on each side by the size of the opposite vertex set
avoids division by the inner distance or the degree. This retains the dependence on
`ε` from Spielman's proof. Taking `ε = δ₀ / 2` gives his bound `(δ₀² / 2) D n` in
`Function.Bijective.sq_div_two_mul_le_hammingNorm_of_mem_tannerCode`.

## References

* Daniel A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025,
  Corollary 29.1.4 (p. 237) and Theorem 29.4.1 (p. 239, proof on pp. 239–240).
-/

public section

open Finset

namespace TauCeti

variable {F U V P : Type*} [Semiring F] [DecidableEq F] [Fintype P] [Fintype U]
  {C₀ : LinearCode F P} {δ₀ ε : ℝ}
  [DecidableEq U] [Fintype V] [DecidableEq V] {R : V × P → U × P}

/-- **Tanner distance bound.** For a bijective port map with `σ₂ ≤ ε D`, if every nonzero
inner word has weight at least `δ₀ D` with `δ₀ ≥ 0`, then every nonzero Tanner word has
weight at least `δ₀ (δ₀ - ε) D n`, where `D` is the degree and `n` the number of left vertices. -/
theorem mul_le_hammingNorm_of_mem_tannerCode (hR : Function.Bijective R) (hδ₀ : 0 ≤ δ₀)
    (hC₀ : ∀ c ∈ C₀, c ≠ 0 → δ₀ * Fintype.card P ≤ hammingNorm c)
    (hσ : secondSingularValue R ≤ ε * Fintype.card P) {x : U × P → F}
    (hx : x ∈ tannerCode R C₀) (hx0 : x ≠ 0) :
    δ₀ * (δ₀ - ε) * Fintype.card P * Fintype.card U ≤ hammingNorm x := by
  let S : Finset U := {u | Function.curry x u ≠ 0}
  let T : Finset V := {v | Function.curry (x ∘ R) v ≠ 0}
  obtain ⟨⟨u, i⟩, hi⟩ := Function.ne_iff.mp hx0
  have hs : 0 < #S := by
    refine card_pos.mpr ⟨u, (mem_filter_univ _).mpr (Function.ne_iff.mpr ⟨i, ?_⟩)⟩
    simpa only [Function.curry_apply, Pi.zero_apply] using hi
  have hn : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u⟩)
  obtain ⟨hl, hr⟩ := mem_tannerCode.mp hx
  have hw : hammingNorm (x ∘ R) = hammingNorm x := by
    simpa only [Equiv.coe_ofBijective] using (Equiv.ofBijective R hR).hammingNorm_comp x
  have hS : (#S : ℝ) * (δ₀ * Fintype.card P) ≤ hammingNorm x :=
    x.card_filter_mul_le_hammingNorm_of_forall_curry fun u ↦
      hC₀ _ (by rw [funext (Function.curry_apply x u)]; exact hl u)
  have hT : (#T : ℝ) * (δ₀ * Fintype.card P) ≤ hammingNorm x := by
    rw [← hw]
    refine (x ∘ R).card_filter_mul_le_hammingNorm_of_forall_curry fun v ↦ hC₀ _ ?_
    rw [funext (Function.curry_apply (x ∘ R) v), Function.comp_def]
    exact hr v
  have he : hammingNorm x ≤ #{p : V × P | (R p).1 ∈ S ∧ p.1 ∈ T} := by
    rw [← hw, hammingNorm]
    refine card_le_card (monotone_filter_right _ fun p _ hp ↦ ?_)
    simp only [S, T, mem_filter_univ, Function.ne_iff, Function.curry_apply, Pi.zero_apply]
    simp only [Function.comp_apply] at hp ⊢
    exact ⟨⟨(R p).2, hp⟩, ⟨p.2, hp⟩⟩
  -- Bound twice the number of supported edges from above and below.
  have hm := (Nat.cast_le (α := ℝ)).mpr he |>.trans
    (card_edges_le_add_secondSingularValue_mul hR S T)
  set D := (Fintype.card P : ℝ)
  have h : (δ₀ - ε) * D * (#S + #T) ≤ 2 * (D * #S * #T / Fintype.card U) := by
    have hσ' : secondSingularValue R * (#S + #T) ≤ ε * D * (#S + #T) := by gcongr
    linarith only [hm, hS, hT, hσ']
  -- Weight the two endpoint estimates by the size of the opposite set.
  rw [← mul_div_assoc, le_div_iff₀ hn] at h
  have hpos : (0 : ℝ) < #S + #T := by positivity
  apply le_of_mul_le_mul_right _ hpos
  linear_combination δ₀ * h + (#T : ℝ) * hS + (#S : ℝ) * hT

/-- **Spielman's distance bound** (Theorem 29.4.1). For a bijective port map of degree `D`
on `n` left vertices, a relative inner weight bound `δ₀` and `σ₂ ≤ δ₀ D / 2` give
a weight bound of `(δ₀² / 2) D n` for every nonzero Tanner word. -/
theorem _root_.Function.Bijective.sq_div_two_mul_le_hammingNorm_of_mem_tannerCode
    (hR : Function.Bijective R)
    (hC₀ : ∀ c ∈ C₀, c ≠ 0 → δ₀ * Fintype.card P ≤ hammingNorm c)
    (hσ : secondSingularValue R ≤ δ₀ / 2 * Fintype.card P) {x : U × P → F}
    (hx : x ∈ tannerCode R C₀) (hx0 : x ≠ 0) :
    δ₀ ^ 2 / 2 * Fintype.card P * Fintype.card U ≤ hammingNorm x := by
  obtain ⟨⟨_, i⟩, _⟩ := Function.ne_iff.mp hx0
  have hD : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hhalf := nonneg_of_mul_nonneg_left ((secondSingularValue_nonneg R).trans hσ) hD
  have hδ₀ : 0 ≤ δ₀ := by linarith only [hhalf]
  refine le_trans (le_of_eq ?_) (mul_le_hammingNorm_of_mem_tannerCode hR hδ₀ hC₀ hσ hx hx0)
  ring

end TauCeti
