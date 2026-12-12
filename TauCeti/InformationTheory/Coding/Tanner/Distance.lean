/-
Copyright (c) 2026 Wentao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Combinatorics.Expanders.Bipartite.Mixing
public import TauCeti.InformationTheory.Coding.Tanner
public import TauCeti.InformationTheory.Hamming

/-!
# Distance of Tanner codes

The support of a nonzero Tanner word meets a set of left vertices and a set of right
vertices. Let `m` be the average of their sizes. The local distance bound gives at least
`δ D m` nonzero edges, while bipartite expander mixing gives at most
`D m² / n + ε D m` edges between these sets. Thus `m ≥ (δ - ε) n`, yielding the weight
bound in `TauCeti.mul_le_hammingNorm_of_mem_tannerCode`.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025,
  Theorem 29.4.1, pp. 239–240.
-/

public section

open Finset

namespace TauCeti

variable {F U V P : Type*} [Fintype U] [Fintype V] [Fintype P]

private theorem mul_card_filter_le_hammingNorm [Zero F] [DecidableEq F] (x : U × P → F)
    {d : ℝ} (h : ∀ u, (fun i ↦ x (u, i)) ≠ 0 → d ≤ hammingNorm (fun i ↦ x (u, i))) :
    d * #{u | (fun i ↦ x (u, i)) ≠ 0} ≤ hammingNorm x := by
  calc
    _ = ∑ u : U with (fun i ↦ x (u, i)) ≠ 0, d := by simp [mul_comm]
    _ ≤ ∑ u, (hammingNorm (fun i ↦ x (u, i)) : ℝ) := by
      rw [sum_filter]
      refine sum_le_sum fun u _ ↦ ?_
      split
      · exact h u ‹_›
      · positivity
    _ = _ := by simp only [hammingNorm, card_filter, Fintype.sum_prod_type, Nat.cast_sum]

-- Average the two local lower bounds, then use AM–GM in the mixing bound.
private theorem tanner_weight_bound {s t n D : ℕ} {w δ ε : ℝ} (hδ : 0 ≤ δ) (hw : 0 < w)
    (hs : δ * D * s ≤ w) (ht : δ * D * t ≤ w)
    (hmix : w ≤ D * (s : ℝ) * t / n + ε * D * (s + t) / 2) :
    δ * (δ - ε) * D * n ≤ w := by
  let m : ℝ := (s + (t : ℝ)) / 2
  have hm : 0 ≤ m := by unfold m; positivity
  have hlo : δ * D * m ≤ w := by unfold m; linarith only [hs, ht]
  have hst : (s : ℝ) * t ≤ m * m := by
    unfold m
    linarith only [sq_nonneg ((s : ℝ) - t)]
  have hhi : w ≤ D * m * m / n + ε * D * m := by
    refine hmix.trans ?_
    rw [mul_assoc (D : ℝ), mul_assoc (D : ℝ) m, mul_div_assoc (ε * D)]
    exact add_le_add_left (by gcongr) _
  have hpos : 0 < D * m := by
    by_contra! h
    have hz := le_antisymm h (mul_nonneg (Nat.cast_nonneg _) hm)
    rw [hz, zero_mul, zero_div, mul_assoc ε, hz, mul_zero, add_zero] at hhi
    exact hw.not_ge hhi
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hw.le
  have hmn : (δ - ε) * n ≤ m := by
    apply le_of_mul_le_mul_left _ hpos
    have h := sub_le_iff_le_add.mpr (hlo.trans hhi)
    have hn' : 0 < (n : ℝ) := by positivity
    linarith only [(le_div_iff₀ hn').mp h]
  calc
    _ = δ * D * ((δ - ε) * n) := by ring
    _ ≤ δ * D * m := by gcongr
    _ ≤ w := hlo

/-- **Tanner distance bound.** Suppose each nonzero inner word has weight at least
`δ D` and the second singular value is at most `ε D`, where `D` is the number of ports.
Every nonzero Tanner word has weight at least `δ (δ - ε)` times its length. -/
theorem mul_le_hammingNorm_of_mem_tannerCode [Semiring F] [DecidableEq F] [DecidableEq U]
    [DecidableEq V] {R : V × P → U × P} (hR : Function.Bijective R) {C₀ : LinearCode F P}
    {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hC₀ : ∀ c ∈ C₀, c ≠ 0 → δ * Fintype.card P ≤ hammingNorm c)
    (hσ : secondSingularValue R ≤ ε * Fintype.card P) {x : U × P → F}
    (hx : x ∈ tannerCode R C₀) (hx0 : x ≠ 0) :
    δ * (δ - ε) * Fintype.card P * Fintype.card U ≤ hammingNorm x := by
  let S : Finset U := {u | (fun i ↦ x (u, i)) ≠ 0}
  let T : Finset V := {v | (fun i ↦ x (R (v, i))) ≠ 0}
  obtain ⟨hl, hr⟩ := mem_tannerCode.mp hx
  have he : hammingNorm (x ∘ R) = hammingNorm x := (Equiv.ofBijective R hR).hammingNorm_comp x
  refine tanner_weight_bound (s := #S) (t := #T) hδ
    (by exact_mod_cast hammingNorm_pos_iff.mpr hx0) ?_ ?_ ?_
  · exact mul_card_filter_le_hammingNorm x fun u ↦ hC₀ _ (hl u)
  · rw [← he]
    exact mul_card_filter_le_hammingNorm (x ∘ R) fun v ↦ hC₀ _ (hr v)
  · refine le_trans ?_ ((card_edges_le_add_secondSingularValue_mul hR S T).trans (by gcongr))
    rw [← he, Nat.cast_le]
    apply card_le_card
    intro p hp
    have h := (mem_filter_univ p).mp hp
    simp only [S, T, mem_filter_univ]
    exact ⟨fun h0 ↦ h (congr_fun h0 (R p).2), fun h0 ↦ h (congr_fun h0 p.2)⟩

end TauCeti
