/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import TauCeti.GameTheory.Bimatrix.Approximate
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compactness and closeness of approximate Nash equilibria

For any finite bimatrix game `(A, B)`, the set of `ε`-approximate Nash equilibria is closed and
compact in `(ι → ℝ) × (κ → ℝ)`. Moreover, approximate Nash equilibria are upper hemicontinuous
as the tolerance tends to zero: for every `ε > 0`, there exists `δ > 0` (depending on the game)
such that every `δ`-approximate Nash equilibrium lies within `ε` in sup norm of an exact
(`0`-approximate) Nash equilibrium.

The proof expresses `IsApproxNash A B δ x y` on the compact product of probability simplices
`simplex ι ×ˢ simplex κ` as the sublevel set `{p | g p ≤ δ}` of the continuous pure-deviation
deficit function `g`, and minimizes `g` on the compact set of strategy pairs at distance at
least `ε` from all exact equilibria. No payoff normalization is assumed, and empty action sets
are allowed.

## Main statements

* `Matrix.isClosed_setOf_isApproxNash`, `Matrix.isCompact_setOf_isApproxNash`: the set of
  `ε`-approximate Nash equilibria is closed and compact.
* `Matrix.exists_pos_forall_isApproxNash_near`: for every `ε > 0`, there is `δ > 0` such that
  every `δ`-approximate Nash equilibrium is within `ε` in sup norm of a `0`-approximate
  equilibrium.
* `Matrix.exists_pos_forall_isWellSupportedNash_near`: the corresponding closeness statement
  for well-supported equilibria.
-/

public section

open Finset TauCeti

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem continuous_sup'_real {X α : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.sup' hs (fun a ↦ f a x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [sup'_singleton] using hf a (mem_singleton_self a)
  | cons a t hat ht ih =>
    have hcons : (fun x ↦ (t.cons a hat).sup' (cons_nonempty _) (fun b ↦ f b x)) =
        fun x ↦ max (f a x) (t.sup' ht (fun b ↦ f b x)) := by
      ext x
      exact sup'_cons ht (fun b ↦ f b x)
    rw [hcons]
    exact (hf a (mem_cons_self a t)).max (ih fun b hb ↦ hf b (mem_cons_of_mem hb))

private noncomputable def approxNashDeficit [Nonempty ι] [Nonempty κ]
    (A B : Matrix ι κ ℝ) (p : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  max (univ.sup' univ_nonempty fun a : ι ↦ (A *ᵥ p.2) a - p.1 ⬝ᵥ (A *ᵥ p.2))
    (univ.sup' univ_nonempty fun b : κ ↦ (p.1 ᵥ* B) b - p.1 ⬝ᵥ (B *ᵥ p.2))

private theorem continuous_approxNashDeficit [Nonempty ι] [Nonempty κ] (A B : Matrix ι κ ℝ) :
    Continuous (approxNashDeficit A B) := by
  have hmulVec (a : ι) : Continuous (fun p : (ι → ℝ) × (κ → ℝ) ↦ (A *ᵥ p.2) a) := by
    simp only [mulVec_apply, dotProduct]
    exact continuous_finsetSum _ fun b _ ↦ continuous_const.mul ((continuous_apply b).comp
      continuous_snd)
  have hvecMul (b : κ) : Continuous (fun p : (ι → ℝ) × (κ → ℝ) ↦ (p.1 ᵥ* B) b) := by
    simp only [vecMul_apply, dotProduct]
    exact continuous_finsetSum _ fun a _ ↦ ((continuous_apply a).comp continuous_fst).mul
      continuous_const
  have hpayA : Continuous (fun p : (ι → ℝ) × (κ → ℝ) ↦ p.1 ⬝ᵥ (A *ᵥ p.2)) := by
    simp only [dotProduct]
    exact continuous_finsetSum _ fun a _ ↦ ((continuous_apply a).comp continuous_fst).mul
      (hmulVec a)
  have hpayB : Continuous (fun p : (ι → ℝ) × (κ → ℝ) ↦ p.1 ⬝ᵥ (B *ᵥ p.2)) := by
    have heq : (fun p : (ι → ℝ) × (κ → ℝ) ↦ p.1 ⬝ᵥ (B *ᵥ p.2)) =
        fun p ↦ ∑ b : κ, (p.1 ᵥ* B) b * p.2 b := by
      ext p
      rw [dotProduct_mulVec]
      rfl
    rw [heq]
    exact continuous_finsetSum _ fun b _ ↦ (hvecMul b).mul
      ((continuous_apply b).comp continuous_snd)
  exact (continuous_sup'_real univ_nonempty _ fun a _ ↦ (hmulVec a).sub hpayA).max
    (continuous_sup'_real univ_nonempty _ fun b _ ↦ (hvecMul b).sub hpayB)

private theorem isApproxNash_iff_deficit_le [Nonempty ι] [Nonempty κ]
    (A B : Matrix ι κ ℝ) (ε : ℝ) (p : (ι → ℝ) × (κ → ℝ)) :
    IsApproxNash A B ε p.1 p.2 ↔
      p ∈ simplex ι ×ˢ simplex κ ∧ approxNashDeficit A B p ≤ ε := by
  rw [isApproxNash_iff_forall_le]
  simp only [Set.mem_prod, approxNashDeficit, max_le_iff, sup'_le_iff, mem_univ, forall_true_left,
    sub_le_iff_le_add', and_assoc]

private theorem approxNashDeficit_nonneg [Nonempty ι] [Nonempty κ]
    (A B : Matrix ι κ ℝ) {p : (ι → ℝ) × (κ → ℝ)} (hp : p ∈ simplex ι ×ˢ simplex κ) :
    0 ≤ approxNashDeficit A B p :=
  ((isApproxNash_iff_deficit_le A B (approxNashDeficit A B p) p).2 ⟨hp, le_rfl⟩).tolerance_nonneg

/-- For any finite bimatrix game `(A, B)` and real tolerance `ε`, the set of `ε`-approximate
Nash equilibria is compact. -/
theorem isCompact_setOf_isApproxNash (A B : Matrix ι κ ℝ) (ε : ℝ) :
    IsCompact {p : (ι → ℝ) × (κ → ℝ) | IsApproxNash A B ε p.1 p.2} := by
  by_cases hι : Nonempty ι
  · by_cases hκ : Nonempty κ
    · have heq : {p : (ι → ℝ) × (κ → ℝ) | IsApproxNash A B ε p.1 p.2} =
          (simplex ι ×ˢ simplex κ) ∩ {p | approxNashDeficit A B p ≤ ε} := by
        ext p
        exact isApproxNash_iff_deficit_le A B ε p
      rw [heq]
      exact ((isCompact_simplex ι).prod (isCompact_simplex κ)).inter_right
        (isClosed_le (continuous_approxNashDeficit A B) continuous_const)
    · have hempty : {p : (ι → ℝ) × (κ → ℝ) | IsApproxNash A B ε p.1 p.2} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hκ (nonempty_of_mem_simplex (isApproxNash_iff.1 h).2.1)
      rw [hempty]
      exact isCompact_empty
  · have hempty : {p : (ι → ℝ) × (κ → ℝ) | IsApproxNash A B ε p.1 p.2} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hι (nonempty_of_mem_simplex (isApproxNash_iff.1 h).1)
    rw [hempty]
    exact isCompact_empty

/-- For any finite bimatrix game `(A, B)` and real tolerance `ε`, the set of `ε`-approximate
Nash equilibria is closed. -/
theorem isClosed_setOf_isApproxNash (A B : Matrix ι κ ℝ) (ε : ℝ) :
    IsClosed {p : (ι → ℝ) × (κ → ℝ) | IsApproxNash A B ε p.1 p.2} :=
  (isCompact_setOf_isApproxNash A B ε).isClosed

/-- **Approximate equilibria are close to exact ones.** For every finite bimatrix game `(A, B)`
and every `ε > 0`, there is `δ > 0` (depending on the game) such that every `δ`-approximate
Nash equilibrium lies within `ε` in sup norm of a `0`-approximate Nash equilibrium. -/
theorem exists_pos_forall_isApproxNash_near (A B : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, IsApproxNash A B δ x y →
      ∃ x₀ y₀, IsApproxNash A B 0 x₀ y₀ ∧ ‖x - x₀‖ < ε ∧ ‖y - y₀‖ < ε := by
  by_cases hι : Nonempty ι
  · by_cases hκ : Nonempty κ
    · let S : Set ((ι → ℝ) × (κ → ℝ)) := simplex ι ×ˢ simplex κ
      let E : Set ((ι → ℝ) × (κ → ℝ)) := {q | IsApproxNash A B 0 q.1 q.2}
      let K : Set ((ι → ℝ) × (κ → ℝ)) :=
        S ∩ ⋂ q ∈ E, {p | ε ≤ ‖p.1 - q.1‖ ∨ ε ≤ ‖p.2 - q.2‖}
      have hS : IsCompact S := (isCompact_simplex ι).prod (isCompact_simplex κ)
      have hK_closed : IsClosed (⋂ q ∈ E, {p : (ι → ℝ) × (κ → ℝ) |
          ε ≤ ‖p.1 - q.1‖ ∨ ε ≤ ‖p.2 - q.2‖}) :=
        isClosed_biInter fun q _ ↦ by
          simp_rw [← dist_eq_norm]
          exact (isClosed_le continuous_const (continuous_fst.dist continuous_const)).union
            (isClosed_le continuous_const (continuous_snd.dist continuous_const))
      have hK : IsCompact K := hS.inter_right hK_closed
      have hnotK (x : ι → ℝ) (y : κ → ℝ) (hxy : (x, y) ∈ S) (hnot : (x, y) ∉ K) :
          ∃ x₀ y₀, IsApproxNash A B 0 x₀ y₀ ∧ ‖x - x₀‖ < ε ∧ ‖y - y₀‖ < ε := by
        simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, hxy, true_and,
          not_forall, not_or, not_le] at hnot
        obtain ⟨⟨x₀, y₀⟩, hE, hx, hy⟩ := hnot
        exact ⟨x₀, y₀, hE, hx, hy⟩
      by_cases hKne : K.Nonempty
      · obtain ⟨p₀, hp₀K, hp₀min⟩ := hK.exists_isMinOn hKne
          (continuous_approxNashDeficit A B).continuousOn
        have hpos : 0 < approxNashDeficit A B p₀ := by
          have hnn := approxNashDeficit_nonneg A B hp₀K.1
          rcases hnn.eq_or_lt with h0 | hlt
          · exfalso
            have hp₀E : p₀ ∈ E := (isApproxNash_iff_deficit_le A B 0 p₀).2 ⟨hp₀K.1, h0.symm.le⟩
            have hdist := Set.mem_iInter₂.1 hp₀K.2 p₀ hp₀E
            simp only [Set.mem_ofPred_eq, sub_self, norm_zero] at hdist
            linarith [hdist.elim id id]
          · exact hlt
        refine ⟨approxNashDeficit A B p₀ / 2, half_pos hpos, fun x y hxy ↦ ?_⟩
        obtain ⟨hSxy, hgxy⟩ := (isApproxNash_iff_deficit_le A B _ (x, y)).1 hxy
        refine hnotK x y hSxy fun hmem ↦ ?_
        have hle : approxNashDeficit A B p₀ ≤ approxNashDeficit A B (x, y) := hp₀min hmem
        linarith
      · refine ⟨1, zero_lt_one, fun x y hxy ↦ ?_⟩
        obtain ⟨hSxy, _⟩ := (isApproxNash_iff_deficit_le A B 1 (x, y)).1 hxy
        exact hnotK x y hSxy fun hmem ↦ hKne ⟨(x, y), hmem⟩
    · exact ⟨1, zero_lt_one, fun _ _ h ↦
        (hκ (nonempty_of_mem_simplex (isApproxNash_iff.1 h).2.1)).elim⟩
  · exact ⟨1, zero_lt_one, fun _ _ h ↦
      (hι (nonempty_of_mem_simplex (isApproxNash_iff.1 h).1)).elim⟩

/-- For every finite bimatrix game `(A, B)` and every `ε > 0`, there is `δ > 0` such that
every `δ`-well-supported Nash equilibrium lies within `ε` in sup norm of an exact Nash
equilibrium. -/
theorem exists_pos_forall_isWellSupportedNash_near (A B : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, IsWellSupportedNash A B δ x y →
      ∃ x₀ y₀, IsWellSupportedNash A B 0 x₀ y₀ ∧ ‖x - x₀‖ < ε ∧ ‖y - y₀‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_isApproxNash_near A B hε
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨x₀, y₀, h0, hx, hy⟩ := h x y hxy.isApproxNash
  exact ⟨x₀, y₀, isApproxNash_zero_iff_isWellSupportedNash.1 h0, hx, hy⟩

/-! ### Sharpness check -/

-- Strict positivity `0 < ε` is necessary: on `Fin 1 × Fin 1`, the unique strategy pair is a
-- `δ`-approximate equilibrium for every `δ > 0`, yet no pair has sup-norm distance `< 0`.
example : ¬ ∃ δ > (0 : ℝ), ∀ x y : Fin 1 → ℝ,
    IsApproxNash (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 δ x y →
      ∃ x₀ y₀, IsApproxNash (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 x₀ y₀ ∧
        ‖x - x₀‖ < 0 ∧ ‖y - y₀‖ < 0 := by
  rintro ⟨δ, hδ, h⟩
  have hx : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ simplex (Fin 1) := by
    rw [mem_simplex_iff]
    exact ⟨fun _ ↦ zero_le_one, by simp⟩
  have hne : IsApproxNash (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 δ
      (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [isApproxNash_iff_forall_le]
    exact ⟨hx, hx, fun _ ↦ by simp [hδ.le], fun _ ↦ by simp [hδ.le]⟩
  obtain ⟨x₀, _, _, hlt, _⟩ := h _ _ hne
  linarith [norm_nonneg ((fun _ : Fin 1 ↦ (1 : ℝ)) - x₀)]

end Matrix
