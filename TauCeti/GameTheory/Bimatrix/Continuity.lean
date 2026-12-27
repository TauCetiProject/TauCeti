/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import TauCeti.GameTheory.Bimatrix.Approximate
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Compactness and closeness of approximate Nash equilibria

For any finite bimatrix game `(A, B)` and any real tolerance `ε`, the sets of `ε`-approximate
Nash equilibria (`Matrix.IsApproxNash`) and `ε`-well-supported Nash equilibria
(`Matrix.IsWellSupportedNash`) are compact and closed in `(ι → ℝ) × (κ → ℝ)`. Moreover, as the
tolerance tends to zero, approximate equilibria approach the set of exact equilibria: for every
`ε > 0`, there exists `δ > 0` (depending on `(A, B)` and `ε`) such that every `δ`-approximate or
`δ`-well-supported Nash equilibrium lies within `ε` in sup norm of an exact (`0`-approximate) Nash
equilibrium. Dependence of `δ` on `(A, B)` is unavoidable, since scaling the payoffs scales the
tolerance.

Compactness follows by expressing each equilibrium condition as a closed constraint inside the
compact product of probability simplices `simplex ι ×ˢ simplex κ`. For closeness to exact
equilibria, on nonempty action types `IsApproxNash A B δ x y` is the sublevel set
`{p ∈ simplex ι ×ˢ simplex κ | g p ≤ δ}` of the continuous pure-deviation deficit `g`, which stays
strictly positive on the compact set of strategy pairs outside the `ε`-neighbourhood of the exact
equilibria and therefore admits a positive lower bound there. No payoff normalization is assumed,
and empty action types as well as negative tolerances are allowed.

## Main results

* `Matrix.isCompact_setOf_isApproxNash`, `Matrix.isClosed_setOf_isApproxNash`: the set of
  `ε`-approximate Nash equilibria is compact and closed.
* `Matrix.isCompact_setOf_isWellSupportedNash`, `Matrix.isClosed_setOf_isWellSupportedNash`: the
  set of `ε`-well-supported Nash equilibria is compact and closed.
* `Matrix.exists_pos_forall_isApproxNash_near`: for every `ε > 0`, there is `δ > 0` such that
  every `δ`-approximate Nash equilibrium is within `ε` in sup norm of a `0`-approximate
  equilibrium.
* `Matrix.exists_pos_forall_isWellSupportedNash_near`: the corresponding closeness statement for
  well-supported equilibria.
-/

public section

open Finset TauCeti

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Compactness and closedness -/

/-- For any finite bimatrix game `(A, B)` and real tolerance `ε`, the set of `ε`-approximate
Nash equilibria is compact. -/
theorem isCompact_setOf_isApproxNash (A B : Matrix ι κ ℝ) (ε : ℝ) :
    IsCompact {p : (ι → ℝ) × (κ → ℝ) | IsApproxNash A B ε p.1 p.2} := by
  have heq : {p : (ι → ℝ) × (κ → ℝ) | IsApproxNash A B ε p.1 p.2} =
      (simplex ι ×ˢ simplex κ) ∩
        ((⋂ a, {p : (ι → ℝ) × (κ → ℝ) | (A *ᵥ p.2) a ≤ p.1 ⬝ᵥ (A *ᵥ p.2) + ε}) ∩
         (⋂ b, {p : (ι → ℝ) × (κ → ℝ) | (p.1 ᵥ* B) b ≤ p.1 ⬝ᵥ (B *ᵥ p.2) + ε})) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_iInter, Set.mem_ofPred_eq,
      isApproxNash_iff_forall_le, and_assoc]
  rw [heq]
  exact ((isCompact_simplex ι).prod (isCompact_simplex κ)).inter_right <|
    (isClosed_iInter fun a ↦ isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun b ↦ isClosed_le (by fun_prop) (by fun_prop))

/-- For any finite bimatrix game `(A, B)` and real tolerance `ε`, the set of `ε`-approximate
Nash equilibria is closed. -/
theorem isClosed_setOf_isApproxNash (A B : Matrix ι κ ℝ) (ε : ℝ) :
    IsClosed {p : (ι → ℝ) × (κ → ℝ) | IsApproxNash A B ε p.1 p.2} :=
  (isCompact_setOf_isApproxNash A B ε).isClosed

/-- For any finite bimatrix game `(A, B)` and real tolerance `ε`, the set of `ε`-well-supported
Nash equilibria is compact. -/
theorem isCompact_setOf_isWellSupportedNash (A B : Matrix ι κ ℝ) (ε : ℝ) :
    IsCompact {p : (ι → ℝ) × (κ → ℝ) | IsWellSupportedNash A B ε p.1 p.2} := by
  have heq : {p : (ι → ℝ) × (κ → ℝ) | IsWellSupportedNash A B ε p.1 p.2} =
      (simplex ι ×ˢ simplex κ) ∩
        ((⋂ a, {p : (ι → ℝ) × (κ → ℝ) | p.1 a ≤ 0} ∪
           ⋂ a', {p | (A *ᵥ p.2) a' ≤ (A *ᵥ p.2) a + ε}) ∩
         (⋂ b, {p : (ι → ℝ) × (κ → ℝ) | p.2 b ≤ 0} ∪
           ⋂ b', {p | (p.1 ᵥ* B) b' ≤ (p.1 ᵥ* B) b + ε})) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq,
      isWellSupportedNash_iff, imp_iff_not_or, not_lt, and_assoc]
  rw [heq]
  exact ((isCompact_simplex ι).prod (isCompact_simplex κ)).inter_right <|
    (isClosed_iInter fun a ↦ (isClosed_le (by fun_prop) continuous_const).union
      (isClosed_iInter fun a' ↦ isClosed_le (by fun_prop) (by fun_prop))).inter
    (isClosed_iInter fun b ↦ (isClosed_le (by fun_prop) continuous_const).union
      (isClosed_iInter fun b' ↦ isClosed_le (by fun_prop) (by fun_prop)))

/-- For any finite bimatrix game `(A, B)` and real tolerance `ε`, the set of `ε`-well-supported
Nash equilibria is closed. -/
theorem isClosed_setOf_isWellSupportedNash (A B : Matrix ι κ ℝ) (ε : ℝ) :
    IsClosed {p : (ι → ℝ) × (κ → ℝ) | IsWellSupportedNash A B ε p.1 p.2} :=
  (isCompact_setOf_isWellSupportedNash A B ε).isClosed

/-! ### Closeness to exact equilibria -/

/-- The maximum pure-strategy deviation gain across both players at strategy pair `p`. -/
private noncomputable def approxNashDeficit [Nonempty ι] [Nonempty κ]
    (A B : Matrix ι κ ℝ) (p : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  max (univ.sup' univ_nonempty fun a : ι ↦ (A *ᵥ p.2) a - p.1 ⬝ᵥ (A *ᵥ p.2))
    (univ.sup' univ_nonempty fun b : κ ↦ (p.1 ᵥ* B) b - p.1 ⬝ᵥ (B *ᵥ p.2))

/-- The pure-deviation deficit `approxNashDeficit A B` is continuous on `(ι → ℝ) × (κ → ℝ)`. -/
private theorem continuous_approxNashDeficit [Nonempty ι] [Nonempty κ] (A B : Matrix ι κ ℝ) :
    Continuous (approxNashDeficit A B) := by
  have hA : Continuous (fun p : (ι → ℝ) × (κ → ℝ) ↦ A *ᵥ p.2) :=
    continuous_const.matrix_mulVec continuous_snd
  have hB : Continuous (fun p : (ι → ℝ) × (κ → ℝ) ↦ B *ᵥ p.2) :=
    continuous_const.matrix_mulVec continuous_snd
  have hv : Continuous (fun p : (ι → ℝ) × (κ → ℝ) ↦ p.1 ᵥ* B) :=
    continuous_fst.matrix_vecMul continuous_const
  exact (Continuous.finset_sup'_apply univ_nonempty fun a _ ↦
      ((continuous_apply a).comp hA).sub (continuous_fst.dotProduct hA)).max
    (Continuous.finset_sup'_apply univ_nonempty fun b _ ↦
      ((continuous_apply b).comp hv).sub (continuous_fst.dotProduct hB))

/-- On nonempty finite action types, `p` is an `ε`-approximate Nash equilibrium exactly when it
lies in the product of simplices and has pure-deviation deficit at most `ε`. -/
private theorem isApproxNash_iff_approxNashDeficit_le [Nonempty ι] [Nonempty κ]
    (A B : Matrix ι κ ℝ) (ε : ℝ) (p : (ι → ℝ) × (κ → ℝ)) :
    IsApproxNash A B ε p.1 p.2 ↔
      p ∈ simplex ι ×ˢ simplex κ ∧ approxNashDeficit A B p ≤ ε := by
  rw [isApproxNash_iff_forall_le]
  simp only [Set.mem_prod, approxNashDeficit, max_le_iff, sup'_le_iff, mem_univ, forall_true_left,
    sub_le_iff_le_add', and_assoc]

/-- **Approximate equilibria are close to exact ones.** For every finite bimatrix game `(A, B)`
and every `ε > 0`, there is `δ > 0` (depending on the game) such that every `δ`-approximate
Nash equilibrium lies within `ε` in sup norm of a `0`-approximate Nash equilibrium. -/
theorem exists_pos_forall_isApproxNash_near (A B : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, IsApproxNash A B δ x y →
      ∃ x₀ y₀, IsApproxNash A B 0 x₀ y₀ ∧ ‖x - x₀‖ < ε ∧ ‖y - y₀‖ < ε := by
  by_cases hne : Nonempty ι ∧ Nonempty κ
  swap
  · refine ⟨1, zero_lt_one, fun _ _ h ↦ (hne ?_).elim⟩
    exact ⟨nonempty_of_mem_simplex (isApproxNash_iff.1 h).1,
      nonempty_of_mem_simplex (isApproxNash_iff.1 h).2.1⟩
  obtain ⟨hι, hκ⟩ := hne
  let S : Set ((ι → ℝ) × (κ → ℝ)) := simplex ι ×ˢ simplex κ
  let E : Set ((ι → ℝ) × (κ → ℝ)) := {q | IsApproxNash A B 0 q.1 q.2}
  let U : Set ((ι → ℝ) × (κ → ℝ)) := ⋃ q ∈ E, Metric.ball q ε
  have hK : IsCompact (S \ U) :=
    ((isCompact_simplex ι).prod (isCompact_simplex κ)).diff
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hpos : ∀ p ∈ S \ U, 0 < approxNashDeficit A B p := fun p ⟨hpS, hpU⟩ ↦
    lt_of_not_ge fun hle ↦ hpU <| Set.mem_biUnion
      ((isApproxNash_iff_approxNashDeficit_le A B 0 p).2 ⟨hpS, hle⟩) (Metric.mem_ball_self hε)
  obtain ⟨m, hm, hle⟩ := hK.exists_forall_le' (continuous_approxNashDeficit A B).continuousOn hpos
  refine ⟨m / 2, half_pos hm, fun x y hxy ↦ ?_⟩
  obtain ⟨hSxy, hdef⟩ := (isApproxNash_iff_approxNashDeficit_le A B _ (x, y)).1 hxy
  have hU : (x, y) ∈ U := by
    by_contra hnot
    linarith [hle (x, y) ⟨hSxy, hnot⟩]
  obtain ⟨⟨x₀, y₀⟩, hE, hball⟩ := Set.mem_iUnion₂.1 hU
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hball
  exact ⟨x₀, y₀, hE, hball.1, hball.2⟩

/-- For every finite bimatrix game `(A, B)` and every `ε > 0`, there is `δ > 0` (depending on
the game) such that every `δ`-well-supported Nash equilibrium lies within `ε` in sup norm of an
exact (`0`-well-supported) Nash equilibrium. -/
theorem exists_pos_forall_isWellSupportedNash_near (A B : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, IsWellSupportedNash A B δ x y →
      ∃ x₀ y₀, IsWellSupportedNash A B 0 x₀ y₀ ∧ ‖x - x₀‖ < ε ∧ ‖y - y₀‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_isApproxNash_near A B hε
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨x₀, y₀, h0, hx, hy⟩ := h x y hxy.isApproxNash
  exact ⟨x₀, y₀, isApproxNash_zero_iff_isWellSupportedNash.1 h0, hx, hy⟩

end Matrix
