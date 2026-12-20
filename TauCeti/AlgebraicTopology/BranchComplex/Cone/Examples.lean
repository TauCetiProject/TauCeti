/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.BranchComplex.Cone
public import TauCeti.AlgebraicTopology.BranchComplex.Examples
import Mathlib.Tactic.FinCases

/-!
# Weighted cones of elementary branch complexes

This file treats three concrete examples: an empty divisor (unique cone point), a smooth
connected divisor (`ConeComplex ≃ₜ ℝ≥0`, `IntegralPoints ≃ ℕ`), and a folded edge where
`Equiv.Perm (Fin 2)` stabilizes the unique `2`-cell without collapsing distinct orbits.
-/

public noncomputable section

namespace TauCeti.BranchComplex

universe u v

/-- Every weighted cone of the empty-divisor model consists of one point. -/
theorem nonempty_unique_cone_emptyDivisor (M : Type v) [Zero M] :
    Nonempty (Unique (emptyDivisor.{u}.Cone M)) :=
  haveI : Subsingleton (emptyDivisor.{u}.Cone M) :=
    Cone.subsingleton_of_isEmpty_succ fun n ↦ isEmpty_truncatedUnit_cell 0 (n + 1) (Nat.succ_pos n)
  ⟨⟨⟨Cone.mk (truncatedUnitCell 0 0 le_rfl) Fin.elim0⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩
theorem smoothConnectedDivisor_eq_mk_one {M : Type v} [AddCommMonoid M]
    (x : smoothConnectedDivisor.{u}.Cone M) :
    x = Cone.mk (truncatedUnitCell 1 1 le_rfl) (fun _ ↦ x.totalWeight) := by
  induction x using Cone.induction with
  | @h n c w =>
    match n with
    | 0 =>
      have hc0 := Subsingleton.elim c
        (smoothConnectedDivisor.{u}.restrict (Fin.castLEEmb (Nat.zero_le 1))
          (truncatedUnitCell 1 1 le_rfl))
      have hw0 : w = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      have hz := Cone.mk_zero_weights (B := smoothConnectedDivisor.{u}) (M := M)
        (truncatedUnitCell 1 1 le_rfl)
      subst hw0
      rw [hc0, ← hz]
      simp [Pi.zero_def]
    | 1 =>
      rw [Subsingleton.elim c (truncatedUnitCell 1 1 le_rfl)]
      congr 1
      funext i
      fin_cases i
      simp
    | k + 2 => exact ((isEmpty_truncatedUnit_cell 1 (k + 2) (by omega)).false c).elim

/-- Total weight identifies the cone of the smooth connected divisor model with its weights. -/
@[expose, simps]
noncomputable def smoothConnectedDivisorConeEquiv (M : Type v) [AddCommMonoid M] :
    smoothConnectedDivisor.{u}.Cone M ≃ M where
  toFun := Cone.totalWeight
  invFun r := Cone.mk (truncatedUnitCell 1 1 le_rfl) (fun _ ↦ r)
  left_inv x := (smoothConnectedDivisor_eq_mk_one x).symm
  right_inv r := by simp

/-- The total weight equivalence is a homeomorphism for continuous addition. -/
@[expose, simps!]
noncomputable def smoothConnectedDivisorConeHomeomorph (M : Type v) [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] : smoothConnectedDivisor.{u}.Cone M ≃ₜ M where
  toEquiv := smoothConnectedDivisorConeEquiv M
  continuous_toFun := Cone.continuous_totalWeight
  continuous_invFun :=
    (Cone.continuous_mk (truncatedUnitCell 1 1 le_rfl)).comp (continuous_pi fun _ ↦ continuous_id)

/-- The transposition fixes the unique two-cell, so swapping its weights preserves its point. -/
theorem mk_foldedEdge_swap {M : Type v} [Zero M] (w : Fin 2 → M) :
    Cone.mk (truncatedUnitCell.{u} 2 2 le_rfl) (w ∘ Equiv.swap 0 1) =
      Cone.mk (truncatedUnitCell.{u} 2 2 le_rfl) w := by
  have h := Cone.mk_equiv (Equiv.swap 0 1) (truncatedUnitCell.{u} 2 2 le_rfl) w
  have hc : (foldedEdge.{u}.restrict (Equiv.swap (0 : Fin 2) 1).toEmbedding
      (truncatedUnitCell.{u} 2 2 le_rfl)) = truncatedUnitCell.{u} 2 2 le_rfl :=
    Subsingleton.elim _ _
  rwa [hc] at h

/-- The folded quadrant is not collapsed to a ray: `(1, 3)` and `(2, 2)` are distinct integral
points of `foldedEdge`. -/
theorem foldedEdge_integralPoints_ne :
    Cone.mk (B := foldedEdge.{u}) (M := ℕ) (truncatedUnitCell 2 2 le_rfl) ![1, 3] ≠
      Cone.mk (B := foldedEdge.{u}) (M := ℕ) (truncatedUnitCell 2 2 le_rfl) ![2, 2] := by
  intro h
  have hw₁ : ∀ i : Fin 2, (![1, 3] : Fin 2 → ℕ) i ≠ 0 := by intro i; fin_cases i <;> decide
  have hw₂ : ∀ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i ≠ 0 := by intro i; fin_cases i <;> decide
  obtain ⟨σ, -, hσ⟩ := (Cone.mk_eq_mk_iff_exists_mem_stabilizer hw₁ hw₂).mp h
  have h0 := hσ 0
  have hval : (![2, 2] : Fin 2 → ℕ) (σ 0) = 2 := by
    generalize σ 0 = j
    fin_cases j <;> rfl
  rw [hval] at h0
  simp at h0


end TauCeti.BranchComplex
