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

/-- Every point of the smooth connected divisor cone is the rank-one cell weighted by
the point's total weight. -/
theorem Cone.eq_mk_totalWeight_of_smoothConnectedDivisor {M : Type v} [AddCommMonoid M]
    (x : smoothConnectedDivisor.{u}.Cone M) :
    x = Cone.mk (truncatedUnitCell 1 1 le_rfl) (fun _ ↦ x.totalWeight) := by
  induction x using Cone.induction with
  | @mk n c w =>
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
noncomputable def smoothConnectedDivisorConeEquiv (M : Type v) [AddCommMonoid M] :
    smoothConnectedDivisor.{u}.Cone M ≃ M where
  toFun := Cone.totalWeight
  invFun r := Cone.mk (truncatedUnitCell 1 1 le_rfl) (fun _ ↦ r)
  left_inv x := (x.eq_mk_totalWeight_of_smoothConnectedDivisor).symm
  right_inv r := by simp

@[simp]
theorem smoothConnectedDivisorConeEquiv_apply (M : Type v) [AddCommMonoid M]
    (x : smoothConnectedDivisor.{u}.Cone M) :
    smoothConnectedDivisorConeEquiv M x = x.totalWeight :=
  (rfl)

@[simp]
theorem smoothConnectedDivisorConeEquiv_symm_apply (M : Type v) [AddCommMonoid M] (w : M) :
    (smoothConnectedDivisorConeEquiv M).symm w =
      Cone.mk (truncatedUnitCell.{u} 1 1 le_rfl) (fun _ ↦ w) :=
  (rfl)

/-- The total weight equivalence is a homeomorphism for continuous addition. -/
noncomputable def smoothConnectedDivisorConeHomeomorph (M : Type v) [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] : smoothConnectedDivisor.{u}.Cone M ≃ₜ M where
  toEquiv := smoothConnectedDivisorConeEquiv M
  continuous_toFun := Cone.continuous_totalWeight
  continuous_invFun :=
    (Cone.continuous_mk (truncatedUnitCell 1 1 le_rfl)).comp (continuous_pi fun _ ↦ continuous_id)

@[simp]
theorem smoothConnectedDivisorConeHomeomorph_apply (M : Type v) [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (x : smoothConnectedDivisor.{u}.Cone M) :
    smoothConnectedDivisorConeHomeomorph M x = x.totalWeight :=
  (rfl)

@[simp]
theorem smoothConnectedDivisorConeHomeomorph_symm_apply (M : Type v) [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (w : M) :
    (smoothConnectedDivisorConeHomeomorph M).symm w =
      Cone.mk (truncatedUnitCell.{u} 1 1 le_rfl) (fun _ ↦ w) :=
  (rfl)

/-- Permuting the weights of any truncated unit cell preserves its cone point. -/
theorem Cone.mk_truncatedUnit_comp_perm {M : Type v} [Zero M] {k n : ℕ}
    (σ : Equiv.Perm (Fin n)) (c : (truncatedUnit.{u} k).cell n) (w : Fin n → M) :
    mk c (w ∘ σ) = mk c w :=
  mk_comp_of_mem_stabilizer (by rw [stabilizer_truncatedUnit_eq_top]; exact Subgroup.mem_top σ) w

/-- The transposition fixes the unique two-cell, so swapping its weights preserves its point. -/
theorem Cone.mk_foldedEdge_swap {M : Type v} [Zero M] (w : Fin 2 → M) :
    Cone.mk (truncatedUnitCell.{u} 2 2 le_rfl) (w ∘ Equiv.swap 0 1) =
      Cone.mk (truncatedUnitCell.{u} 2 2 le_rfl) w :=
  Cone.mk_truncatedUnit_comp_perm (Equiv.swap 0 1) (truncatedUnitCell 2 2 le_rfl) w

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
