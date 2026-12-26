/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Core
public import TauCeti.GameTheory.Cooperative.MarginalVector
public import TauCeti.GameTheory.Cooperative.Shapley.Basic
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Data.Fintype.Sort
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Positivity

/-!
# The core and Shapley value in the Weber set

The Weber set is the convex hull of the marginal vectors of a cooperative game. Every core
payoff belongs to this hull, without assuming that the game is convex. The worth of the empty
coalition must be zero; negative coalition worths and empty player sets are allowed. Moreover,
for every set function (without convexity or normalization), the Shapley value lies in the Weber
set because it is the uniform average of the marginal vectors over all player orders.

The key inequality compares a core payoff with the marginal vector in an order of decreasing
linear weights. Summation by parts turns this comparison into the coalition inequalities for
prefixes of that order. Separation from the finite convex hull then gives Weber's inclusion.

The inclusion and Weber-set membership of the Shapley value are due to R. J. Weber,
*Probabilistic values for games*, in *The Shapley Value* (1988), Chapter 7. The proof by
separation follows J. J. M. Derks, *A short proof of the inclusion of the core in the Weber set*,
*International Journal of Game Theory* 21 (1992), 149–150, https://doi.org/10.1007/BF01245457.
-/

public section

namespace TauCeti

open Finset
open scoped Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A core payoff of a normalized game has weighted total at least that of the marginal vector
in any order of decreasing weights. The weights may have either sign. -/
theorem sum_mul_marginalVector_le_of_mem_core {v : Finset ι → ℝ} (hv : v ∅ = 0)
    {x : ι → ℝ} (hx : x ∈ core v) (w : ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι))
    (hw : Antitone (w ∘ σ.symm)) :
    ∑ i, w i * marginalVector v σ i ≤ ∑ i, w i * x i := by
  let y : Fin (Fintype.card ι) → ℝ := w ∘ σ.symm
  let Y : ℕ → ℝ := Function.extend Fin.val y 0
  have hY (k : Fin (Fintype.card ι)) : Y k = y k :=
    Fin.val_injective.extend_apply y 0 k
  have hprefix (z : ι → ℝ) (k : ℕ) :
      prefixSum k (z ∘ σ.symm) = ∑ i ∈ orderPrefix σ k, z i := by
    rw [prefixSum_def]
    exact sum_equiv σ.symm (by simp) (by simp)
  have hfull : ∑ i, marginalVector v σ i = ∑ i, x i := by
    rw [sum_marginalVector, hv, sub_zero, sum_eq_of_mem_core hx]
  have hsum (z : ι → ℝ) : ∑ i, w i * z i =
      ∑ k : Fin (Fintype.card ι), (Y k - Y (k + 1)) * prefixSum (k + 1) (z ∘ σ.symm) := by
    rw [← σ.symm.sum_comp (fun i ↦ w i * z i)]
    exact sum_smul_by_parts_prefixSum_extend y (z ∘ σ.symm)
  rw [hsum, hsum]
  refine sum_le_sum fun k _ ↦ ?_
  by_cases hk : k.val + 1 < Fintype.card ι
  · have hnext : Y (k + 1) = y ⟨k.val + 1, hk⟩ := hY ⟨k.val + 1, hk⟩
    apply mul_le_mul_of_nonneg_left
    · rw [hprefix, hprefix, sum_orderPrefix_marginalVector, hv, sub_zero]
      exact le_sum_of_mem_core hx _
    · rw [hY, hnext]
      exact sub_nonneg.mpr (hw (Fin.le_def.mpr (Nat.le_succ _)))
  -- At the last prefix, efficiency gives equality regardless of the coefficient's sign.
  · have hlast : Fintype.card ι ≤ k.val + 1 := by omega
    rw [hprefix, hprefix, orderPrefix_eq_univ σ hlast, hfull]

/-- **Weber's inclusion.** Every core payoff of a normalized game is a convex combination of
its marginal vectors. No convexity assumption on the game is required. -/
theorem core_subset_convexHull_range_marginalVector {v : Finset ι → ℝ} (hv : v ∅ = 0) :
    core v ⊆ convexHull ℝ (Set.range (marginalVector v)) := by
  intro x hx
  by_contra hnot
  have hcompact := (Set.finite_range (marginalVector v)).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f, u, hxu, hu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) hcompact.isClosed hnot
  let w : ι → ℝ := fun i ↦ f (fun j ↦ if i = j then 1 else 0)
  have hf (z : ι → ℝ) : f z = ∑ i, w i * z i := by
    simpa [w, mul_comm] using f.toLinearMap.pi_apply_eq_sum_univ z
  obtain ⟨σ, hanti⟩ := Fintype.exists_equiv_fin_antitone_comp_symm w
  have hle := sum_mul_marginalVector_le_of_mem_core hv hx w σ hanti
  rw [← hf, ← hf] at hle
  exact (hxu.trans (hu _ (subset_convexHull ℝ _ (Set.mem_range_self σ)))).not_ge hle

/-- For every set function, the Shapley value lies in the Weber set (the convex hull of its
marginal vectors). Neither convexity nor normalization is required. -/
theorem shapleyValue_mem_convexHull_range_marginalVector (v : Finset ι → ℝ) :
    shapleyValue v ∈ convexHull ℝ (Set.range (marginalVector v)) := by
  refine mem_convexHull_of_exists_fintype (fun _ ↦ ((Fintype.card ι)! : ℝ)⁻¹)
    (marginalVector v) (fun _ ↦ by positivity) ?_ (fun σ ↦ Set.mem_range_self σ) ?_
  · simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_equiv (Fintype.equivFin ι)]
    exact mul_inv_cancel₀ (by positivity)
  · ext i
    rw [shapleyValue_eq_sum_marginalVector, div_eq_inv_mul, Finset.sum_apply, mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul]

-- The glove game has a core point even though its worth function is not convex.
example : Pi.single (0 : Fin 3) (1 : ℝ) ∈
    convexHull ℝ (Set.range (marginalVector
      (fun S : Finset (Fin 3) ↦ if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0))) := by
  apply core_subset_convexHull_range_marginalVector (by simp)
  refine mem_core.mpr ⟨by simp, fun S ↦ ?_⟩
  simp only [Pi.single_apply, sum_ite_eq']
  split_ifs <;> simp_all

-- With no players, the normalized game's unique payoff still lies in the hull.
example {v : Finset (Fin 0) → ℝ} (hv : v ∅ = 0) (x : Fin 0 → ℝ) :
    x ∈ convexHull ℝ (Set.range (marginalVector v)) := by
  apply core_subset_convexHull_range_marginalVector hv
  refine mem_core.mpr ⟨?_, fun S ↦ ?_⟩
  · simpa using hv.symm
  · have hS : S = ∅ := Subsingleton.elim _ _
    simp [hS, hv]

end TauCeti
