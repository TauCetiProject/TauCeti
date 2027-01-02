/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.ODE.RungeKutta.ElementaryWeights
public import TauCeti.Combinatorics.ButcherTree.Product
import Mathlib.Algebra.BigOperators.Fin

/-!
# Composition of Runge–Kutta tableaux

A step of size `h` of the method `(A₁, b₁, c₁)` with `s₁` stages, followed by a step of the same
size of the method `(A₂, b₂, c₂)` with `s₂` stages, is one step of size `h` of the method with
`s₁ + s₂` stages and the tableau

`A = [A₁, 0; 𝟙 b₁ᵀ, A₂]`, `b = (b₁, b₂)`, `c = (c₁, 1 + c₂)`.

This file defines this composite tableau, relates its stages and increment to those of the two
steps, and shows that its B-series coefficients are the composition product of those of the two
methods.

## Main definitions

* `TauCeti.ButcherTableau.comp T₁ T₂`: the composite tableau, with its entries on the stages
  `Fin.castAdd s₂ i` of the first method and `Fin.natAdd s₁ i` of the second.

## Main results

* `TauCeti.ButcherTableau.isExplicit_comp_iff`: the composite tableau is explicit exactly when
  both tableaux are.
* `TauCeti.ButcherTableau.isStage_comp_iff`: a stage vector of the composite tableau is a stage
  vector `k₁` of the first method followed by a stage vector of the second method at the point
  `(t + h, y + h • ∑ i, b₁ i • k₁ i)` reached by the first step.
* `TauCeti.ButcherTableau.increment_comp`: if each of the two successive steps has exactly one
  stage vector, the increment of the composite method is the sum of the two increments.
* `TauCeti.OrderedTree.stageWeight_comp_castAdd`, `TauCeti.OrderedTree.stageWeight_comp_natAdd`:
  the stage weights of the composite tableau; those of the second method's stages are sums over the
  ordered subtrees `TauCeti.OrderedTree.cuts`.
* `TauCeti.OrderedTree.weight_comp`, `TauCeti.ButcherTableau.rkCoeff_comp`: the elementary weights
  of the composite tableau, and the identity `rkCoeff (T₁ ∘ T₂) = rkCoeff T₁ · rkCoeff T₂` for the
  composition product `TauCeti.butcherProduct`.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer,
  2006, Section III.1.3, (1.28) and (1.34), pp. 59–61.
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  (382a), p. 300, and Theorem 384A, p. 309.
-/

public section

open Finset

namespace TauCeti

namespace ButcherTableau

variable {s₁ s₂ : ℕ}

/-- The **composite tableau** of a step with `T₁` followed by a step of the same size with `T₂`:
its matrix has the diagonal blocks `T₁.A`, `T₂.A`, the lower left block with all rows equal to
`T₁.b`, and the upper right block `0`; its weights are `(T₁.b, T₂.b)` and its nodes
`(T₁.c, 1 + T₂.c)`. -/
def comp (T₁ : ButcherTableau s₁) (T₂ : ButcherTableau s₂) : ButcherTableau (s₁ + s₂) where
  A := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks T₁.A 0 (Matrix.of fun _ j ↦ T₁.b j) T₂.A)
  b := Sum.elim T₁.b T₂.b ∘ finSumFinEquiv.symm
  c := Sum.elim T₁.c (fun i ↦ 1 + T₂.c i) ∘ finSumFinEquiv.symm

section Entries

variable (T₁ : ButcherTableau s₁) (T₂ : ButcherTableau s₂)

/-- The matrix of the composite tableau, as a reindexed block matrix. -/
theorem comp_A : (T₁.comp T₂).A = Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks T₁.A 0 (Matrix.of fun _ j ↦ T₁.b j) T₂.A) := by
  rw [comp]

/-- The weights of the composite tableau are those of `T₁` followed by those of `T₂`. -/
theorem comp_b : (T₁.comp T₂).b = Sum.elim T₁.b T₂.b ∘ finSumFinEquiv.symm := by
  rw [comp]

/-- The nodes of the composite tableau are those of `T₁` followed by those of `T₂` plus `1`. -/
theorem comp_c : (T₁.comp T₂).c = Sum.elim T₁.c (fun i ↦ 1 + T₂.c i) ∘ finSumFinEquiv.symm := by
  rw [comp]

/-- The stages of the first method depend on each other through `T₁.A`. -/
@[simp]
theorem comp_A_castAdd_castAdd (i j : Fin s₁) :
    (T₁.comp T₂).A (Fin.castAdd s₂ i) (Fin.castAdd s₂ j) = T₁.A i j := by
  simp [comp_A]

/-- The stages of the first method do not depend on those of the second. -/
@[simp]
theorem comp_A_castAdd_natAdd (i : Fin s₁) (j : Fin s₂) :
    (T₁.comp T₂).A (Fin.castAdd s₂ i) (Fin.natAdd s₁ j) = 0 := by
  simp [comp_A]

/-- Every stage of the second method depends on those of the first through the weights `T₁.b`. -/
@[simp]
theorem comp_A_natAdd_castAdd (i : Fin s₂) (j : Fin s₁) :
    (T₁.comp T₂).A (Fin.natAdd s₁ i) (Fin.castAdd s₂ j) = T₁.b j := by
  simp [comp_A]

/-- The stages of the second method depend on each other through `T₂.A`. -/
@[simp]
theorem comp_A_natAdd_natAdd (i j : Fin s₂) :
    (T₁.comp T₂).A (Fin.natAdd s₁ i) (Fin.natAdd s₁ j) = T₂.A i j := by
  simp [comp_A]

/-- The weights of the composite tableau at the stages of the first method. -/
@[simp]
theorem comp_b_castAdd (i : Fin s₁) : (T₁.comp T₂).b (Fin.castAdd s₂ i) = T₁.b i := by
  simp [comp_b]

/-- The weights of the composite tableau at the stages of the second method. -/
@[simp]
theorem comp_b_natAdd (i : Fin s₂) : (T₁.comp T₂).b (Fin.natAdd s₁ i) = T₂.b i := by
  simp [comp_b]

/-- The nodes of the composite tableau at the stages of the first method. -/
@[simp]
theorem comp_c_castAdd (i : Fin s₁) : (T₁.comp T₂).c (Fin.castAdd s₂ i) = T₁.c i := by
  simp [comp_c]

/-- The nodes of the composite tableau at the stages of the second method. -/
@[simp]
theorem comp_c_natAdd (i : Fin s₂) : (T₁.comp T₂).c (Fin.natAdd s₁ i) = 1 + T₂.c i := by
  simp [comp_c]

end Entries

variable {T₁ : ButcherTableau s₁} {T₂ : ButcherTableau s₂}

/-- The composite tableau is explicit exactly when both tableaux are. -/
@[simp]
theorem isExplicit_comp_iff : (T₁.comp T₂).IsExplicit ↔ T₁.IsExplicit ∧ T₂.IsExplicit := by
  simp only [isExplicit_iff, Fin.forall_fin_add, comp_A_castAdd_castAdd, comp_A_castAdd_natAdd,
    comp_A_natAdd_castAdd, comp_A_natAdd_natAdd, (Fin.strictMono_castAdd s₂).le_iff_le,
    Fin.natAdd_le_natAdd_iff, implies_true, and_true]
  have hlt (i : Fin s₂) (j : Fin s₁) : ¬Fin.natAdd s₁ i ≤ Fin.castAdd s₂ j := by
    rw [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd]
    omega
  simp only [hlt, false_imp_iff, implies_true, true_and]

/-! ### The composite step -/

section Step

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {f : ℝ → E → E} {t : ℝ} {y : E} {h : ℝ}

/-- **The stages of the composite method.** A vector solves the stage equations of the composite
tableau at `(t, y)` with step `h` exactly when its first `s₁` entries `k₁` solve those of `T₁` at
`(t, y)` and its last `s₂` entries solve those of `T₂` at `(t + h, y + h • ∑ i, T₁.b i • k₁ i)`. -/
theorem isStage_comp_iff {k : Fin (s₁ + s₂) → E} :
    (T₁.comp T₂).IsStage f t y h k ↔
      T₁.IsStage f t y h (fun i ↦ k (Fin.castAdd s₂ i)) ∧
        T₂.IsStage f (t + h) (y + h • ∑ i, T₁.b i • k (Fin.castAdd s₂ i)) h
          (fun i ↦ k (Fin.natAdd s₁ i)) := by
  have ht (i : Fin s₂) : t + (1 + T₂.c i) * h = t + h + T₂.c i * h := by ring
  simp [isStage_iff, Fin.forall_fin_add, Fin.sum_univ_add, ht, smul_add, add_assoc]

variable (hk₁ : ∃! k, T₁.IsStage f t y h k)
  (hk₂ : ∃! k, T₂.IsStage f (t + h) (y + h • T₁.increment f t y h) h k)

include hk₁ hk₂

/-- If each of the two successive steps has exactly one stage vector, the stage vector of the
composite method consists of these two vectors. -/
theorem stages_comp : (T₁.comp T₂).stages f t y h = Fin.append (T₁.stages f t y h)
    (T₂.stages f (t + h) (y + h • T₁.increment f t y h) h) := by
  refine stages_eq_of_isStage (isStage_comp_iff.2 ?_) fun k hk ↦ ?_
  · simp only [Fin.append_left, Fin.append_right, ← increment_def]
    exact ⟨isStage_stages hk₁, isStage_stages hk₂⟩
  · obtain ⟨h₁, h₂⟩ := isStage_comp_iff.1 hk
    have e₁ := hk₁.unique h₁ (isStage_stages hk₁)
    simp only [funext_iff] at e₁
    simp only [e₁, ← increment_def] at h₂
    have e₂ := hk₂.unique h₂ (isStage_stages hk₂)
    rw [← Fin.append_castAdd_natAdd (f := k), funext e₁, e₂]

/-- **The composite method takes the two steps in succession.** If each of the two steps has
exactly one stage vector, the increment of the composite method at `(t, y)` is the increment of `T₁`
at `(t, y)` plus that of `T₂` at the point `(t + h, y + h • T₁.increment f t y h)` reached by the
first step. -/
theorem increment_comp : (T₁.comp T₂).increment f t y h = T₁.increment f t y h +
    T₂.increment f (t + h) (y + h • T₁.increment f t y h) h := by
  rw [increment_def, stages_comp hk₁ hk₂, Fin.sum_univ_add]
  simp only [comp_b_castAdd, comp_b_natAdd, Fin.append_left, Fin.append_right, ← increment_def]

end Step

end ButcherTableau

/-! ### The elementary weights of the composite tableau -/

namespace OrderedTree

variable {s₁ s₂ : ℕ} (T₁ : ButcherTableau s₁) (T₂ : ButcherTableau s₂)

/-- The stage weights of the composite tableau at the stages of the first method are the stage
weights of the first method. -/
@[simp]
theorem stageWeight_comp_castAdd (τ : OrderedTree) (i : Fin s₁) :
    τ.stageWeight (T₁.comp T₂) (Fin.castAdd s₂ i) = τ.stageWeight T₁ i := by
  induction τ generalizing i with
  | node m ch ih => simp [Fin.sum_univ_add, ih]

/-- A linear combination of sums over the cuts of a tree, taken inside the sum. -/
private theorem sum_mul_sum_map_cuts {s : ℕ} (x : Fin s → ℝ) (F : OrderedTree → Fin s → ℝ)
    (a : OrderedTree → ℝ) (τ : OrderedTree) :
    ∑ i, x i * (τ.cuts.map fun q ↦ F q.1 i * (q.2.map a).prod).sum =
      (τ.cuts.map fun q ↦ (∑ i, x i * F q.1 i) * (q.2.map a).prod).sum := by
  simp only [← List.sum_map_mul_left, Finset.sum_mul, mul_assoc]
  simp only [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sum_map_sum]

/-- The stage weights of the composite tableau at the stages of the second method: the sum over the
cuts `(θ, τ \ θ)` of the stage weight of `θ` for `T₂` times the elementary weights for `T₁` of the
removed subtrees. -/
theorem stageWeight_comp_natAdd (τ : OrderedTree) (i : Fin s₂) :
    τ.stageWeight (T₁.comp T₂) (Fin.natAdd s₁ i) =
      (τ.cuts.map fun q ↦ q.1.stageWeight T₂ i * (q.2.map (weight T₁)).prod).sum := by
  induction τ generalizing i with
  | node m ch ih =>
    rw [sum_map_cuts_node (F := (stageWeight T₂ · i))
      (g := fun θ ↦ ∑ l, T₂.A i l * θ.stageWeight T₂ l) _ fun n c ↦ stageWeight_node T₂ n c i]
    simp only [stageWeight_node, Fin.sum_univ_add, ButcherTableau.comp_A_natAdd_castAdd,
      ButcherTableau.comp_A_natAdd_natAdd, stageWeight_comp_castAdd, ih, ← weight_def,
      sum_mul_sum_map_cuts]

/-- The elementary weight of the composite tableau at `τ` is the elementary weight for `T₁` plus the
sum over the cuts `(θ, τ \ θ)` of the elementary weight of `θ` for `T₂` times those for `T₁` of the
removed subtrees. -/
theorem weight_comp (τ : OrderedTree) :
    τ.weight (T₁.comp T₂) = τ.weight T₁ +
      (τ.cuts.map fun q ↦ q.1.weight T₂ * (q.2.map (weight T₁)).prod).sum := by
  rw [weight_def, Fin.sum_univ_add]
  simp only [ButcherTableau.comp_b_castAdd, ButcherTableau.comp_b_natAdd,
    stageWeight_comp_castAdd, stageWeight_comp_natAdd, sum_mul_sum_map_cuts, ← weight_def]

end OrderedTree

/-- **Composition of Runge–Kutta methods.** The B-series coefficients of the composite tableau, a
step with `T₁` followed by a step with `T₂`, are the composition product of the B-series
coefficients of `T₁` and `T₂`. -/
theorem ButcherTableau.rkCoeff_comp {s₁ s₂ : ℕ} (T₁ : ButcherTableau s₁)
    (T₂ : ButcherTableau s₂) :
    (T₁.comp T₂).rkCoeff = butcherProduct T₁.rkCoeff T₂.rkCoeff := by
  funext x
  rcases x with _ | t
  · simp
  · obtain ⟨τ, rfl⟩ := ButcherTree.mk_surjective t
    simp [butcherProduct_some_mk, OrderedTree.weight_comp]

end TauCeti
