/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.Combinatorics.Ramsey.Rado.Sufficiency

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Data.Matrix.Block

/-!
# Rado's consistency theorem

Two partition regular systems in disjoint sets of variables can be solved simultaneously in one
colour: if `A x = 0` and `B y = 0` are partition regular, so is the block-diagonal system
`fromBlocks A 0 0 B`, and the same holds for finitely many systems. Consequently, every finite
colouring of the positive integers has a colour class containing a positive solution of every
partition regular system.

By Rado's theorem, each system has solutions in all `(t, p, c)`-sets for suitable `t, p, c`.
Restricting the generators of a large `(t, p, c)`-set to an initial segment and multiplying the
solutions by suitable integers brings these sets to common parameters, so a single
`(t, p, c)`-set contains solutions of all the systems at once, and Deuber's theorem makes one
such set monochromatic.

## Main results

* `Matrix.IsPartitionRegular.fromBlocks`,
  `Matrix.isPartitionRegular_fromBlocks_zero₁₂_zero₂₁_iff`: the block-diagonal system of two
  systems is partition regular exactly when both are.
* `Matrix.IsPartitionRegular.blockDiagonal'`, `Matrix.isPartitionRegular_blockDiagonal'_iff`: the
  same for a finite family of systems.
* `Matrix.columnsCondition_fromBlocks_zero₁₂_zero₂₁_iff`,
  `Matrix.columnsCondition_blockDiagonal'_iff`: the corresponding statements for the columns
  condition.
* `TauCeti.exists_color_forall_isPartitionRegular`: for every colouring `χ : ℕ → κ` of the
  positive integers with finitely many colours, some colour class contains a positive solution of
  every partition regular system.
* Checks: `Matrix.not_isPartitionRegular_fromBlocks_schur_two_neg_one`;
  `TauCeti.not_exists_schur_solution_forall_eq_two_or_three`, Schur's equation has no positive
  solution with all entries in `{2, 3}`; and
  `TauCeti.exists_schur_solution_forall_ne_two_and_ne_three`, it has one with no entry in
  `{2, 3}`.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3, p. 37.
* R. Rado, *Studien zur Kombinatorik*, Math. Z. 36 (1933), 424–480.
-/

public section

open Finset TauCeti

namespace Matrix

variable {ι ι' κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- If every `(t, p, c)`-set contains a solution of `A y = 0`, then so does every
`(t', p', d * c)`-set with `t ≤ t'` and `d * p ≤ p'`. -/
private theorem forall_exists_mpcSet_mono {A : Matrix ι κ ℚ} {t p c t' p' : ℕ} (d : ℕ)
    (h : ∀ x : Fin t → ℤ, ∃ y : κ → ℤ, (∀ i, y i ∈ mpcSet p c x) ∧ A *ᵥ (fun i ↦ (y i : ℚ)) = 0)
    (ht : t ≤ t') (hp : d * p ≤ p') (x : Fin t' → ℤ) :
    ∃ y : κ → ℤ, (∀ i, y i ∈ mpcSet p' (d * c) x) ∧ A *ᵥ (fun i ↦ (y i : ℚ)) = 0 := by
  obtain ⟨y, hy, hAy⟩ := h (x ∘ Fin.castLEOrderEmb ht)
  refine ⟨fun i ↦ d * y i, fun i ↦ mpcSet_mono hp x
    (mpcSet_comp_orderEmbedding _ x (natCast_mul_mem_mpcSet_mul d (hy i))), ?_⟩
  have hcast : (fun i ↦ (((d : ℤ) * y i : ℤ) : ℚ)) = (d : ℚ) • fun i ↦ (y i : ℚ) := by
    ext i
    simp
  rw [hcast, mulVec_smul, hAy, smul_zero]

/-- **Rado's consistency theorem** for two systems: if `A x = 0` and `B y = 0` are partition
regular, so is the system `fromBlocks A 0 0 B` in the variables of both. -/
theorem IsPartitionRegular.fromBlocks {A : Matrix ι κ ℚ} {B : Matrix ι' κ' ℚ}
    (hA : A.IsPartitionRegular) (hB : B.IsPartitionRegular) :
    (fromBlocks A 0 0 B).IsPartitionRegular := by
  obtain ⟨t, p, c, -, hc, h⟩ := ((isPartitionRegular_iff_columnsCondition A).1 hA).exists_mpc
  obtain ⟨t', p', c', -, hc', h'⟩ := ((isPartitionRegular_iff_columnsCondition B).1 hB).exists_mpc
  refine isPartitionRegular_of_forall_mpcSet (t := t + t') (p := c' * p + c * p') (c := c' * c)
    (Nat.mul_pos hc' hc) fun x ↦ ?_
  obtain ⟨y, hy, hAy⟩ := forall_exists_mpcSet_mono c' h (Nat.le_add_right t t')
    (Nat.le_add_right _ _) x
  obtain ⟨y', hy', hBy'⟩ := forall_exists_mpcSet_mono c h' (Nat.le_add_left t' t)
    (Nat.le_add_left _ _) x
  refine ⟨Sum.elim y y', Sum.forall.2 ⟨hy, fun i ↦ mul_comm c c' ▸ hy' i⟩,
    (fromBlocks_zero₁₂_zero₂₁_mulVec_eq_zero_iff _ _ _).2 ⟨hAy, hBy'⟩⟩

/-- A system `fromBlocks A 0 0 B` in two disjoint sets of variables is partition regular exactly
when both `A` and `B` are. -/
theorem isPartitionRegular_fromBlocks_zero₁₂_zero₂₁_iff {A : Matrix ι κ ℚ} {B : Matrix ι' κ' ℚ} :
    (fromBlocks A 0 0 B).IsPartitionRegular ↔ A.IsPartitionRegular ∧ B.IsPartitionRegular := by
  refine ⟨fun h ↦ ⟨isPartitionRegular_iff.2 fun r χ ↦ ?_, isPartitionRegular_iff.2 fun r χ ↦ ?_⟩,
    fun h ↦ h.1.fromBlocks h.2⟩
  · obtain ⟨x, hx, hAx, hχ⟩ := isPartitionRegular_iff.1 h r χ
    exact ⟨x ∘ Sum.inl, fun i ↦ hx _,
      ((fromBlocks_zero₁₂_zero₂₁_mulVec_eq_zero_iff _ _ _).1 hAx).1, fun i j ↦ hχ _ _⟩
  · obtain ⟨x, hx, hAx, hχ⟩ := isPartitionRegular_iff.1 h r χ
    exact ⟨x ∘ Sum.inr, fun i ↦ hx _,
      ((fromBlocks_zero₁₂_zero₂₁_mulVec_eq_zero_iff _ _ _).1 hAx).2, fun i j ↦ hχ _ _⟩

/-- The columns condition holds for `fromBlocks A 0 0 B` exactly when it holds for `A` and `B`. -/
theorem columnsCondition_fromBlocks_zero₁₂_zero₂₁_iff {A : Matrix ι κ ℚ} {B : Matrix ι' κ' ℚ} :
    (fromBlocks A 0 0 B).ColumnsCondition ↔ A.ColumnsCondition ∧ B.ColumnsCondition := by
  simp only [← isPartitionRegular_iff_columnsCondition,
    isPartitionRegular_fromBlocks_zero₁₂_zero₂₁_iff]

section BlockDiagonal

variable {o : Type*} [Fintype o] [DecidableEq o] {m' n' : o → Type*} [∀ k, Fintype (n' k)]

/-- **Rado's consistency theorem**: if each of finitely many systems `M k x = 0` is partition
regular, so is the block-diagonal system `blockDiagonal' M` in the variables of all of them. -/
theorem IsPartitionRegular.blockDiagonal' {M : ∀ k, Matrix (m' k) (n' k) ℚ}
    (hM : ∀ k, (M k).IsPartitionRegular) : (blockDiagonal' M).IsPartitionRegular := by
  choose t p c _ hc h using fun k ↦
    ((isPartitionRegular_iff_columnsCondition _).1 (hM k)).exists_mpc
  -- The solutions for the block `k` are multiplied by `d k = ∏ l ≠ k, c l`, so that all blocks
  -- share the coefficient `∏ l, c l`.
  let d (k : o) : ℕ := ∏ l ∈ univ.erase k, c l
  have hdc (k : o) : d k * c k = ∏ l, c l := prod_erase_mul _ _ (mem_univ k)
  refine isPartitionRegular_of_forall_mpcSet (t := ∑ k, t k) (p := ∑ k, d k * p k)
    (c := ∏ k, c k) (prod_pos fun k _ ↦ hc k : 0 < ∏ k, c k) fun x ↦ ?_
  choose y hy hMy using fun k ↦ forall_exists_mpcSet_mono (d k) (h k)
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k))
    (single_le_sum (f := fun k ↦ d k * p k) (fun _ _ ↦ Nat.zero_le _) (mem_univ k)) x
  exact ⟨fun i ↦ y i.1 i.2, fun i ↦ hdc i.1 ▸ hy i.1 i.2,
    (blockDiagonal'_mulVec_eq_zero_iff _ _).2 hMy⟩

/-- A block-diagonal system `blockDiagonal' M` is partition regular exactly when each of its
blocks is. -/
theorem isPartitionRegular_blockDiagonal'_iff {M : ∀ k, Matrix (m' k) (n' k) ℚ} :
    (blockDiagonal' M).IsPartitionRegular ↔ ∀ k, (M k).IsPartitionRegular := by
  refine ⟨fun h k ↦ isPartitionRegular_iff.2 fun r χ ↦ ?_, IsPartitionRegular.blockDiagonal'⟩
  obtain ⟨x, hx, hMx, hχ⟩ := isPartitionRegular_iff.1 h r χ
  exact ⟨fun j ↦ x ⟨k, j⟩, fun j ↦ hx _, (blockDiagonal'_mulVec_eq_zero_iff _ _).1 hMx k,
    fun i j ↦ hχ _ _⟩

/-- The columns condition holds for `blockDiagonal' M` exactly when it holds for each block. -/
theorem columnsCondition_blockDiagonal'_iff {M : ∀ k, Matrix (m' k) (n' k) ℚ} :
    (blockDiagonal' M).ColumnsCondition ↔ ∀ k, (M k).ColumnsCondition := by
  simp only [← isPartitionRegular_iff_columnsCondition, isPartitionRegular_blockDiagonal'_iff]

end BlockDiagonal

/-- Check: `fromBlocks !![1, 1, -1] 0 0 !![2, -1]` is not partition regular, since its solutions
restrict to solutions of `2 x = y`. -/
theorem not_isPartitionRegular_fromBlocks_schur_two_neg_one :
    ¬ (fromBlocks !![1, 1, -1] 0 0 !![2, -1] :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 3 ⊕ Fin 2) ℚ).IsPartitionRegular := fun h ↦
  not_isPartitionRegular_two_neg_one (isPartitionRegular_fromBlocks_zero₁₂_zero₂₁_iff.1 h).2

end Matrix

namespace TauCeti

open scoped Matrix

/-- **One colour class solves every partition regular system**: for every colouring of the
positive integers with finitely many colours there is a colour `c` such that every partition
regular system `A x = 0` has a positive solution all of whose entries have colour `c`. -/
theorem exists_color_forall_isPartitionRegular {κ : Type*} [Finite κ] (χ : ℕ → κ) :
    ∃ c : κ, ∀ (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℚ), A.IsPartitionRegular →
      ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ A *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧ ∀ i, χ (x i) = c := by
  classical
  have := Fintype.ofFinite κ
  -- Otherwise every colour `c` has a partition regular system `A c` without solution in colour
  -- `c`, and a monochromatic solution of the block-diagonal system of all `A c` restricts to a
  -- solution of each `A c` in its own colour.
  by_contra! hno
  choose k n A hA hno using hno
  obtain ⟨x, hx, hAx, hχ⟩ := (Matrix.IsPartitionRegular.blockDiagonal' hA).exists_mono χ
  have hres (c : κ) : A c *ᵥ (fun j ↦ (x ⟨c, j⟩ : ℚ)) = 0 :=
    (Matrix.blockDiagonal'_mulVec_eq_zero_iff _ _).1 hAx c
  -- Some block has a variable, by the counterexample for the arbitrary colour `χ 0`. All entries
  -- of `x` have the colour of its value, contradicting the counterexample for that colour.
  obtain ⟨i, -⟩ := hno (χ 0) _ (fun _ ↦ hx _) (hres _)
  obtain ⟨j, hj⟩ := hno (χ (x ⟨χ 0, i⟩)) _ (fun _ ↦ hx _) (hres _)
  exact hj (hχ _ _)

/-- Check: Schur's equation `x₀ + x₁ = x₂` has no positive solution with all entries in
`{2, 3}`. -/
theorem not_exists_schur_solution_forall_eq_two_or_three :
    ¬ ∃ x : Fin 3 → ℕ, (∀ i, 0 < x i) ∧
      (!![1, 1, -1] : Matrix (Fin 1) (Fin 3) ℚ) *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧
      ∀ i, x i = 2 ∨ x i = 3 := by
  rintro ⟨x, -, hAx, hx⟩
  have := (schur_mulVec_natCast_eq_zero_iff x).1 hAx
  have := hx 0
  have := hx 1
  have := hx 2
  omega

/-- Check: Schur's equation `x₀ + x₁ = x₂` has a positive solution with no entry in `{2, 3}`,
namely `4 + 4 = 8`. -/
theorem exists_schur_solution_forall_ne_two_and_ne_three :
    ∃ x : Fin 3 → ℕ, (∀ i, 0 < x i) ∧
      (!![1, 1, -1] : Matrix (Fin 1) (Fin 3) ℚ) *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧
      ∀ i, x i ≠ 2 ∧ x i ≠ 3 :=
  ⟨![4, 4, 8], by decide, (schur_mulVec_natCast_eq_zero_iff _).2 rfl, by decide⟩

end TauCeti
