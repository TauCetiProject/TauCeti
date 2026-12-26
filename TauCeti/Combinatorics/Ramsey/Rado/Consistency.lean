/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Combinatorics.Ramsey.Rado.Sufficiency

import TauCeti.Data.Matrix.Block

/-!
# Rado's consistency theorem

Finitely many systems are partition regular together, in disjoint variables, exactly when each of
them is. By Rado's theorem this is a statement about the columns condition: the partitions of the
columns of the systems into blocks are merged index by index. Consequently, for every colouring
with finitely many colours, one colour class contains a positive solution of every partition
regular system.

## Main results

* `Matrix.ColumnsCondition.fromCols`, `Matrix.columnsCondition_of_forall_submatrix_sigma`: a matrix
  satisfies the columns condition if its columns split into families that do.
* `Matrix.IsPartitionRegular.fromBlocks`, `Matrix.isPartitionRegular_fromBlocks_iff`: **Rado's
  consistency theorem** for two systems in disjoint variables.
* `Matrix.IsPartitionRegular.blockDiagonal'`, `Matrix.isPartitionRegular_blockDiagonal'_iff`: the
  same for finitely many systems.
* `Matrix.exists_color_forall_isPartitionRegular`: one colour class solves every partition regular
  system.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3, p. 37.
-/

public section

open Finset

namespace Matrix

variable {ι ι' κ κ' : Type*} [Fintype κ] [Fintype κ']

/-! ### Merging families of columns -/

/-- A partition of the columns that witnesses the columns condition still does after adding empty
blocks at the end. -/
theorem sum_col_mem_span_castLE {A : Matrix ι κ ℚ} {t T : ℕ} {b : κ → Fin t}
    (hb : ∀ s, ∑ i with b i = s, A.col i ∈ Submodule.span ℚ (A.col '' {i | b i < s}))
    (h : t ≤ T) (s : Fin T) : ∑ i with (b i).castLE h = s, A.col i ∈
      Submodule.span ℚ (A.col '' {i | (b i).castLE h < s}) := by
  by_cases hs : (s : ℕ) < t
  · simpa [Fin.ext_iff, Fin.lt_def] using hb ⟨s, hs⟩
  · rw [filter_false_of_mem fun i _ hi ↦ hs (by rw [← hi]; exact (b i).isLt), sum_empty]
    exact zero_mem _

/-- If two matrices with the same rows satisfy the columns condition, so does the matrix with the
columns of both. -/
theorem ColumnsCondition.fromCols {A : Matrix ι κ ℚ} {B : Matrix ι κ' ℚ}
    (hA : A.ColumnsCondition) (hB : B.ColumnsCondition) :
    (Matrix.fromCols A B).ColumnsCondition := by
  obtain ⟨t, a, ha⟩ := columnsCondition_iff.1 hA
  obtain ⟨u, b, hb⟩ := columnsCondition_iff.1 hB
  refine columnsCondition_iff.2 ⟨max t u, Sum.elim (fun i ↦ (a i).castLE (le_max_left t u))
    fun i ↦ (b i).castLE (le_max_right t u), fun s ↦ ?_⟩
  have h₁ := sum_col_mem_span_castLE ha (le_max_left t u) s
  have h₂ := sum_col_mem_span_castLE hb (le_max_right t u) s
  rw [sum_filter] at h₁ h₂ ⊢
  rw [Fintype.sum_sum_type]
  refine add_mem (Submodule.span_mono ?_ h₁) (Submodule.span_mono ?_ h₂)
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨Sum.inl i, hi, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨Sum.inr i, hi, rfl⟩

variable {o : Type*} [Fintype o] {m n : o → Type*} [∀ c, Fintype (n c)]

/-- If the columns of a matrix split into finitely many families, each of which satisfies the
columns condition, then so does the matrix. -/
theorem columnsCondition_of_forall_submatrix_sigma {A : Matrix ι (Σ c, n c) ℚ}
    (hA : ∀ c, (A.submatrix id (Sigma.mk c)).ColumnsCondition) : A.ColumnsCondition := by
  choose t b hb using fun c ↦ columnsCondition_iff.1 (hA c)
  have ht (c : o) : t c ≤ univ.sup t := le_sup (mem_univ c)
  refine columnsCondition_iff.2 ⟨univ.sup t, fun k ↦ (b k.1 k.2).castLE (ht k.1), fun s ↦ ?_⟩
  rw [sum_filter, Fintype.sum_sigma]
  simp only [← sum_filter]
  refine sum_mem fun c _ ↦ Submodule.span_mono ?_ (sum_col_mem_span_castLE (hb c) (ht c) s)
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨⟨c, i⟩, hi, rfl⟩

/-! ### Systems in disjoint variables -/

/-- If every solution of `B x = 0` restricts along `f` to a solution of `A y = 0`, then `A` is
partition regular when `B` is. -/
theorem IsPartitionRegular.of_comp {A : Matrix ι κ ℚ} {B : Matrix ι' κ' ℚ}
    (hB : B.IsPartitionRegular) (f : κ → κ')
    (h : ∀ x : κ' → ℚ, B *ᵥ x = 0 → A *ᵥ (x ∘ f) = 0) : A.IsPartitionRegular :=
  isPartitionRegular_iff.2 fun r χ ↦
    let ⟨x, hx, hBx, hχ⟩ := isPartitionRegular_iff.1 hB r χ
    ⟨x ∘ f, fun _ ↦ hx _, h _ hBx, fun _ _ ↦ hχ _ _⟩

/-- **Consistency of the columns condition for two systems** in disjoint variables. -/
theorem ColumnsCondition.fromBlocks {A : Matrix ι κ ℚ} {B : Matrix ι' κ' ℚ}
    (hA : A.ColumnsCondition) (hB : B.ColumnsCondition) :
    (Matrix.fromBlocks A 0 0 B).ColumnsCondition := by
  rw [← fromCols_fromRows_eq_fromBlocks]
  refine .fromCols
    ((columnsCondition_submatrix_left_iff (fromRows A 0) (f := Sum.inl) ?_).1 (by exact hA))
    ((columnsCondition_submatrix_left_iff (fromRows 0 B) (f := Sum.inr) ?_).1 (by exact hB))
  · rintro (i | i) hi
    exacts [(hi ⟨i, rfl⟩).elim, rfl]
  · rintro (i | i) hi
    exacts [rfl, (hi ⟨i, rfl⟩).elim]

/-- **Rado's consistency theorem for two systems**: if two systems are partition regular, so is the
system formed by both in disjoint variables. -/
theorem IsPartitionRegular.fromBlocks {A : Matrix ι κ ℚ} {B : Matrix ι' κ' ℚ}
    (hA : A.IsPartitionRegular) (hB : B.IsPartitionRegular) :
    (Matrix.fromBlocks A 0 0 B).IsPartitionRegular := by
  rw [isPartitionRegular_iff_columnsCondition] at hA hB ⊢
  exact hA.fromBlocks hB

/-- Two systems in disjoint variables are partition regular together exactly when each is. -/
theorem isPartitionRegular_fromBlocks_iff {A : Matrix ι κ ℚ} {B : Matrix ι' κ' ℚ} :
    (fromBlocks A 0 0 B).IsPartitionRegular ↔ A.IsPartitionRegular ∧ B.IsPartitionRegular := by
  refine ⟨fun h ↦ ⟨h.of_comp Sum.inl fun x hx ↦ ?_, h.of_comp Sum.inr fun x hx ↦ ?_⟩,
    fun h ↦ h.1.fromBlocks h.2⟩
  · exact funext fun i ↦ by simpa [fromBlocks_mulVec] using congrFun hx (Sum.inl i)
  · exact funext fun i ↦ by simpa [fromBlocks_mulVec] using congrFun hx (Sum.inr i)

variable [DecidableEq o]

/-- **Consistency of the columns condition**: a block diagonal matrix satisfies the columns
condition when each of its blocks does. -/
theorem ColumnsCondition.blockDiagonal' {A : ∀ c, Matrix (m c) (n c) ℚ}
    (hA : ∀ c, (A c).ColumnsCondition) : (Matrix.blockDiagonal' A).ColumnsCondition := by
  refine columnsCondition_of_forall_submatrix_sigma fun c ↦
    (columnsCondition_submatrix_left_iff _ (f := Sigma.mk c) ?_).1 ?_
  · rintro ⟨c', i⟩ hi
    have hc : c' ≠ c := fun h ↦ hi (by subst h; exact ⟨i, rfl⟩)
    exact funext fun j ↦ blockDiagonal'_apply_ne A i j hc
  · convert hA c using 1
    ext i j
    exact blockDiagonal'_apply_eq A c i j

/-- **Rado's consistency theorem**: a block diagonal matrix of partition regular matrices is
partition regular. -/
theorem IsPartitionRegular.blockDiagonal' {A : ∀ c, Matrix (m c) (n c) ℚ}
    (hA : ∀ c, (A c).IsPartitionRegular) : (Matrix.blockDiagonal' A).IsPartitionRegular := by
  simp only [isPartitionRegular_iff_columnsCondition] at hA ⊢
  exact .blockDiagonal' hA

/-- A block diagonal matrix is partition regular exactly when each of its blocks is. -/
theorem isPartitionRegular_blockDiagonal'_iff {A : ∀ c, Matrix (m c) (n c) ℚ} :
    (blockDiagonal' A).IsPartitionRegular ↔ ∀ c, (A c).IsPartitionRegular :=
  ⟨fun h c ↦ h.of_comp (Sigma.mk c) fun x hx ↦ funext fun i ↦
    (blockDiagonal'_mulVec_apply A x c i).symm.trans (congrFun hx ⟨c, i⟩), .blockDiagonal'⟩

/-! ### One colour class for all systems -/

/-- **One colour class solves every partition regular system**: for every colouring with finitely
many colours there is a colour `c` such that every partition regular system has a positive solution
all of whose entries have colour `c`. -/
theorem exists_color_forall_isPartitionRegular {C : Type*} [Finite C] (χ : ℕ → C) :
    ∃ c : C, ∀ (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℚ), A.IsPartitionRegular →
      ∃ x : Fin n → ℕ, (∀ i, 0 < x i) ∧ A *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧ ∀ i, χ (x i) = c := by
  classical
  have := Fintype.ofFinite C
  -- Otherwise each colour `c` has a system `A c` without a solution of colour `c`. Combine them.
  by_contra! h
  choose k n A hA hno using h
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  obtain ⟨x, hx, hAx, hχ⟩ := isPartitionRegular_iff.1 (.blockDiagonal' hA) r (e ∘ χ)
  have hbad (c : C) : ∃ i, χ (x ⟨c, i⟩) ≠ c := hno c _ (fun _ ↦ hx _) <| funext fun i ↦
    (blockDiagonal'_mulVec_apply A (fun k ↦ (x k : ℚ)) c i).symm.trans (congrFun hAx ⟨c, i⟩)
  -- The solution has some entry; its colour `c` is the colour of all entries.
  obtain ⟨i₀, -⟩ := hbad (χ 0)
  obtain ⟨i, hi⟩ := hbad (χ (x ⟨χ 0, i₀⟩))
  exact hi (e.injective (hχ _ _))

/-- Check: `x + y = z` together with `2 u = v` in disjoint variables is not partition regular,
because `2 u = v` is not. -/
theorem not_isPartitionRegular_fromBlocks_schur_two_neg_one :
    ¬ (fromBlocks (!![1, 1, -1] : Matrix (Fin 1) (Fin 3) ℚ) 0 0
      (!![2, -1] : Matrix (Fin 1) (Fin 2) ℚ)).IsPartitionRegular :=
  fun h ↦ not_isPartitionRegular_two_neg_one (isPartitionRegular_fromBlocks_iff.1 h).2

end Matrix

namespace TauCeti

/-- Check: colour `2` and `3` with `1` and every other number with `0`. Then `x + y = z` has a
positive solution in colour `c` exactly when `c = 0`, so `0` is the only colour that
`Matrix.exists_color_forall_isPartitionRegular` can produce. -/
theorem exists_schur_color_iff (c : Fin 2) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y = z ∧
      ∀ w ∈ ({x, y, z} : Finset ℕ), (if w = 2 ∨ w = 3 then 1 else 0 : Fin 2) = c) ↔ c = 0 := by
  constructor
  · rintro ⟨x, y, z, -, -, -, hxyz, h⟩
    by_contra hc
    have hw (w : ℕ) (hw : w ∈ ({x, y, z} : Finset ℕ)) : w = 2 ∨ w = 3 := by
      by_contra hw'
      exact hc (by simpa [hw'] using (h w hw).symm)
    have hx := hw x (by simp)
    have hy := hw y (by simp)
    have hz := hw z (by simp)
    omega
  · rintro rfl
    exact ⟨4, 4, 8, by decide⟩

end TauCeti
