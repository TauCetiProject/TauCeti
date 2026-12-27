/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Geometry.RealAlgebraic.Stack.Band
import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Existence

/-!
# The cells of a hyperbola, and a staircase that is not definable

Two examples for the cell decomposition theorem. Coordinate `0` of `ℝ²` is the fibre coordinate and
coordinate `1` is the base coordinate.

* `TauCeti.OMinimalStructure.exists_isCellDecomposition_hyperbola`: the hyperbola `x₁ x₀ = 1` is a
  union of cells of a decomposition of `ℝ²` with seven cells. The decomposition lies over
  `(-∞, 0)`, `{0}` and `(0, ∞)`. Over each half-line there are three cells, namely the branch of the
  hyperbola and the bands below and above it, and over `{0}` there is one, the whole line.
* `TauCeti.OMinimalStructure.not_definable_staircase`: the set of pairs `(m, n)` of natural numbers
  with `m ≤ n` is definable in no o-minimal structure on `ℝ`. Each of its fibres over the second
  coordinate is finite, but the fibre over `n` has `n + 1` points, and there is no uniform bound.
-/

public section

open Function Set

namespace TauCeti.OMinimalStructure

variable (S : OMinimalStructure ℝ)

/-- The set of pairs of natural numbers `(m, n)` with `m ≤ n` is definable in no o-minimal structure
on `ℝ`, although its fibre over each value of the second coordinate is finite. -/
theorem not_definable_staircase :
    ¬ S.Definable 2 {x | ∃ m n : ℕ, m ≤ n ∧ x 0 = m ∧ x 1 = n} := by
  intro hS
  obtain ⟨N, hN⟩ := S.exists_ncard_le hS
  have hfiber : {t : ℝ | (Fin.cons t fun _ ↦ (N : ℝ) : Fin 2 → ℝ) ∈
      {x : Fin 2 → ℝ | ∃ m n : ℕ, m ≤ n ∧ x 0 = m ∧ x 1 = n}} = (↑) '' Iic N := by
    ext t
    simp [Fin.cons_one, eq_comm]
  have h := hN fun _ ↦ (N : ℝ)
  rw [hfiber, ncard_image_of_injective _ Nat.cast_injective] at h
  simp at h

/-- The two open half-lines and the origin form a cell decomposition of the line. -/
private theorem isCellDecomposition_sign :
    S.IsCellDecomposition 1 {{x | x 0 < 0}, {x | x 0 = 0}, {x | 0 < x 0}} := by
  -- These are the cells of the stack over the point `ℝ⁰` with the single value `0`.
  have h : S.IsCellDecomposition 0 {univ} := .zero
  convert h.biUnion_stackCells (k := fun _ ↦ 1) (θ := fun _ _ _ ↦ (0 : ℝ)) (fun C hC ↦
    ⟨fun _ ↦ definableFunOn_const (h.definable hC) 0, fun _ ↦ continuousOn_const,
      fun _ _ ↦ Subsingleton.strictMono _⟩) using 1
  have h₀ :=
    image_cylinder_sectionSet_domRestrict (univ : Set (Fin 0 → ℝ)) (fun (_ : Fin 1) _ ↦ 0) 0
  have h₁ := image_cylinder_sectorSet_domRestrict_zero (univ : Set (Fin 0 → ℝ)) fun _ ↦ 0
  have h₂ := image_cylinder_sectorSet_domRestrict_one (univ : Set (Fin 0 → ℝ)) fun _ ↦ 0
  simp only [mem_univ, true_and] at h₀ h₁ h₂
  rw [biUnion_singleton]
  ext E
  simp only [mem_insert_iff, mem_singleton_iff, mem_stackCells, Nat.reduceAdd, Fin.exists_fin_one,
    Fin.exists_fin_two, h₀, h₁, h₂]
  grind

/-- The base coordinate of a point of `ℝ²` is coordinate `0` of its tail. -/
private theorem tail_apply_zero (y : Fin 2 → ℝ) : Fin.tail y 0 = y 1 := by
  simp [Fin.tail_def]

variable (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
include hmul

/-- At most one copy of the function `x ↦ x⁻¹`, and none if `0` lies in the base, is a definable
stack. -/
private theorem isDefinableStack_inv {C : Set (Fin 1 → ℝ)} {k : ℕ} (hC : S.Definable 1 C)
    (hk : k ≤ 1) (hk₀ : 0 < k → ∀ x ∈ C, x 0 ≠ 0) :
    S.IsDefinableStack C fun (_ : Fin k) x ↦ (x 0)⁻¹ := by
  have := Fin.subsingleton_iff_le_one.2 hk
  refine ⟨fun i ↦ definableFunOn_iff_tail.2 ?_, fun i ↦
    ContinuousOn.inv₀ (by fun_prop) (hk₀ i.pos), fun x _ ↦ Subsingleton.strictMono _⟩
  have hC₂ : S.Definable 2 {y | Fin.tail y ∈ C} := hC.setOf_tail_mem
  have h := ((definableFunOn_apply hC₂ 0).mul hmul (definableFunOn_apply hC₂ 1))
    |>.definable_inter_preimage (B := {1}) (by simp)
  convert h using 1
  ext y
  refine and_congr_right fun hy ↦ ?_
  have hy₁ : y 1 ≠ 0 := by simpa only [tail_apply_zero] using hk₀ i.pos _ hy
  simp [tail_apply_zero, mul_eq_one_iff_eq_inv₀ hy₁]

omit hmul in
/-- Over a base on which either `x ≠ 0` everywhere and the stack is `x ↦ x⁻¹`, or `x = 0` everywhere
and the stack is empty, each cell lies in the hyperbola or is disjoint from it. -/
private theorem subset_or_disjoint_hyperbola {C : Set (Fin 1 → ℝ)} {k : ℕ}
    (hk : 0 < k → ∀ x ∈ C, x 0 ≠ 0) (hk₀ : k = 0 → ∀ x ∈ C, x 0 = 0) {E : Set (Fin 2 → ℝ)}
    (hE : E ∈ stackCells C fun (_ : Fin k) ↦ C.domRestrict fun x ↦ (x 0)⁻¹) :
    E ⊆ {x | x 1 * x 0 = 1} ∨ Disjoint E {x | x 1 * x 0 = 1} := by
  rcases mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · refine .inl fun y hy ↦ ?_
    obtain ⟨hyC, hy⟩ := mem_image_cylinder.1 hy
    simp only [mem_sectionSet, domRestrict_apply, tail_apply_zero] at hy
    have hy₁ : y 1 ≠ 0 := by simpa only [tail_apply_zero] using hk i.pos _ hyC
    simp [← hy, hy₁]
  · refine .inr (disjoint_left.2 fun y hy hyH ↦ ?_)
    obtain ⟨hyC, hy⟩ := mem_image_cylinder.1 hy
    rw [mem_ofPred_eq, ← tail_apply_zero y] at hyH
    have hpos : 0 < k := Nat.pos_of_ne_zero fun h ↦ left_ne_zero_of_mul_eq_one hyH (hk₀ h _ hyC)
    exact disjoint_left.1 (disjoint_sectionSet_sectorSet _ ⟨0, hpos⟩ j)
      (by rw [mem_sectionSet, domRestrict_apply, inv_eq_of_mul_eq_one_right hyH]) hy

/-- In an o-minimal structure on `ℝ` with definable multiplication, the hyperbola `x₁ x₀ = 1` is a
union of cells of a decomposition of `ℝ²` with exactly seven cells, lying over the decomposition of
the line into the two open half-lines and the origin. -/
theorem exists_isCellDecomposition_hyperbola :
    ∃ 𝒟, S.IsCellDecomposition 2 𝒟 ∧
      image Fin.tail '' 𝒟 = {{x | x 0 < 0}, {x | x 0 = 0}, {x | 0 < x 0}} ∧
      (∀ E ∈ 𝒟, E ⊆ {x | x 1 * x 0 = 1} ∨ Disjoint E {x | x 1 * x 0 = 1}) ∧ 𝒟.ncard = 7 := by
  classical
  set 𝒟₀ : Set (Set (Fin 1 → ℝ)) := {{x | x 0 < 0}, {x | x 0 = 0}, {x | 0 < x 0}}
  have h₀ : S.IsCellDecomposition 1 𝒟₀ := isCellDecomposition_sign S
  -- Over a half-line take the graph of `x ↦ x⁻¹`, and over `{0}` the stack with no functions.
  let k (C : Set (Fin 1 → ℝ)) : ℕ := if C = {x | x 0 = 0} then 0 else 1
  have hk (C) (hC : C ∈ 𝒟₀) (hpos : 0 < k C) : ∀ x ∈ C, x 0 ≠ 0 := by
    have hCZ : C ≠ {x | x 0 = 0} := fun h ↦ by simp [k, h] at hpos
    rcases hC with rfl | rfl | rfl
    exacts [fun x hx ↦ ne_of_lt hx, absurd rfl hCZ, fun x hx ↦ ne_of_gt hx]
  have hθ (C) (hC : C ∈ 𝒟₀) := isDefinableStack_inv S hmul (h₀.definable hC)
    (show k C ≤ 1 by dsimp only [k]; split_ifs <;> simp) (hk C hC)
  have hmono (C) (hC : C ∈ 𝒟₀) (x : C) :
      StrictMono fun _ : Fin (k C) ↦ C.domRestrict (fun x ↦ (x 0)⁻¹) x :=
    (hθ C hC).strictMono x x.property
  refine ⟨_, h₀.biUnion_stackCells hθ, image_image_tail_iUnion_stackCells hmono, fun E hE ↦ ?_, ?_⟩
  · obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 hE
    refine subset_or_disjoint_hyperbola (hk C hC) (fun h x hx ↦ ?_) hE
    have hCZ : C = {x | x 0 = 0} := by simpa [k] using h
    exact hCZ.subset hx
  · -- The three stacks have `3`, `1` and `3` cells, and no cell lies in two of them.
    have hcard (C) (hC : C ∈ 𝒟₀) := (h₀.nonempty hC).ncard_stackCells (hmono C hC)
    have hNZ : {x : Fin 1 → ℝ | x 0 < 0} ≠ {x | x 0 = 0} := fun h ↦ by
      simpa using congr((fun _ ↦ -1) ∈ $h)
    have hNP : {x : Fin 1 → ℝ | x 0 < 0} ≠ {x | 0 < x 0} := fun h ↦ by
      simpa [(zero_lt_one' ℝ).not_gt] using congr((fun _ ↦ 1) ∈ $h)
    have hPZ : {x : Fin 1 → ℝ | 0 < x 0} ≠ {x | x 0 = 0} := fun h ↦ by
      simpa using congr((fun _ ↦ 1) ∈ $h)
    rw [Set.Finite.ncard_biUnion h₀.finite fun C _ ↦ finite_stackCells C _,
      finsum_mem_congr rfl hcard, finsum_mem_insert _ (by simp [hNZ, hNP]) (toFinite _),
      finsum_mem_pair hPZ.symm]
    · simp [k, hNZ, hPZ]
    · exact fun C hC C' hC' hne ↦ disjoint_left.2 fun E hE hE' ↦ hne <|
        (image_tail_of_mem_stackCells (hmono C hC) hE).symm.trans
          (image_tail_of_mem_stackCells (hmono C' hC') hE')

end TauCeti.OMinimalStructure
