/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Swap
public import TauCeti.Algebra.Order.BigOperators.Majorization.RobinHood

import TauCeti.Data.Fintype.Sort
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Majorization through T-transforms

A *T-transform* is a matrix `a • 1 + b • Matrix.swap R i j` with `a, b ≥ 0` and `a + b = 1`: a
convex combination of the identity and a transposition matrix. It is doubly stochastic, and it acts
on a vector `x` by a Robin Hood transfer: it moves `b * (x i - x j)` from the coordinate `i` to the
coordinate `j`. T-transforms are the elementary steps of majorization: `x ≺ y` exactly when `x` is
obtained from `y` by finitely many of them. This file proves this over every linearly ordered field,
with bounds on the number of steps for vectors indexed by a finite type with `n` elements.

* If `x` and `y` are similarly ordered (`Monovary x y`; for instance, both are decreasing), then
  `n - 1` T-transforms suffice.
* In general, `n - 1` T-transforms suffice after a rearrangement of the coordinates of `y`.
* A rearrangement is itself a product of at most `n - 1` transpositions, which are T-transforms, so
  `2 * (n - 1)` T-transforms always suffice.

The bound `n - 1` can fail for vectors that are not similarly ordered. For instance
`(1, 7, 7, 1) ≺ (3, 2, 0, 11)`, but no product of at most three T-transforms carries the second
vector to the first.

The matrix notion `Matrix.IsTTransform` differs from `TauCeti.IsTTransform`, which relates two
vectors and allows an arbitrary permutation of the coordinates after the transfer.

## Main definitions

* `Matrix.IsTTransform`: a matrix is a T-transform.

## Main results

* `Matrix.IsTTransform.mem_doublyStochastic`: T-transforms are doubly stochastic.
* `Matrix.IsTTransform.exists_mulVec_eq_robinHood`,
  `Matrix.exists_isTTransform_mulVec_eq_robinHood`: T-transforms act on vectors by Robin Hood
  transfers, and over a linearly ordered field every transfer arises in this way.
* `TauCeti.Majorizes.exists_list_isTTransform_of_monovary`: for similarly ordered `x ≺ y`, the
  number of T-transforms is less than the number of coordinates at which `x` and `y` differ (none
  when `x = y`).
* `TauCeti.majorizes_iff_exists_list_isTTransform_of_monovary`: `x ≺ y` through at most `n - 1`
  T-transforms, for similarly ordered vectors.
* `TauCeti.majorizes_iff_exists_perm_list_isTTransform`: `x ≺ y` through a rearrangement and at most
  `n - 1` T-transforms.
* `TauCeti.majorizes_iff_exists_list_isTTransform`: `x ≺ y` through at most `2 * (n - 1)`
  T-transforms.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press
  (1952), Theorem 46 (p. 49).
* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), 2.B.1 (p. 32) and 2.B.1.a (p. 33).
-/

public section

open Finset Matrix

/-! ### T-transform matrices -/

namespace Matrix

variable {ι R : Type*} [DecidableEq ι]

section Semiring

variable [Semiring R] [PartialOrder R]

/-- A matrix is a *T-transform* if it is a convex combination of the identity and the transposition
matrix `Matrix.swap R i j` of two coordinates `i` and `j`. -/
def IsTTransform (T : Matrix ι ι R) : Prop :=
  ∃ i j, T ∈ segment R 1 (swap R i j)

/-- The defining formula of `Matrix.IsTTransform`. -/
theorem isTTransform_iff {T : Matrix ι ι R} :
    T.IsTTransform ↔ ∃ i j, ∃ a b : R, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • 1 + b • swap R i j = T :=
  Iff.rfl

/-- A transposition matrix is a T-transform. -/
@[simp]
theorem isTTransform_swap [ZeroLEOneClass R] (i j : ι) : (swap R i j).IsTTransform :=
  ⟨i, j, right_mem_segment R _ _⟩

/-- The identity matrix is a T-transform. -/
@[simp]
theorem isTTransform_one [ZeroLEOneClass R] [Nonempty ι] : (1 : Matrix ι ι R).IsTTransform :=
  let ⟨i⟩ := ‹Nonempty ι›
  ⟨i, i, left_mem_segment R _ _⟩

/-- A T-transform is doubly stochastic. -/
theorem IsTTransform.mem_doublyStochastic [Fintype ι] [IsOrderedRing R] {T : Matrix ι ι R}
    (hT : T.IsTTransform) : T ∈ doublyStochastic R ι := by
  obtain ⟨i, j, hT⟩ := hT
  exact convex_doublyStochastic.segment_subset (one_mem _) permMatrix_mem_doublyStochastic hT

end Semiring

/-- The matrix `a • 1 + b • Matrix.swap R i j` with `a + b = 1` acts on `x` by a Robin Hood
transfer: it moves the fraction `b` of the difference `x i - x j` from the coordinate `i` to the
coordinate `j`. -/
theorem smul_one_add_smul_swap_mulVec [Ring R] [Fintype ι] {a b : R} (hab : a + b = 1)
    (i j : ι) (x : ι → R) :
    (a • 1 + b • swap R i j) *ᵥ x = TauCeti.robinHood x i j (b * (x i - x j)) := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, swap_mulVec,
    TauCeti.smul_add_smul_comp_swap hab, smul_eq_mul]

/-- A T-transform acts on every vector `x` by a Robin Hood transfer from a coordinate to one with no
larger value. The coordinates and the amount depend on `x`. -/
theorem IsTTransform.exists_mulVec_eq_robinHood [Ring R] [LinearOrder R] [IsOrderedRing R]
    [Fintype ι] {T : Matrix ι ι R} (hT : T.IsTTransform) (x : ι → R) :
    ∃ i j δ, 0 ≤ δ ∧ δ ≤ x i - x j ∧ T *ᵥ x = TauCeti.robinHood x i j δ := by
  obtain ⟨i, j, a, b, ha, hb, hab, rfl⟩ := isTTransform_iff.1 hT
  have hb1 : b ≤ 1 := hab ▸ le_add_of_nonneg_left ha
  rcases le_total (x j) (x i) with h | h
  · exact ⟨i, j, _, mul_nonneg hb (sub_nonneg.2 h), mul_le_of_le_one_left (sub_nonneg.2 h) hb1,
      smul_one_add_smul_swap_mulVec hab i j x⟩
  · exact ⟨j, i, _, mul_nonneg hb (sub_nonneg.2 h), mul_le_of_le_one_left (sub_nonneg.2 h) hb1,
      swap_comm (R := R) i j ▸ smul_one_add_smul_swap_mulVec hab j i x⟩

/-- Over a linearly ordered field, every Robin Hood transfer of `x` from a coordinate to one with no
larger value is the action of a T-transform. -/
theorem exists_isTTransform_mulVec_eq_robinHood [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype ι] {x : ι → R} {i j : ι} {δ : R} (hδ : 0 ≤ δ) (hδ' : δ ≤ x i - x j) :
    ∃ T : Matrix ι ι R, T.IsTTransform ∧ T *ᵥ x = TauCeti.robinHood x i j δ := by
  have hd : 0 ≤ x i - x j := hδ.trans hδ'
  have hab : 1 - δ / (x i - x j) + δ / (x i - x j) = 1 := sub_add_cancel _ _
  refine ⟨_, ⟨i, j, _, _, sub_nonneg.2 (div_le_one_of_le₀ hδ' hd), div_nonneg hδ hd, hab, rfl⟩, ?_⟩
  rw [smul_one_add_smul_swap_mulVec hab, div_mul_cancel_of_imp fun h ↦ hδ.antisymm' (h ▸ hδ')]

end Matrix

/-! ### Majorization -/

namespace TauCeti

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- A product of T-transforms carries `y` to a vector majorized by `y`. -/
theorem majorizes_list_prod_mulVec_of_isTTransform [Ring K] [LinearOrder K] [IsOrderedRing K]
    {L : List (Matrix ι ι K)} (hL : ∀ T ∈ L, T.IsTTransform) (y : ι → K) :
    Majorizes (L.prod *ᵥ y) y := by
  induction L with
  | nil => simp
  | cons T L ih =>
    obtain ⟨hT, hL⟩ := List.forall_mem_cons.1 hL
    obtain ⟨i, j, δ, hδ, hδ', h⟩ := hT.exists_mulVec_eq_robinHood (L.prod *ᵥ y)
    rw [List.prod_cons, ← mulVec_mulVec, h]
    exact (majorizes_robinHood hδ hδ').trans (ih hL)

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Majorization of similarly ordered vectors through T-transforms.** If `x ≺ y` and `x` and `y`
are similarly ordered, then `x` is obtained from `y` by successive T-transforms, fewer than the
number of coordinates at which `x` and `y` differ (none when `x = y`). -/
theorem Majorizes.exists_list_isTTransform_of_monovary {x y : ι → K} (h : Majorizes x y)
    (hxy : Monovary x y) :
    ∃ L : List (Matrix ι ι K), L.length ≤ #{i | x i ≠ y i} - 1 ∧ (∀ T ∈ L, T.IsTTransform) ∧
      x = L.prod *ᵥ y := by
  obtain ⟨m, hm, L, rfl, hL, hx⟩ := h.exists_mem_of_monovary
    (K := fun m ↦ {z | ∃ L : List (Matrix ι ι K), L.length = m ∧ (∀ T ∈ L, T.IsTTransform) ∧
      z = L.prod *ᵥ y})
    (by
      rintro m _ ⟨L, rfl, hL, rfl⟩ i j δ hδ hδ'
      obtain ⟨T, hT, hTy⟩ := exists_isTTransform_mulVec_eq_robinHood hδ hδ'
      exact ⟨T :: L, by simp, List.forall_mem_cons.2 ⟨hT, hL⟩, by
        rw [List.prod_cons, ← mulVec_mulVec, hTy]⟩)
    hxy ⟨[], by simp⟩
  exact ⟨L, hm, hL, hx⟩

/-- **Majorization through T-transforms, for similarly ordered vectors.** If `x` and `y` are
similarly ordered, for instance both decreasing, then `x` is majorized by `y` exactly when `x` is
obtained from `y` by at most `card ι - 1` successive T-transforms. -/
theorem majorizes_iff_exists_list_isTTransform_of_monovary {x y : ι → K} (hxy : Monovary x y) :
    Majorizes x y ↔ ∃ L : List (Matrix ι ι K), L.length ≤ Fintype.card ι - 1 ∧
      (∀ T ∈ L, T.IsTTransform) ∧ x = L.prod *ᵥ y := by
  refine ⟨fun h ↦ ?_, fun ⟨L, _, hL, hx⟩ ↦ hx ▸ majorizes_list_prod_mulVec_of_isTTransform hL y⟩
  obtain ⟨L, hlen, hL⟩ := h.exists_list_isTTransform_of_monovary hxy
  exact ⟨L, hlen.trans (Nat.sub_le_sub_right (card_le_univ _) 1), hL⟩

/-- **Majorization through a rearrangement and T-transforms.** A vector `x` is majorized by `y`
exactly when `x` is obtained from a rearrangement of `y` by at most `card ι - 1` successive
T-transforms. -/
theorem majorizes_iff_exists_perm_list_isTTransform (x y : ι → K) :
    Majorizes x y ↔ ∃ (σ : Equiv.Perm ι) (L : List (Matrix ι ι K)),
      L.length ≤ Fintype.card ι - 1 ∧ (∀ T ∈ L, T.IsTTransform) ∧ x = L.prod *ᵥ (y ∘ σ) := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, L, _, hL, hx⟩ ↦
    (majorizes_comp_perm_right_iff σ).1 (hx ▸ majorizes_list_prod_mulVec_of_isTTransform hL _)⟩
  -- Rearrange `y` in the order of `x`, by listing the coordinates so that each is decreasing.
  obtain ⟨s, hs⟩ := Fintype.exists_equiv_fin_antitone_comp_symm x
  obtain ⟨t, ht⟩ := Fintype.exists_equiv_fin_antitone_comp_symm y
  have hxy : Monovary x (y ∘ s.trans t.symm) := by
    simpa [Function.comp_def] using (hs.monovary ht).comp_right s
  exact ⟨_, (majorizes_iff_exists_list_isTTransform_of_monovary hxy).1
    ((majorizes_comp_perm_right_iff _).2 h)⟩

/-- **Majorization through T-transforms.** A vector `x` is majorized by `y` exactly when `x` is
obtained from `y` by at most `2 * (card ι - 1)` successive T-transforms. For similarly ordered
vectors `card ι - 1` of them suffice
(`TauCeti.majorizes_iff_exists_list_isTTransform_of_monovary`), but not in general. -/
theorem majorizes_iff_exists_list_isTTransform (x y : ι → K) :
    Majorizes x y ↔ ∃ L : List (Matrix ι ι K), L.length ≤ 2 * (Fintype.card ι - 1) ∧
      (∀ T ∈ L, T.IsTTransform) ∧ x = L.prod *ᵥ y := by
  refine ⟨fun h ↦ ?_, fun ⟨L, _, hL, hx⟩ ↦ hx ▸ majorizes_list_prod_mulVec_of_isTTransform hL y⟩
  obtain ⟨σ, L, hlen, hL, hx⟩ := (majorizes_iff_exists_perm_list_isTTransform x y).1 h
  obtain ⟨L', hlen', hL', hσ⟩ := σ.exists_list_swap_prod_eq_permMatrix (R := K)
  refine ⟨L ++ L', by rw [List.length_append]; omega, fun T hT ↦ ?_, by
    rw [hx, List.prod_append, ← mulVec_mulVec, hσ, permMatrix_mulVec]⟩
  rcases List.mem_append.1 hT with hT | hT
  · exact hL T hT
  · obtain ⟨i, j, -, rfl⟩ := hL' T hT
    exact isTTransform_swap i j

end TauCeti
