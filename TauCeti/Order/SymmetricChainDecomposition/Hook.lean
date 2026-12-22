/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SymmetricChainDecomposition.Basic
public import TauCeti.Order.Grade

import TauCeti.Order.Chain.Basic

/-!
# The hook decomposition of a graded order times a chain

Let `P` be a symmetric chain decomposition of total rank `R` of a finite `ℕ`-graded order `α`, and
let `k : ℕ`. Each part of `P` is a saturated chain `c₀ ⋖ c₁ ⋖ ⋯ ⋖ c_m`, and the grid
`{c₀, …, c_m} × {0, …, k}` inside `α × Fin (k + 1)` is cut into the *hooks*
`H_j = {(c₀, j), (c₁, j), …, (c_{m-j}, j), (c_{m-j}, j + 1), …, (c_{m-j}, k)}` for
`0 ≤ j ≤ min m k`: the hook `H_j` first runs along the chain at height `j`, then up the second
factor. The hooks are saturated chains, and since the chain is symmetric about `R` in `α`, each
hook is symmetric about `R + k` in `α × Fin (k + 1)`, graded by the sum of the grades.

The hook through `(c_p, a)` is `H_j` for `j = min a (m - p)`: the point lies on the horizontal arm
of `H_a` when `a ≤ m - p`, and on the vertical arm of `H_{m-p}` otherwise. Since `m - p` is the
largest grade in the part of `c_p` minus the grade of `c_p`, the hooks are the classes of the
points with the same part and the same such index, which is how `Finpartition.hookDecomposition`
is defined.

Applied coordinate by coordinate, this is the inductive step of the de Bruijn–Tengbergen–Kruyswijk
decomposition of a finite product of chains.

## Main definitions

* `Finpartition.hookIndex`: the index `j` of the hook through a point of `α × Fin (k + 1)`.
* `Finpartition.hookDecomposition`: the partition of `α × Fin (k + 1)` into hooks.

## Main results

* `Finpartition.mem_part_hookDecomposition`: two points lie in a common hook exactly when their
  first coordinates lie in a common part and their hook indices agree.
* `Finpartition.mem_part_hookDecomposition_of_image_grade`: membership in a hook in terms of
  the grade interval of its original part.
* `Finpartition.image_grade_part_hookDecomposition`: the grade interval of each hook.
* `Finpartition.IsSymmetricChainDecomposition.hookDecomposition`: the hooks form a symmetric
  chain decomposition of `α × Fin (k + 1)` of total rank `R + k`.

## References

* N. G. de Bruijn, C. van Ebbenhorst Tengbergen, D. Kruyswijk, *On the set of divisors of a
  number*, Nieuw Arch. Wiskunde (2) 23 (1951), 191–193.
* I. Anderson, *Combinatorics of Finite Sets*, Oxford University Press, 1987, Chapter 3.
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [PartialOrder α] [GradeOrder ℕ α] [Fintype α] [DecidableEq α]
  (P : Finpartition (univ : Finset α)) {k : ℕ}

/-- The index of the hook through `(x, a)`: the minimum of `a` and of the number of steps from `x`
up to the largest grade in the part of `P` containing `x`. -/
def hookIndex (p : α × Fin (k + 1)) : ℕ :=
  min (p.2 : ℕ) ((P.part p.1).sup (grade ℕ) - grade ℕ p.1)

/-- The hook index of `(x, a)` is `min a (h - grade ℕ x)`, where `h` is the largest grade in the
part of `P` containing `x`. -/
theorem hookIndex_apply (x : α) (a : Fin (k + 1)) :
    P.hookIndex (x, a) = min (a : ℕ) ((P.part x).sup (grade ℕ) - grade ℕ x) :=
  (rfl)

variable (k) in
/-- The *hook decomposition* of `α × Fin (k + 1)` determined by a partition `P` of `α`: two points
lie in a common part when their first coordinates lie in a common part of `P` and their hook
indices agree. When `P` is a symmetric chain decomposition, its parts are the hooks
`{(c₀, j), …, (c_{m-j}, j), (c_{m-j}, j + 1), …, (c_{m-j}, k)}` of the parts `c₀ ⋖ ⋯ ⋖ c_m`
of `P`. -/
def hookDecomposition : Finpartition (univ : Finset (α × Fin (k + 1))) :=
  (⊥ : Finpartition (univ.image fun p : α × Fin (k + 1) ↦ (P.part p.1, P.hookIndex p))).comap
    fun p ↦ (P.part p.1, P.hookIndex p)

/-- Two points lie in a common part of the hook decomposition exactly when their first
coordinates lie in a common part of `P` and their hook indices agree. -/
@[simp] theorem mem_part_hookDecomposition {p q : α × Fin (k + 1)} :
    q ∈ (P.hookDecomposition k).part p ↔
      P.part q.1 = P.part p.1 ∧ P.hookIndex q = P.hookIndex p := by
  rw [hookDecomposition, mem_part_comap (mem_univ _), part_bot (mem_image_of_mem _ (mem_univ _))]
  simp

variable {P} {R : ℕ} {x : α} {r : ℕ}

/-- If the grades of the part of `x` fill the interval `[r, R - r]`, then the largest of them is
`R - r`. -/
private theorem sup_grade_part_eq (hr : (P.part x).image (grade ℕ) = Icc r (R - r)) :
    (P.part x).sup (grade ℕ) = R - r := by
  obtain ⟨hsurj, hgrade⟩ := image_eq_iff_surjOn_mapsTo.1 hr
  refine le_antisymm (Finset.sup_le fun y hy ↦ (mem_Icc.1 (hgrade hy)).2) ?_
  have := mem_Icc.1 (hgrade (P.mem_part_self.2 (mem_univ x)))
  obtain ⟨y, hy, hyR⟩ := hsurj (right_mem_Icc.2 (by omega))
  exact hyR ▸ le_sup hy

/-- If the grades of the part of `x` fill the interval `[r, R - r]`, then the hook through
`(x, a)` consists of the points `(y, b)` with `y` in the part of `x` and
`min b (R - r - grade ℕ y) = min a (R - r - grade ℕ x)`. -/
theorem mem_part_hookDecomposition_of_image_grade
    (hr : (P.part x).image (grade ℕ) = Icc r (R - r)) (a : Fin (k + 1))
    (q : α × Fin (k + 1)) : q ∈ (P.hookDecomposition k).part (x, a) ↔
      q.1 ∈ P.part x ∧ min (q.2 : ℕ) (R - r - grade ℕ q.1) = min (a : ℕ) (R - r - grade ℕ x) := by
  have hc : P.part x ∈ P.parts := P.part_mem.2 (mem_univ x)
  rw [mem_part_hookDecomposition, P.part_eq_iff_mem hc, hookIndex, hookIndex]
  refine and_congr_right fun hq ↦ ?_
  rw [P.part_eq_of_mem hc hq, sup_grade_part_eq hr]

/-- If the part of `x` is a chain whose grades fill the interval `[r, R - r]`, then the hook
through `(x, a)` is a chain. -/
private theorem isChain_part_hookDecomposition (hch : IsChain (· ≤ ·) (P.part x : Set α))
    (hr : (P.part x).image (grade ℕ) = Icc r (R - r)) (a : Fin (k + 1)) :
    IsChain (· ≤ ·) ((P.hookDecomposition k).part (x, a) : Set (α × Fin (k + 1))) := by
  have hmem := mem_part_hookDecomposition_of_image_grade hr a
  have hgrade := (image_eq_iff_surjOn_mapsTo.1 hr).2
  -- Two points of the hook are ordered as their grades are.
  have key (q₁) (h₁ : q₁ ∈ (P.hookDecomposition k).part (x, a)) (q₂)
      (h₂ : q₂ ∈ (P.hookDecomposition k).part (x, a)) (h : grade ℕ q₁ ≤ grade ℕ q₂) :
      q₁ ≤ q₂ := by
    obtain ⟨hq₁, hj₁⟩ := (hmem q₁).1 h₁
    obtain ⟨hq₂, hj₂⟩ := (hmem q₂).1 h₂
    have := mem_Icc.1 (hgrade hq₁)
    have := mem_Icc.1 (hgrade hq₂)
    rw [Prod.grade_eq_add, Prod.grade_eq_add, Fin.grade_eq_val, Fin.grade_eq_val] at h
    refine Prod.le_def.2 ⟨(hch.le_iff_le_of_strictMonoOn
      ((grade_strictMono (𝕆 := ℕ)).strictMonoOn _) hq₁ hq₂).2 (by omega),
      Fin.le_iff_val_le_val.2 (by omega)⟩
  intro q₁ h₁ q₂ h₂ _
  rcases le_total (grade ℕ q₁) (grade ℕ q₂) with h | h
  · exact Or.inl (key q₁ h₁ q₂ h₂ h)
  · exact Or.inr (key q₂ h₂ q₁ h₁ h)

/-- If the grades of the part of `x` fill the interval `[r, R - r]`, then the grades of the hook
`H_j` through `(x, a)` fill the interval `[r + j, R + k - (r + j)]`. -/
theorem image_grade_part_hookDecomposition
    (hr : (P.part x).image (grade ℕ) = Icc r (R - r)) (a : Fin (k + 1)) :
    ((P.hookDecomposition k).part (x, a)).image (grade ℕ) =
      Icc (r + P.hookIndex (x, a)) (R + k - (r + P.hookIndex (x, a))) := by
  have hmem := mem_part_hookDecomposition_of_image_grade hr a
  obtain ⟨hsurj, hgrade⟩ := image_eq_iff_surjOn_mapsTo.1 hr
  have hx := mem_Icc.1 (hgrade (P.mem_part_self.2 (mem_univ x)))
  have hak : (a : ℕ) ≤ k := Fin.is_le a
  -- The hook index is `j = min a (R - r - grade ℕ x)`.
  have hj : P.hookIndex (x, a) = min (a : ℕ) (R - r - grade ℕ x) := by
    rw [hookIndex_apply, sup_grade_part_eq hr]
  rw [hj]
  ext v
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨⟨y, b⟩, hq, rfl⟩
    obtain ⟨hy, hjy⟩ := (hmem (y, b)).1 hq
    have : r ≤ grade ℕ y ∧ grade ℕ y ≤ R - r := mem_Icc.1 (hgrade hy)
    have hbk : (b : ℕ) ≤ k := Fin.is_le b
    simp only [Prod.grade_eq_add, Fin.grade_eq_val] at hjy ⊢
    omega
  · -- A grade `v` up to `R - r` is taken on the horizontal arm, a larger one on the vertical arm.
    rintro ⟨hv₁, hv₂⟩
    set j := min (a : ℕ) (R - r - grade ℕ x)
    by_cases hvT : v ≤ R - r
    · obtain ⟨y, hy, hyv⟩ := hsurj (mem_Icc.2 (by omega) : v - j ∈ Icc r (R - r))
      refine ⟨(y, ⟨j, by omega⟩), (hmem _).2 ⟨hy, by simp only; omega⟩, ?_⟩
      simp only [Prod.grade_eq_add, Fin.grade_eq_val]
      omega
    · obtain ⟨y, hy, hyv⟩ := hsurj (mem_Icc.2 (by omega) : R - r - j ∈ Icc r (R - r))
      refine ⟨(y, ⟨v - (R - r) + j, by omega⟩), (hmem _).2 ⟨hy, by simp only; omega⟩, ?_⟩
      simp only [Prod.grade_eq_add, Fin.grade_eq_val]
      omega

/-- **The hook decomposition.** If `P` is a symmetric chain decomposition of `α` of total rank
`R`, then the hooks form a symmetric chain decomposition of `α × Fin (k + 1)` of total rank
`R + k`. -/
theorem IsSymmetricChainDecomposition.hookDecomposition (hP : P.IsSymmetricChainDecomposition R)
    (k : ℕ) : (P.hookDecomposition k).IsSymmetricChainDecomposition (R + k) := by
  rw [isSymmetricChainDecomposition_iff]
  intro c hc
  obtain ⟨⟨x, a⟩, hp⟩ := (P.hookDecomposition k).nonempty_of_mem_parts hc
  rw [← (P.hookDecomposition k).part_eq_of_mem hc hp]
  obtain ⟨hch, r, hr⟩ :=
    isSymmetricChainDecomposition_iff.1 hP _ (P.part_mem.2 (mem_univ x))
  exact ⟨isChain_part_hookDecomposition hch hr a, _, image_grade_part_hookDecomposition hr a⟩

/-- The hook through a point has `k` more elements than its original part, less two for each
step of its hook index. -/
theorem IsSymmetricChainDecomposition.card_part_hookDecomposition
    (hP : P.IsSymmetricChainDecomposition R) (a : Fin (k + 1)) :
    #((P.hookDecomposition k).part (x, a)) + 2 * P.hookIndex (x, a) = #(P.part x) + k := by
  have hc := P.part_mem.2 (mem_univ x)
  obtain ⟨z, hz⟩ := hP.exists_isLeast hc
  have hr := hP.image_grade hc hz
  have himage := image_grade_part_hookDecomposition hr a
  have hinj := (hP.hookDecomposition k).injOn_grade
    ((P.hookDecomposition k).part_mem.2 (mem_univ (x, a)))
  have hcard := card_image_of_injOn hinj
  rw [himage, Nat.card_Icc] at hcard
  have hx := (hP.exists_mem_grade_eq_iff hc hz).1
    ⟨x, P.mem_part_self.2 (mem_univ x), rfl⟩
  have hj : P.hookIndex (x, a) = min (a : ℕ) (R - grade ℕ z - grade ℕ x) := by
    rw [hookIndex_apply, sup_grade_part_eq hr]
  rw [hP.card_of_mem_parts hc hz]
  have := Fin.is_le a
  omega

end Finpartition
