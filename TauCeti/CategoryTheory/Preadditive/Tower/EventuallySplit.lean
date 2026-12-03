/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import TauCeti.CategoryTheory.Functor.InverseSystem
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim

/-!
# Towers whose transitions are eventually split epimorphisms

If the transitions `Fₙ₊₁ ⟶ Fₙ` of a tower in a preadditive category are split epimorphisms for all
`n ≥ N`, the product–difference map `1 - s` of `∏ₙ Fₙ` is a split epimorphism, so `lim¹ F = 0`.
This covers towers whose transitions are eventually isomorphisms. Given `y`, a preimage `x` is
`xₙ = Σ_{n ≤ j < N} yⱼ` (pushed to `Fₙ`) below `N`, and `x_N = 0`, `xₙ₊₁ = t (xₙ - yₙ)` from `N` on.

## Main declarations

* `CategoryTheory.Functor.isSplitEpi_towerDifference_of_le`: `1 - s` is a split epimorphism when
  the transitions from `N` on have sections.
* `CategoryTheory.Functor.isZero_towerLimOne_of_isSplitEpi_of_le`,
  `CategoryTheory.Functor.isZero_towerLimOne_of_isIso_of_le`: then `lim¹ F = 0`; in particular
  when the transitions are eventually isomorphisms.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits Opposite

universe v u

namespace Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] {F : ℕᵒᵖ ⥤ C}
  [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- Given sections `t n` of the transitions for `n ≥ N`, the part of a section of the
product–difference map above `N`: `0` up to `N`, and `(u n - πₙ) ≫ t n` from `N` on. -/
private def eventualComponent (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1)))) :
    ∀ n : ℕ, (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ F.obj (op n)
  | 0 => 0
  | n + 1 => if h : N ≤ n then (eventualComponent N t n - Pi.π _ n) ≫ t n h else 0

private lemma eventualComponent_eq_zero (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1)))) :
    ∀ n, n ≤ N → eventualComponent N t n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp [eventualComponent, show ¬N ≤ n by lia]

/-- The components of a section of the product–difference map. -/
private def splitComponentOfLE (N : ℕ) (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1))))
    (n : ℕ) : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ F.obj (op n) :=
  eventualComponent N t n +
    ∑ j ∈ Finset.Ico n N, if h : n ≤ j then Pi.π _ j ≫ F.map (homOfLE h).op else 0

/-- **Eventually split towers.** If every transition `Fₙ₊₁ ⟶ Fₙ` with `n ≥ N` has a section,
the product–difference map of the tower is a split epimorphism. -/
theorem isSplitEpi_towerDifference_of_le (N : ℕ)
    (t : ∀ n, N ≤ n → (F.obj (op n) ⟶ F.obj (op (n + 1))))
    (ht : ∀ n (h : N ≤ n), t n h ≫ F.map (homOfLE (Nat.le_add_right n 1)).op = 𝟙 _) :
    IsSplitEpi F.towerDifference := by
  refine ⟨⟨Pi.lift (splitComponentOfLE N t), Pi.hom_ext _ _ fun n ↦ ?_⟩⟩
  simp only [Category.assoc, towerDifference_π, Preadditive.comp_sub, Pi.lift_comp_π_assoc,
    Pi.lift_comp_π, Category.id_comp]
  unfold splitComponentOfLE
  rw [Preadditive.add_comp, Preadditive.sum_comp]
  rcases le_or_gt N n with hn | hn
  · rw [Finset.Ico_eq_empty_of_le hn, Finset.Ico_eq_empty_of_le (by lia)]
    simp only [eventualComponent, hn, ↓reduceDIte, Category.assoc, ht n hn, Category.comp_id,
      Finset.sum_empty, add_zero, Preadditive.sub_comp]
    abel
  · rw [eventualComponent_eq_zero N t n hn.le, eventualComponent_eq_zero N t (n + 1) hn,
      Finset.sum_eq_sum_Ico_succ_bot hn]
    simp only [le_refl, ↓reduceDIte, homOfLE_refl, op_id, F.map_id, Category.comp_id, zero_comp,
      zero_add]
    rw [add_sub_assoc, add_eq_left, sub_eq_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : n + 1 ≤ j := (Finset.mem_Ico.1 hj).1
    have hj'' : n ≤ j := by lia
    simp only [hj', hj'', ↓reduceDIte, Category.assoc,
      F.map_homOfLE_op_comp_map_homOfLE_op]

/-- If the transitions `Fₙ₊₁ ⟶ Fₙ` are split epimorphisms for all `n ≥ N`, then `lim¹ F = 0`. -/
theorem isZero_towerLimOne_of_isSplitEpi_of_le [HasCokernel F.towerDifference] (N : ℕ)
    (h : ∀ n, N ≤ n → IsSplitEpi (F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    IsZero F.towerLimOne := by
  have := isSplitEpi_towerDifference_of_le N
    (fun n hn ↦ have := h n hn; section_ (F.map (homOfLE (Nat.le_add_right n 1)).op))
    fun n hn ↦ by
      have := h n hn
      exact IsSplitEpi.id _
  exact isZero_cokernel_of_epi _

/-- If the transitions `Fₙ₊₁ ⟶ Fₙ` are isomorphisms for all `n ≥ N`, then `lim¹ F = 0`. -/
theorem isZero_towerLimOne_of_isIso_of_le [HasCokernel F.towerDifference] (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    IsZero F.towerLimOne :=
  isZero_towerLimOne_of_isSplitEpi_of_le N fun n hn ↦ have := h n hn; inferInstance

end Functor

end CategoryTheory
