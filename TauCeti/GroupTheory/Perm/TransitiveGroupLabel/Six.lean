/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Basic
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Cyclic
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.CycleTypes
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Order
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Parity

/-!
# Separation of the transitive groups of degree six

A subgroup of the symmetric group on six points carries at most one of the labels `6T1`, …, `6T16`.
The orders of the reference subgroups leave the pairs `6T1`, `6T2` (order `6`), `6T3`, `6T4`
(order `12`), `6T9`, `6T10` (order `36`) and the triple `6T6`, `6T7`, `6T8` (order `24`). The
groups `6T4`, `6T7` and `6T10` consist of even permutations and the others in these lists do not.
The group `6T1` is cyclic and `6T2`, the regular representation of `S₃`, is not. The groups `6T6`
and `6T8` are not conjugate because the first contains the transposition `(2 5)`, whereas in `6T8`
every odd element exchanges two of the pairs `{0, 3}`, `{1, 4}`, `{2, 5}`, so it is not a
transposition.

## Main results

* `TauCeti.not_isCyclic_referenceSubgroup_six_one`: `6T2` is not cyclic.
* `TauCeti.not_isSwap_of_mem_referenceSubgroup_six_seven`: `6T8` contains no transposition.
* `TauCeti.TransitiveGroupLabel.eq_of_six`: a subgroup of `S₆` carries at most one label.

## References

* G. Butler, J. McKay, *The transitive groups of degree up to eleven*, Comm. Algebra 11 (1983),
  863–911.
* J. H. Conway, A. Hulpke, J. McKay, *On transitive permutation groups*, LMS J. Comput. Math. 1
  (1998), 1–8.

## Tags

transitive group, conjugacy, label
-/

public section

namespace TauCeti

open Equiv Equiv.Perm

/-- The reference subgroup of `6T2` is not cyclic: its two generators `(0 2 4)(1 3 5)` and
`(0 3)(1 2)(4 5)` do not commute. -/
theorem not_isCyclic_referenceSubgroup_six_one :
    ¬ IsCyclic (referenceSubgroup 6 ⟨1, by simp⟩) := by
  rw [referenceSubgroup_six_one]
  intro h
  let H := Subgroup.closure
    {(c[0, 2, 4] * c[1, 3, 5] : Perm (Fin 6)), c[0, 3] * c[1, 2] * c[4, 5]}
  let a : H := ⟨c[0, 2, 4] * c[1, 3, 5], Subgroup.subset_closure (by simp)⟩
  let b : H := ⟨c[0, 3] * c[1, 2] * c[4, 5], Subgroup.subset_closure (by simp)⟩
  exact absurd (congrArg Subtype.val (mul_comm' a b)) (by decide)

/-- The index of the pair `{i, i + 3}` containing a point. -/
private def pairIndex : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]

/-- The group `6T8` permutes the pairs `{0, 3}`, `{1, 4}`, `{2, 5}`, and the permutation of the
pairs has the same sign as the permutation of the points. -/
private theorem exists_sign_eq_of_mem_referenceSubgroup_six_seven {σ : Perm (Fin 6)}
    (hσ : σ ∈ referenceSubgroup 6 ⟨7, by simp⟩) :
    ∃ π : Perm (Fin 3), sign π = sign σ ∧ ∀ i, pairIndex (σ i) = π (pairIndex i) := by
  rw [referenceSubgroup_six_seven] at hσ
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain rfl | rfl | rfl := hx
    exacts [⟨1, by decide, by decide⟩, ⟨c[0, 2, 1], by decide, by decide⟩,
      ⟨c[0, 1], by decide, by decide⟩]
  | one => exact ⟨1, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨π, hπ, hx⟩ := hx
    obtain ⟨ρ, hρ, hy⟩ := hy
    exact ⟨π * ρ, by simp [hπ, hρ], fun i ↦ by simp [hx, hy]⟩
  | inv x _ hx =>
    obtain ⟨π, hπ, hx⟩ := hx
    refine ⟨π⁻¹, by simp [hπ], fun i ↦ ?_⟩
    rw [Perm.eq_inv_iff_eq, ← hx, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

/-- The reference subgroup of `6T8` contains no transposition: its odd elements exchange two of the
pairs `{0, 3}`, `{1, 4}`, `{2, 5}`, so they move at least four points. The group `6T6`, of the same
order, contains the transposition `(2 5)`. -/
theorem not_isSwap_of_mem_referenceSubgroup_six_seven {σ : Perm (Fin 6)}
    (hσ : σ ∈ referenceSubgroup 6 ⟨7, by simp⟩) : ¬ σ.IsSwap := by
  rintro ⟨x, y, hxy, rfl⟩
  obtain ⟨π, hπ, h⟩ := exists_sign_eq_of_mem_referenceSubgroup_six_seven hσ
  rw [sign_swap hxy] at hπ
  have key : ∀ π : Perm (Fin 3), sign π = -1 → ∀ x y : Fin 6,
      ¬ ∀ i, pairIndex (swap x y i) = π (pairIndex i) := by decide +kernel
  exact key π hπ x y h

/-- A subgroup of `S₆` does not carry both labels `6T1` and `6T2`. -/
private theorem not_transitiveGroupLabel_six_zero_and_one {G : Subgroup (Perm (Fin 6))}
    (h₀ : TransitiveGroupLabel (n := 6) ⟨0, by simp⟩ G)
    (h₁ : TransitiveGroupLabel (n := 6) ⟨1, by simp⟩ G) : False :=
  not_isCyclic_referenceSubgroup_six_one
    (h₁.isCyclic_iff.1 (h₀.isCyclic_iff.2 (isCyclic_referenceSubgroup_index_zero _)))

/-- A subgroup of `S₆` does not carry both labels `6T6` and `6T8`. -/
private theorem not_transitiveGroupLabel_six_five_and_seven {G : Subgroup (Perm (Fin 6))}
    (h₅ : TransitiveGroupLabel (n := 6) ⟨5, by simp⟩ G)
    (h₇ : TransitiveGroupLabel (n := 6) ⟨7, by simp⟩ G) : False := by
  obtain ⟨σ, hσ, h⟩ : fullCycleType (c[2, 5] : Perm (Fin 6)) ∈
      fullCycleType '' (referenceSubgroup 6 ⟨7, by simp⟩ : Set (Perm (Fin 6))) := by
    rw [← h₇.image_fullCycleType_eq, h₅.image_fullCycleType_eq, referenceSubgroup_six_five]
    exact Set.mem_image_of_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
  refine not_isSwap_of_mem_referenceSubgroup_six_seven hσ ?_
  rw [isSwap_iff_cycleType, ← filter_fullCycleType_eq_cycleType, h,
    filter_fullCycleType_eq_cycleType, ← isSwap_iff_cycleType]
  exact ⟨2, 5, by decide, by decide⟩

/-- The orders of the sixteen reference subgroups of degree six. -/
private def order : Fin 16 → ℕ :=
  ![6, 6, 12, 12, 18, 24, 24, 24, 36, 36, 48, 60, 72, 120, 360, 720]

private theorem natCard_referenceSubgroup_six (j : TransitiveGroupIndex 6) :
    Nat.card (referenceSubgroup 6 j) = order (j.cast numTransitiveGroups_six) := by
  obtain ⟨a, ha⟩ := j
  rw [numTransitiveGroups_six] at ha
  interval_cases a
  exacts [natCard_referenceSubgroup_six_zero, natCard_referenceSubgroup_six_one,
    natCard_referenceSubgroup_six_two, natCard_referenceSubgroup_six_three,
    natCard_referenceSubgroup_six_four, natCard_referenceSubgroup_six_five,
    natCard_referenceSubgroup_six_six, natCard_referenceSubgroup_six_seven,
    natCard_referenceSubgroup_six_eight, natCard_referenceSubgroup_six_nine,
    natCard_referenceSubgroup_six_ten, natCard_referenceSubgroup_six_eleven,
    natCard_referenceSubgroup_six_twelve, natCard_referenceSubgroup_six_thirteen,
    natCard_referenceSubgroup_six_fourteen, natCard_referenceSubgroup_six_fifteen]

/-- Order and parity leave only the pairs `6T1`, `6T2` and `6T6`, `6T8`. -/
private theorem eq_or_of_order_eq_of_parity_eq (j k : TransitiveGroupIndex 6)
    (hcard : order (j.cast numTransitiveGroups_six) = order (k.cast numTransitiveGroups_six))
    (hsign : ((j : ℕ) = 3 ∨ (j : ℕ) = 6 ∨ (j : ℕ) = 9 ∨ (j : ℕ) = 11 ∨ (j : ℕ) = 14) ↔
      ((k : ℕ) = 3 ∨ (k : ℕ) = 6 ∨ (k : ℕ) = 9 ∨ (k : ℕ) = 11 ∨ (k : ℕ) = 14)) :
    j = k ∨ (j = ⟨0, by simp⟩ ∧ k = ⟨1, by simp⟩ ∨ j = ⟨1, by simp⟩ ∧ k = ⟨0, by simp⟩) ∨
      (j = ⟨5, by simp⟩ ∧ k = ⟨7, by simp⟩ ∨ j = ⟨7, by simp⟩ ∧ k = ⟨5, by simp⟩) := by
  simp only [Fin.ext_iff]
  have key : ∀ a b : Fin 16, order a = order b →
      (((a : ℕ) = 3 ∨ (a : ℕ) = 6 ∨ (a : ℕ) = 9 ∨ (a : ℕ) = 11 ∨ (a : ℕ) = 14) ↔
        ((b : ℕ) = 3 ∨ (b : ℕ) = 6 ∨ (b : ℕ) = 9 ∨ (b : ℕ) = 11 ∨ (b : ℕ) = 14)) →
      (a : ℕ) = b ∨ ((a : ℕ) = 0 ∧ (b : ℕ) = 1 ∨ (a : ℕ) = 1 ∧ (b : ℕ) = 0) ∨
        ((a : ℕ) = 5 ∧ (b : ℕ) = 7 ∨ (a : ℕ) = 7 ∧ (b : ℕ) = 5) := by
    decide +kernel
  exact key (j.cast numTransitiveGroups_six) (k.cast numTransitiveGroups_six) hcard hsign

/-- **Separation of the degree-six labels.** A subgroup of the symmetric group on six points
carries at most one label. -/
theorem TransitiveGroupLabel.eq_of_six {j k : TransitiveGroupIndex 6}
    {G : Subgroup (Perm (Fin 6))} (hj : TransitiveGroupLabel j G)
    (hk : TransitiveGroupLabel k G) : j = k := by
  have hcard := hj.natCard_eq.symm.trans hk.natCard_eq
  have hsign := hj.le_alternatingGroup_iff_label_six.symm.trans hk.le_alternatingGroup_iff_label_six
  rw [natCard_referenceSubgroup_six, natCard_referenceSubgroup_six] at hcard
  obtain rfl | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) :=
    eq_or_of_order_eq_of_parity_eq j k hcard hsign
  · rfl
  · exact (not_transitiveGroupLabel_six_zero_and_one hj hk).elim
  · exact (not_transitiveGroupLabel_six_zero_and_one hk hj).elim
  · exact (not_transitiveGroupLabel_six_five_and_seven hj hk).elim
  · exact (not_transitiveGroupLabel_six_five_and_seven hk hj).elim

end TauCeti
