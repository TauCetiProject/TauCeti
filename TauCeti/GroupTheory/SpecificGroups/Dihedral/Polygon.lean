/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Perm.Partition
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.Data.ZMod.Count
import TauCeti.GroupTheory.GroupAction.Orbit.CycleType
import TauCeti.GroupTheory.Perm.Involution

/-!
# The dihedral group acting on the vertices of a polygon

Number the vertices of the regular `n`-gon by `ZMod n`, in cyclic order. The symmetries of the
polygon permute them: the rotation `r i` sends the vertex `x` to `x + i`, and the reflection `sr i`
sends it to `-(x + i)`. This file defines the action of `DihedralGroup n` on `ZMod n` and computes
the cycle types of the permutations that occur.

If the vertex `x` is placed at `e^{2πix/n}`, these are the formulas for the action of
`DihedralGroup n` on the plane in `TauCeti.Analysis.Complex.DihedralIsometry`. The definition makes
sense for every `n`, including `n = 0`, where `DihedralGroup 0` acts on the integers by translations
and reflections. The action is transitive, and it is faithful unless `n` is `1` or `2`.

## Main results

* `TauCeti.instMulActionDihedralGroupZMod`: the action of `DihedralGroup n` on `ZMod n`.
* `DihedralGroup.faithfulSMul_zmod_iff`: it is faithful exactly when `n ≠ 1` and `n ≠ 2`.
* `DihedralGroup.fullCycleType_toPerm_r`: the rotation `r i` has `n / d` cycles of length `d`, for
  `d` the order of `i`.
* `DihedralGroup.fullCycleType_toPerm_sr_of_odd`: for odd `n`, every reflection fixes one vertex and
  exchanges the others in pairs.
* `DihedralGroup.fullCycleType_toPerm_sr_of_even`: for even `n`, the reflection `sr i` fixes two
  opposite vertices when `i` is even, and no vertex otherwise.
-/

public section

open DihedralGroup Finset MulAction

namespace TauCeti

variable {n : ℕ}

/-- `DihedralGroup n` acts on the vertices `ZMod n` of the `n`-gon: `r i` sends `x` to `x + i`, and
`sr i` sends `x` to `-(x + i)`. -/
instance instSMulDihedralGroupZMod : SMul (DihedralGroup n) (ZMod n) where
  smul
    | r i, x => x + i
    | sr i, x => -(x + i)

/-- The rotation `r i` sends the vertex `x` to `x + i`. -/
@[simp]
theorem _root_.DihedralGroup.r_smul_zmod (i x : ZMod n) : r i • x = x + i :=
  (rfl)

/-- The reflection `sr i` sends the vertex `x` to `-(x + i)`. -/
@[simp]
theorem _root_.DihedralGroup.sr_smul_zmod (i x : ZMod n) : sr i • x = -(x + i) :=
  (rfl)

instance instMulActionDihedralGroupZMod : MulAction (DihedralGroup n) (ZMod n) where
  one_smul x := by rw [one_def, r_smul_zmod, add_zero]
  mul_smul g h x := by
    rcases g with i | i <;> rcases h with j | j <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, r_smul_zmod, sr_smul_zmod] <;> abel

/-- The rotations already act transitively on the vertices. -/
instance instIsPretransitiveDihedralGroupZMod : IsPretransitive (DihedralGroup n) (ZMod n) where
  exists_smul_eq x y := ⟨r (y - x), by rw [r_smul_zmod, add_sub_cancel]⟩

/-- **The action on the vertices is faithful exactly when `n` is neither `1` nor `2`.** On the
vertices of a polygon with one or two vertices, the reflection `sr 0` acts trivially. -/
theorem _root_.DihedralGroup.faithfulSMul_zmod_iff :
    FaithfulSMul (DihedralGroup n) (ZMod n) ↔ n ≠ 1 ∧ n ≠ 2 := by
  have htwo : (2 : ZMod n) = 0 ↔ n = 1 ∨ n = 2 := by
    rw [← Nat.dvd_prime Nat.prime_two, ← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat]
  rw [← not_or, ← htwo]
  refine ⟨fun _ h ↦ ?_, fun h ↦ faithfulSMul_iff.2 fun g hg ↦ ?_⟩
  · have : sr (0 : ZMod n) = 1 := eq_of_smul_eq_smul (α := ZMod n) fun x ↦ by
      rw [sr_smul_zmod, one_smul, add_zero, neg_eq_iff_add_eq_zero, ← two_mul, h, zero_mul]
    rw [one_def] at this
    cases this
  · rcases g with i | i
    · have := hg 0
      rw [r_smul_zmod, zero_add] at this
      rw [this, r_zero]
    · have h₀ := hg 0
      have h₁ := hg 1
      rw [sr_smul_zmod, zero_add, neg_eq_zero] at h₀
      rw [sr_smul_zmod, h₀, add_zero, neg_eq_iff_add_eq_zero, one_add_one_eq_two] at h₁
      exact absurd h₁ h

variable [NeZero n]

/-- **The cycle type of a rotation of the `n`-gon.** The rotation `r i` permutes the vertices in
`n / d` cycles of length `d`, where `d` is the order of `i` in `ZMod n`. -/
theorem _root_.DihedralGroup.fullCycleType_toPerm_r (i : ZMod n) :
    (toPerm (r i) : Equiv.Perm (ZMod n)).fullCycleType =
      Multiset.replicate (n / addOrderOf i) (addOrderOf i) := by
  -- `r i` acts as translation by `i`, and the group of translations acts freely.
  have h : (toPerm (r i) : Equiv.Perm (ZMod n)) = toPerm (Multiplicative.ofAdd i) :=
    Equiv.ext fun x ↦ by
      rw [toPerm_apply, toPerm_apply, r_smul_zmod, ofAdd_smul, vadd_eq_add, add_comm]
  rw [h, fullCycleType_toPerm_eq_replicate, Nat.card_zmod, orderOf_ofAdd_eq_addOrderOf]

/-- The cycle type of a reflection of the `n`-gon, in terms of the vertices it fixes. -/
private theorem fullCycleType_toPerm_sr (i : ZMod n) :
    (toPerm (sr i) : Equiv.Perm (ZMod n)).fullCycleType =
      Multiset.replicate #{x : ZMod n | 2 * x = -i} 1 +
        Multiset.replicate ((n - #{x : ZMod n | 2 * x = -i}) / 2) 2 := by
  have hsq : (toPerm (sr i) : Equiv.Perm (ZMod n)) ^ 2 = 1 := by
    rw [← toPermHom_apply, ← map_pow, sq, sr_mul_self, map_one]
  have hfix (x : ZMod n) : (toPerm (sr i) : Equiv.Perm (ZMod n)) x = x ↔ 2 * x = -i := by
    rw [toPerm_apply, sr_smul_zmod]
    constructor <;> intro h <;> linear_combination -h
  simp only [Equiv.Perm.fullCycleType_of_sq_eq_one hsq, hfix, ZMod.card]

/-- **The cycle type of a reflection of a polygon with an odd number of vertices**: it fixes one
vertex and exchanges the others in pairs. -/
theorem _root_.DihedralGroup.fullCycleType_toPerm_sr_of_odd (hn : Odd n) (i : ZMod n) :
    (toPerm (sr i) : Equiv.Perm (ZMod n)).fullCycleType = 1 ::ₘ Multiset.replicate (n / 2) 2 := by
  rw [fullCycleType_toPerm_sr, ZMod.card_filter_two_mul_eq_of_odd hn, Multiset.replicate_one,
    Multiset.singleton_add]
  obtain ⟨m, rfl⟩ := hn
  congr 2
  omega

/-- **The cycle type of a reflection of a polygon with an even number of vertices.** For even `i`
the reflection `sr i` fixes two vertices and exchanges the others in pairs; otherwise it fixes no
vertex. -/
theorem _root_.DihedralGroup.fullCycleType_toPerm_sr_of_even (hn : Even n) (i : ZMod n)
    [Decidable (Even i)] :
    (toPerm (sr i) : Equiv.Perm (ZMod n)).fullCycleType =
      if Even i then Multiset.replicate 2 1 + Multiset.replicate (n / 2 - 1) 2
      else Multiset.replicate (n / 2) 2 := by
  classical
  rw [fullCycleType_toPerm_sr, ZMod.card_filter_two_mul_eq_of_even hn]
  simp only [even_neg]
  split_ifs
  · congr 2
    omega
  · simp

end TauCeti
