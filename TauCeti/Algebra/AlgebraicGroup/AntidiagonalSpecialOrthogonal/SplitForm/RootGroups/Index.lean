/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.RootSubgroup.Basic
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.RootDatum
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Indices and roots of the root subgroups of `SO(q_l)`

Let `w_k` be the weights of the diagonal torus of `ker(det) ⊆ O(q_l)`, so that the root of the root
subgroup with index `(i, j)` or `(i, m)` is `w_i - w_j` or `w_i`
(`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormRootIndex.root`). Write `i' = l - 1 - i`. The
indices `(i, j)` and `(j', i')` give the same root and the same root subgroup, with parameters of
opposite sign. An index is *standard* if it is short, or if it is a long index `(i, j)` with
`i < j'`. This file shows that every root has exactly one standard index, and determines the set of
roots.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `diagonalTorusWeight_dotProduct`: the dot products of the weights `w_k`.
* `SplitFormRootIndex.opposite`: the index of the opposite root.
* `SplitFormRootIndex.IsStandard`: the standard indices.
* `SplitFormRootIndex.exists_isStandard_root_eq` and
  `SplitFormRootIndex.IsStandard.eq_of_root_eq`: every root has exactly one standard index.
* `exists_splitFormRootIndex_root_eq_iff`: the roots are the integral vectors of squared length `2`
  and, for odd `l`, those of squared length `1`.
* `SplitFormRootIndex.ofRoot`: the standard index of a root.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the root subgroups of the
  orthogonal groups in the antidiagonal model.
-/

public section

open Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u

variable {l : ℕ}

/-! ### Dot products of the weights -/

/-- An index is one of the first `l / 2`, a mirror image of one of them, or the middle index. -/
private theorem exists_castLE_eq_or_rev_castLE_eq_or_rev_eq (i : Fin l) :
    (∃ k, Fin.castLE (Nat.div_le_self l 2) k = i) ∨
      (∃ k, (Fin.castLE (Nat.div_le_self l 2) k).rev = i) ∨ i.rev = i := by
  have h := Fin.val_rev i
  by_cases h1 : (i : ℕ) < l / 2
  · exact .inl ⟨⟨i, h1⟩, Fin.ext rfl⟩
  by_cases h2 : (i.rev : ℕ) < l / 2
  · exact .inr (.inl ⟨⟨i.rev, h2⟩, Fin.rev_eq_iff.mpr (Fin.ext rfl)⟩)
  · exact .inr (.inr (Fin.ext (by omega)))

/-- **The dot products of the weights of the diagonal torus**: `w_i · w_j` is `1` if `i = j`, `-1`
if `i` is the mirror image of `j`, and `0` otherwise. For the middle index both terms cancel. -/
theorem diagonalTorusWeight_dotProduct (i j : Fin l) :
    diagonalTorusWeight.{u} l i ⬝ᵥ diagonalTorusWeight.{u} l j =
      (if i = j then 1 else 0) - (if i = j.rev then 1 else 0) := by
  have key (k : Fin (l / 2)) : diagonalTorusWeight.{u} l i ⬝ᵥ
      diagonalTorusWeight.{u} l (Fin.castLE (Nat.div_le_self l 2) k) =
        (if i = Fin.castLE (Nat.div_le_self l 2) k then 1 else 0) -
          (if i = (Fin.castLE (Nat.div_le_self l 2) k).rev then 1 else 0) := by
    rw [diagonalTorusWeight_castLE, dotProduct_single, mul_one, diagonalTorusWeight_apply]
    congr 2
    · simp only [Fin.ext_iff, Fin.val_castLE]
    · rw [← Fin.rev_eq_iff, Fin.ext_iff, Fin.val_castLE]
  rcases exists_castLE_eq_or_rev_castLE_eq_or_rev_eq j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | hj
  · exact key k
  · rw [diagonalTorusWeight_rev, dotProduct_neg, key, Fin.rev_rev, neg_sub]
  · rw [diagonalTorusWeight_eq_zero_of_rev_eq hj, dotProduct_zero, hj, sub_self]

/-! ### Opposite indices -/

/-- The index `(j, i)` of the root opposite to that of `(i, j)`. -/
def RootSubgroupIndex.opposite (r : RootSubgroupIndex l) : RootSubgroupIndex l :=
  ⟨r.j, r.i, r.ne.symm, r.j_ne_rev, r.i_ne_rev,
    fun h ↦ r.j_ne_rev_i (by rw [h, Fin.rev_rev])⟩

@[simp]
theorem RootSubgroupIndex.i_opposite (r : RootSubgroupIndex l) : r.opposite.i = r.j :=
  (rfl)

@[simp]
theorem RootSubgroupIndex.j_opposite (r : RootSubgroupIndex l) : r.opposite.j = r.i :=
  (rfl)

/-- The index `(i', m)` of the short root opposite to that of `(i, m)`. -/
def ShortRootIndex.opposite (s : ShortRootIndex l) : ShortRootIndex l :=
  ⟨s.i.rev, s.m, s.rev_m, s.rev_ne_m⟩

@[simp]
theorem ShortRootIndex.i_opposite (s : ShortRootIndex l) : s.opposite.i = s.i.rev :=
  (rfl)

@[simp]
theorem ShortRootIndex.m_opposite (s : ShortRootIndex l) : s.opposite.m = s.m :=
  (rfl)

namespace SplitFormRootIndex

/-- The index of the opposite root: `(j, i)` for `(i, j)`, and `(i', m)` for `(i, m)`. -/
def opposite : SplitFormRootIndex l → SplitFormRootIndex l
  | long r => long r.opposite
  | short s => short s.opposite

@[simp]
theorem opposite_long (r : RootSubgroupIndex l) : (long r).opposite = long r.opposite :=
  (rfl)

@[simp]
theorem opposite_short (s : ShortRootIndex l) : (short s).opposite = short s.opposite :=
  (rfl)

/-- The root of the opposite index is the opposite root. -/
@[simp]
theorem root_opposite (α : SplitFormRootIndex l) : α.opposite.root.{u} = -α.root.{u} := by
  cases α with
  | long r =>
    rw [opposite_long, root_long, root_long, RootSubgroupIndex.root_def, RootSubgroupIndex.root_def,
      RootSubgroupIndex.i_opposite, RootSubgroupIndex.j_opposite, neg_sub]
  | short s =>
    rw [opposite_short, root_short, root_short, ShortRootIndex.i_opposite, diagonalTorusWeight_rev]

/-! ### Squared lengths and pairings of the roots -/

/-- The dot product of a weight of the diagonal torus with the root `w_i - w_j`. -/
theorem diagonalTorusWeight_dotProduct_root (α : SplitFormRootIndex l) (k : Fin l) :
    diagonalTorusWeight.{u} l k ⬝ᵥ α.root.{u} =
      ((if k = α.i then 1 else 0) - (if k = α.i.rev then 1 else 0)) -
        ((if k = α.j then 1 else 0) - (if k = α.j.rev then 1 else 0)) := by
  rw [root_def, dotProduct_sub, diagonalTorusWeight_dotProduct, diagonalTorusWeight_dotProduct]

/-- The long roots have squared length `2`. -/
theorem root_long_dotProduct_self (r : RootSubgroupIndex l) :
    (long r).root.{u} ⬝ᵥ (long r).root.{u} = 2 := by
  have h : r.i ≠ r.j.rev := fun h ↦ r.j_ne_rev_i (by rw [h, Fin.rev_rev])
  nth_rw 1 [root_def]
  rw [sub_dotProduct, diagonalTorusWeight_dotProduct_root, diagonalTorusWeight_dotProduct_root]
  simp [r.ne, r.ne.symm, r.i_ne_rev, r.j_ne_rev, r.j_ne_rev_i, h]

/-- The short roots have squared length `1`. -/
theorem root_short_dotProduct_self (s : ShortRootIndex l) :
    (short s).root.{u} ⬝ᵥ (short s).root.{u} = 1 := by
  rw [root_short, diagonalTorusWeight_dotProduct, ite_eq_left rfl, ite_eq_right s.i_ne_rev,
    sub_zero]

/-! ### Standard indices -/

/-- An index is *standard* if it is short, or if it is a long index `(i, j)` with `i < j'`. -/
def IsStandard : SplitFormRootIndex l → Prop
  | long r => r.i < r.j.rev
  | short _ => True

@[simp]
theorem isStandard_long (r : RootSubgroupIndex l) : (long r).IsStandard ↔ r.i < r.j.rev :=
  Iff.rfl

@[simp]
theorem isStandard_short (s : ShortRootIndex l) : (short s).IsStandard :=
  trivial

/-- The opposite of a standard index is standard. -/
theorem IsStandard.opposite {α : SplitFormRootIndex l} (h : α.IsStandard) :
    α.opposite.IsStandard := by
  cases α with
  | long r =>
    rw [isStandard_long] at h
    rw [opposite_long, isStandard_long, RootSubgroupIndex.i_opposite, RootSubgroupIndex.j_opposite,
      Fin.lt_rev_iff]
    exact h
  | short s => exact isStandard_short _

/-- **Every root has a standard index**: `(i, j)` and `(j', i')` have the same root, and one of them
is standard. -/
theorem exists_isStandard_root_eq (α : SplitFormRootIndex l) :
    ∃ β : SplitFormRootIndex l, β.IsStandard ∧ β.root.{u} = α.root.{u} := by
  cases α with
  | short s => exact ⟨short s, isStandard_short s, rfl⟩
  | long r =>
    have h : r.i ≠ r.j.rev := fun h ↦ r.j_ne_rev_i (by rw [h, Fin.rev_rev])
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨long r, (isStandard_long r).mpr h, rfl⟩
    · refine ⟨long ⟨r.j.rev, r.i.rev, fun e ↦ r.ne (Fin.rev_injective e).symm,
        fun e ↦ r.j_ne_rev (Fin.rev_injective e), fun e ↦ r.i_ne_rev (Fin.rev_injective e),
        fun e ↦ h.ne' (Fin.rev_injective e)⟩, ?_, ?_⟩
      · exact (isStandard_long _).mpr (h.trans_eq (Fin.rev_rev _).symm)
      · rw [root_def, root_def, i_long, j_long, i_long, j_long, diagonalTorusWeight_rev,
          diagonalTorusWeight_rev]
        abel

/-- If a long index `(p, q)` has the root of `(i, j)`, then `i` is `p` or `q'`. -/
private theorem i_eq_or_eq_rev_of_root_eq {r t : RootSubgroupIndex l}
    (h : (long r).root.{u} = (long t).root.{u}) : r.i = t.i ∨ r.i = t.j.rev := by
  by_contra hne
  rw [not_or] at hne
  have h' : r.i ≠ r.j.rev := fun h ↦ r.j_ne_rev_i (by rw [h, Fin.rev_rev])
  have h1 := diagonalTorusWeight_dotProduct_root.{u} (long r) r.i
  rw [h, diagonalTorusWeight_dotProduct_root] at h1
  simp only [i_long, j_long, hne.1, hne.2, r.ne, r.i_ne_rev, h', ite_true, ite_false] at h1
  split_ifs at h1 <;> omega

/-- If a long index `(p, q)` has the root of `(i, j)`, then `j` is `q` or `p'`. -/
private theorem j_eq_or_eq_rev_of_root_eq {r t : RootSubgroupIndex l}
    (h : (long r).root.{u} = (long t).root.{u}) : r.j = t.j ∨ r.j = t.i.rev := by
  have h' : (long r.opposite).root.{u} = (long t.opposite).root.{u} := by
    rw [← opposite_long, ← opposite_long, root_opposite, root_opposite, h]
  simpa using i_eq_or_eq_rev_of_root_eq h'

/-- **A root has at most one standard index.** -/
theorem IsStandard.eq_of_root_eq {α β : SplitFormRootIndex l} (hα : α.IsStandard)
    (hβ : β.IsStandard) (h : α.root.{u} = β.root.{u}) : α = β := by
  have hself := congrArg₂ (· ⬝ᵥ ·) h h
  cases α with
  | long r =>
    cases β with
    | short t =>
      simp only [root_long_dotProduct_self, root_short_dotProduct_self] at hself
      omega
    | long t =>
      rw [isStandard_long] at hα hβ
      have e1 := i_eq_or_eq_rev_of_root_eq h
      have e2 := j_eq_or_eq_rev_of_root_eq h
      have h1 := r.j_ne_rev_i
      have h2 := t.j_ne_rev_i
      simp only [Fin.ext_iff, Fin.lt_def, Fin.val_rev, ne_eq] at e1 e2 hα hβ h1 h2
      have hi : r.i = t.i := Fin.ext (by omega)
      have hj : r.j = t.j := Fin.ext (by omega)
      cases r
      cases t
      simp_all
  | short s =>
    cases β with
    | long t =>
      simp only [root_long_dotProduct_self, root_short_dotProduct_self] at hself
      omega
    | short t =>
      rw [root_short, root_short] at h
      have hi : s.i = t.i := diagonalTorusWeight_injective h
      have hm : s.m = t.m := t.m_eq s
      cases s
      cases t
      simp_all

end SplitFormRootIndex

/-! ### The set of roots -/

section Roots

/-- The integral vectors of squared length two are long roots. -/
private theorem exists_root_eq_of_dotProduct_self_eq_two {x : ULift.{u} (Fin (l / 2)) → ℤ}
    (hx : x ⬝ᵥ x = 2) : ∃ α : SplitFormRootIndex l, α.root.{u} = x := by
  obtain ⟨a, b, hab, h⟩ := exists_eq_single_sub_or_add_or_neg_add hx
  have ha := a.isLt
  have hb := b.isLt
  have hab' : (a : ℕ) ≠ b := fun h ↦ hab (Fin.ext h)
  simp only [← diagonalTorusWeight_castLE] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨.long ⟨Fin.castLE (Nat.div_le_self l 2) a, Fin.castLE (Nat.div_le_self l 2) b,
      ?_, ?_, ?_, ?_⟩, ?_⟩
    any_goals
      simp only [ne_eq, Fin.ext_iff, Fin.val_rev, Fin.val_castLE]
      omega
    rw [SplitFormRootIndex.root_def, SplitFormRootIndex.i_long, SplitFormRootIndex.j_long]
  · refine ⟨.long ⟨Fin.castLE (Nat.div_le_self l 2) a, (Fin.castLE (Nat.div_le_self l 2) b).rev,
      ?_, ?_, ?_, ?_⟩, ?_⟩
    any_goals
      simp only [ne_eq, Fin.ext_iff, Fin.val_rev, Fin.val_castLE]
      omega
    rw [SplitFormRootIndex.root_def, SplitFormRootIndex.i_long, SplitFormRootIndex.j_long,
      diagonalTorusWeight_rev, sub_neg_eq_add]
  · refine ⟨.long ⟨(Fin.castLE (Nat.div_le_self l 2) a).rev, Fin.castLE (Nat.div_le_self l 2) b,
      ?_, ?_, ?_, ?_⟩, ?_⟩
    any_goals
      simp only [ne_eq, Fin.ext_iff, Fin.val_rev, Fin.val_castLE]
      omega
    rw [SplitFormRootIndex.root_def, SplitFormRootIndex.i_long, SplitFormRootIndex.j_long,
      diagonalTorusWeight_rev, neg_add, sub_eq_add_neg]

/-- For odd `l` the integral vectors of squared length one are short roots. -/
private theorem exists_root_eq_of_dotProduct_self_eq_one (hl : Odd l)
    {x : ULift.{u} (Fin (l / 2)) → ℤ} (hx : x ⬝ᵥ x = 1) :
    ∃ α : SplitFormRootIndex l, α.root.{u} = x := by
  obtain ⟨n, hn⟩ := hl
  let m : Fin l := ⟨l / 2, by omega⟩
  have hm : m.rev = m := Fin.ext (by simp only [m, Fin.val_rev]; omega)
  obtain ⟨⟨a⟩, h | h⟩ := mem_signedCoordinateVectors.mp
    (mem_signedCoordinateVectors_iff_dotProduct_self_eq_one.mpr hx)
  all_goals have ha := a.isLt
  · refine ⟨.short ⟨Fin.castLE (Nat.div_le_self l 2) a, m, hm, fun h ↦ ?_⟩, ?_⟩
    · have := congrArg Fin.val h
      simp only [m, Fin.val_castLE] at this
      omega
    · rw [SplitFormRootIndex.root_short, diagonalTorusWeight_castLE, h]
  · refine ⟨.short ⟨(Fin.castLE (Nat.div_le_self l 2) a).rev, m, hm, fun h ↦ ?_⟩, ?_⟩
    · have := congrArg Fin.val h
      simp only [m, Fin.val_rev, Fin.val_castLE] at this
      omega
    · rw [SplitFormRootIndex.root_short, diagonalTorusWeight_rev_castLE, h]

/-- **The roots of `ker(det) ⊆ O(q_l)`** are the integral vectors of squared length `2` and, for odd
`l`, those of squared length `1`. -/
theorem exists_splitFormRootIndex_root_eq_iff {x : ULift.{u} (Fin (l / 2)) → ℤ} :
    (∃ α : SplitFormRootIndex l, α.root.{u} = x) ↔ x ⬝ᵥ x = 2 ∨ Odd l ∧ x ⬝ᵥ x = 1 := by
  constructor
  · rintro ⟨α, rfl⟩
    cases α with
    | long r => exact .inl (SplitFormRootIndex.root_long_dotProduct_self r)
    | short s =>
      refine .inr ⟨?_, SplitFormRootIndex.root_short_dotProduct_self s⟩
      have h := congrArg Fin.val s.rev_m
      have := s.m.isLt
      rw [Fin.val_rev] at h
      exact ⟨s.m, by omega⟩
  · rintro (h | ⟨hl, h⟩)
    · exact exists_root_eq_of_dotProduct_self_eq_two h
    · exact exists_root_eq_of_dotProduct_self_eq_one hl h

namespace SplitFormRootIndex

/-- The standard index of a root, given as a vector of squared length `2` or, for odd `l`, `1`. -/
noncomputable def ofRoot (x : ULift.{u} (Fin (l / 2)) → ℤ) (hx : x ⬝ᵥ x = 2 ∨ Odd l ∧ x ⬝ᵥ x = 1) :
    SplitFormRootIndex l :=
  (exists_isStandard_root_eq.{u} (exists_splitFormRootIndex_root_eq_iff.mpr hx).choose).choose

/-- The index `ofRoot x` is standard. -/
theorem isStandard_ofRoot {x : ULift.{u} (Fin (l / 2)) → ℤ}
    (hx : x ⬝ᵥ x = 2 ∨ Odd l ∧ x ⬝ᵥ x = 1) : (ofRoot x hx).IsStandard :=
  (exists_isStandard_root_eq.{u}
    (exists_splitFormRootIndex_root_eq_iff.mpr hx).choose).choose_spec.1

/-- The root of the index `ofRoot x` is `x`. -/
@[simp]
theorem root_ofRoot {x : ULift.{u} (Fin (l / 2)) → ℤ} (hx : x ⬝ᵥ x = 2 ∨ Odd l ∧ x ⬝ᵥ x = 1) :
    (ofRoot x hx).root.{u} = x :=
  (exists_isStandard_root_eq.{u}
    (exists_splitFormRootIndex_root_eq_iff.mpr hx).choose).choose_spec.2.trans
      (exists_splitFormRootIndex_root_eq_iff.mpr hx).choose_spec

/-- The index `ofRoot x` is the only standard index with root `x`. -/
theorem IsStandard.ofRoot_eq {α : SplitFormRootIndex l} (hα : α.IsStandard)
    {x : ULift.{u} (Fin (l / 2)) → ℤ} (h : α.root.{u} = x)
    (hx : x ⬝ᵥ x = 2 ∨ Odd l ∧ x ⬝ᵥ x = 1) : ofRoot x hx = α :=
  (isStandard_ofRoot hx).eq_of_root_eq hα ((root_ofRoot hx).trans h.symm)

end SplitFormRootIndex

end Roots

end TauCeti.AntidiagonalSpecialOrthogonal
