/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import TauCeti.CategoryTheory.Triangulated.TStructure.TExact

/-!
# Comparison of t-structures

The aisles and the coaisles of a t-structure on a pretriangulated category determine each other by
orthogonality. So an inclusion between the aisles of two t-structures is the opposite inclusion
between their coaisles, and two t-structures are equal as soon as one aisle and the complementary
coaisle of the first are contained in those of the second. No boundedness is assumed.

## Main results

* `CategoryTheory.Triangulated.TStructure.ext`: t-structures with the same aisles and coaisles
  are equal.
* `CategoryTheory.Triangulated.TStructure.le_le_le_iff_ge_le_ge`: an inclusion of aisles of two
  t-structures is the opposite inclusion of coaisles.
* `CategoryTheory.Triangulated.TStructure.eq_of_le_le_of_ge_le`: two t-structures are equal if, for
  one integer `n`, the aisle `≤ n` and the coaisle `≥ n + 1` of the first are contained in those of
  the second.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Two t-structures with the same aisles `le n` and the same coaisles `ge n` are equal. -/
@[ext]
lemma ext {t t' : TStructure C} (hle : t.le = t'.le) (hge : t.ge = t'.ge) : t = t' := by
  cases t
  cases t'
  cases hle
  cases hge
  rfl

/-- For two t-structures `t` and `t'`, the aisle `t.le m` is contained in the aisle `t'.le n` if and
only if the coaisle `t'.ge (n + 1)` is contained in the coaisle `t.ge (m + 1)`. -/
lemma le_le_le_iff_ge_le_ge {t t' : TStructure C} {m m' n n' : ℤ} (hm : m + 1 = m')
    (hn : n + 1 = n') : t.le m ≤ t'.le n ↔ t'.ge n' ≤ t.ge m' := by
  simpa [ObjectProperty.le_def] using
    Adjunction.id.forall_isLE_obj_iff_forall_isGE_obj t t' hm hn

/-- Two t-structures are equal if, for one integer `n`, the aisle `≤ n` and the coaisle `≥ n + 1` of
the first are contained in those of the second. -/
lemma eq_of_le_le_of_ge_le {t t' : TStructure C} (n : ℤ) (hle : t.le n ≤ t'.le n)
    (hge : t.ge (n + 1) ≤ t'.ge (n + 1)) : t = t' := by
  have hle' : t.le n = t'.le n := le_antisymm hle ((le_le_le_iff_ge_le_ge rfl rfl).2 hge)
  have hge' : t.ge (n + 1) = t'.ge (n + 1) :=
    le_antisymm hge ((le_le_le_iff_ge_le_ge rfl rfl).1 hle)
  refine ext (funext fun m ↦ ?_) (funext fun m ↦ ?_)
  · rw [← t.shift_le (m - n) n m (by lia), hle', t'.shift_le (m - n) n m (by lia)]
  · rw [← t.shift_ge (m - (n + 1)) (n + 1) m (by lia), hge',
      t'.shift_ge (m - (n + 1)) (n + 1) m (by lia)]

end CategoryTheory.Triangulated.TStructure
