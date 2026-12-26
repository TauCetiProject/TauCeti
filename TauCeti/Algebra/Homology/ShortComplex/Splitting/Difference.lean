/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# The difference of two splittings of a short complex

Two splittings `s` and `t` of a short complex `X₁ ⟶ X₂ ⟶ X₃` in a preadditive category differ by a
morphism `s.diff t : X₃ ⟶ X₁`. It measures the difference of the two sections and, with the opposite
sign, the difference of the two retractions. For the local splittings of a locally split short exact
sequence of sheaves, the differences form the Čech cocycle of the extension.

## Main definitions

* `CategoryTheory.ShortComplex.Splitting.diff`: the difference of two splittings.

## Main results

* `CategoryTheory.ShortComplex.Splitting.diff_f`, `CategoryTheory.ShortComplex.Splitting.g_diff`:
  the differences of the sections and of the retractions.
* `CategoryTheory.ShortComplex.Splitting.diff_add_diff`: the cocycle relation.
* `CategoryTheory.ShortComplex.Splitting.op_diff_op`: passing to the opposite category changes the
  sign of the difference.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (1.2.1.8)–(1.2.1.12).
-/

public section

namespace CategoryTheory.ShortComplex.Splitting

variable {C : Type*} [Category* C] [Preadditive C] {S : ShortComplex C} (s t u : S.Splitting)

/-- The difference of two splittings: the section of the first followed by the retraction of the
second. -/
def diff : S.X₃ ⟶ S.X₁ := s.s ≫ t.r

/-- The defining formula of `CategoryTheory.ShortComplex.Splitting.diff`. -/
theorem diff_def : s.diff t = s.s ≫ t.r := (rfl)

/-- The difference of two splittings, followed by `S.f`, is the difference of the sections. -/
@[reassoc]
theorem diff_f : s.diff t ≫ S.f = s.s - t.s := by
  rw [diff_def, Category.assoc, r_f, Preadditive.comp_sub, Category.comp_id, s_g_assoc]

/-- `S.g` followed by the difference of two splittings is the difference of the retractions, in the
opposite order. -/
@[reassoc]
theorem g_diff : S.g ≫ s.diff t = t.r - s.r := by
  rw [diff_def, g_s_assoc, Preadditive.sub_comp, Category.id_comp, Category.assoc, f_r,
    Category.comp_id]

/-- The difference of a splitting with itself is zero. -/
@[simp]
theorem diff_self : s.diff s = 0 := s.s_r

/-- **The cocycle relation** for the differences of three splittings. -/
theorem diff_add_diff : s.diff t + t.diff u = s.diff u := by
  have := u.mono_f
  simp [← cancel_mono S.f, Preadditive.add_comp, diff_f]

/-- Exchanging the two splittings changes the sign of their difference. -/
theorem neg_diff : -s.diff t = t.diff s :=
  neg_eq_of_add_eq_zero_right (by rw [diff_add_diff, diff_self])

/-- Two splittings are equal if and only if their difference vanishes. -/
@[simp]
theorem diff_eq_zero_iff : s.diff t = 0 ↔ s = t := by
  refine ⟨fun h ↦ ext_s _ _ ?_, fun h ↦ h ▸ s.diff_self⟩
  rw [← sub_eq_zero, ← diff_f, h, Limits.zero_comp]

/-- An additive functor preserves the difference of two splittings. -/
theorem map_diff_map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    (s.map F).diff (t.map F) = F.map (s.diff t) := by
  simp [diff_def]

/-- **The sign of the dual extension**: passing to the opposite category changes the sign of the
difference of two splittings. -/
theorem op_diff_op : s.op.diff t.op = (-s.diff t).op := by
  rw [neg_diff, diff_def, diff_def, op_s, op_r, op_comp]

/-- Let `a` and `b` be morphisms out of `S.X₂` that agree on `S.X₁`, such that `a` vanishes on the
section of `s` and `b` on the section of `t`. Then `S.g`, followed by the difference of the
splittings and by the common restriction of `a` and `b`, is `-(a - b)`. -/
theorem g_diff_comp {Z : C} {a b : S.X₂ ⟶ Z} (ha : s.s ≫ a = 0) (hb : t.s ≫ b = 0)
    (hab : S.f ≫ a = S.f ≫ b) : S.g ≫ s.diff t ≫ S.f ≫ a = -(a - b) := by
  rw [diff_f_assoc, Preadditive.sub_comp, ha, zero_sub, Preadditive.comp_neg, g_s_assoc,
    Preadditive.sub_comp, Category.id_comp, Category.assoc, hab, ← Category.assoc, r_f]
  simp [Preadditive.sub_comp, hb]

end CategoryTheory.ShortComplex.Splitting
