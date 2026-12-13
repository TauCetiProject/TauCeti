/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Restriction.Basic

/-!
# Loose composition of restriction and extension factorizations

Two restrictions with a common middle frame have a canonical globular comparison from the
composite of their loose arrows to a restriction of the composite. Dually, an extension of a
composite maps to the composite of two extensions. These comparisons need not be invertible
when the common frame is arbitrary.

`Restriction.hcomp_lift` and `Extension.hcomp_desc` compute the factorization of a loose
composite from the individual factorizations. They allow sliding calculations without choosing
companions or conjoints globally.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Proposition 5.5 and Appendix C.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
variable {a b c a' b' c' : D} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}

namespace Restriction

variable {n : Loose a' b'} {n' : Loose b' c'}

/-- The canonical comparison from a composite of restrictions to a restriction of the
composite, obtained by factoring the loose composite of their cartesian cells. -/
def looseCompComparison (R : Restriction f n g) (S : Restriction g n' h)
    (T : Restriction f (n ⊙ n') h) : Globular (R.loose ⊙ S.loose) T.loose :=
  T.lift (hcomp R.cell S.cell) (Category.id_comp f) (Category.id_comp h)

theorem looseCompComparison_def (R : Restriction f n g) (S : Restriction g n' h)
    (T : Restriction f (n ⊙ n') h) :
    R.looseCompComparison S T =
      T.lift (hcomp R.cell S.cell) (Category.id_comp f) (Category.id_comp h) := (rfl)

/-- The comparison recovers the loose composite of the two restriction cells. -/
@[simp]
theorem looseCompComparison_vcomp_cell (R : Restriction f n g) (S : Restriction g n' h)
    (T : Restriction f (n ⊙ n') h) :
    vcomp (R.looseCompComparison S T) T.cell (Category.id_comp f) (Category.id_comp h) =
      hcomp R.cell S.cell :=
  T.lift_vcomp _ _ _

/-- The loose-composition comparison is characterized by its composite with the
restriction cell. -/
theorem looseCompComparison_eq_iff (R : Restriction f n g) (S : Restriction g n' h)
    (T : Restriction f (n ⊙ n') h) (φ : Globular (R.loose ⊙ S.loose) T.loose) :
    R.looseCompComparison S T = φ ↔
      vcomp φ T.cell (Category.id_comp f) (Category.id_comp h) = hcomp R.cell S.cell := by
  constructor
  · rintro rfl
    exact R.looseCompComparison_vcomp_cell S T
  · intro hφ
    exact (T.lift_unique _ _ _ φ hφ).symm

/-- Factorization respects loose composition, followed by the canonical comparison. -/
theorem hcomp_lift (R : Restriction f n g) (S : Restriction g n' h)
    (T : Restriction f (n ⊙ n') h) {m : Loose a b} {m' : Loose b c}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    Globular.comp
        (hcomp (R.lift α (Category.id_comp f) (Category.id_comp g))
          (S.lift β (Category.id_comp g) (Category.id_comp h))) (R.looseCompComparison S T) =
      T.lift (hcomp α β) (Category.id_comp f) (Category.id_comp h) := by
  refine T.lift_unique _ _ _ _ ?_
  rw [Globular.comp_def, PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := h),
    looseCompComparison_vcomp_cell,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
      (hg := Category.id_comp g) (hh := Category.id_comp h), R.lift_vcomp, S.lift_vcomp]

end Restriction

namespace Extension

variable {m : Loose a b} {m' : Loose b c}

/-- The canonical comparison from an extension of a composite to the composite of
extensions, obtained by factoring the loose composite of their opcartesian cells. -/
def looseCompComparison (R : Extension f m g) (S : Extension g m' h)
    (T : Extension f (m ⊙ m') h) : Globular T.loose (R.loose ⊙ S.loose) :=
  T.desc (hcomp R.cell S.cell) (Category.comp_id f) (Category.comp_id h)

theorem looseCompComparison_def (R : Extension f m g) (S : Extension g m' h)
    (T : Extension f (m ⊙ m') h) :
    R.looseCompComparison S T =
      T.desc (hcomp R.cell S.cell) (Category.comp_id f) (Category.comp_id h) := (rfl)

/-- The extension cell followed by the comparison is the loose composite of the two
extension cells. -/
@[simp]
theorem cell_vcomp_looseCompComparison (R : Extension f m g) (S : Extension g m' h)
    (T : Extension f (m ⊙ m') h) :
    vcomp T.cell (R.looseCompComparison S T) (Category.comp_id f) (Category.comp_id h) =
      hcomp R.cell S.cell :=
  T.vcomp_desc _ _ _

/-- The loose-composition comparison is characterized by precomposition with the
extension cell. -/
theorem looseCompComparison_eq_iff (R : Extension f m g) (S : Extension g m' h)
    (T : Extension f (m ⊙ m') h) (φ : Globular T.loose (R.loose ⊙ S.loose)) :
    R.looseCompComparison S T = φ ↔
      vcomp T.cell φ (Category.comp_id f) (Category.comp_id h) = hcomp R.cell S.cell := by
  constructor
  · rintro rfl
    exact R.cell_vcomp_looseCompComparison S T
  · intro hφ
    exact (T.desc_unique _ _ _ φ hφ).symm

/-- Factorization respects loose composition, preceded by the canonical comparison. -/
theorem hcomp_desc (R : Extension f m g) (S : Extension g m' h)
    (T : Extension f (m ⊙ m') h) {n : Loose a' b'} {n' : Loose b' c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    Globular.comp (R.looseCompComparison S T)
        (hcomp (R.desc α (Category.comp_id f) (Category.comp_id g))
          (S.desc β (Category.comp_id g) (Category.comp_id h))) =
      T.desc (hcomp α β) (Category.comp_id f) (Category.comp_id h) := by
  refine T.desc_unique _ _ _ _ ?_
  rw [Globular.comp_def, ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := h),
    cell_vcomp_looseCompComparison,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id f)
      (hg := Category.comp_id g) (hh := Category.comp_id h), R.vcomp_desc, S.vcomp_desc]

end Extension

end TauCeti
