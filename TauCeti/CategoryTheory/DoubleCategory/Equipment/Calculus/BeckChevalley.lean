/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Basic

/-!
# Beck–Chevalley comparisons in equipments

For commuting squares `h ≫ p = f ≫ u` and `k ≫ q = g ≫ v`, the universal cells of
restriction and extension determine a comparison
`extend f (restrict h m k) g ⟶ restrict u (extend p m q) v`.
It need not be invertible. Its defining property is that pasting it between the extension
cell along `(f, g)` and the restriction cell along `(u, v)` gives the restriction cell along
`(h, k)` followed by the extension cell along `(p, q)`.

`Restriction.beckChevalley` works with any four specified universal cells, without chosen
companions or even an equipment assumption. `IsEquipment.beckChevalley` specializes it to
the chosen calculus. The pasting characterization gives uniqueness and naturality.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace Restriction

variable {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}
  {m : Loose a b}

/-- The Beck–Chevalley comparison obtained by descending and then lifting the pasting of
the top restriction and right extension cells around two commuting tight squares. -/
def beckChevalley (R : Restriction h m k) (E : Extension p m q)
    (E' : Extension f R.loose g) (R' : Restriction u E.loose v)
    (s : CommSq h f p u) (t : CommSq k g q v) : Globular E'.loose R'.loose :=
  R'.lift (E'.desc (vcomp R.cell E.cell rfl rfl) s.w.symm t.w.symm)
    (Category.id_comp u) (Category.id_comp v)

/-- Pasting the comparison between its two universal cells recovers the other path around
the commuting squares. -/
@[simp]
theorem cell_vcomp_beckChevalley_vcomp_cell (R : Restriction h m k) (E : Extension p m q)
    (E' : Extension f R.loose g) (R' : Restriction u E.loose v)
    (s : CommSq h f p u) (t : CommSq k g q v) :
    vcomp E'.cell
        (vcomp (R.beckChevalley E E' R' s t) R'.cell
          (Category.id_comp u) (Category.id_comp v)) s.w.symm t.w.symm =
      vcomp R.cell E.cell rfl rfl := by
  rw [beckChevalley, R'.lift_vcomp, E'.vcomp_desc _ s.w.symm t.w.symm]

/-- The universal-cell pasting equation uniquely determines the Beck–Chevalley comparison. -/
theorem beckChevalley_unique (R : Restriction h m k) (E : Extension p m q)
    (E' : Extension f R.loose g) (R' : Restriction u E.loose v)
    (s : CommSq h f p u) (t : CommSq k g q v) (β : Globular E'.loose R'.loose)
    (hβ : vcomp E'.cell (vcomp β R'.cell (Category.id_comp u) (Category.id_comp v))
      s.w.symm t.w.symm = vcomp R.cell E.cell rfl rfl) :
    β = R.beckChevalley E E' R' s t := by
  apply IsCartesianCell.vcomp_ext R'.cell (Category.id_comp u) (Category.id_comp v)
  apply IsOpcartesianCell.vcomp_ext E'.cell s.w.symm t.w.symm
  rw [cell_vcomp_beckChevalley_vcomp_cell]
  exact hβ

/-- Descending after lifting gives the same comparison as lifting after descending. -/
theorem beckChevalley_eq_desc_lift (R : Restriction h m k) (E : Extension p m q)
    (E' : Extension f R.loose g) (R' : Restriction u E.loose v)
    (s : CommSq h f p u) (t : CommSq k g q v) :
    R.beckChevalley E E' R' s t =
      E'.desc (R'.lift (vcomp R.cell E.cell rfl rfl) s.w.symm t.w.symm)
        (Category.comp_id f) (Category.comp_id g) := by
  symm
  apply R.beckChevalley_unique E E' R' s t
  rw [← PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ s.w.symm t.w.symm,
    E'.vcomp_desc, R'.lift_vcomp _ s.w.symm t.w.symm]

/-- When the restriction edges `h`, `k`, `u`, `v` are tight identities and both restrictions
are identity restrictions, the comparison is the identity on the specified extension. -/
@[simp]
theorem beckChevalley_id_restrictions {a b c d : D} {p : a ⟶ c} {q : b ⟶ d}
    {m : Loose a b} (E : Extension p m q) :
    (Restriction.id m).beckChevalley E E (Restriction.id E.loose)
        ⟨by simp⟩ ⟨by simp⟩ = cellId E.loose := by
  symm
  apply (Restriction.id m).beckChevalley_unique E E (Restriction.id E.loose)
  -- Using id_cell leaves E indexed by (Restriction.id m).loose in implicit arguments,
  -- so simp cannot type-check E.loose at its transparency level. Normalize the indices first.
  dsimp only [Restriction.id, Restriction.ofCellIso, CellIso.refl]
  apply (Cell.cast_inj (Category.id_comp p) (Category.id_comp q)).mp
  simp only [PseudoDoubleCategory.cast_vcomp, CellIso.refl_hom,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

/-- When the extension edges `f`, `g`, `p`, `q` are tight identities and both extensions
are identity extensions, the comparison is the identity on the specified restriction. -/
@[simp]
theorem beckChevalley_id_extensions {a b c d : D} {h : a ⟶ c} {k : b ⟶ d}
    {m : Loose c d} (R : Restriction h m k) :
    R.beckChevalley (Extension.id m) (Extension.id R.loose) R
        ⟨by simp⟩ ⟨by simp⟩ = cellId R.loose := by
  symm
  apply R.beckChevalley_unique (Extension.id m) (Extension.id R.loose) R
  -- Using id_cell leaves R indexed by (Extension.id m).loose in implicit arguments,
  -- so simp cannot type-check R.cell at its transparency level. Normalize the indices first.
  dsimp only [Extension.id, Extension.ofCellIso, CellIso.refl]
  apply (Cell.cast_inj (Category.comp_id h) (Category.comp_id k)).mp
  simp only [PseudoDoubleCategory.cast_vcomp, CellIso.refl_hom,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

end Restriction

namespace IsEquipment

variable [IsEquipment D]
  {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

/-- The canonical Beck–Chevalley comparison from extension of restriction to restriction of
extension, for a pair of commuting tight squares. -/
noncomputable def beckChevalley (s : CommSq h f p u) (t : CommSq k g q v)
    (m : Loose a b) :
    Globular (extend f (restrict h m k) g) (restrict u (extend p m q) v) :=
  (Restriction.ofIsCartesianCell (restrictCell h m k)).beckChevalley
    (Extension.ofIsOpcartesianCell (extendCell p m q))
    (Extension.ofIsOpcartesianCell (m := restrict h m k) (extendCell f (restrict h m k) g))
    (Restriction.ofIsCartesianCell (n := extend p m q) (restrictCell u (extend p m q) v)) s t

/-- The chosen comparison is the comparison of the chosen universal cells. -/
theorem beckChevalley_def (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      (Restriction.ofIsCartesianCell (restrictCell h m k)).beckChevalley
        (Extension.ofIsOpcartesianCell (extendCell p m q))
        (Extension.ofIsOpcartesianCell (m := restrict h m k) (extendCell f (restrict h m k) g))
        (Restriction.ofIsCartesianCell (n := extend p m q) (restrictCell u (extend p m q) v))
        s t := (rfl)

/-- The chosen comparison can also be obtained by lifting and then descending. -/
theorem beckChevalley_eq_desc_lift
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      IsOpcartesianCell.desc (extendCell f (restrict h m k) g)
        (IsCartesianCell.lift (restrictCell u (extend p m q) v)
          (vcomp (restrictCell h m k) (extendCell p m q) rfl rfl) s.w.symm t.w.symm)
        (Category.comp_id f) (Category.comp_id g) := by
  rw [beckChevalley_def]
  exact Restriction.beckChevalley_eq_desc_lift _ _ _ _ s t

/-- The pasting equation characterizing the chosen Beck–Chevalley comparison. -/
@[simp]
theorem extendCell_vcomp_beckChevalley_vcomp_restrictCell
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    vcomp (extendCell f (restrict h m k) g)
        (vcomp (beckChevalley s t m) (restrictCell u (extend p m q) v)
          (Category.id_comp u) (Category.id_comp v)) s.w.symm t.w.symm =
      vcomp (restrictCell h m k) (extendCell p m q) rfl rfl := by
  rw [beckChevalley_def]
  -- Cell projections do not determine their bundled universal cells during elaboration.
  exact Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofIsCartesianCell (restrictCell h m k))
    (Extension.ofIsOpcartesianCell (extendCell p m q))
    (Extension.ofIsOpcartesianCell (m := restrict h m k) (extendCell f (restrict h m k) g))
    (Restriction.ofIsCartesianCell (n := extend p m q) (restrictCell u (extend p m q) v)) s t

/-- Uniqueness of the chosen Beck–Chevalley comparison from its pasting equation. -/
theorem beckChevalley_unique (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b)
    (β : Globular (extend f (restrict h m k) g) (restrict u (extend p m q) v))
    (hβ : vcomp (extendCell f (restrict h m k) g)
      (vcomp β (restrictCell u (extend p m q) v)
        (Category.id_comp u) (Category.id_comp v)) s.w.symm t.w.symm =
      vcomp (restrictCell h m k) (extendCell p m q) rfl rfl) :
    β = beckChevalley s t m := by
  rw [beckChevalley_def]
  -- The loose-arrow types of β do not determine the bundled universal cells.
  exact Restriction.beckChevalley_unique (Restriction.ofIsCartesianCell (restrictCell h m k))
    (Extension.ofIsOpcartesianCell (extendCell p m q))
    (Extension.ofIsOpcartesianCell (m := restrict h m k) (extendCell f (restrict h m k) g))
    (Restriction.ofIsCartesianCell (n := extend p m q) (restrictCell u (extend p m q) v)) s t β hβ

/-- Beck–Chevalley comparison is natural in the loose arrow. -/
theorem beckChevalley_naturality (s : CommSq h f p u) (t : CommSq k g q v)
    {m n : Loose a b} (α : Globular m n) :
    Globular.comp (extendMap f g (restrictMap h k α)) (beckChevalley s t n) =
      Globular.comp (beckChevalley s t m) (restrictMap u v (extendMap p q α)) := by
  apply IsCartesianCell.vcomp_ext (restrictCell u (extend p n q) v)
    (Category.id_comp u) (Category.id_comp v)
  apply IsOpcartesianCell.vcomp_ext (extendCell f (restrict h m k) g) s.w.symm t.w.symm
  simp only [Globular.comp_def, PseudoDoubleCategory.globular_vcomp_vcomp]
  -- Each pasting is the restriction cell, followed by α and the extension cell.
  calc
    _ = vcomp (restrictMap h k α)
        (vcomp (restrictCell h n k) (extendCell p n q) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) := by
      rw [← PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ s.w.symm t.w.symm,
        extendCell_vcomp_extendMap]
      simp only [PseudoDoubleCategory.globular_vcomp_vcomp,
        extendCell_vcomp_beckChevalley_vcomp_restrictCell]
    _ = vcomp (restrictCell h m k)
        (vcomp α (extendCell p n q) (Category.id_comp p) (Category.id_comp q)) rfl rfl := by
      rw [← PseudoDoubleCategory.globular_vcomp_vcomp _ _ _ rfl rfl,
        restrictMap_vcomp_restrictCell]
      exact PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ rfl rfl
    _ = _ := by
      rw [restrictMap_vcomp_restrictCell,
        ← PseudoDoubleCategory.vcomp_vcomp_globular (beckChevalley s t m) _ _,
        ← PseudoDoubleCategory.vcomp_vcomp_globular _ _ _ s.w.symm t.w.symm,
        extendCell_vcomp_beckChevalley_vcomp_restrictCell]
      simp only [PseudoDoubleCategory.vcomp_vcomp_globular, extendCell_vcomp_extendMap]

end IsEquipment

end TauCeti
