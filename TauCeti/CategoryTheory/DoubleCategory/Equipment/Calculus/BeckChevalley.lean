/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Adjunction
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.FiberedCategory.Bifibration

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
the chosen calculus, and `IsEquipment.beckChevalleyNatTrans` packages it into a natural
transformation `restrictFunctor h k ⋙ extendFunctor f g ⟶ extendFunctor p q ⋙ restrictFunctor u v`
that agrees with the mates of `restrictCommSqIso s t` and `extendCommSqIso s t`, as well as with the
bifibration Beck–Chevalley transformation of `PseudoDoubleCategory.srcTgt D`.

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

section NatTransAndMates

/-- The Beck–Chevalley comparison as a natural transformation
`restrictFunctor h k ⋙ extendFunctor f g ⟶ extendFunctor p q ⋙ restrictFunctor u v`. -/
@[expose]
noncomputable def beckChevalleyNatTrans (s : CommSq h f p u) (t : CommSq k g q v) :
    restrictFunctor h k ⋙ extendFunctor f g ⟶
      extendFunctor p q ⋙ restrictFunctor u v where
  app m := beckChevalley s t m
  naturality {m n} α := by
    erw [Functor.comp_map, Functor.comp_map, extendFunctor_map, restrictFunctor_map,
      restrictFunctor_map, extendFunctor_map]
    exact beckChevalley_naturality s t α

@[simp]
theorem beckChevalleyNatTrans_app (s : CommSq h f p u) (t : CommSq k g q v)
    (m : LooseHom a b) :
    (beckChevalleyNatTrans s t).app m = beckChevalley s t m :=
  rfl

private theorem mateEquiv_beckChevalleyNatTrans_app (s : CommSq h f p u) (t : CommSq k g q v)
    (n : LooseHom x y) :
    ((CategoryTheory.mateEquiv (extensionRestrictionAdjunction p q)
        (extensionRestrictionAdjunction f g) (beckChevalleyNatTrans s t)).app n :
        Globular (restrict h (restrict p n q) k) (restrict f (restrict u n v) g)) =
      vcomp ((extensionRestrictionAdjunction f g).unit.app (restrict h (restrict p n q) k))
        (vcomp (restrictMap f g (beckChevalley s t (restrict p n q)))
          (restrictMap f g (restrictMap u v ((extensionRestrictionAdjunction p q).counit.app n)))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [CategoryTheory.mateEquiv_apply, NatTrans.comp_app,
    Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  simp only [Category.id_comp, Category.comp_id]
  erw [LooseHom.comp_def, LooseHom.comp_def, restrictFunctor_map, restrictFunctor_map,
    restrictFunctor_map, beckChevalleyNatTrans_app]
  rfl

private theorem vcomp_restrictMap_vcomp_restrictMap_vcomp_restrictCell
    {a b c d e₁ e₂ : D} {f : a ⟶ c} {g : b ⟶ d} {u : c ⟶ e₁} {v : d ⟶ e₂}
    {m : Loose c d} {m₁ m₂ : Loose e₁ e₂}
    (α : Globular m (restrict u m₁ v)) (ε : Globular m₁ m₂) :
    vcomp (vcomp (restrictMap f g α) (restrictMap f g (restrictMap u v ε))
        (Category.id_comp _) (Category.id_comp _))
      (vcomp (restrictCell f (restrict u m₂ v) g) (restrictCell u m₂ v) rfl rfl)
      (Category.id_comp (f ≫ u)) (Category.id_comp (g ≫ v)) =
      vcomp (restrictCell f m g)
        (vcomp α
          (vcomp (restrictCell u m₁ v) ε (Category.comp_id u) (Category.comp_id v))
          (Category.id_comp u) (Category.id_comp v))
        rfl rfl := by
  rw [PseudoDoubleCategory.vcomp_assoc (restrictMap f g α) (restrictMap f g _)
      (vcomp (restrictCell f _ g) (restrictCell u m₂ v) rfl rfl)
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := f ≫ u) (g₂₃ := g ≫ v),
    ← PseudoDoubleCategory.vcomp_assoc_right_globular_left (restrictMap f g (restrictMap u v ε))
      (restrictCell f _ g) (restrictCell u m₂ v) (Category.id_comp f) (Category.id_comp g),
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc_right_globular_middle (restrictCell f _ g)
      (restrictMap u v ε) (restrictCell u m₂ v) (Category.comp_id _) (Category.comp_id _) rfl rfl,
    restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc_right_globular_left (restrictMap f g α)
      (restrictCell f _ g)
      (vcomp (restrictCell u m₁ v) ε (Category.comp_id u) (Category.comp_id v))
      (Category.id_comp f) (Category.id_comp g),
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc (restrictCell f m g) α
      (vcomp (restrictCell u m₁ v) ε (Category.comp_id u) (Category.comp_id v))
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := u) (g₂₃ := v) (f₁₂₃ := f ≫ u) (g₁₂₃ := g ≫ v)]
  all_goals rfl

private theorem mateEquiv_beckChevalleyNatTrans_vcomp (s : CommSq h f p u) (t : CommSq k g q v)
    (n : LooseHom x y) :
    vcomp
        ((CategoryTheory.mateEquiv (extensionRestrictionAdjunction p q)
          (extensionRestrictionAdjunction f g) (beckChevalleyNatTrans s t)).app n)
        (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) rfl rfl)
        (Category.id_comp (f ≫ u)) (Category.id_comp (g ≫ v)) =
      vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) s.w t.w := by
  let η : Globular (restrict h (restrict p n q) k)
      (restrict f (extend f (restrict h (restrict p n q) k) g) g) :=
    (extensionRestrictionAdjunction f g).unit.app (restrict h (restrict p n q) k)
  let ε : Globular (extend p (restrict p n q) q) n :=
    (extensionRestrictionAdjunction p q).counit.app n
  erw [mateEquiv_beckChevalleyNatTrans_app s t n]
  change vcomp (vcomp η
      (vcomp (restrictMap f g (beckChevalley s t (restrict p n q)))
        (restrictMap f g (restrictMap u v ε)) (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _))
    (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) rfl rfl)
    (Category.id_comp (f ≫ u)) (Category.id_comp (g ≫ v)) = _
  have hη : vcomp η (restrictCell f (extend f (restrict h (restrict p n q) k) g) g)
      (Category.id_comp f) (Category.id_comp g) =
      extendCell f (restrict h (restrict p n q) k) g := by
    erw [extensionRestrictionAdjunction_unit_app_vcomp]
  rw [PseudoDoubleCategory.vcomp_assoc η _
      (vcomp (restrictCell f _ g) (restrictCell u n v) rfl rfl)
      (f₂₃ := f ≫ u) (g₂₃ := g ≫ v) (f₁₂₃ := f ≫ u) (g₁₂₃ := g ≫ v),
    vcomp_restrictMap_vcomp_restrictMap_vcomp_restrictCell (beckChevalley s t (restrict p n q)) ε,
    ← PseudoDoubleCategory.vcomp_assoc_right_globular_left η (restrictCell f _ g)
      (vcomp (beckChevalley s t _) (vcomp (restrictCell u _ v) ε (Category.comp_id u)
        (Category.comp_id v)) (Category.id_comp u) (Category.id_comp v))
      (Category.id_comp f) (Category.id_comp g),
    hη,
    ← PseudoDoubleCategory.vcomp_assoc_right_globular_left (beckChevalley s t _)
      (restrictCell u _ v) ε (Category.id_comp u) (Category.id_comp v)
      (Category.comp_id u) (Category.comp_id v),
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f _ g)
      (vcomp (beckChevalley s t _) (restrictCell u _ v) (Category.id_comp u) (Category.id_comp v))
      ε (f₁₂ := h ≫ p) (g₁₂ := k ≫ q) (f₂₃ := u) (g₂₃ := v) (f₁₂₃ := f ≫ u) (g₁₂₃ := g ≫ v)
      s.w.symm t.w.symm (Category.comp_id u) (Category.comp_id v)
      ((Category.comp_id (h ≫ p)).trans s.w) ((Category.comp_id (k ≫ q)).trans t.w) rfl rfl,
    extendCell_vcomp_beckChevalley_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc (restrictCell h _ k) (extendCell p _ q)
      ε rfl rfl (Category.comp_id p) (Category.comp_id q)
      ((Category.comp_id (h ≫ p)).trans s.w) ((Category.comp_id (k ≫ q)).trans t.w) s.w t.w,
    extendCell_vcomp_extensionRestrictionAdjunction_counit_app]
  all_goals rfl

/-- `beckChevalleyNatTrans s t` is the inverse mate of `(restrictCommSqIso s t).inv` along
`extensionRestrictionAdjunction`. -/
theorem beckChevalleyNatTrans_eq_mateEquiv_symm_restrictCommSqIso
    (s : CommSq h f p u) (t : CommSq k g q v) :
    beckChevalleyNatTrans s t =
      (CategoryTheory.mateEquiv (extensionRestrictionAdjunction p q)
        (extensionRestrictionAdjunction f g)).symm (restrictCommSqIso s t).inv := by
  refine (Equiv.eq_symm_apply _).mpr ?_
  ext n
  let R₁ := Restriction.ofIsCartesianCell (restrictCell u n v)
  let R₂ : Restriction f (restrict u n v) g :=
    Restriction.ofIsCartesianCell (restrictCell f (restrict u n v) g)
  have hcar : IsCartesianCell
      (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) rfl rfl) :=
    (R₁.comp R₂ rfl rfl).isCartesianCell
  refine IsCartesianCell.vcomp_ext
    (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) rfl rfl)
    (Category.id_comp (f ≫ u)) (Category.id_comp (g ≫ v)) ?_
  erw [mateEquiv_beckChevalleyNatTrans_vcomp s t n]
  symm
  let i : Globular (restrict h (restrict p n q) k) (restrict f (restrict u n v) g) :=
    (restrictCommSqIso s t).inv.app n
  let j : Globular (restrict f (restrict u n v) g) (restrict h (restrict p n q) k) :=
    (restrictCommSqIso s t).hom.app n
  have happ := congrArg (fun φ : restrictFunctor p q ⋙ restrictFunctor h k ⟶ _ ↦ φ.app n)
    (restrictCommSqIso s t).inv_hom_id
  have hcell :
      vcomp (vcomp i j (Category.id_comp _) (Category.id_comp _))
        (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl := by
    have hij : vcomp i j (Category.id_comp _) (Category.id_comp _) =
        cellId (restrict h (restrict p n q) k) := by
      erw [← LooseHom.comp_def, ← NatTrans.comp_app, happ, NatTrans.id_app, LooseHom.id_def]
      rfl
    rw [hij, PseudoDoubleCategory.id_vcomp]
  rw [PseudoDoubleCategory.vcomp_assoc i j
      (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl)
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b') (f₂₃ := h ≫ p) (g₂₃ := k ≫ q)
      (f₁₂₃ := h ≫ p) (g₁₂₃ := k ≫ q),
    show vcomp j (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) s.w.symm t.w.symm from
        restrictCommSqIso_hom_app_vcomp s t n] at hcell
  have hcast := congrArg (fun c ↦ Cell.cast c s.w t.w) hcell
  rw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_vcomp,
    ← PseudoDoubleCategory.cast_vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v)
      rfl rfl s.w.symm t.w.symm,
    PseudoDoubleCategory.vcomp_cast_right] at hcast
  change vcomp i (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) rfl rfl)
    (Category.id_comp (f ≫ u)) (Category.id_comp (g ≫ v)) = _
  dsimp only [i] at hcast ⊢
  exact hcast

private theorem extendCell_vcomp_extendCommSqIso_inv_app
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a b) :
    vcomp (vcomp (extendCell f (restrict h m k) g) (extendCell u (extend f (restrict h m k) g) v)
          rfl rfl)
        ((extendCommSqIso s t).inv.app (restrict h m k))
        (Category.comp_id (f ≫ u)) (Category.comp_id (g ≫ v)) =
      vcomp (extendCell h (restrict h m k) k)
        (extendCell p (extend h (restrict h m k) k) q) s.w t.w := by
  have hinvhom := congrArg
    (fun φ : extendFunctor h k ⋙ extendFunctor p q ⟶ _ ↦ φ.app (restrict h m k))
    (extendCommSqIso s t).hom_inv_id
  have h0 :
      vcomp (vcomp (extendCell h (restrict h m k) k)
          (extendCell p (extend h (restrict h m k) k) q) s.w t.w)
        (vcomp ((extendCommSqIso s t).hom.app (restrict h m k))
          ((extendCommSqIso s t).inv.app (restrict h m k))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id (f ≫ u)) (Category.comp_id (g ≫ v)) =
      vcomp (extendCell h (restrict h m k) k)
        (extendCell p (extend h (restrict h m k) k) q) s.w t.w := by
    erw [← LooseHom.comp_def, ← NatTrans.comp_app, hinvhom, NatTrans.id_app, LooseHom.id_def,
      PseudoDoubleCategory.vcomp_id]
  erw [← PseudoDoubleCategory.vcomp_assoc _ ((extendCommSqIso s t).hom.app _) _
      (f₁₂ := f ≫ u) (g₁₂ := g ≫ v) (f₂₃ := 𝟙 x) (g₂₃ := 𝟙 y)
      (f₁₂₃ := f ≫ u) (g₁₂₃ := g ≫ v),
    extendCommSqIso_hom_app_vcomp] at h0
  exact h0

private theorem mateEquiv_extendCommSqIso_inv_app (s : CommSq h f p u) (t : CommSq k g q v)
    (m : LooseHom a b) :
    ((CategoryTheory.mateEquiv (extensionRestrictionAdjunction h k)
        (extensionRestrictionAdjunction u v) (extendCommSqIso s t).inv).app m :
        Globular (extend f (restrict h m k) g) (restrict u (extend p m q) v)) =
      vcomp ((extensionRestrictionAdjunction u v).unit.app (extend f (restrict h m k) g))
        (vcomp (restrictMap u v ((extendCommSqIso s t).inv.app (restrict h m k)))
          (restrictMap u v (extendMap p q ((extensionRestrictionAdjunction h k).counit.app m)))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [CategoryTheory.mateEquiv_apply, NatTrans.comp_app,
    Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  simp only [Category.id_comp, Category.comp_id]
  erw [LooseHom.comp_def, LooseHom.comp_def, restrictFunctor_map, restrictFunctor_map,
    extendFunctor_map]
  rfl

private theorem mateEquiv_extendCommSqIso_inv_app_vcomp_restrictCell
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a b) :
    vcomp
        ((CategoryTheory.mateEquiv (extensionRestrictionAdjunction h k)
          (extensionRestrictionAdjunction u v) (extendCommSqIso s t).inv).app m)
        (restrictCell u (extend p m q) v) (Category.id_comp u) (Category.id_comp v) =
      vcomp (extendCell u (extend f (restrict h m k) g) v)
        (vcomp ((extendCommSqIso s t).inv.app (restrict h m k))
          (extendMap p q ((extensionRestrictionAdjunction h k).counit.app m))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id u) (Category.comp_id v) := by
  let η : Globular (extend f (restrict h m k) g)
      (restrict u (extend u (extend f (restrict h m k) g) v) v) :=
    (extensionRestrictionAdjunction u v).unit.app (extend f (restrict h m k) g)
  let inv : Globular (extend u (extend f (restrict h m k) g) v)
      (extend p (extend h (restrict h m k) k) q) :=
    (extendCommSqIso s t).inv.app (restrict h m k)
  let ε : Globular (extend h (restrict h m k) k) m :=
    (extensionRestrictionAdjunction h k).counit.app m
  have hη : vcomp η (restrictCell u (extend u (extend f (restrict h m k) g) v) v)
      (Category.id_comp u) (Category.id_comp v) =
      extendCell u (extend f (restrict h m k) g) v := by
    erw [extensionRestrictionAdjunction_unit_app_vcomp]
  erw [mateEquiv_extendCommSqIso_inv_app s t m]
  change vcomp (vcomp η
      (vcomp (restrictMap u v inv) (restrictMap u v (extendMap p q ε))
        (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _))
    (restrictCell u (extend p m q) v) (Category.id_comp u) (Category.id_comp v) = _
  rw [PseudoDoubleCategory.vcomp_assoc η
      (vcomp (restrictMap u v inv) (restrictMap u v (extendMap p q ε))
        (Category.id_comp _) (Category.id_comp _))
      (restrictCell u (extend p m q) v) (f₂₃ := u) (g₂₃ := v) (f₁₂₃ := u) (g₁₂₃ := v),
    PseudoDoubleCategory.vcomp_assoc (restrictMap u v inv) (restrictMap u v (extendMap p q ε))
      (restrictCell u (extend p m q) v) (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 y') (f₂₃ := u) (g₂₃ := v),
    restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc_right_globular_left (restrictMap u v inv)
      (restrictCell u _ v) (extendMap p q ε) (Category.id_comp u) (Category.id_comp v),
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc (restrictCell u _ v) inv (extendMap p q ε)
      (f₂₃ := 𝟙 x) (g₂₃ := 𝟙 y) (f₁₂₃ := u) (g₁₂₃ := v),
    ← PseudoDoubleCategory.vcomp_assoc_right_globular_left η (restrictCell u _ v)
      (vcomp inv (extendMap p q ε) (Category.id_comp _) (Category.id_comp _))
      (Category.id_comp u) (Category.id_comp v),
    hη]
  all_goals first | rfl | exact Category.comp_id _

/-- `beckChevalleyNatTrans s t` is the mate of `(extendCommSqIso s t).inv` along
`extensionRestrictionAdjunction`. -/
theorem beckChevalleyNatTrans_eq_mateEquiv_extendCommSqIso
    (s : CommSq h f p u) (t : CommSq k g q v) :
    beckChevalleyNatTrans s t =
      CategoryTheory.mateEquiv (extensionRestrictionAdjunction h k)
        (extensionRestrictionAdjunction u v) (extendCommSqIso s t).inv := by
  ext m
  symm
  apply beckChevalley_unique s t m
  erw [mateEquiv_extendCommSqIso_inv_app_vcomp_restrictCell s t m,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f (restrict h m k) g)
      (extendCell u (extend f (restrict h m k) g) v) _
      (f₁₂ := f ≫ u) (g₁₂ := g ≫ v) (f₂₃ := u) (g₂₃ := v)
      (f₁₂₃ := h ≫ p) (g₁₂₃ := k ≫ q) rfl rfl (Category.comp_id u) (Category.comp_id v)
      ((Category.comp_id (f ≫ u)).trans s.w.symm) ((Category.comp_id (g ≫ v)).trans t.w.symm)
      s.w.symm t.w.symm,
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (extendCell f (restrict h m k) g) (extendCell u _ v) rfl rfl)
      ((extendCommSqIso s t).inv.app (restrict h m k)) _
      (f₁₂ := f ≫ u) (g₁₂ := g ≫ v) (f₂₃ := 𝟙 x) (g₂₃ := 𝟙 y) (f₁₂₃ := h ≫ p) (g₁₂₃ := k ≫ q)
      (Category.comp_id (f ≫ u)) (Category.comp_id (g ≫ v))
      (Category.id_comp (𝟙 x)) (Category.id_comp (𝟙 y))
      ((Category.comp_id (f ≫ u)).trans s.w.symm) ((Category.comp_id (g ≫ v)).trans t.w.symm)
      ((Category.comp_id (f ≫ u)).trans s.w.symm) ((Category.comp_id (g ≫ v)).trans t.w.symm)]
  · let ε : Globular (extend h (restrict h m k) k) m :=
      (extensionRestrictionAdjunction h k).counit.app m
    erw [extendCell_vcomp_extendCommSqIso_inv_app]
    change vcomp (vcomp (extendCell h (restrict h m k) k) (extendCell p _ q) s.w t.w)
        (extendMap p q ε) _ _ = _
    rw [PseudoDoubleCategory.vcomp_assoc (extendCell h _ k) (extendCell p _ q) (extendMap p q ε)
        (f₁₂ := f ≫ u) (g₁₂ := g ≫ v) (f₂₃ := p) (g₂₃ := q) (f₁₂₃ := h ≫ p) (g₁₂₃ := k ≫ q)
        s.w t.w (Category.comp_id p) (Category.comp_id q)
        ((Category.comp_id (f ≫ u)).trans s.w.symm) ((Category.comp_id (g ≫ v)).trans t.w.symm)
        rfl rfl,
      extendCell_vcomp_extendMap,
      ← PseudoDoubleCategory.vcomp_assoc (extendCell h _ k) ε (extendCell p m q)
        (f₁₂ := h) (g₁₂ := k) (f₂₃ := p) (g₂₃ := q) (f₁₂₃ := h ≫ p) (g₁₂₃ := k ≫ q)
        (Category.comp_id h) (Category.comp_id k) (Category.id_comp p) (Category.id_comp q)
        (by simp) (by simp) rfl rfl,
      extendCell_vcomp_extensionRestrictionAdjunction_counit_app]

/-- Under `LooseArrow.looseHomToFiber`, `IsEquipment.beckChevalley s t m` coincides with the
bifibration Beck–Chevalley component of `PseudoDoubleCategory.srcTgt D`. -/
theorem srcTgt_beckChevalley_app (s : CommSq h f p u) (t : CommSq k g q v)
    (m : LooseHom a b) :
    (LooseArrow.looseHomToFiber x' y').map (beckChevalley s t m) =
      (Functor.beckChevalley (srcTgtCocleavage (D := D)) (srcTgtCleavage (D := D))
          (⟨Prod.ext s.w t.w⟩ :
            CommSq (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
              (CategoryTheory.Prod.mkHom p q) (CategoryTheory.Prod.mkHom u v))).app
        ((LooseArrow.looseHomToFiber a b).obj m) := by
  let sq : CommSq (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
      (CategoryTheory.Prod.mkHom p q) (CategoryTheory.Prod.mkHom u v) := ⟨Prod.ext s.w t.w⟩
  refine Functor.beckChevalley_app_uniq (srcTgtCocleavage (D := D)) (srcTgtCleavage (D := D))
    sq ((LooseArrow.looseHomToFiber a b).obj m)
    ((LooseArrow.looseHomToFiber x' y').map (beckChevalley s t m)) ?_
  refine LooseArrow.Hom.ext (show f ≫ 𝟙 x' ≫ u = h ≫ p by simp [s.w])
    (show g ≫ 𝟙 y' ≫ v = k ≫ q by simp [t.w]) ?_
  change (vcomp (extendCell f (restrict h m k) g)
      (vcomp (beckChevalley s t m) (restrictCell u (extend p m q) v) rfl rfl) rfl rfl).cast _ _ =
    vcomp (restrictCell h m k) (extendCell p m q) rfl rfl
  rw [PseudoDoubleCategory.cast_vcomp,
    show vcomp (extendCell f (restrict h m k) g)
        (vcomp (beckChevalley s t m) (restrictCell u (extend p m q) v) rfl rfl)
        (by simp [s.w]) (by simp [t.w]) =
      vcomp (extendCell f (restrict h m k) g)
        ((vcomp (beckChevalley s t m) (restrictCell u (extend p m q) v) rfl rfl).cast
          (Category.id_comp u) (Category.id_comp v)) s.w.symm t.w.symm from
      (PseudoDoubleCategory.vcomp_cast_right _ _ _ _ _ _).symm,
    PseudoDoubleCategory.cast_vcomp]
  exact extendCell_vcomp_beckChevalley_vcomp_restrictCell s t m

end NatTransAndMates

end IsEquipment


end TauCeti
