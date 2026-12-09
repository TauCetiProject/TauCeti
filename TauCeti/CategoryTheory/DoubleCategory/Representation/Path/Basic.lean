/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Strict
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation

/-!
# Coherent reduction of paths in a strict representation

When the bicategory of represented generators is strict, recursive representation
agrees with composition in the extracted edge category. Reducing a concatenation
agrees with reducing its two factors and then applying the binary comparison,
including when either factor is empty. These identities allow path-boundary
cells to be compared with expanded singleton-boundary squares compatibly with
pasting. Applying the same results to the transpose supplies the corresponding
vertical reductions.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 3.13.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory DoubleCategoryStruct
open scoped Bicategory

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V}
  (R : D.HorizontalRepresentation) [Bicategory.Strict R.GeneratorBicategory]

/-- Recursive representation is evaluation in the category of represented generators. -/
theorem rep_eq_composePath {a b : O} (p : @Quiver.Path O H a b) :
    R.rep p = @composePath O R.edgeCategory a b p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    cases p with
    | nil => exact (Category.id_comp (self := R.edgeCategory) f).symm
    | cons p g =>
      rw [rep_cons_cons, ih, @composePath_cons O R.edgeCategory]
      rfl

/-- Concatenation of arbitrary paths is represented by the composite of their
representatives. The empty cases use the actual unit laws on generators. -/
@[simp]
theorem rep_comp {a b c : O} (p : @Quiver.Path O H a b) (q : @Quiver.Path O H b c) :
    R.rep (p.comp q) = R.mul (R.rep p) (R.rep q) := by
  simp only [R.rep_eq_composePath]
  rw [@composePath_comp O R.edgeCategory]
  exact R.edgeCategory_comp _ _

/-- Appending a generator also uses binary composition when the prefix is empty. -/
theorem rep_cons {a b c : O} (p : @Quiver.Path O H a b) (f : @Quiver.Hom O H b c) :
    R.rep (p.cons f) = R.mul (R.rep p) f := by
  rw [R.rep_eq_composePath, @composePath_cons O R.edgeCategory, ← R.rep_eq_composePath]
  rfl

/-- Recursive reduction commutes with appending one generator, including an empty
prefix. The equality transport records the strict unit law in that case. -/
theorem repIso_cons {a b c : O} (p : @Quiver.Path O H a b) (f : @Quiver.Hom O H b c) :
    D.hCompIso (R.repIso p) (Iso.refl (⟨f.toPath⟩ : D.HorizontalGlobular b c)) ≪≫
      R.mulIso (R.rep p) f =
      R.repIso (p.cons f) ≪≫ eqToIso
        (congrArg (fun x ↦ (⟨@Quiver.Hom.toPath O H a c x⟩ : D.HorizontalGlobular a c))
          (R.rep_cons p f)) := by
  cases p with
  | nil =>
    simp only [repIso_nil, repIso_cons_nil, rep_nil]
    have h := R.unitIso_mulIso f
    refine h.trans ?_
    exact (eqToIso_trans _ _).trans (Iso.refl_trans _).symm
  | cons p g =>
    have h := congrArg (fun e ↦ e ≪≫ R.mulIso (R.rep (p.cons g)) f)
      (D.hCompIso_refl_right (R.repIso (p.cons g)) f.toPath)
    exact h.trans ((R.repIso_cons_cons p g f).symm.trans
      (Iso.trans_refl (R.repIso ((p.cons g).cons f))).symm)

private theorem repIso_cons_hom_heq {a b c : O} (p : @Quiver.Path O H a b)
    (f : @Quiver.Hom O H b c) :
    (R.repIso (p.cons f)).hom.cell ≍
      D.vComp (D.hComp (R.repIso p).hom.cell (D.vId f.toPath))
        (R.mulIso (R.rep p) f).hom.cell := by
  have h := congrArg (fun e ↦ e.hom.cell) (R.repIso_cons p f)
  simp only [Iso.trans_hom, eqToIso.hom, HorizontalGlobular.comp_cell,
    HorizontalGlobular.eqToHom_cell, hCompIso_hom_cell, Iso.refl_hom,
    HorizontalGlobular.id_cell, vComp_cast_bottom, D.vComp_vId,
    DoubleCategoryStruct.Cell.cast_cast] at h
  grind only [DoubleCategoryStruct.Cell.cast_heq]

private theorem repIso_comp_nil_hom_heq {a b : O} (p : @Quiver.Path O H a b) :
    (R.repIso p).hom.cell ≍
      D.vComp (D.hComp (R.repIso p).hom.cell (R.unitIso b).hom.cell)
        (R.mulIso (R.rep p) (R.unit b)).hom.cell := by
  -- Keep the explicit path category and its globular categories visible to
  -- congruence closure, without installing a competing global edge instance.
  let : Category O := pathCategory O H
  let (x y : O) : Category (D.HorizontalGlobular x y) := inferInstance
  let : Bicategory D.HorizontalBicategory := inferInstance
  have hid := Quiver.pathCategory_id H b
  have h := congrArg (fun e ↦ e.hom.cell) (R.mulIso_unitIso (R.rep p))
  have t := congrArg (fun e ↦ e.hom.cell)
    (D.hCompIso_trans (R.repIso p) (Iso.refl _) (Iso.refl _) (R.unitIso b))
  have e := congrArg (fun e ↦ e.hom.cell) (D.hCompIso_id_right (R.repIso p))
  simp only [Iso.trans_hom, eqToIso.hom, Iso.refl_hom, hCompIso_hom_cell,
    HorizontalGlobular.comp_cell, HorizontalGlobular.eqToHom_cell,
    HorizontalGlobular.id_cell] at h t e
  have assoc := D.vComp_assoc
    (D.hComp (R.repIso p).hom.cell (D.vId (@Quiver.Path.nil O H b)))
    (D.hComp (D.vId (R.rep p).toPath) (R.unitIso b).hom.cell)
    (R.mulIso (R.rep p) (R.unit b)).hom.cell
  generalize hα : (R.repIso p).hom.cell = α at *
  generalize hυ : (R.unitIso b).hom.cell = υ at *
  generalize hμ : (R.mulIso (R.rep p) (R.unit b)).hom.cell = μ at *
  clear hα hυ hμ
  grind -reducible only [Cell.cast_heq, D.vComp_vId, D.vId_vComp]

private theorem repIso_comp_hom_heq {a b c : O} (p : @Quiver.Path O H a b)
    (q : @Quiver.Path O H b c) :
    (R.repIso (p.comp q)).hom.cell ≍
      D.vComp (D.hComp (R.repIso p).hom.cell (R.repIso q).hom.cell)
        (R.mulIso (R.rep p) (R.rep q)).hom.cell := by
  -- Keep the explicit path category and its globular categories visible to
  -- congruence closure, without installing a competing global edge instance.
  let : Category O := pathCategory O H
  let (x y : O) : Category (D.HorizontalGlobular x y) := inferInstance
  let : Bicategory D.HorizontalBicategory := inferInstance
  induction q with
  | nil =>
    simpa only [Quiver.Path.comp_nil, repIso_nil, rep_nil] using R.repIso_comp_nil_hom_heq p
  | @cons c d q f ih =>
    have hp := R.repIso_cons_hom_heq (p.comp q) f
    have hq := R.repIso_cons_hom_heq q f
    have hrep := R.rep_comp p q
    have hcons := R.rep_cons q f
    have hcomp := Quiver.pathCategory_comp H p q
    have hqf : edgeComp (pathCategory O H) q f.toPath = q.cons f :=
      Quiver.Path.comp_toPath_eq_cons q f
    have assoc := congrArg (fun e ↦ e.hom.cell)
      (R.mulIso_assoc (R.rep p) (R.rep q) f)
    simp only [Iso.trans_hom, eqToIso.hom, Iso.refl_hom, hCompIso_hom_cell,
      HorizontalGlobular.comp_cell, HorizontalGlobular.eqToHom_cell,
      HorizontalGlobular.id_cell] at assoc
    have interchange := D.interchange (R.repIso p).hom.cell
      (D.hComp (R.repIso q).hom.cell (D.vId f.toPath))
      (D.vId (R.rep p).toPath) (R.mulIso (R.rep q) f).hom.cell
    have interchange' := D.interchange (D.hComp (R.repIso p).hom.cell
      (R.repIso q).hom.cell) (D.vId f.toPath)
      (R.mulIso (R.rep p) (R.rep q)).hom.cell (D.vId f.toPath)
    have hc := D.hComp_assoc (R.repIso p).hom.cell (R.repIso q).hom.cell (D.vId f.toPath)
    have vassoc := D.vComp_assoc
      (D.hComp (R.repIso p).hom.cell (D.hComp (R.repIso q).hom.cell (D.vId f.toPath)))
      (D.hComp (D.vId (R.rep p).toPath) (R.mulIso (R.rep q) f).hom.cell)
      (R.mulIso (R.rep p) (R.mul (R.rep q) f)).hom.cell
    have vassoc' := D.vComp_assoc
      (D.hComp (D.hComp (R.repIso p).hom.cell (R.repIso q).hom.cell) (D.vId f.toPath))
      (D.hComp (R.mulIso (R.rep p) (R.rep q)).hom.cell (D.vId f.toPath))
      (R.mulIso (R.mul (R.rep p) (R.rep q)) f).hom.cell
    simp only [Quiver.Path.comp_cons]
    grind -reducible only [Cell.cast_heq, D.vComp_vId, D.vId_vComp]

/-- Reducing two paths separately and then their binary composite gives the
recursive comparison of the concatenation, after the equality of representatives. -/
theorem repIso_comp {a b c : O} (p : @Quiver.Path O H a b) (q : @Quiver.Path O H b c) :
    D.hCompIso (R.repIso p) (R.repIso q) ≪≫ R.mulIso (R.rep p) (R.rep q) =
      R.repIso (p.comp q) ≪≫ eqToIso
        (congrArg (fun x ↦ (⟨@Quiver.Hom.toPath O H a c x⟩ : D.HorizontalGlobular a c))
          (R.rep_comp p q)) := by
  have h := R.repIso_comp_hom_heq p q
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Iso.trans_hom, eqToIso.hom, HorizontalGlobular.comp_cell,
    HorizontalGlobular.eqToHom_cell, hCompIso_hom_cell, vComp_cast_bottom,
    D.vComp_vId, Cell.cast_cast]
  apply eq_of_heq
  exact (Cell.cast_heq _ _ _ _ _).trans
    (h.symm.trans (Cell.cast_heq _ _ _ _ _).symm)

/-- In a strict horizontal representation, the concatenation comparison reduces to the
equality isomorphism witnessing `R.rep_comp`. -/
theorem repCompIso_eq_eqToIso {a b c : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) :
    R.repCompIso p q =
      @eqToIso (D.HorizontalGenerator a c) inferInstance _ _ (R.rep_comp p.edge q.edge) := by
  apply (D.singletonFunctor a c).mapIso_injective
  apply Iso.ext
  rw [← cancel_epi (R.repIso (p.edge.comp q.edge)).hom]
  have h1 := congrArg Iso.hom (R.repIso_comp_trans_mapIso_repCompIso p q)
  have h2 := congrArg Iso.hom (R.repIso_comp p.edge q.edge)
  simp only [Iso.trans_hom] at h1 h2
  rw [h1, h2]
  -- Unfold `Bicategory.homCategory` wrappers on `eqToIso_map` along `singletonFunctor`.
  erw [eqToIso_map (D.singletonFunctor a c)]

/-- Reducing the top of a horizontal pasting agrees with reducing both tops
before pasting and applying the binary comparison. -/
theorem changeTop_repIso_comp {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeTop (R.repIso (p.comp q)) (D.hComp α β) =
      (D.changeTop (R.mulIso (R.rep p) (R.rep q))
        (D.hComp (D.changeTop (R.repIso p) α) (D.changeTop (R.repIso q) β))).cast
          (congrArg (@Quiver.Hom.toPath O H a c) (R.rep_comp p q).symm) rfl rfl rfl := by
  rw [R.changeTop_repIso_hComp α β, R.repCompIso_eq_eqToIso]
  -- Unfold `Bicategory.homCategory` wrappers on `eqToIso_map` along `singletonFunctor`.
  erw [eqToIso_map (D.singletonFunctor a c)]
  exact D.changeTop_eqToIso
    (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H a c) (R.rep_comp p q).symm)) _

/-- Reducing the bottom of a horizontal pasting agrees with reducing both
bottoms before pasting and applying the binary comparison. -/
theorem changeBottom_repIso_comp {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeBottom (R.repIso (r.comp t)) (D.hComp α β) =
      (D.changeBottom (R.mulIso (R.rep r) (R.rep t))
        (D.hComp (D.changeBottom (R.repIso r) α) (D.changeBottom (R.repIso t) β))).cast
          rfl (congrArg (@Quiver.Hom.toPath O H d f) (R.rep_comp r t).symm) rfl rfl := by
  rw [R.changeBottom_repIso_hComp α β, R.repCompIso_eq_eqToIso]
  -- Unfold `Bicategory.homCategory` wrappers on `eqToIso_map` along `singletonFunctor`.
  erw [eqToIso_map (D.singletonFunctor d f)]
  exact D.changeBottom_eqToIso
    (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H d f) (R.rep_comp r t).symm)) _

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
