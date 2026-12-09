/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation

/-!
# Reducing the four boundaries of a cell

A chosen representation replaces every path by a singleton through an invertible
globular cell. Applying these comparisons on all four sides gives an equivalence
between arbitrary path cells and squares on their represented generators. The
inverse restores the original paths, including empty paths.

When a generator bicategory is strict, reduction respects pasting in its
direction. These formulas identify path cells with singleton-boundary squares
compatibly with both pastings, for use in expansion and extraction.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Proposition 3.13.
-/

public section

universe s u h v

namespace TauCeti.ImplicitDoubleCategory.Representation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O : Type u} {H : Quiver.{h} O} {V : Quiver.{v} O}
  {D : ImplicitDoubleCategory.{s} O H V} (R : D.Representation)

/-- Replace all four paths by their represented generators. The inverse changes
all four boundaries back, retaining the original paths rather than only their composites. -/
def reduceCellEquiv {a b c d : O} (p : @Quiver.Path O H a b)
    (q : @Quiver.Path O H c d) (l : @Quiver.Path O V a c) (r : @Quiver.Path O V b d) :
    D.Cell p q l r ≃ D.Square (R.horizontal.rep p) (R.horizontal.rep q)
      (R.vertical.rep l) (R.vertical.rep r) where
  toFun α := D.changeBottom (R.horizontal.repIso q)
    (D.changeTop (R.horizontal.repIso p)
      (D.changeRight (R.vertical.repIso r) (D.changeLeft (R.vertical.repIso l) α)))
  invFun α := D.changeLeft (R.vertical.repIso l).symm
    (D.changeRight (R.vertical.repIso r).symm
      (D.changeTop (R.horizontal.repIso p).symm
        (D.changeBottom (R.horizontal.repIso q).symm α)))
  left_inv α := by simp
  right_inv α := by simp

/-- The forward reduction pastes the four recursive representation comparisons. -/
theorem reduceCellEquiv_apply {a b c d : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H c d} {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (α : D.Cell p q l r) :
    R.reduceCellEquiv p q l r α = D.changeBottom (R.horizontal.repIso q)
      (D.changeTop (R.horizontal.repIso p)
        (D.changeRight (R.vertical.repIso r) (D.changeLeft (R.vertical.repIso l) α))) := (rfl)

/-- The inverse reduction uses the inverse of each recursive comparison. -/
theorem reduceCellEquiv_symm_apply {a b c d : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H c d} {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (α : D.Square (R.horizontal.rep p) (R.horizontal.rep q)
      (R.vertical.rep l) (R.vertical.rep r)) :
    (R.reduceCellEquiv p q l r).symm α = D.changeLeft (R.vertical.repIso l).symm
      (D.changeRight (R.vertical.repIso r).symm
        (D.changeTop (R.horizontal.repIso p).symm
          (D.changeBottom (R.horizontal.repIso q).symm α))) := (rfl)

/-- Reducing singleton boundaries fixes every square. -/
@[simp]
theorem reduceCellEquiv_toPath {a b c d : O} {p : @Quiver.Hom O H a b}
    {q : @Quiver.Hom O H c d} {l : @Quiver.Hom O V a c} {r : @Quiver.Hom O V b d}
    (α : D.Square p q l r) :
    R.reduceCellEquiv (@Quiver.Hom.toPath O H _ _ p) (@Quiver.Hom.toPath O H _ _ q)
      (@Quiver.Hom.toPath O V _ _ l) (@Quiver.Hom.toPath O V _ _ r) α = α := by
  rw [reduceCellEquiv_apply]
  simp only [Quiver.Hom.toPath, HorizontalRepresentation.repIso_cons_nil]
  -- `repIso_cons_nil` uses explicit cons/nil paths; the refl laws use `Hom.toPath`.
  erw [D.changeLeft_refl, D.changeRight_refl, D.changeTop_refl, D.changeBottom_refl]

/-- Reduction commutes with transposition, which exchanges the two pairs of
boundary changes. -/
theorem reduceCellEquiv_transpose {a b c d : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H c d} {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}
    (α : D.Cell p q l r) :
    R.transpose.reduceCellEquiv l r p q α = R.reduceCellEquiv p q l r α := by
  dsimp only [reduceCellEquiv, Equiv.coe_fn_mk, Representation.transpose]
  -- Unfold the transposed globular cell families to match the boundary-change laws.
  erw [← D.changeLeft_eq_transpose_changeTop, ← D.changeRight_eq_transpose_changeBottom]
  erw [D.transpose.changeLeft_eq_transpose_changeTop,
    D.transpose.changeRight_eq_transpose_changeBottom]
  simp only [StrictDoubleCategory.transpose_transpose]
  rw [D.changeLeft_changeBottom, D.changeRight_changeBottom,
    D.changeLeft_changeTop, D.changeRight_changeTop]

/-- The horizontal identity reduces to the represented horizontal identity on
the representative of its vertical path. -/
-- Used explicitly: simp normalizes the represented empty boundaries before matching.
theorem reduceCellEquiv_hId {a b : O} (l : @Quiver.Path O V a b) :
    R.reduceCellEquiv (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H b) l l (D.hId l) =
      R.hId (R.vertical.rep l) := by
  rw [reduceCellEquiv_apply, D.changeRight_changeLeft_hId, hId_def]
  simp only [HorizontalRepresentation.repIso_nil]
  -- Globular comparisons use cons/nil singletons; the identity formula uses `Hom.toPath`.
  rfl

/-- The vertical identity reduces to the represented vertical identity on the
representative of its horizontal path. -/
-- Used explicitly: simp normalizes the represented empty boundaries before matching.
theorem reduceCellEquiv_vId {a b : O} (p : @Quiver.Path O H a b) :
    R.reduceCellEquiv p p .nil .nil (D.vId p) = R.vId (R.horizontal.rep p) := by
  have h := R.transpose.reduceCellEquiv_hId p
  -- `Representation.transpose` exchanges the chosen representations; its cells are unchanged.
  erw [R.reduceCellEquiv_transpose, R.transpose_hId] at h
  exact h

/-- Reducing a recursive horizontal comparison gives the vertical identity square
on its representative. This also covers the chosen binary and nullary comparisons. -/
-- Used explicitly: simp normalizes the represented empty boundaries before matching.
theorem reduceCellEquiv_repIso_hom {a b : O} (p : @Quiver.Path O H a b) :
    R.reduceCellEquiv p (@Quiver.Hom.toPath O H a b (R.horizontal.rep p))
      (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V b)
      (R.horizontal.repIso p).hom.cell = R.vId (R.horizontal.rep p) := by
  rw [reduceCellEquiv_apply]
  simp only [Quiver.Hom.toPath, HorizontalRepresentation.repIso_cons_nil]
  -- Match the explicit cons/nil singleton with `Hom.toPath` in the refl law.
  erw [D.changeBottom_refl]
  -- The same singleton unfolding identifies the cell types in the commutation laws.
  erw [← D.changeRight_changeTop, ← D.changeLeft_changeTop, vId_def]
  have h := congrArg HorizontalGlobular.Hom.cell (R.horizontal.repIso p).inv_hom_id
  simp only [HorizontalGlobular.comp_cell, HorizontalGlobular.id_cell] at h
  -- `changeTop_def` computes as globular composition after unfolding its cell family.
  erw [D.changeTop_def]
  -- Globular identity cells use `Hom.toPath`, whereas the goal uses cons/nil.
  erw [h]
  simp only [HorizontalRepresentation.repIso_nil]
  -- Globular comparisons use cons/nil singletons; the identity formula uses `Hom.toPath`.
  rfl

/-- Reducing a recursive vertical comparison gives the horizontal identity
square on its representative. -/
-- Used explicitly: simp normalizes the represented empty boundaries before matching.
theorem reduceCellEquiv_vertical_repIso_hom {a b : O} (l : @Quiver.Path O V a b) :
    R.reduceCellEquiv (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H b)
      l (@Quiver.Hom.toPath O V a b (R.vertical.rep l))
      (R.vertical.repIso l).hom.cell = R.hId (R.vertical.rep l) := by
  have h := R.transpose.reduceCellEquiv_repIso_hom l
  -- Unfold `Representation.transpose` to identify its horizontal comparison with the vertical one.
  erw [R.reduceCellEquiv_transpose] at h
  have ht := R.transpose.transpose_hId (R.vertical.rep l)
  simp only [StrictDoubleCategory.transpose_transpose] at ht
  exact h.trans ht.symm

/-- The inverse reduction on a square whose four boundaries are chosen identity generators
restores empty path boundaries via the four inverse nullary comparisons. -/
theorem reduceCellEquiv_symm_nil {a : O}
    (α : D.Square (R.horizontal.unit a) (R.horizontal.unit a)
      (R.vertical.unit a) (R.vertical.unit a)) :
    (R.reduceCellEquiv (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H a)
      (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V a)).symm α =
      D.changeLeft (R.vertical.unitIso a).symm
        (D.changeRight (R.vertical.unitIso a).symm
          (D.changeTop (R.horizontal.unitIso a).symm
            (D.changeBottom (R.horizontal.unitIso a).symm α))) := by
  -- Unfold semireducible path-representation definitions on empty paths.
  erw [reduceCellEquiv_symm_apply]
  simp only [HorizontalRepresentation.repIso_nil]
  rfl

/-- Reducing a horizontal globular cell pastes the two vertical nullary comparisons on the
left and right boundaries. -/
theorem reduceCellEquiv_nil_vertical {a b : O}
    {p q : @Quiver.Path O H a b}
    (α : D.Cell p q (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V b)) :
    R.reduceCellEquiv p q (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V b) α =
      D.changeBottom (R.horizontal.repIso q)
        (D.changeTop (R.horizontal.repIso p)
          (D.changeRight (R.vertical.unitIso b)
            (D.changeLeft (R.vertical.unitIso a) α))) := by
  -- Unfold semireducible path-representation definitions on empty vertical boundaries.
  erw [reduceCellEquiv_apply]
  simp only [HorizontalRepresentation.repIso_nil]
  rfl

/-- Reducing a vertical globular cell pastes the two horizontal nullary comparisons on the
top and bottom boundaries. -/
theorem reduceCellEquiv_nil_horizontal {a c : O}
    {l r : @Quiver.Path O V a c}
    (α : D.Cell (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H c) l r) :
    R.reduceCellEquiv (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H c) l r α =
      D.changeBottom (R.horizontal.unitIso c)
        (D.changeTop (R.horizontal.unitIso a)
          (D.changeRight (R.vertical.repIso r)
            (D.changeLeft (R.vertical.repIso l) α))) := by
  -- Unfold semireducible path-representation definitions on empty horizontal boundaries.
  erw [reduceCellEquiv_apply]
  simp only [HorizontalRepresentation.repIso_nil]
  rfl

/-- Reducing a cell with four empty path boundaries pastes the four chosen nullary
comparisons. -/
theorem reduceCellEquiv_nil {a : O}
    (α : D.Cell (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H a)
      (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V a)) :
    R.reduceCellEquiv (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H a)
      (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V a) α =
      D.changeBottom (R.horizontal.unitIso a)
        (D.changeTop (R.horizontal.unitIso a)
          (D.changeRight (R.vertical.unitIso a)
            (D.changeLeft (R.vertical.unitIso a) α))) := by
  rw [R.reduceCellEquiv_nil_vertical]
  simp only [HorizontalRepresentation.repIso_nil]
  -- Empty-path representatives and singleton notation unfold to the unit boundaries.
  rfl

/-- Reducing a cell with a top path ending in two generators factors its top boundary through the
whiskered prefix comparison followed by the outer binary comparison. -/
theorem reduceCellEquiv_top_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O H a b) (s : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d)
    {q : @Quiver.Path O H e g} {l : @Quiver.Path O V a e} {r : @Quiver.Path O V d g}
    (α : D.Cell (@Quiver.Path.cons O H a c d
      (@Quiver.Path.cons O H a b c t s) h)
      q l r) :
    R.reduceCellEquiv (@Quiver.Path.cons O H a c d
        (@Quiver.Path.cons O H a b c t s) h)
        q l r α =
      D.changeBottom (R.horizontal.repIso q)
        (D.changeTop (R.horizontal.mulIso (R.horizontal.rep (@Quiver.Path.cons O H a b c t s)) h)
          (D.changeTop ((D.hWhiskerRight (@Quiver.Hom.toPath O H c d h)).mapIso
              (R.horizontal.repIso (@Quiver.Path.cons O H a b c t s)))
            (D.changeRight (R.vertical.repIso r) (D.changeLeft (R.vertical.repIso l) α)))) := by
  -- Unfold semireducible path-composition and representative definitions when matching boundaries.
  erw [reduceCellEquiv_apply, HorizontalRepresentation.repIso_cons_cons,
    D.changeTop_trans]
  rfl

/-- Inverse reduction restores a top path ending in two generators via the inverse outer
and whiskered prefix comparisons. -/
theorem reduceCellEquiv_symm_top_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O H a b) (s : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d)
    {q : @Quiver.Path O H e g} {l : @Quiver.Path O V a e} {r : @Quiver.Path O V d g}
    (α : D.Square (R.horizontal.mul (R.horizontal.rep (@Quiver.Path.cons O H a b c t s)) h)
      (R.horizontal.rep q)
      (R.vertical.rep l) (R.vertical.rep r)) :
    (R.reduceCellEquiv (@Quiver.Path.cons O H a c d
        (@Quiver.Path.cons O H a b c t s) h)
        q l r).symm α =
      D.changeLeft (R.vertical.repIso l).symm
        (D.changeRight (R.vertical.repIso r).symm
          (D.changeTop ((D.hWhiskerRight (@Quiver.Hom.toPath O H c d h)).mapIso
              (R.horizontal.repIso (@Quiver.Path.cons O H a b c t s))).symm
            (D.changeTop (R.horizontal.mulIso (R.horizontal.rep (@Quiver.Path.cons O H a b c t s))
              h).symm
              (D.changeBottom (R.horizontal.repIso q).symm α)))) := by
  -- Unfold semireducible path-composition and representative definitions when matching boundaries.
  erw [reduceCellEquiv_symm_apply, HorizontalRepresentation.repIso_cons_cons,
    ← D.changeTop_trans]
  rfl

/-- Reducing a cell with a bottom path ending in two generators factors its bottom boundary
through the whiskered prefix comparison followed by the outer binary comparison. -/
theorem reduceCellEquiv_bottom_cons_cons {a b c d e g : O}
    {p : @Quiver.Path O H a b}
    (t : @Quiver.Path O H c d) (s : @Quiver.Hom O H d e) (h : @Quiver.Hom O H e g)
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b g}
    (α : D.Cell p (@Quiver.Path.cons O H c e g
      (@Quiver.Path.cons O H c d e t s) h)
      l r) :
    R.reduceCellEquiv p (@Quiver.Path.cons O H c e g
        (@Quiver.Path.cons O H c d e t s) h)
        l r α =
      D.changeBottom (R.horizontal.mulIso (R.horizontal.rep (@Quiver.Path.cons O H c d e t s)) h)
        (D.changeBottom ((D.hWhiskerRight (@Quiver.Hom.toPath O H e g h)).mapIso
            (R.horizontal.repIso (@Quiver.Path.cons O H c d e t s)))
          (D.changeTop (R.horizontal.repIso p)
            (D.changeRight (R.vertical.repIso r) (D.changeLeft (R.vertical.repIso l) α)))) := by
  -- Unfold semireducible path-composition and representative definitions when matching boundaries.
  erw [reduceCellEquiv_apply, HorizontalRepresentation.repIso_cons_cons,
    D.changeBottom_trans]
  rfl

/-- Inverse reduction restores a bottom path ending in two generators via the inverse outer
and whiskered prefix comparisons. -/
theorem reduceCellEquiv_symm_bottom_cons_cons {a b c d e g : O}
    {p : @Quiver.Path O H a b}
    (t : @Quiver.Path O H c d) (s : @Quiver.Hom O H d e) (h : @Quiver.Hom O H e g)
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b g}
    (α : D.Square (R.horizontal.rep p) (R.horizontal.mul (R.horizontal.rep (@Quiver.Path.cons O H
      c d e t s)) h)
      (R.vertical.rep l) (R.vertical.rep r)) :
    (R.reduceCellEquiv p (@Quiver.Path.cons O H c e g
        (@Quiver.Path.cons O H c d e t s) h)
        l r).symm α =
      D.changeLeft (R.vertical.repIso l).symm
        (D.changeRight (R.vertical.repIso r).symm
          (D.changeTop (R.horizontal.repIso p).symm
            (D.changeBottom ((D.hWhiskerRight (@Quiver.Hom.toPath O H e g h)).mapIso
                (R.horizontal.repIso (@Quiver.Path.cons O H c d e t s))).symm
              (D.changeBottom (R.horizontal.mulIso (R.horizontal.rep (@Quiver.Path.cons O H c d e
                t s)) h).symm α)))) := by
  -- Unfold semireducible path-composition and representative definitions when matching boundaries.
  erw [reduceCellEquiv_symm_apply, HorizontalRepresentation.repIso_cons_cons,
    ← D.changeBottom_trans]
  rfl

/-- Reduction factors a left path ending in two generators
through the whiskered prefix comparison and the outer binary comparison. -/
theorem reduceCellEquiv_left_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O V a b) (s : @Quiver.Hom O V b c) (h : @Quiver.Hom O V c d)
    {p : @Quiver.Path O H a e} {q : @Quiver.Path O H d g}
    {r : @Quiver.Path O V e g}
    (α : D.Cell p q (@Quiver.Path.cons O V a c d (@Quiver.Path.cons O V a b c t s) h) r) :
    R.reduceCellEquiv p q (@Quiver.Path.cons O V a c d (@Quiver.Path.cons O V a b c t s) h) r α =
      D.changeBottom (R.horizontal.repIso q)
        (D.changeTop (R.horizontal.repIso p)
          (D.changeRight (R.vertical.repIso r)
            (D.changeLeft (R.vertical.mulIso (R.vertical.rep (@Quiver.Path.cons O V a b c t s)) h)
              (D.changeLeft ((D.transpose.hWhiskerRight (@Quiver.Hom.toPath O V c d h)).mapIso
                  (R.vertical.repIso (@Quiver.Path.cons O V a b c t s))) α)))) := by
  -- Unfold the vertical comparison through the transposed horizontal representation.
  erw [reduceCellEquiv_apply, HorizontalRepresentation.repIso_cons_cons,
    D.changeLeft_trans]
  -- Singleton notation in the comparison computes to the same path boundaries.
  rfl

/-- Inverse reduction restores a left path ending in two generators
through the whiskered prefix comparison and the outer binary comparison. -/
theorem reduceCellEquiv_symm_left_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O V a b) (s : @Quiver.Hom O V b c) (h : @Quiver.Hom O V c d)
    {p : @Quiver.Path O H a e} {q : @Quiver.Path O H d g}
    {r : @Quiver.Path O V e g}
    (α : D.Square (R.horizontal.rep p) (R.horizontal.rep q) (R.vertical.rep (@Quiver.Path.cons O V
      a c d (@Quiver.Path.cons O V a b c t s) h)) (R.vertical.rep r)) :
    (R.reduceCellEquiv p q (@Quiver.Path.cons O V a c d (@Quiver.Path.cons O V a b c t s) h)
      r).symm α =
      D.changeLeft (((D.transpose.hWhiskerRight (@Quiver.Hom.toPath O V c d h)).mapIso
            (R.vertical.repIso (@Quiver.Path.cons O V a b c t s))).symm)
        (D.changeLeft ((R.vertical.mulIso (R.vertical.rep (@Quiver.Path.cons O V a b c t s))
          h).symm)
          (D.changeRight ((R.vertical.repIso r).symm)
            (D.changeTop ((R.horizontal.repIso p).symm)
              (D.changeBottom ((R.horizontal.repIso q).symm) α)))) := by
  -- Unfold the vertical comparison through the transposed horizontal representation.
  erw [reduceCellEquiv_symm_apply, HorizontalRepresentation.repIso_cons_cons,
    ← D.changeLeft_trans]
  -- Singleton notation in the comparison computes to the same path boundaries.
  rfl

/-- Reduction factors a right path ending in two generators
through the whiskered prefix comparison and the outer binary comparison. -/
theorem reduceCellEquiv_right_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O V c d) (s : @Quiver.Hom O V d e) (h : @Quiver.Hom O V e g)
    {p : @Quiver.Path O H a c} {q : @Quiver.Path O H b g}
    {l : @Quiver.Path O V a b}
    (α : D.Cell p q l (@Quiver.Path.cons O V c e g (@Quiver.Path.cons O V c d e t s) h)) :
    R.reduceCellEquiv p q l (@Quiver.Path.cons O V c e g (@Quiver.Path.cons O V c d e t s) h) α =
      D.changeBottom (R.horizontal.repIso q)
        (D.changeTop (R.horizontal.repIso p)
          (D.changeRight (R.vertical.mulIso (R.vertical.rep (@Quiver.Path.cons O V c d e t s)) h)
            (D.changeRight ((D.transpose.hWhiskerRight (@Quiver.Hom.toPath O V e g h)).mapIso
                (R.vertical.repIso (@Quiver.Path.cons O V c d e t s)))
              (D.changeLeft (R.vertical.repIso l) α)))) := by
  -- Unfold the vertical comparison through the transposed horizontal representation.
  erw [reduceCellEquiv_apply, HorizontalRepresentation.repIso_cons_cons,
    D.changeRight_trans]
  -- Singleton notation in the comparison computes to the same path boundaries.
  rfl

/-- Inverse reduction restores a right path ending in two generators
through the whiskered prefix comparison and the outer binary comparison. -/
theorem reduceCellEquiv_symm_right_cons_cons {a b c d e g : O}
    (t : @Quiver.Path O V c d) (s : @Quiver.Hom O V d e) (h : @Quiver.Hom O V e g)
    {p : @Quiver.Path O H a c} {q : @Quiver.Path O H b g}
    {l : @Quiver.Path O V a b}
    (α : D.Square (R.horizontal.rep p) (R.horizontal.rep q) (R.vertical.rep l) (R.vertical.rep
      (@Quiver.Path.cons O V c e g (@Quiver.Path.cons O V c d e t s) h))) :
    (R.reduceCellEquiv p q l (@Quiver.Path.cons O V c e g (@Quiver.Path.cons O V c d e t s)
      h)).symm α =
      D.changeLeft ((R.vertical.repIso l).symm)
        (D.changeRight (((D.transpose.hWhiskerRight (@Quiver.Hom.toPath O V e g h)).mapIso
              (R.vertical.repIso (@Quiver.Path.cons O V c d e t s))).symm)
          (D.changeRight ((R.vertical.mulIso (R.vertical.rep (@Quiver.Path.cons O V c d e t s))
            h).symm)
            (D.changeTop ((R.horizontal.repIso p).symm)
              (D.changeBottom ((R.horizontal.repIso q).symm) α)))) := by
  -- Unfold the vertical comparison through the transposed horizontal representation.
  erw [reduceCellEquiv_symm_apply, HorizontalRepresentation.repIso_cons_cons,
    ← D.changeRight_trans]
  -- Singleton notation in the comparison computes to the same path boundaries.
  rfl

/-- Reducing a horizontal pasting agrees with pasting the reduced squares horizontally
after adjusting both outer boundaries by `repCompIso`, without strictness. -/
theorem reduceCellEquiv_hComp_repCompIso {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a d} {m : @Quiver.Path O V b e} {n : @Quiver.Path O V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeBottom ((D.singletonFunctor d f).mapIso (R.horizontal.repCompIso ⟨r⟩ ⟨t⟩))
        (D.changeTop ((D.singletonFunctor a c).mapIso (R.horizontal.repCompIso ⟨p⟩ ⟨q⟩))
          (R.reduceCellEquiv (@Quiver.Path.comp O H a b c p q)
            (@Quiver.Path.comp O H d e f r t) l n (D.hComp α β))) =
      R.hComp (R.reduceCellEquiv p r l m α) (R.reduceCellEquiv q t m n β) := by
  rw [reduceCellEquiv_apply, reduceCellEquiv_apply, reduceCellEquiv_apply, hComp_def]
  rw [D.changeLeft_hComp, D.changeRight_hComp,
    ← D.changeBottom_changeTop ((D.singletonFunctor a c).mapIso (R.horizontal.repCompIso ⟨p⟩ ⟨q⟩))
      (R.horizontal.repIso (@Quiver.Path.comp O H _ _ _ r t)),
    R.horizontal.changeTop_repIso_comp_repCompIso,
    D.changeBottom_changeTop (R.horizontal.mulIso (R.horizontal.rep p) (R.horizontal.rep q)),
    D.changeBottom_changeTop (R.horizontal.mulIso (R.horizontal.rep p) (R.horizontal.rep q)),
    R.horizontal.changeBottom_repIso_comp_repCompIso]
  simp only [D.changeBottom_changeTop, D.hComp_changeBottom_changeBottom,
    D.hComp_changeTop_changeTop, ← D.changeBottom_trans, ← D.changeTop_trans]
  congr 2
  conv_rhs =>
    rw [D.changeRight_changeLeft, ← D.changeLeft_hComp, ← D.changeRight_hComp,
      D.hComp_changeRight_changeLeft]
  rw [D.changeRight_hComp, D.changeLeft_hComp]

/-- Reducing a vertical pasting agrees with pasting the reduced squares vertically
after adjusting both outer vertical boundaries by `repCompIso`, without strictness. -/
theorem reduceCellEquiv_vComp_repCompIso {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d} {r : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b d}
    {n : @Quiver.Path O V c e} {t : @Quiver.Path O V d f}
    (α : D.Cell p q l m) (β : D.Cell q r n t) :
    D.changeRight ((D.transpose.singletonFunctor b f).mapIso (R.vertical.repCompIso ⟨m⟩ ⟨t⟩))
        (D.changeLeft ((D.transpose.singletonFunctor a e).mapIso (R.vertical.repCompIso ⟨l⟩ ⟨n⟩))
          (R.reduceCellEquiv p r (@Quiver.Path.comp O V a c e l n)
            (@Quiver.Path.comp O V b d f m t) (D.vComp α β))) =
      R.vComp (R.reduceCellEquiv p q l m α) (R.reduceCellEquiv q r n t β) := by
  have h := R.transpose.reduceCellEquiv_hComp_repCompIso α β
  erw [R.reduceCellEquiv_transpose, R.reduceCellEquiv_transpose,
    R.reduceCellEquiv_transpose, R.transpose_hComp] at h
  erw [D.changeLeft_eq_transpose_changeTop, D.changeRight_eq_transpose_changeBottom]
  exact h

open scoped Bicategory in
/-- Without strictness, reassociating horizontal represented square pasting conjugates the
top and bottom boundaries by the singleton images of the induced associator. -/
theorem hComp_assoc_associator {a b c d e f g k : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H b c} {r : @Quiver.Hom O H c d}
    {p' : @Quiver.Hom O H e f} {q' : @Quiver.Hom O H f g} {r' : @Quiver.Hom O H g k}
    {l : @Quiver.Hom O V a e} {m : @Quiver.Hom O V b f}
    {n : @Quiver.Hom O V c g} {t : @Quiver.Hom O V d k}
    (α : D.Square p p' l m) (β : D.Square q q' m n) (γ : D.Square r r' n t) :
    D.changeBottom ((D.singletonFunctor e k).mapIso
          (@Bicategory.associator R.horizontal.GeneratorBicategory _ ⟨e⟩ ⟨f⟩ ⟨g⟩ ⟨k⟩ p' q' r'))
        (D.changeTop ((D.singletonFunctor a d).mapIso
            (@Bicategory.associator R.horizontal.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ p q r))
          (R.hComp (R.hComp α β) γ)) =
      R.hComp α (R.hComp β γ) := by
  erw [hComp_def, hComp_def, hComp_def, hComp_def]
  erw [D.hComp_changeBottom_left, D.hComp_changeTop_left,
    D.hComp_changeBottom_right, D.hComp_changeTop_right]
  repeat erw [← D.changeBottom_changeTop]
  erw [← D.changeTop_trans, ← D.changeTop_trans, ← D.changeBottom_trans, ← D.changeBottom_trans]
  erw [R.horizontal.hCompIso_mulIso_assoc, R.horizontal.hCompIso_mulIso_assoc]
  erw [D.changeTop_trans, D.changeTop_trans, D.changeBottom_trans, D.changeBottom_trans]
  conv_lhs =>
    erw [D.changeBottom_changeTop (R.horizontal.mulIso p (R.horizontal.mul q r)),
      D.changeBottom_changeTop (D.hCompIso (Iso.refl _) (R.horizontal.mulIso q r))]
  congr 4
  rw [D.changeTop_eqToIso, D.changeBottom_eqToIso, D.hComp_assoc]
  exact eq_of_heq ((Cell.cast_heq ..).trans (Cell.cast_heq ..))

open scoped Bicategory in
/-- Without strictness, reassociating vertical represented square pasting conjugates the
left and right boundaries by the singleton images of the induced vertical associator. -/
theorem vComp_assoc_associator {a b c d e f g k : O}
    {p : @Quiver.Hom O H a e} {p' : @Quiver.Hom O H b f}
    {q' : @Quiver.Hom O H c g} {r' : @Quiver.Hom O H d k}
    {l : @Quiver.Hom O V a b} {m : @Quiver.Hom O V b c} {n : @Quiver.Hom O V c d}
    {l' : @Quiver.Hom O V e f} {m' : @Quiver.Hom O V f g} {n' : @Quiver.Hom O V g k}
    (α : D.Square p p' l l') (β : D.Square p' q' m m') (γ : D.Square q' r' n n') :
    D.changeRight ((D.transpose.singletonFunctor e k).mapIso
          (@Bicategory.associator R.vertical.GeneratorBicategory _ ⟨e⟩ ⟨f⟩ ⟨g⟩ ⟨k⟩ l' m' n'))
        (D.changeLeft ((D.transpose.singletonFunctor a d).mapIso
            (@Bicategory.associator R.vertical.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ l m n))
          (R.vComp (R.vComp α β) γ)) =
      R.vComp α (R.vComp β γ) := by
  have h := R.transpose.hComp_assoc_associator α β γ
  erw [R.transpose_hComp, R.transpose_hComp, R.transpose_hComp, R.transpose_hComp] at h
  erw [D.changeLeft_eq_transpose_changeTop, D.changeRight_eq_transpose_changeBottom]
  exact h

variable [Bicategory.Strict R.horizontal.GeneratorBicategory]
  [Bicategory.Strict R.vertical.GeneratorBicategory]

omit [Bicategory.Strict R.vertical.GeneratorBicategory] in
/-- Horizontal reduction is compatible with pasting. The two concatenated
representatives are identified with the binary composites by strictness. -/
theorem reduceCellEquiv_hComp {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a d} {m : @Quiver.Path O V b e} {n : @Quiver.Path O V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    R.reduceCellEquiv (@Quiver.Path.comp O H a b c p q)
      (@Quiver.Path.comp O H d e f r t) l n (D.hComp α β) =
      (R.hComp (R.reduceCellEquiv p r l m α) (R.reduceCellEquiv q t m n β)).cast
        (congrArg (@Quiver.Hom.toPath O H a c) (R.horizontal.rep_comp p q).symm)
        (congrArg (@Quiver.Hom.toPath O H d f) (R.horizontal.rep_comp r t).symm) rfl rfl := by
  have h := R.reduceCellEquiv_hComp_repCompIso α β
  rw [R.horizontal.repCompIso_eq_eqToIso, R.horizontal.repCompIso_eq_eqToIso,
    eqToIso_map, eqToIso_map, D.changeTop_eqToIso, D.changeBottom_cast,
    D.changeBottom_eqToIso, Cell.cast_cast] at h
  apply eq_of_heq
  exact (Cell.cast_heq _ _ _ _ _).symm.trans ((heq_of_eq h).trans (Cell.cast_heq _ _ _ _ _).symm)

omit [Bicategory.Strict R.horizontal.GeneratorBicategory] in
/-- Vertical reduction is compatible with pasting, by the horizontal law in the
transposed double category. -/
theorem reduceCellEquiv_vComp {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d} {r : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b d}
    {n : @Quiver.Path O V c e} {t : @Quiver.Path O V d f}
    (α : D.Cell p q l m) (β : D.Cell q r n t) :
    R.reduceCellEquiv p r (@Quiver.Path.comp O V a c e l n)
      (@Quiver.Path.comp O V b d f m t) (D.vComp α β) =
      (R.vComp (R.reduceCellEquiv p q l m α) (R.reduceCellEquiv q r n t β)).cast
        rfl rfl (congrArg (@Quiver.Hom.toPath O V a e) (R.vertical.rep_comp l n).symm)
        (congrArg (@Quiver.Hom.toPath O V b f) (R.vertical.rep_comp m t).symm) := by
  have h := R.transpose.reduceCellEquiv_hComp α β
  -- The transposed path-cell families compute to the original vertical cell families.
  erw [R.reduceCellEquiv_transpose, R.reduceCellEquiv_transpose,
    R.reduceCellEquiv_transpose, R.transpose_hComp] at h
  exact h.trans (DoubleCategoryStruct.transpose_cast _ _ _ _ _ _)

end TauCeti.ImplicitDoubleCategory.Representation
