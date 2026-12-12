/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Reduction

/-!
# Weak coherence of represented squares without strictness

In a represented implicit double category whose induced generator bicategories are not assumed
strict, represented square composition `R.hComp` and `R.vComp` satisfies the associativity and
unit laws up to the derived unitors and associators of `R.horizontal.GeneratorBicategory` and
`R.vertical.GeneratorBicategory`. Similarly, reducing triple path pastings along `reduceCellEquiv`
commutes with the two parenthesized triple concatenation comparisons `repCompIso`.

These non-strict coherence identities specialize to the strict associativity and unit laws when
the generator bicategories are strict, and supply the represented associativity laws used by the
general mates isomorphism.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3, Remark 3.5, and Proposition 3.13.
-/

public section

universe s u h v

namespace TauCeti.ImplicitDoubleCategory.Representation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory

variable {O : Type u} {H : Quiver.{h} O} {V : Quiver.{v} O}
  {D : ImplicitDoubleCategory.{s} O H V} (R : D.Representation)

/-! ### Generator-boundary naturality of represented square pasting -/

section Naturality

/-- Changing the top generator of the left factor in `R.hComp` pulls out as right whiskering
in the horizontal generator bicategory. -/
theorem hComp_changeTop_left {a b c d x y : O}
    {p p' : @Quiver.Hom O H a b} {q : @Quiver.Hom O H b c}
    {r : @Quiver.Hom O H d x} {t : @Quiver.Hom O H x y}
    {l : @Quiver.Hom O V a d} {m : @Quiver.Hom O V b x} {n : @Quiver.Hom O V c y}
    (ep : @Iso (D.HorizontalGenerator a b) inferInstance p p')
    (α : D.Square p r l m) (β : D.Square q t m n) :
    R.hComp (D.changeTop ((D.singletonFunctor a b).mapIso ep) α) β =
      D.changeTop ((D.singletonFunctor a c).mapIso
          (@Bicategory.whiskerRightIso R.horizontal.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ p p' ep q))
        (R.hComp α β) := by
  simp only [hComp_def]
  rw [D.hComp_changeTop_left]
  -- Move `changeBottom` outside all `changeTop` layers so the inverse `mulIso`s cancel.
  erw [R.horizontal.singletonFunctor_mapIso_whiskerRightIso, D.changeTop_trans,
    D.changeTop_trans, ← D.changeBottom_changeTop, ← D.changeBottom_changeTop,
    D.changeTop_symm_changeTop, D.hCompIso_refl_right, ← D.changeTop_trans,
    D.changeTop_trans, ← D.changeBottom_changeTop]
  rfl

/-- Changing the top generator of the right factor in `R.hComp` pulls out as left whiskering
in the horizontal generator bicategory. -/
theorem hComp_changeTop_right {a b c d x y : O}
    {p : @Quiver.Hom O H a b} {q q' : @Quiver.Hom O H b c}
    {r : @Quiver.Hom O H d x} {t : @Quiver.Hom O H x y}
    {l : @Quiver.Hom O V a d} {m : @Quiver.Hom O V b x} {n : @Quiver.Hom O V c y}
    (eq : @Iso (D.HorizontalGenerator b c) inferInstance q q')
    (α : D.Square p r l m) (β : D.Square q t m n) :
    R.hComp α (D.changeTop ((D.singletonFunctor b c).mapIso eq) β) =
      D.changeTop ((D.singletonFunctor a c).mapIso
          (@Bicategory.whiskerLeftIso R.horizontal.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ p q q' eq))
        (R.hComp α β) := by
  simp only [hComp_def]
  rw [D.hComp_changeTop_right]
  -- Move `changeBottom` outside all `changeTop` layers so the inverse `mulIso`s cancel.
  erw [R.horizontal.singletonFunctor_mapIso_whiskerLeftIso, D.changeTop_trans,
    D.changeTop_trans, ← D.changeBottom_changeTop, ← D.changeBottom_changeTop,
    D.changeTop_symm_changeTop, D.hCompIso_refl_left, ← D.changeTop_trans,
    D.changeTop_trans, ← D.changeBottom_changeTop]
  rfl

/-- Changing the bottom generator of the left factor in `R.hComp` pulls out as right whiskering
in the horizontal generator bicategory. -/
theorem hComp_changeBottom_left {a b c d x y : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H b c}
    {r r' : @Quiver.Hom O H d x} {t : @Quiver.Hom O H x y}
    {l : @Quiver.Hom O V a d} {m : @Quiver.Hom O V b x} {n : @Quiver.Hom O V c y}
    (er : @Iso (D.HorizontalGenerator d x) inferInstance r r')
    (α : D.Square p r l m) (β : D.Square q t m n) :
    R.hComp (D.changeBottom ((D.singletonFunctor d x).mapIso er) α) β =
      D.changeBottom ((D.singletonFunctor d y).mapIso
          (@Bicategory.whiskerRightIso R.horizontal.GeneratorBicategory _ ⟨d⟩ ⟨x⟩ ⟨y⟩ r r' er t))
        (R.hComp α β) := by
  simp only [hComp_def]
  rw [D.hComp_changeBottom_left, ← D.changeBottom_changeTop, ← D.changeBottom_trans]
  -- `GeneratorBicategory` has `Bicategory.homCategory` rather than `InducedCategory.instCategory`.
  erw [R.horizontal.singletonFunctor_mapIso_whiskerRightIso, D.changeBottom_trans,
    D.changeBottom_trans, D.hCompIso_refl_right, D.changeBottom_symm_changeBottom,
    ← D.changeBottom_trans]
  rfl

/-- Changing the bottom generator of the right factor in `R.hComp` pulls out as left whiskering
in the horizontal generator bicategory. -/
theorem hComp_changeBottom_right {a b c d x y : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H b c}
    {r : @Quiver.Hom O H d x} {t t' : @Quiver.Hom O H x y}
    {l : @Quiver.Hom O V a d} {m : @Quiver.Hom O V b x} {n : @Quiver.Hom O V c y}
    (et : @Iso (D.HorizontalGenerator x y) inferInstance t t')
    (α : D.Square p r l m) (β : D.Square q t m n) :
    R.hComp α (D.changeBottom ((D.singletonFunctor x y).mapIso et) β) =
      D.changeBottom ((D.singletonFunctor d y).mapIso
          (@Bicategory.whiskerLeftIso R.horizontal.GeneratorBicategory _ ⟨d⟩ ⟨x⟩ ⟨y⟩ r t t' et))
        (R.hComp α β) := by
  simp only [hComp_def]
  rw [D.hComp_changeBottom_right, ← D.changeBottom_changeTop, ← D.changeBottom_trans]
  -- `GeneratorBicategory` has `Bicategory.homCategory` rather than `InducedCategory.instCategory`.
  erw [R.horizontal.singletonFunctor_mapIso_whiskerLeftIso, D.changeBottom_trans,
    D.changeBottom_trans, D.hCompIso_refl_left, D.changeBottom_symm_changeBottom,
    ← D.changeBottom_trans]
  rfl

/-- Changing the left generator of the top factor in `R.vComp` pulls out as right whiskering
in the vertical generator bicategory. -/
theorem vComp_changeLeft_left {a b c d x y : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d} {r : @Quiver.Hom O H x y}
    {l l' : @Quiver.Hom O V a c} {m : @Quiver.Hom O V b d}
    {n : @Quiver.Hom O V c x} {t : @Quiver.Hom O V d y}
    (el : @Iso (D.transpose.HorizontalGenerator a c) inferInstance l l')
    (α : D.Square p q l m) (β : D.Square q r n t) :
    R.vComp (D.changeLeft ((D.transpose.singletonFunctor a c).mapIso el) α) β =
      D.changeLeft ((D.transpose.singletonFunctor a x).mapIso
          (@Bicategory.whiskerRightIso R.vertical.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨x⟩ l l' el n))
        (R.vComp α β) := by
  have h := R.transpose.hComp_changeTop_left el α β
  -- Transposition exchanges `hComp`/`changeTop` with `vComp`/`changeLeft`.
  erw [← D.changeLeft_eq_transpose_changeTop,
    ← D.changeLeft_eq_transpose_changeTop, transpose_hComp, transpose_hComp] at h
  exact h

/-- Changing the left generator of the bottom factor in `R.vComp` pulls out as left whiskering
in the vertical generator bicategory. -/
theorem vComp_changeLeft_right {a b c d x y : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d} {r : @Quiver.Hom O H x y}
    {l : @Quiver.Hom O V a c} {m : @Quiver.Hom O V b d}
    {n n' : @Quiver.Hom O V c x} {t : @Quiver.Hom O V d y}
    (en : @Iso (D.transpose.HorizontalGenerator c x) inferInstance n n')
    (α : D.Square p q l m) (β : D.Square q r n t) :
    R.vComp α (D.changeLeft ((D.transpose.singletonFunctor c x).mapIso en) β) =
      D.changeLeft ((D.transpose.singletonFunctor a x).mapIso
          (@Bicategory.whiskerLeftIso R.vertical.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨x⟩ l n n' en))
        (R.vComp α β) := by
  have h := R.transpose.hComp_changeTop_right en α β
  -- Transposition exchanges `hComp`/`changeTop` with `vComp`/`changeLeft`.
  erw [← D.changeLeft_eq_transpose_changeTop,
    ← D.changeLeft_eq_transpose_changeTop, transpose_hComp, transpose_hComp] at h
  exact h

/-- Changing the right generator of the top factor in `R.vComp` pulls out as right whiskering
in the vertical generator bicategory. -/
theorem vComp_changeRight_left {a b c d x y : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d} {r : @Quiver.Hom O H x y}
    {l : @Quiver.Hom O V a c} {m m' : @Quiver.Hom O V b d}
    {n : @Quiver.Hom O V c x} {t : @Quiver.Hom O V d y}
    (em : @Iso (D.transpose.HorizontalGenerator b d) inferInstance m m')
    (α : D.Square p q l m) (β : D.Square q r n t) :
    R.vComp (D.changeRight ((D.transpose.singletonFunctor b d).mapIso em) α) β =
      D.changeRight ((D.transpose.singletonFunctor b y).mapIso
          (@Bicategory.whiskerRightIso R.vertical.GeneratorBicategory _ ⟨b⟩ ⟨d⟩ ⟨y⟩ m m' em t))
        (R.vComp α β) := by
  have h := R.transpose.hComp_changeBottom_left em α β
  -- Transposition exchanges `hComp`/`changeBottom` with `vComp`/`changeRight`.
  erw [← D.changeRight_eq_transpose_changeBottom,
    ← D.changeRight_eq_transpose_changeBottom, transpose_hComp, transpose_hComp] at h
  exact h

/-- Changing the right generator of the bottom factor in `R.vComp` pulls out as left whiskering
in the vertical generator bicategory. -/
theorem vComp_changeRight_right {a b c d x y : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d} {r : @Quiver.Hom O H x y}
    {l : @Quiver.Hom O V a c} {m : @Quiver.Hom O V b d}
    {n : @Quiver.Hom O V c x} {t t' : @Quiver.Hom O V d y}
    (et : @Iso (D.transpose.HorizontalGenerator d y) inferInstance t t')
    (α : D.Square p q l m) (β : D.Square q r n t) :
    R.vComp α (D.changeRight ((D.transpose.singletonFunctor d y).mapIso et) β) =
      D.changeRight ((D.transpose.singletonFunctor b y).mapIso
          (@Bicategory.whiskerLeftIso R.vertical.GeneratorBicategory _ ⟨b⟩ ⟨d⟩ ⟨y⟩ m t t' et))
        (R.vComp α β) := by
  have h := R.transpose.hComp_changeBottom_right et α β
  -- Transposition exchanges `hComp`/`changeBottom` with `vComp`/`changeRight`.
  erw [← D.changeRight_eq_transpose_changeBottom,
    ← D.changeRight_eq_transpose_changeBottom, transpose_hComp, transpose_hComp] at h
  exact h

end Naturality

/-! ### Weak associativity and unit laws of represented squares -/

section WeakLaws

private theorem changeTop_hCompIso_cancel {a b c d e : O}
    {p p' : @Quiver.Path O H a b} {q q' : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {l : @Quiver.Path O V a d} {m : @Quiver.Path O V c e}
    {ep : (⟨p⟩ : D.HorizontalGlobular a b) ≅ ⟨p'⟩}
    {ep' : (⟨p'⟩ : D.HorizontalGlobular a b) ≅ ⟨p⟩}
    {eq : (⟨q⟩ : D.HorizontalGlobular b c) ≅ ⟨q'⟩}
    {eq' : (⟨q'⟩ : D.HorizontalGlobular b c) ≅ ⟨q⟩}
    (hp : ep ≪≫ ep' = Iso.refl _) (hq : eq ≪≫ eq' = Iso.refl _)
    (α : D.Cell (@Quiver.Path.comp O H a b c p q) r l m) :
    D.changeTop (D.hCompIso ep' eq') (D.changeTop (D.hCompIso ep eq) α) = α := by
  rw [← D.changeTop_trans, ← D.hCompIso_trans, hp, hq, D.hCompIso_refl_left,
    Functor.mapIso_refl]
  erw [D.changeTop_refl]

private theorem changeBottom_hCompIso_cancel {a b c d e : O}
    {p : @Quiver.Path O H a b} {q q' : @Quiver.Path O H c d}
    {r r' : @Quiver.Path O H d e} {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b e}
    {eq : (⟨q⟩ : D.HorizontalGlobular c d) ≅ ⟨q'⟩}
    {eq' : (⟨q'⟩ : D.HorizontalGlobular c d) ≅ ⟨q⟩}
    {er : (⟨r⟩ : D.HorizontalGlobular d e) ≅ ⟨r'⟩}
    {er' : (⟨r'⟩ : D.HorizontalGlobular d e) ≅ ⟨r⟩}
    (hq : eq ≪≫ eq' = Iso.refl _) (hr : er ≪≫ er' = Iso.refl _)
    (α : D.Cell p (@Quiver.Path.comp O H c d e q r) l m) :
    D.changeBottom (D.hCompIso eq' er') (D.changeBottom (D.hCompIso eq er) α) = α := by
  rw [← D.changeBottom_trans, ← D.hCompIso_trans, hq, hr, D.hCompIso_refl_left,
    Functor.mapIso_refl]
  erw [D.changeBottom_refl]

/-- Horizontal represented square pasting satisfies associativity up to the derived
associator of `R.horizontal.GeneratorBicategory`, without assuming strictness. -/
theorem changeBottom_changeTop_associator_hComp {a b c d x y z w : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H b c} {r : @Quiver.Hom O H c d}
    {p' : @Quiver.Hom O H x y} {q' : @Quiver.Hom O H y z} {r' : @Quiver.Hom O H z w}
    {l : @Quiver.Hom O V a x} {m : @Quiver.Hom O V b y}
    {n : @Quiver.Hom O V c z} {t : @Quiver.Hom O V d w}
    (α : D.Square p p' l m) (β : D.Square q q' m n) (γ : D.Square r r' n t) :
    D.changeBottom ((D.singletonFunctor x w).mapIso
        (@Bicategory.associator R.horizontal.GeneratorBicategory _ ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨w⟩ p' q' r'))
      (D.changeTop ((D.singletonFunctor a d).mapIso
          (@Bicategory.associator R.horizontal.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ p q r))
        (R.hComp (R.hComp α β) γ)) =
      R.hComp α (R.hComp β γ) := by
  -- `GeneratorBicategory` hom-categories require default transparency when matching `mapIso`.
  erw [R.horizontal.singletonFunctor_mapIso_associator p q r,
    R.horizontal.singletonFunctor_mapIso_associator p' q' r',
    hComp_def, hComp_def, hComp_def, hComp_def,
    D.hComp_changeBottom_left, D.hComp_changeTop_left,
    D.hComp_changeBottom_right, D.hComp_changeTop_right]
  repeat' erw [D.changeBottom_changeTop]
  repeat' erw [D.changeTop_trans]
  repeat' erw [D.changeBottom_trans]
  erw [D.changeTop_changeTop_symm, D.changeBottom_changeBottom_symm]
  erw [changeTop_hCompIso_cancel (D := D) (Iso.self_symm_id _) (Iso.refl_trans _),
    changeBottom_hCompIso_cancel (D := D) (Iso.self_symm_id _) (Iso.refl_trans _)]
  erw [D.changeTop_eqToIso, D.changeBottom_eqToIso, D.hComp_assoc]
  repeat' erw [D.changeBottom_cast]
  repeat' erw [D.changeTop_cast]

/-- The represented horizontal identity square is a left unit up to the derived left unitor
of `R.horizontal.GeneratorBicategory`, without assuming strictness. -/
theorem changeBottom_changeTop_leftUnitor_hId_hComp {a b c d : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {l : @Quiver.Hom O V a c} {r : @Quiver.Hom O V b d} (α : D.Square p q l r) :
    D.changeBottom ((D.singletonFunctor c d).mapIso
        (@Bicategory.leftUnitor R.horizontal.GeneratorBicategory _ ⟨c⟩ ⟨d⟩ q))
      (D.changeTop ((D.singletonFunctor a b).mapIso
          (@Bicategory.leftUnitor R.horizontal.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ p))
        (R.hComp (R.hId l) α)) = α := by
  -- `GeneratorBicategory` hom-categories require default transparency when matching `mapIso`.
  erw [R.horizontal.singletonFunctor_mapIso_leftUnitor p,
    R.horizontal.singletonFunctor_mapIso_leftUnitor q,
    hComp_def, hId_def, D.hComp_changeBottom_left, D.hComp_changeTop_left]
  repeat' erw [D.changeBottom_changeTop]
  repeat' erw [D.changeTop_trans]
  repeat' erw [D.changeBottom_trans]
  erw [D.changeTop_changeTop_symm, D.changeBottom_changeBottom_symm]
  erw [changeTop_hCompIso_cancel (D := D) (Iso.self_symm_id _) (Iso.refl_trans _),
    changeBottom_hCompIso_cancel (D := D) (Iso.self_symm_id _) (Iso.refl_trans _)]
  erw [D.changeTop_eqToIso, D.changeBottom_eqToIso, D.hId_hComp, Cell.cast_cast]
  rfl

/-- The represented horizontal identity square is a right unit up to the derived right unitor
of `R.horizontal.GeneratorBicategory`, without assuming strictness. -/
theorem changeBottom_changeTop_rightUnitor_hComp_hId {a b c d : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {l : @Quiver.Hom O V a c} {r : @Quiver.Hom O V b d} (α : D.Square p q l r) :
    D.changeBottom ((D.singletonFunctor c d).mapIso
        (@Bicategory.rightUnitor R.horizontal.GeneratorBicategory _ ⟨c⟩ ⟨d⟩ q))
      (D.changeTop ((D.singletonFunctor a b).mapIso
          (@Bicategory.rightUnitor R.horizontal.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ p))
        (R.hComp α (R.hId r))) = α := by
  -- `GeneratorBicategory` hom-categories require default transparency when matching `mapIso`.
  erw [R.horizontal.singletonFunctor_mapIso_rightUnitor p,
    R.horizontal.singletonFunctor_mapIso_rightUnitor q,
    hComp_def, hId_def, D.hComp_changeBottom_right, D.hComp_changeTop_right]
  repeat' erw [D.changeBottom_changeTop]
  repeat' erw [D.changeTop_trans]
  repeat' erw [D.changeBottom_trans]
  erw [D.changeTop_changeTop_symm, D.changeBottom_changeBottom_symm]
  erw [changeTop_hCompIso_cancel (D := D) (Iso.refl_trans _) (Iso.self_symm_id _),
    changeBottom_hCompIso_cancel (D := D) (Iso.refl_trans _) (Iso.self_symm_id _)]
  erw [D.changeTop_eqToIso, D.changeBottom_eqToIso, D.hComp_hId, Cell.cast_cast]
  rfl

/-- Vertical represented square pasting satisfies associativity up to the derived
associator of `R.vertical.GeneratorBicategory`, without assuming strictness. -/
theorem changeRight_changeLeft_associator_vComp {a b c d x y z w : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {r : @Quiver.Hom O H x y} {t : @Quiver.Hom O H z w}
    {l : @Quiver.Hom O V a c} {m : @Quiver.Hom O V c x} {n : @Quiver.Hom O V x z}
    {l' : @Quiver.Hom O V b d} {m' : @Quiver.Hom O V d y} {n' : @Quiver.Hom O V y w}
    (α : D.Square p q l l') (β : D.Square q r m m') (γ : D.Square r t n n') :
    D.changeRight ((D.transpose.singletonFunctor b w).mapIso
        (@Bicategory.associator R.vertical.GeneratorBicategory _ ⟨b⟩ ⟨d⟩ ⟨y⟩ ⟨w⟩ l' m' n'))
      (D.changeLeft ((D.transpose.singletonFunctor a z).mapIso
          (@Bicategory.associator R.vertical.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨x⟩ ⟨z⟩ l m n))
        (R.vComp (R.vComp α β) γ)) =
      R.vComp α (R.vComp β γ) := by
  have h := R.transpose.changeBottom_changeTop_associator_hComp α β γ
  -- Transposition exchanges `hComp`/`changeTop`/`changeBottom` with
  -- `vComp`/`changeLeft`/`changeRight`.
  erw [transpose_hComp, transpose_hComp, transpose_hComp, transpose_hComp,
    ← D.changeLeft_eq_transpose_changeTop, ← D.changeRight_eq_transpose_changeBottom] at h
  exact h

/-- The represented vertical identity square is a left unit up to the derived left unitor
of `R.vertical.GeneratorBicategory`, without assuming strictness. -/
theorem changeRight_changeLeft_leftUnitor_vId_vComp {a b c d : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {l : @Quiver.Hom O V a c} {r : @Quiver.Hom O V b d} (α : D.Square p q l r) :
    D.changeRight ((D.transpose.singletonFunctor b d).mapIso
        (@Bicategory.leftUnitor R.vertical.GeneratorBicategory _ ⟨b⟩ ⟨d⟩ r))
      (D.changeLeft ((D.transpose.singletonFunctor a c).mapIso
          (@Bicategory.leftUnitor R.vertical.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ l))
        (R.vComp (R.vId p) α)) = α := by
  have h := R.transpose.changeBottom_changeTop_leftUnitor_hId_hComp α
  -- Transposition exchanges `hComp`/`hId`/`changeTop`/`changeBottom` with
  -- `vComp`/`vId`/`changeLeft`/`changeRight`.
  erw [transpose_hComp, transpose_hId, ← D.changeLeft_eq_transpose_changeTop,
    ← D.changeRight_eq_transpose_changeBottom] at h
  exact h

/-- The represented vertical identity square is a right unit up to the derived right unitor
of `R.vertical.GeneratorBicategory`, without assuming strictness. -/
theorem changeRight_changeLeft_rightUnitor_vComp_vId {a b c d : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {l : @Quiver.Hom O V a c} {r : @Quiver.Hom O V b d} (α : D.Square p q l r) :
    D.changeRight ((D.transpose.singletonFunctor b d).mapIso
        (@Bicategory.rightUnitor R.vertical.GeneratorBicategory _ ⟨b⟩ ⟨d⟩ r))
      (D.changeLeft ((D.transpose.singletonFunctor a c).mapIso
          (@Bicategory.rightUnitor R.vertical.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ l))
        (R.vComp α (R.vId q))) = α := by
  have h := R.transpose.changeBottom_changeTop_rightUnitor_hComp_hId α
  -- Transposition exchanges `hComp`/`hId`/`changeTop`/`changeBottom` with
  -- `vComp`/`vId`/`changeLeft`/`changeRight`.
  erw [transpose_hComp, transpose_hId, ← D.changeLeft_eq_transpose_changeTop,
    ← D.changeRight_eq_transpose_changeBottom] at h
  exact h

end WeakLaws

/-! ### Triple path-pasting reduction via `repCompIso` -/

section TripleReduction

/-- Reducing a left-associated triple horizontal pasting commutes with the left-associated
triple concatenation comparison `repCompIso`, without assuming strictness. -/
theorem changeBottom_changeTop_repCompIso_reduceCellEquiv_hComp_left {a b c d x y z w : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c} {r : @Quiver.Path O H c d}
    {p' : @Quiver.Path O H x y} {q' : @Quiver.Path O H y z} {r' : @Quiver.Path O H z w}
    {l : @Quiver.Path O V a x} {m : @Quiver.Path O V b y}
    {n : @Quiver.Path O V c z} {t : @Quiver.Path O V d w}
    (α : D.Cell p p' l m) (β : D.Cell q q' m n) (γ : D.Cell r r' n t) :
    D.changeBottom ((D.singletonFunctor x w).mapIso
        (R.horizontal.repCompIso ⟨@Quiver.Path.comp O H x y z p' q'⟩ ⟨r'⟩ ≪≫
          @Bicategory.whiskerRightIso R.horizontal.GeneratorBicategory _ ⟨x⟩ ⟨z⟩ ⟨w⟩ _ _
            (R.horizontal.repCompIso ⟨p'⟩ ⟨q'⟩) (R.horizontal.rep r')))
      (D.changeTop ((D.singletonFunctor a d).mapIso
          (R.horizontal.repCompIso ⟨@Quiver.Path.comp O H a b c p q⟩ ⟨r⟩ ≪≫
            @Bicategory.whiskerRightIso R.horizontal.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩ _ _
              (R.horizontal.repCompIso ⟨p⟩ ⟨q⟩) (R.horizontal.rep r)))
        (R.reduceCellEquiv
          (@Quiver.Path.comp O H a c d (@Quiver.Path.comp O H a b c p q) r)
          (@Quiver.Path.comp O H x z w (@Quiver.Path.comp O H x y z p' q') r') l t
          (D.hComp (D.hComp α β) γ))) =
      R.hComp (R.hComp (R.reduceCellEquiv p p' l m α) (R.reduceCellEquiv q q' m n β))
        (R.reduceCellEquiv r r' n t γ) := by
  -- `GeneratorBicategory` hom-categories require `erw` for `mapIso_trans`.
  erw [(D.singletonFunctor x w).mapIso_trans, (D.singletonFunctor a d).mapIso_trans,
    D.changeTop_trans, D.changeBottom_trans]
  rw [D.changeBottom_changeTop, R.changeBottom_changeTop_repCompIso_reduceCellEquiv_hComp]
  erw [← R.hComp_changeTop_left, ← R.hComp_changeBottom_left]
  rw [R.changeBottom_changeTop_repCompIso_reduceCellEquiv_hComp]

/-- Reducing a right-associated triple horizontal pasting commutes with the right-associated
triple concatenation comparison `repCompIso`, without assuming strictness. -/
theorem changeBottom_changeTop_repCompIso_reduceCellEquiv_hComp_right {a b c d x y z w : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c} {r : @Quiver.Path O H c d}
    {p' : @Quiver.Path O H x y} {q' : @Quiver.Path O H y z} {r' : @Quiver.Path O H z w}
    {l : @Quiver.Path O V a x} {m : @Quiver.Path O V b y}
    {n : @Quiver.Path O V c z} {t : @Quiver.Path O V d w}
    (α : D.Cell p p' l m) (β : D.Cell q q' m n) (γ : D.Cell r r' n t) :
    D.changeBottom ((D.singletonFunctor x w).mapIso
        (R.horizontal.repCompIso ⟨p'⟩ ⟨@Quiver.Path.comp O H y z w q' r'⟩ ≪≫
          @Bicategory.whiskerLeftIso R.horizontal.GeneratorBicategory _ ⟨x⟩ ⟨y⟩ ⟨w⟩
            (R.horizontal.rep p') _ _ (R.horizontal.repCompIso ⟨q'⟩ ⟨r'⟩)))
      (D.changeTop ((D.singletonFunctor a d).mapIso
          (R.horizontal.repCompIso ⟨p⟩ ⟨@Quiver.Path.comp O H b c d q r⟩ ≪≫
            @Bicategory.whiskerLeftIso R.horizontal.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
              (R.horizontal.rep p) _ _ (R.horizontal.repCompIso ⟨q⟩ ⟨r⟩)))
        (R.reduceCellEquiv
          (@Quiver.Path.comp O H a b d p (@Quiver.Path.comp O H b c d q r))
          (@Quiver.Path.comp O H x y w p' (@Quiver.Path.comp O H y z w q' r')) l t
          (D.hComp α (D.hComp β γ)))) =
      R.hComp (R.reduceCellEquiv p p' l m α)
        (R.hComp (R.reduceCellEquiv q q' m n β) (R.reduceCellEquiv r r' n t γ)) := by
  -- `GeneratorBicategory` hom-categories require `erw` for `mapIso_trans`.
  erw [(D.singletonFunctor x w).mapIso_trans, (D.singletonFunctor a d).mapIso_trans,
    D.changeTop_trans, D.changeBottom_trans]
  rw [D.changeBottom_changeTop, R.changeBottom_changeTop_repCompIso_reduceCellEquiv_hComp]
  erw [← R.hComp_changeTop_right, ← R.hComp_changeBottom_right]
  rw [R.changeBottom_changeTop_repCompIso_reduceCellEquiv_hComp]

/-- Reducing a left-associated triple vertical pasting commutes with the left-associated
triple concatenation comparison `repCompIso`, without assuming strictness. -/
theorem changeRight_changeLeft_repCompIso_reduceCellEquiv_vComp_left {a b c d x y z w : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {r : @Quiver.Path O H x y} {t : @Quiver.Path O H z w}
    {l : @Quiver.Path O V a c} {m : @Quiver.Path O V c x} {n : @Quiver.Path O V x z}
    {l' : @Quiver.Path O V b d} {m' : @Quiver.Path O V d y} {n' : @Quiver.Path O V y w}
    (α : D.Cell p q l l') (β : D.Cell q r m m') (γ : D.Cell r t n n') :
    D.changeRight ((D.transpose.singletonFunctor b w).mapIso
        (R.vertical.repCompIso ⟨@Quiver.Path.comp O V b d y l' m'⟩ ⟨n'⟩ ≪≫
          @Bicategory.whiskerRightIso R.vertical.GeneratorBicategory _ ⟨b⟩ ⟨y⟩ ⟨w⟩ _ _
            (R.vertical.repCompIso ⟨l'⟩ ⟨m'⟩) (R.vertical.rep n')))
      (D.changeLeft ((D.transpose.singletonFunctor a z).mapIso
          (R.vertical.repCompIso ⟨@Quiver.Path.comp O V a c x l m⟩ ⟨n⟩ ≪≫
            @Bicategory.whiskerRightIso R.vertical.GeneratorBicategory _ ⟨a⟩ ⟨x⟩ ⟨z⟩ _ _
              (R.vertical.repCompIso ⟨l⟩ ⟨m⟩) (R.vertical.rep n)))
        (R.reduceCellEquiv p t
          (@Quiver.Path.comp O V a x z (@Quiver.Path.comp O V a c x l m) n)
          (@Quiver.Path.comp O V b y w (@Quiver.Path.comp O V b d y l' m') n')
          (D.vComp (D.vComp α β) γ))) =
      R.vComp (R.vComp (R.reduceCellEquiv p q l l' α) (R.reduceCellEquiv q r m m' β))
        (R.reduceCellEquiv r t n n' γ) := by
  -- `GeneratorBicategory` hom-categories require `erw` for `mapIso_trans`.
  erw [(D.transpose.singletonFunctor b w).mapIso_trans,
    (D.transpose.singletonFunctor a z).mapIso_trans, D.changeLeft_trans, D.changeRight_trans]
  rw [D.changeRight_changeLeft, R.changeRight_changeLeft_repCompIso_reduceCellEquiv_vComp]
  erw [← R.vComp_changeLeft_left, ← R.vComp_changeRight_left]
  rw [R.changeRight_changeLeft_repCompIso_reduceCellEquiv_vComp]

/-- Reducing a right-associated triple vertical pasting commutes with the right-associated
triple concatenation comparison `repCompIso`, without assuming strictness. -/
theorem changeRight_changeLeft_repCompIso_reduceCellEquiv_vComp_right {a b c d x y z w : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {r : @Quiver.Path O H x y} {t : @Quiver.Path O H z w}
    {l : @Quiver.Path O V a c} {m : @Quiver.Path O V c x} {n : @Quiver.Path O V x z}
    {l' : @Quiver.Path O V b d} {m' : @Quiver.Path O V d y} {n' : @Quiver.Path O V y w}
    (α : D.Cell p q l l') (β : D.Cell q r m m') (γ : D.Cell r t n n') :
    D.changeRight ((D.transpose.singletonFunctor b w).mapIso
        (R.vertical.repCompIso ⟨l'⟩ ⟨@Quiver.Path.comp O V d y w m' n'⟩ ≪≫
          @Bicategory.whiskerLeftIso R.vertical.GeneratorBicategory _ ⟨b⟩ ⟨d⟩ ⟨w⟩
            (R.vertical.rep l') _ _ (R.vertical.repCompIso ⟨m'⟩ ⟨n'⟩)))
      (D.changeLeft ((D.transpose.singletonFunctor a z).mapIso
          (R.vertical.repCompIso ⟨l⟩ ⟨@Quiver.Path.comp O V c x z m n⟩ ≪≫
            @Bicategory.whiskerLeftIso R.vertical.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨z⟩
              (R.vertical.rep l) _ _ (R.vertical.repCompIso ⟨m⟩ ⟨n⟩)))
        (R.reduceCellEquiv p t
          (@Quiver.Path.comp O V a c z l (@Quiver.Path.comp O V c x z m n))
          (@Quiver.Path.comp O V b d w l' (@Quiver.Path.comp O V d y w m' n'))
          (D.vComp α (D.vComp β γ)))) =
      R.vComp (R.reduceCellEquiv p q l l' α)
        (R.vComp (R.reduceCellEquiv q r m m' β) (R.reduceCellEquiv r t n n' γ)) := by
  -- `GeneratorBicategory` hom-categories require `erw` for `mapIso_trans`.
  erw [(D.transpose.singletonFunctor b w).mapIso_trans,
    (D.transpose.singletonFunctor a z).mapIso_trans, D.changeLeft_trans, D.changeRight_trans]
  rw [D.changeRight_changeLeft, R.changeRight_changeLeft_repCompIso_reduceCellEquiv_vComp]
  erw [← R.vComp_changeLeft_right, ← R.vComp_changeRight_right]
  rw [R.changeRight_changeLeft_repCompIso_reduceCellEquiv_vComp]

end TripleReduction

end TauCeti.ImplicitDoubleCategory.Representation
