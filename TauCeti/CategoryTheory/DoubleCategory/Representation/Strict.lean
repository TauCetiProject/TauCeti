/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Pasting
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Square

/-!
# Strict represented square composition

When the bicategory of represented generators is strict, its composition and identity define
an ordinary category of edges. Its coherence equalities identify the two reductions of a
triple boundary. Consequently the represented square pastings are associative and unital,
with transport along the corresponding edge equalities. Without strictness, represented
square pasting is associative up to the singleton images of the induced generator
associators (`hComp_assoc_associator` and `vComp_assoc_associator`).

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12 and Proposition 3.13.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory
open scoped Bicategory

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V}
  (R : D.HorizontalRepresentation) [Bicategory.Strict R.GeneratorBicategory]

/-- The chosen generator identities and composites form an ordinary edge category when
the induced bicategory is strict. It is supplied explicitly to avoid competing instances. -/
@[expose, instance_reducible]
def edgeCategory : Category.{h} O where
  Hom a b := @Quiver.Hom O H a b
  id := R.unit
  comp := R.mul
  id_comp {a b} f :=
    @Bicategory.Strict.id_comp R.GeneratorBicategory _ _ ⟨a⟩ ⟨b⟩ f
  comp_id {a b} f :=
    @Bicategory.Strict.comp_id R.GeneratorBicategory _ _ ⟨a⟩ ⟨b⟩ f
  assoc {a b c d} f g k :=
    @Bicategory.Strict.assoc R.GeneratorBicategory _ _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g k

@[simp]
theorem edgeCategory_id (a : O) : StrictDoubleCategory.edgeId R.edgeCategory a = R.unit a := (rfl)

@[simp]
theorem edgeCategory_comp {a b c : O} (f : @Quiver.Hom O H a b) (g : @Quiver.Hom O H b c) :
    StrictDoubleCategory.edgeComp R.edgeCategory f g = R.mul f g := (rfl)

variable {a b c d : O}

/-- The two binary reductions of a length-three path agree after the equality of chosen
composites. Strictness of the induced associator is essential to this equality. -/
theorem mulIso_assoc (f : @Quiver.Hom O H a b) (g : @Quiver.Hom O H b c)
    (k : @Quiver.Hom O H c d) :
    D.hCompIso (R.mulIso f g) (Iso.refl _) ≪≫
        R.mulIso (R.mul f g) k =
      -- Constructor congruence keeps the boundary endpoints visible to transport simplification.
      eqToIso (congrArg HorizontalGlobular.mk (Category.assoc (self := pathCategory O H) _ _ _)) ≪≫
        D.hCompIso (Iso.refl _) (R.mulIso g k) ≪≫
        R.mulIso f (R.mul g k) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk (congrArg (@Quiver.Hom.toPath O H _ _)
          (Category.assoc (self := R.edgeCategory) f g k).symm)) := by
  apply Iso.ext
  dsimp only [Iso.trans]
  rw [D.hCompIso_def, D.hCompIso_def]
  dsimp only [Functor.mapIso, Iso.prod, Iso.refl]
  have h := R.singletonPseudofunctor.mapComp_assoc_left_inv
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) f g k
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv,
    PrelaxFunctor.map₂_eqToHom] at h
  -- Compute the singleton inclusion so that whiskering is in the path hom-category.
  dsimp only [singletonPseudofunctor, BicategoryInductionData.inclusion, inductionData,
    Iso.symm_inv] at h
  exact h

/-- Reducing a chosen left identity agrees with the equality of the represented generators. -/
theorem unitIso_mulIso (f : @Quiver.Hom O H a b) :
    D.hCompIso (R.unitIso a) (Iso.refl _) ≪≫ R.mulIso (R.unit a) f =
      eqToIso (HorizontalGlobular.ext (Category.id_comp (self := pathCategory O H) _)) ≪≫
        eqToIso (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H _ _)
          (Category.id_comp (self := R.edgeCategory) f).symm)) := by
  apply Iso.ext
  dsimp only [Iso.trans]
  have h := R.singletonPseudofunctor.mapComp_id_left_inv
    (a := ⟨a⟩) (b := ⟨b⟩) f
  simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.inv,
    PrelaxFunctor.map₂_eqToHom] at h
  -- Compute the singleton inclusion before cancelling the whiskered nullary comparison.
  dsimp only [singletonPseudofunctor, BicategoryInductionData.inclusion, inductionData,
    Iso.symm_inv, Iso.symm_hom] at h
  erw [h]
  rw [D.hCompIso_def]
  dsimp only [Functor.mapIso, Iso.prod, Iso.refl]
  -- Right whiskering in the path bicategory is the existing globular whiskering functor.
  change (D.hWhiskerRight f.toPath).map (R.unitIso a).hom ≫
    (D.hWhiskerRight f.toPath).map (R.unitIso a).inv ≫ _ = _
  erw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- Reducing a chosen right identity agrees with the equality of the represented generators. -/
theorem mulIso_unitIso (f : @Quiver.Hom O H a b) :
    D.hCompIso (Iso.refl _) (R.unitIso b) ≪≫ R.mulIso f (R.unit b) =
      eqToIso (HorizontalGlobular.ext (Category.comp_id (self := pathCategory O H) _)) ≪≫
        eqToIso (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H _ _)
          (Category.comp_id (self := R.edgeCategory) f).symm)) := by
  apply Iso.ext
  dsimp only [Iso.trans]
  have h := R.singletonPseudofunctor.mapComp_id_right_inv
    (a := ⟨a⟩) (b := ⟨b⟩) f
  simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.inv,
    PrelaxFunctor.map₂_eqToHom] at h
  -- Compute the singleton inclusion before cancelling the whiskered nullary comparison.
  dsimp only [singletonPseudofunctor, BicategoryInductionData.inclusion, inductionData,
    Iso.symm_inv, Iso.symm_hom] at h
  erw [h]
  rw [D.hCompIso_def]
  dsimp only [Functor.mapIso, Iso.prod, Iso.refl]
  -- Left whiskering in the path bicategory is the existing globular whiskering functor.
  change (D.hWhiskerLeft f.toPath).map (R.unitIso b).hom ≫
    (D.hWhiskerLeft f.toPath).map (R.unitIso b).inv ≫ _ = _
  erw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end TauCeti.StrictDoubleCategory.HorizontalRepresentation

namespace TauCeti.ImplicitDoubleCategory.Representation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O : Type u} {H : Quiver.{h} O} {V : Quiver.{v} O}
  {D : ImplicitDoubleCategory.{s} O H V} (R : D.Representation)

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
  let eTop : D.HorizontalIso
      (@Quiver.Hom.toPath O H _ _ (R.horizontal.mul (R.horizontal.mul p q) r))
      (@Quiver.Hom.toPath O H _ _ (R.horizontal.mul p (R.horizontal.mul q r))) :=
    (D.singletonFunctor a d).mapIso
      (@Bicategory.associator R.horizontal.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ p q r)
  let eBot : D.HorizontalIso
      (@Quiver.Hom.toPath O H _ _ (R.horizontal.mul (R.horizontal.mul p' q') r'))
      (@Quiver.Hom.toPath O H _ _ (R.horizontal.mul p' (R.horizontal.mul q' r'))) :=
    (D.singletonFunctor e k).mapIso
      (@Bicategory.associator R.horizontal.GeneratorBicategory _ ⟨e⟩ ⟨f⟩ ⟨g⟩ ⟨k⟩ p' q' r')
  -- Fold the local abbreviations `eTop`/`eBot` and normalize `Bicategory.homCategory` to
  -- `InducedCategory.instCategory` so `simp only [hComp_def]` matches.
  change D.changeBottom eBot (D.changeTop eTop (R.hComp (R.hComp α β) γ)) = _
  simp only [hComp_def]
  rw [D.hComp_changeBottom_left, D.hComp_changeTop_left,
    D.hComp_changeBottom_right, D.hComp_changeTop_right]
  simp only [← D.changeBottom_changeTop, ← D.changeTop_trans, ← D.changeBottom_trans]
  have hTop : D.hCompIso (R.horizontal.mulIso p q) (Iso.refl _) ≪≫
      R.horizontal.mulIso (R.horizontal.mul p q) r ≪≫ eTop =
      eqToIso (congrArg HorizontalGlobular.mk (Category.assoc (self := pathCategory O H) _ _ _)) ≪≫
        D.hCompIso (Iso.refl _) (R.horizontal.mulIso q r) ≪≫
        R.horizontal.mulIso p (R.horizontal.mul q r) :=
    R.horizontal.hCompIso_mulIso_assoc p q r
  have hBot : D.hCompIso (R.horizontal.mulIso p' q') (Iso.refl _) ≪≫
      R.horizontal.mulIso (R.horizontal.mul p' q') r' ≪≫ eBot =
      eqToIso (congrArg HorizontalGlobular.mk (Category.assoc (self := pathCategory O H) _ _ _)) ≪≫
        D.hCompIso (Iso.refl _) (R.horizontal.mulIso q' r') ≪≫
        R.horizontal.mulIso p' (R.horizontal.mul q' r') :=
    R.horizontal.hCompIso_mulIso_assoc p' q' r'
  simp only [Iso.trans_assoc, hTop, hBot]
  simp only [D.changeTop_trans, D.changeBottom_trans, D.changeBottom_changeTop,
    D.changeTop_eqToIso, D.changeBottom_eqToIso, D.changeTop_cast, D.changeBottom_cast,
    D.hComp_assoc, Cell.cast_cast]
  exact eq_of_heq (Cell.cast_heq ..)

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

section Horizontal

variable [Bicategory.Strict R.horizontal.GeneratorBicategory]

/-- Horizontal represented square pasting is associative when the horizontal generator
bicategory is strict. The boundary transport uses the resulting ordinary edge category. -/
theorem hComp_assoc {a b c d e f g k : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H b c} {r : @Quiver.Hom O H c d}
    {p' : @Quiver.Hom O H e f} {q' : @Quiver.Hom O H f g} {r' : @Quiver.Hom O H g k}
    {l : @Quiver.Hom O V a e} {m : @Quiver.Hom O V b f}
    {n : @Quiver.Hom O V c g} {t : @Quiver.Hom O V d k}
    (α : D.Square p p' l m) (β : D.Square q q' m n) (γ : D.Square r r' n t) :
    R.hComp (R.hComp α β) γ =
      (R.hComp α (R.hComp β γ)).cast
        (congrArg (@Quiver.Hom.toPath O H _ _)
          (Category.assoc (self := R.horizontal.edgeCategory) p q r).symm)
        (congrArg (@Quiver.Hom.toPath O H _ _)
          (Category.assoc (self := R.horizontal.edgeCategory) p' q' r').symm) rfl rfl := by
  simp only [hComp_def]
  rw [D.hComp_changeBottom_left, D.hComp_changeTop_left,
    D.hComp_changeBottom_right, D.hComp_changeTop_right]
  simp only [D.changeBottom_changeTop, ← D.changeTop_trans, ← D.changeBottom_trans]
  simp only [R.horizontal.mulIso_assoc, D.changeTop_trans, D.changeBottom_trans,
    D.changeTop_eqToIso, D.changeBottom_eqToIso]
  simp only [D.changeTop_cast, D.changeBottom_cast, D.hComp_assoc, Cell.cast_cast]

/-- The represented horizontal identity square is a left unit for square pasting. -/
@[simp]
theorem hId_hComp {a b c d : O} {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {l : @Quiver.Hom O V a c} {r : @Quiver.Hom O V b d} (α : D.Square p q l r) :
    R.hComp (R.hId l) α = α.cast
      (congrArg (@Quiver.Hom.toPath O H _ _)
        (Category.id_comp (self := R.horizontal.edgeCategory) p).symm)
      (congrArg (@Quiver.Hom.toPath O H _ _)
        (Category.id_comp (self := R.horizontal.edgeCategory) q).symm) rfl rfl := by
  rw [hComp_def, hId_def, D.hComp_changeBottom_left, D.hComp_changeTop_left]
  simp only [D.changeBottom_changeTop, ← D.changeTop_trans, ← D.changeBottom_trans]
  simp only [R.horizontal.unitIso_mulIso, D.changeTop_trans, D.changeBottom_trans,
    D.changeTop_eqToIso, D.changeBottom_eqToIso]
  simp only [D.hId_hComp, Cell.cast_cast]

/-- The represented horizontal identity square is a right unit for square pasting. -/
@[simp]
theorem hComp_hId {a b c d : O} {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {l : @Quiver.Hom O V a c} {r : @Quiver.Hom O V b d} (α : D.Square p q l r) :
    R.hComp α (R.hId r) = α.cast
      (congrArg (@Quiver.Hom.toPath O H _ _)
        (Category.comp_id (self := R.horizontal.edgeCategory) p).symm)
      (congrArg (@Quiver.Hom.toPath O H _ _)
        (Category.comp_id (self := R.horizontal.edgeCategory) q).symm) rfl rfl := by
  rw [hComp_def, hId_def, D.hComp_changeBottom_right, D.hComp_changeTop_right]
  simp only [D.changeBottom_changeTop, ← D.changeTop_trans, ← D.changeBottom_trans]
  simp only [R.horizontal.mulIso_unitIso, D.changeTop_trans, D.changeBottom_trans,
    D.changeTop_eqToIso, D.changeBottom_eqToIso]
  simp only [D.hComp_hId, Cell.cast_cast]

end Horizontal

section Vertical

variable [Bicategory.Strict R.vertical.GeneratorBicategory]

/-- Vertical represented square pasting is associative when the vertical generator
bicategory is strict. -/
theorem vComp_assoc {a b c d e f g k : O}
    {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {r : @Quiver.Hom O H e f} {t : @Quiver.Hom O H g k}
    {l : @Quiver.Hom O V a c} {m : @Quiver.Hom O V c e} {n : @Quiver.Hom O V e g}
    {l' : @Quiver.Hom O V b d} {m' : @Quiver.Hom O V d f} {n' : @Quiver.Hom O V f k}
    (α : D.Square p q l l') (β : D.Square q r m m') (γ : D.Square r t n n') :
    R.vComp (R.vComp α β) γ =
      (R.vComp α (R.vComp β γ)).cast rfl rfl
        (congrArg (@Quiver.Hom.toPath O V _ _)
          (Category.assoc (self := R.vertical.edgeCategory) l m n).symm)
        (congrArg (@Quiver.Hom.toPath O V _ _)
          (Category.assoc (self := R.vertical.edgeCategory) l' m' n').symm) := by
  have h := R.transpose.hComp_assoc α β γ
  erw [transpose_hComp, transpose_hComp, transpose_hComp, transpose_hComp,
    DoubleCategoryStruct.transpose_cast] at h
  exact h

/-- The represented vertical identity square is a left unit for square pasting. -/
@[simp]
theorem vId_vComp {a b c d : O} {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {l : @Quiver.Hom O V a c} {r : @Quiver.Hom O V b d} (α : D.Square p q l r) :
    R.vComp (R.vId p) α = α.cast rfl rfl
      (congrArg (@Quiver.Hom.toPath O V _ _)
        (Category.id_comp (self := R.vertical.edgeCategory) l).symm)
      (congrArg (@Quiver.Hom.toPath O V _ _)
        (Category.id_comp (self := R.vertical.edgeCategory) r).symm) := by
  have h := R.transpose.hId_hComp α
  erw [transpose_hComp, transpose_hId, DoubleCategoryStruct.transpose_cast] at h
  exact h

/-- The represented vertical identity square is a right unit for square pasting. -/
@[simp]
theorem vComp_vId {a b c d : O} {p : @Quiver.Hom O H a b} {q : @Quiver.Hom O H c d}
    {l : @Quiver.Hom O V a c} {r : @Quiver.Hom O V b d} (α : D.Square p q l r) :
    R.vComp α (R.vId q) = α.cast rfl rfl
      (congrArg (@Quiver.Hom.toPath O V _ _)
        (Category.comp_id (self := R.vertical.edgeCategory) l).symm)
      (congrArg (@Quiver.Hom.toPath O V _ _)
        (Category.comp_id (self := R.vertical.edgeCategory) r).symm) := by
  have h := R.transpose.hComp_hId α
  erw [transpose_hComp, transpose_hId, DoubleCategoryStruct.transpose_cast] at h
  exact h

end Vertical

end TauCeti.ImplicitDoubleCategory.Representation
