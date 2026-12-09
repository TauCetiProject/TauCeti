/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Pasting
public import Mathlib.CategoryTheory.Whiskering

/-!
# Concatenation comparisons for represented paths

In a horizontal representation, the representative of a concatenation need not
equal the binary composite of the representatives. There is instead a canonical
isomorphism: expand the representative back to the concatenated path, reduce
its two factors separately, and apply the chosen binary comparison. The
comparison is natural in both globular cells and includes empty paths. Its
singleton and empty cases recover the binary comparison, associator and unitors
of the represented generator bicategory. Naturality uses Mathlib's product and
whiskering of natural isomorphisms.

Applying these constructions to the transpose gives their vertical counterparts.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definitions 3.1–3.3 and
  Remark 3.5.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory

open CategoryTheory

/-- The underlying globular morphism of an equality morphism between horizontal generators
is the equality morphism between their singleton paths. -/
theorem horizontalGenerator_eqToHom_hom {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
    {D : StrictDoubleCategory.{s} O (pathCategory O H) V} {a b : O}
    {f g : D.HorizontalGenerator a b} (h : f = g) :
    (@eqToHom (D.HorizontalGenerator a b) _ f g h).hom =
      eqToHom (congrArg (fun x ↦
        (⟨@Quiver.Hom.toPath O H _ _ x⟩ : D.HorizontalGlobular a b)) h) := by
  subst h
  simp

namespace HorizontalRepresentation

open scoped Bicategory

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V}
  (R : D.HorizontalRepresentation)

/-- Reducing concatenated paths is naturally isomorphic to composing their
reduced generators. Both paths may be empty. -/
def repCompComparison (a b c : O) :
    D.hCompFunctor ⋙ R.repFunctor a c ≅
      (R.repFunctor a b).prod (R.repFunctor b c) ⋙ R.compFunctor a b c :=
  let e₀ : (𝟭 (D.HorizontalGlobular a b)).prod (𝟭 (D.HorizontalGlobular b c)) ≅
      (R.repFunctor a b ⋙ D.singletonFunctor a b).prod
        (R.repFunctor b c ⋙ D.singletonFunctor b c) :=
    NatIso.prod (R.repComparison a b) (R.repComparison b c)
  let e := Functor.isoWhiskerRight e₀ (D.hCompFunctor ⋙ R.repFunctor a c)
  -- The product of identity functors at the source acts as the identity.
  -- The target compFunctor fixes its object map to mul, rather than rep of two singletons.
  -- Its map is the same whiskered map; repackage components to use that functor record.
  NatIso.ofComponents (fun pq ↦ e.app pq) (by
    intro pq pq' α
    exact e.hom.naturality α)

/-- Compare the representative of a concatenation with the binary composite of
the two representatives, without assuming strictness of generator composition. -/
def repCompIso {a b c : O} (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    @Iso (D.HorizontalGenerator a c) inferInstance
      (R.rep (p.edge.comp q.edge)) (R.mul (R.rep p.edge) (R.rep q.edge)) :=
  (R.repCompComparison a b c).app (p, q)

/-- The concatenation comparison expands the composite path, reduces its two
factors, and applies the binary representation. -/
@[simp]
theorem repCompIso_hom_hom {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    (R.repCompIso p q).hom.hom =
      (R.repIso (p.edge.comp q.edge)).inv ≫
        (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom ≫
          (R.mulIso (R.rep p.edge) (R.rep q.edge)).hom := by
  dsimp only [repCompIso, repCompComparison]
  rw [Iso.app_hom]
  -- The repackaged component has endpoints in compFunctor, rather than the whiskered functor.
  erw [@NatIso.ofComponents_hom_app]
  rw [Iso.app_hom]
  rw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.comp_map,
    NatIso.prod_hom]
  dsimp only [NatTrans.prod]
  rw [repComparison_hom_app, repComparison_hom_app]
  rw [repFunctor_map_hom]
  rw [D.hCompIso_def]
  congr 2
  exact congrArg Iso.hom (R.repIso_cons_cons_nil _ _)

/-- The inverse comparison reverses the same three boundary changes. -/
@[simp]
theorem repCompIso_inv_hom {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    (R.repCompIso p q).inv.hom =
      (R.mulIso (R.rep p.edge) (R.rep q.edge)).inv ≫
        (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).inv ≫
          (R.repIso (p.edge.comp q.edge)).hom := by
  have h : (D.singletonFunctor a c).mapIso (R.repCompIso p q) =
      (R.repIso (p.edge.comp q.edge)).symm ≪≫
        D.hCompIso (R.repIso p.edge) (R.repIso q.edge) ≪≫
          R.mulIso (R.rep p.edge) (R.rep q.edge) := by
    apply Iso.ext
    exact R.repCompIso_hom_hom p q
  simpa only [Functor.mapIso_inv, inducedFunctor_map, Iso.trans_inv, Iso.symm_inv,
    Category.assoc] using congrArg Iso.inv h

@[simp]
theorem repCompComparison_hom_app {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    (R.repCompComparison a b c).hom.app (p, q) = (R.repCompIso p q).hom := (rfl)

@[simp]
theorem repCompComparison_inv_app {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    (R.repCompComparison a b c).inv.app (p, q) = (R.repCompIso p q).inv := (rfl)

/-- The comparison for a nonempty path followed by a singleton path is the identity:
the recursive representation of `(p.cons g).cons f` already uses `mul` on `rep (p.cons g)`
and `f`. -/
@[simp]
theorem repCompIso_cons_singleton {a b c d : O} (p : @Quiver.Path O H a b)
    (g : @Quiver.Hom O H b c) (f : @Quiver.Hom O H c d) :
    R.repCompIso ⟨p.cons g⟩ ⟨f.toPath⟩ =
      @Iso.refl (D.HorizontalGenerator a d) inferInstance (R.mul (R.rep (p.cons g)) f) := by
  apply Iso.ext
  apply InducedCategory.hom_ext
  rw [repCompIso_hom_hom]
  -- Compute `(p.cons g).comp f.toPath` as `(p.cons g).cons f` before applying `repIso_cons_cons`.
  change (R.repIso ((p.cons g).cons f)).inv ≫
      (D.hCompIso (R.repIso (p.cons g)) (R.repIso f.toPath)).hom ≫
        (R.mulIso (R.rep (p.cons g)) f).hom =
    𝟙 (⟨(R.mul (R.rep (p.cons g)) f).toPath⟩ : D.HorizontalGlobular a d)
  erw [R.repIso_cons_cons p g f, R.repIso_cons_nil f, D.hCompIso_refl_right,
    Iso.trans_inv, Functor.mapIso_inv, Functor.mapIso_hom]
  erw [Category.assoc, ← Category.assoc ((D.hWhiskerRight f.toPath).map (R.repIso (p.cons g)).inv),
    ← (D.hWhiskerRight f.toPath).map_comp, Iso.inv_hom_id,
    (D.hWhiskerRight f.toPath).map_id, Category.id_comp]
  exact (R.mulIso (R.rep (p.cons g)) f).inv_hom_id

/-- The comparison for two singleton paths is the identity: their recursive
representation already uses precisely the chosen binary comparison. -/
@[simp]
theorem repCompIso_singleton {a b c : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) :
    R.repCompIso ⟨f.toPath⟩ ⟨g.toPath⟩ =
      @Iso.refl (D.HorizontalGenerator a c) inferInstance (R.mul f g) :=
  R.repCompIso_cons_singleton (@Quiver.Path.nil O H a) f g

private theorem hCompIso_eq_whiskerLeft_comp_whiskerRight {a b c : O}
    {p p' : @Quiver.Path O H a b} {q q' : @Quiver.Path O H b c}
    (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).hom =
      @CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
          (HorizontalGlobular.mk p) (HorizontalGlobular.mk q) (HorizontalGlobular.mk q') eq.hom ≫
        @CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
          (HorizontalGlobular.mk p) (HorizontalGlobular.mk p') ep.hom
          (HorizontalGlobular.mk q') := by
  apply HorizontalGlobular.hom_ext
  rw [hCompIso_hom_cell, HorizontalGlobular.comp_cell]
  simp only [HorizontalBicategory.whiskerLeft_cell, HorizontalBicategory.whiskerRight_cell,
    D.interchange, D.vComp_vId, D.vId_vComp,
    DoubleCategoryStruct.hComp_cast_cast, DoubleCategoryStruct.Cell.cast_cast]
  rfl

private theorem hCompIso_eq_whiskerRight_comp_whiskerLeft {a b c : O}
    {p p' : @Quiver.Path O H a b} {q q' : @Quiver.Path O H b c}
    (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).hom =
      @CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
          (HorizontalGlobular.mk p) (HorizontalGlobular.mk p') ep.hom (HorizontalGlobular.mk q) ≫
        @CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
          (HorizontalGlobular.mk p') (HorizontalGlobular.mk q)
          (HorizontalGlobular.mk q') eq.hom := by
  apply HorizontalGlobular.hom_ext
  rw [hCompIso_hom_cell, HorizontalBicategory.hComp_cell]

/-- Rewriting the path domain of `repIso` inverse commutes with equality morphisms. -/
theorem eqToHom_comp_repIso_inv {a b : O} {p q : @Quiver.Path O H a b} (h : p = q) :
    eqToHom (congrArg (fun x ↦ (⟨x.toPath⟩ : D.HorizontalGlobular a b)) (congrArg R.rep h)) ≫
        (R.repIso q).inv =
      (R.repIso p).inv ≫ eqToHom (congrArg HorizontalGlobular.mk h) := by
  subst h
  simp

/-- Comparing an empty path followed by an arbitrary path inserts the inverse left
unitor of the represented generator bicategory after transporting along `nil_comp`. -/
theorem repCompIso_nil_left {a b : O} (p : D.HorizontalGlobular a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ p =
      @eqToIso (D.HorizontalGenerator a b) _ _ _ (congrArg R.rep (Quiver.Path.nil_comp p.edge)) ≪≫
        (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p.edge)).symm := by
  apply Iso.ext
  apply InducedCategory.hom_ext
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  -- `leftUnitor` uses the `Bicategory.homCategory` instance on `R.GeneratorBicategory`.
  erw [InducedCategory.comp_hom, repCompIso_hom_hom, eqToIso.hom,
    horizontalGenerator_eqToHom_hom]
  dsimp only [HorizontalGlobular.edge, HorizontalRepresentation.rep]
  rw [R.repIso_nil a]
  erw [BicategoryInductionData.leftUnitor_inv_hom (I := R.inductionData)]
  dsimp only [HorizontalRepresentation.inductionData, Iso.symm_inv]
  rw [hCompIso_eq_whiskerLeft_comp_whiskerRight]
  have hn :
      @CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨a⟩ ⟨b⟩
          (𝟙 (⟨a⟩ : D.HorizontalBicategory)) (HorizontalGlobular.mk p.edge)
          (HorizontalGlobular.mk (R.rep p.edge).toPath) (R.repIso p.edge).hom ≫
        (@CategoryTheory.Bicategory.leftUnitor D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath)).hom =
      (@CategoryTheory.Bicategory.leftUnitor D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩
          (HorizontalGlobular.mk p.edge)).hom ≫
        (R.repIso p.edge).hom :=
    @CategoryTheory.Bicategory.leftUnitor_naturality D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p.edge) (HorizontalGlobular.mk (R.rep p.edge).toPath)
      (R.repIso p.edge).hom
  rw [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.inv]
  have hnat :
      @CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨a⟩ ⟨b⟩
          (HorizontalGlobular.mk (@Quiver.Path.nil O H a)) (HorizontalGlobular.mk p.edge)
          (HorizontalGlobular.mk (R.rep p.edge).toPath) (R.repIso p.edge).hom =
        eqToHom (congrArg HorizontalGlobular.mk (Quiver.Path.nil_comp p.edge)) ≫
          (R.repIso p.edge).hom ≫
          (@CategoryTheory.Bicategory.leftUnitor D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩
            (HorizontalGlobular.mk (R.rep p.edge).toPath)).inv := by
    rw [← Category.assoc]
    apply (Iso.eq_comp_inv _).2
    rw [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom] at hn
    exact hn
  erw [Category.assoc, hnat, Category.assoc (eqToHom _),
    ← Category.assoc (R.repIso (Quiver.Path.nil.comp p.edge)).inv (eqToHom _),
    ← eqToHom_comp_repIso_inv (R := R) (Quiver.Path.nil_comp p.edge), Category.assoc,
    Category.assoc (R.repIso p.edge).hom, Iso.inv_hom_id_assoc]
  rfl

/-- Comparing an empty path followed by a singleton inserts the inverse left
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_singleton {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ ⟨f.toPath⟩ =
      (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  have h := R.repCompIso_nil_left ⟨f.toPath⟩
  rw [h]
  apply Iso.ext
  apply InducedCategory.hom_ext
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  erw [InducedCategory.comp_hom, eqToIso.hom, horizontalGenerator_eqToHom_hom]
  erw [Category.id_comp]
  rfl

/-- Comparing an arbitrary path followed by an empty path inserts the inverse right
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_right {a b : O} (p : D.HorizontalGlobular a b) :
    R.repCompIso p ⟨@Quiver.Path.nil O H b⟩ =
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p.edge)).symm := by
  apply Iso.ext
  apply InducedCategory.hom_ext
  dsimp only [Iso.symm_hom]
  rw [repCompIso_hom_hom]
  dsimp only [HorizontalGlobular.edge, HorizontalRepresentation.rep]
  rw [R.repIso_nil b]
  erw [BicategoryInductionData.rightUnitor_inv_hom (I := R.inductionData)]
  dsimp only [HorizontalRepresentation.inductionData, Iso.symm_inv]
  rw [hCompIso_eq_whiskerRight_comp_whiskerLeft]
  have hn :
      @CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨b⟩
          (HorizontalGlobular.mk p.edge) (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (R.repIso p.edge).hom (𝟙 (⟨b⟩ : D.HorizontalBicategory)) =
        eqToHom (congrArg HorizontalGlobular.mk (Quiver.Path.comp_nil p.edge)) ≫
          (R.repIso p.edge).hom ≫
          (@CategoryTheory.Bicategory.rightUnitor D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩
            (HorizontalGlobular.mk (R.rep p.edge).toPath)).inv := by
    rw [← Category.assoc]
    apply (Iso.eq_comp_inv _).2
    rw [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom]
    exact (@CategoryTheory.Bicategory.rightUnitor_naturality D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩
      (HorizontalGlobular.mk p.edge) (HorizontalGlobular.mk (R.rep p.edge).toPath)
      (R.repIso p.edge).hom)
  rw [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.inv, Category.assoc]
  dsimp only [Quiver.Path.comp_nil]
  erw [hn]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- Comparing a singleton followed by an empty path inserts the inverse right
unitor of the represented generator bicategory. -/
theorem repCompIso_singleton_nil {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨f.toPath⟩ ⟨@Quiver.Path.nil O H b⟩ =
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm :=
  R.repCompIso_nil_right ⟨f.toPath⟩

private theorem whiskerRight_hom_inv_assoc {a b c : O}
    {f g : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩} (e : f ≅ g)
    (h : (⟨b⟩ : D.HorizontalBicategory) ⟶ ⟨c⟩) {Z : D.HorizontalGlobular a c}
    (k : f ≫ h ⟶ Z) :
    (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ f g e.hom h) ≫
      (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ g f e.inv h) ≫
      k = k := by
  rw [← Category.assoc, ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
    Bicategory.id_whiskerRight, Category.id_comp]

private theorem singletonFunctor_map_repCompIso_whiskerRight {a b c d : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c)
    (r : D.HorizontalGlobular c d) :
    ((R.repCompIso ⟨p.edge.comp q.edge⟩ r ≪≫
          Bicategory.whiskerRightIso (B := R.GeneratorBicategory)
            (a := ⟨a⟩) (b := ⟨c⟩) (c := ⟨d⟩) (R.repCompIso p q) (R.rep r.edge) ≪≫
          (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
            (R.rep p.edge) (R.rep q.edge) (R.rep r.edge))).hom).hom =
      (R.repIso ((p.edge.comp q.edge).comp r.edge)).inv ≫
        (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩
          (HorizontalGlobular.mk p.edge ≫ HorizontalGlobular.mk q.edge)
          (HorizontalGlobular.mk r.edge) (HorizontalGlobular.mk (R.rep r.edge).toPath)
          (R.repIso r.edge).hom) ≫
        (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩
          (HorizontalGlobular.mk p.edge ≫ HorizontalGlobular.mk q.edge)
          (HorizontalGlobular.mk (R.rep p.edge).toPath ≫ HorizontalGlobular.mk q.edge)
          (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
            (HorizontalGlobular.mk p.edge) (HorizontalGlobular.mk (R.rep p.edge).toPath)
            (R.repIso p.edge).hom (HorizontalGlobular.mk q.edge))
          (HorizontalGlobular.mk (R.rep r.edge).toPath)) ≫
        (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath ≫ HorizontalGlobular.mk q.edge)
          (HorizontalGlobular.mk (R.rep p.edge).toPath ≫
            HorizontalGlobular.mk (R.rep q.edge).toPath)
          (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
            (HorizontalGlobular.mk (R.rep p.edge).toPath)
            (HorizontalGlobular.mk q.edge) (HorizontalGlobular.mk (R.rep q.edge).toPath)
            (R.repIso q.edge).hom)
          (HorizontalGlobular.mk (R.rep r.edge).toPath)) ≫
        (@CategoryTheory.Bicategory.associator D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (HorizontalGlobular.mk (R.rep q.edge).toPath)
          (HorizontalGlobular.mk (R.rep r.edge).toPath)).hom ≫
        (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (HorizontalGlobular.mk (R.rep q.edge).toPath ≫
            HorizontalGlobular.mk (R.rep r.edge).toPath)
          (HorizontalGlobular.mk (R.mul (R.rep q.edge) (R.rep r.edge)).toPath)
          (R.mulIso (R.rep q.edge) (R.rep r.edge)).hom) ≫
        (R.mulIso (R.rep p.edge) (R.mul (R.rep q.edge) (R.rep r.edge))).hom := by
  dsimp only [Iso.trans_hom]
  -- Unfold `Bicategory.homCategory` on `R.GeneratorBicategory` to `InducedCategory`.
  erw [InducedCategory.comp_hom, InducedCategory.comp_hom, Bicategory.whiskerRightIso_hom,
    BicategoryInductionData.whiskerRight_hom, BicategoryInductionData.associator_hom_hom]
  dsimp only [HorizontalRepresentation.inductionData, Iso.symm_hom, Iso.symm_inv,
    HorizontalGlobular.edge]
  -- Eliminate `GeneratorBicategory` composition in favor of `R.mul` so `simp` sees pure
  -- `D.HorizontalGlobular` / `D.HorizontalBicategory` compositions.
  change (R.repCompIso ⟨p.edge.comp q.edge⟩ r).hom.hom ≫
      ((R.mulIso (R.rep (p.edge.comp q.edge)) (R.rep r.edge)).inv ≫
        (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep (p.edge.comp q.edge)).toPath)
          (HorizontalGlobular.mk (R.mul (R.rep p.edge) (R.rep q.edge)).toPath)
          (R.repCompIso p q).hom.hom
          (HorizontalGlobular.mk (R.rep r.edge).toPath)) ≫
        (R.mulIso (R.mul (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge)).hom) ≫
      ((R.mulIso (R.mul (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge)).inv ≫
        (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.mul (R.rep p.edge) (R.rep q.edge)).toPath)
          (HorizontalGlobular.mk (R.rep p.edge).toPath ≫
            HorizontalGlobular.mk (R.rep q.edge).toPath)
          (R.mulIso (R.rep p.edge) (R.rep q.edge)).inv
          (HorizontalGlobular.mk (R.rep r.edge).toPath)) ≫
        (@CategoryTheory.Bicategory.associator D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (HorizontalGlobular.mk (R.rep q.edge).toPath)
          (HorizontalGlobular.mk (R.rep r.edge).toPath)).hom ≫
        (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (HorizontalGlobular.mk (R.rep q.edge).toPath ≫
            HorizontalGlobular.mk (R.rep r.edge).toPath)
          (HorizontalGlobular.mk (R.mul (R.rep q.edge) (R.rep r.edge)).toPath)
          (R.mulIso (R.rep q.edge) (R.rep r.edge)).hom) ≫
        (R.mulIso (R.rep p.edge) (R.mul (R.rep q.edge) (R.rep r.edge))).hom) = _
  rw [repCompIso_hom_hom, repCompIso_hom_hom,
    hCompIso_eq_whiskerLeft_comp_whiskerRight (R.repIso (p.edge.comp q.edge)) (R.repIso r.edge),
    hCompIso_eq_whiskerRight_comp_whiskerLeft (R.repIso p.edge) (R.repIso q.edge)]
  repeat erw [Bicategory.comp_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [whiskerRight_hom_inv_assoc (D := D) (R.repIso (p.edge.comp q.edge))
      (HorizontalGlobular.mk (R.rep r.edge).toPath),
    whiskerRight_hom_inv_assoc (D := D) (R.mulIso (R.rep p.edge) (R.rep q.edge))
      (HorizontalGlobular.mk (R.rep r.edge).toPath)]
  rfl

private theorem singletonFunctor_map_repCompIso_whiskerLeft {a b c d : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c)
    (r : D.HorizontalGlobular c d) :
    ((@eqToIso (D.HorizontalGenerator a d) _ _ _
            (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≪≫
          R.repCompIso p ⟨q.edge.comp r.edge⟩ ≪≫
          Bicategory.whiskerLeftIso (B := R.GeneratorBicategory)
            (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨d⟩) (R.rep p.edge) (R.repCompIso q r)).hom).hom =
      (R.repIso ((p.edge.comp q.edge).comp r.edge)).inv ≫
        eqToHom (congrArg HorizontalGlobular.mk (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≫
        (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          (HorizontalGlobular.mk p.edge) (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (R.repIso p.edge).hom (HorizontalGlobular.mk q.edge ≫ HorizontalGlobular.mk r.edge)) ≫
        (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (HorizontalGlobular.mk q.edge ≫ HorizontalGlobular.mk r.edge)
          (HorizontalGlobular.mk (R.rep q.edge).toPath ≫ HorizontalGlobular.mk r.edge)
          (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨b⟩ ⟨c⟩ ⟨d⟩
            (HorizontalGlobular.mk q.edge) (HorizontalGlobular.mk (R.rep q.edge).toPath)
            (R.repIso q.edge).hom (HorizontalGlobular.mk r.edge))) ≫
        (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (HorizontalGlobular.mk (R.rep q.edge).toPath ≫ HorizontalGlobular.mk r.edge)
          (HorizontalGlobular.mk (R.rep q.edge).toPath ≫
            HorizontalGlobular.mk (R.rep r.edge).toPath)
          (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨b⟩ ⟨c⟩ ⟨d⟩
            (HorizontalGlobular.mk (R.rep q.edge).toPath)
            (HorizontalGlobular.mk r.edge) (HorizontalGlobular.mk (R.rep r.edge).toPath)
            (R.repIso r.edge).hom)) ≫
        (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (HorizontalGlobular.mk (R.rep q.edge).toPath ≫
            HorizontalGlobular.mk (R.rep r.edge).toPath)
          (HorizontalGlobular.mk (R.mul (R.rep q.edge) (R.rep r.edge)).toPath)
          (R.mulIso (R.rep q.edge) (R.rep r.edge)).hom) ≫
        (R.mulIso (R.rep p.edge) (R.mul (R.rep q.edge) (R.rep r.edge))).hom := by
  dsimp only [Iso.trans_hom]
  -- `leftUnitor`/`whiskerLeft` use `Bicategory.homCategory` on `R.GeneratorBicategory`.
  erw [InducedCategory.comp_hom, InducedCategory.comp_hom, Bicategory.whiskerLeftIso_hom,
    eqToIso.hom, horizontalGenerator_eqToHom_hom, repCompIso_hom_hom,
    BicategoryInductionData.whiskerLeft_hom]
  dsimp only [HorizontalRepresentation.inductionData, Iso.symm_hom, Iso.symm_inv,
    HorizontalGlobular.edge]
  rw [hCompIso_eq_whiskerRight_comp_whiskerLeft (R.repIso p.edge) (R.repIso (q.edge.comp r.edge))]
  erw [repCompIso_hom_hom]
  rw [hCompIso_eq_whiskerRight_comp_whiskerLeft (R.repIso q.edge) (R.repIso r.edge)]
  repeat rw [Bicategory.whiskerLeft_comp]
  repeat erw [Category.assoc]
  erw [← Category.assoc (eqToHom _),
    eqToHom_comp_repIso_inv (R := R) (Quiver.Path.comp_assoc p.edge q.edge r.edge),
    Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  have hcancel :
      ∀ {Z : D.HorizontalGlobular a d}
        (h : (HorizontalGlobular.mk (R.rep p.edge).toPath ≫
          HorizontalGlobular.mk (q.edge.comp r.edge) :
            (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨d⟩) ⟶ Z),
      (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (HorizontalGlobular.mk (q.edge.comp r.edge))
          (HorizontalGlobular.mk (R.rep (q.edge.comp r.edge)).toPath)
          (R.repIso (q.edge.comp r.edge)).hom) ≫
        (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          (HorizontalGlobular.mk (R.rep p.edge).toPath)
          (HorizontalGlobular.mk (R.rep (q.edge.comp r.edge)).toPath)
          (HorizontalGlobular.mk (q.edge.comp r.edge))
          (R.repIso (q.edge.comp r.edge)).inv) ≫ h = h := by
    intro Z h
    rw [← Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.id_comp]
  erw [hcancel]
  rfl

private theorem whiskerLeft_whisker_exchange_assoc {a b c d : O}
    {f : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩}
    {g g' : (⟨b⟩ : D.HorizontalBicategory) ⟶ ⟨c⟩}
    {h h' : (⟨c⟩ : D.HorizontalBicategory) ⟶ ⟨d⟩}
    (η : g ⟶ g') (θ : h ⟶ h') {Z : D.HorizontalGlobular a d} (k : f ≫ (g' ≫ h') ⟶ Z) :
    (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩ f (g ≫ h) (g ≫ h')
        (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨b⟩ ⟨c⟩ ⟨d⟩ g h h' θ)) ≫
      (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          f (g ≫ h') (g' ≫ h')
        (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨b⟩ ⟨c⟩ ⟨d⟩
          g g' η h')) ≫
      k =
    (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩ f (g ≫ h) (g' ≫ h)
        (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨b⟩ ⟨c⟩ ⟨d⟩ g g' η h)) ≫
      (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          f (g' ≫ h) (g' ≫ h')
        (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨b⟩ ⟨c⟩ ⟨d⟩ g' h h' θ)) ≫
      k := by
  have hwe := @CategoryTheory.Bicategory.whisker_exchange D.HorizontalBicategory _ ⟨b⟩ ⟨c⟩ ⟨d⟩
    g g' h h' η θ
  rw [← Category.assoc _ (_ ◁ _), ← Bicategory.whiskerLeft_comp, hwe,
    Bicategory.whiskerLeft_comp, Category.assoc]

/-- Associativity of the concatenation comparison: comparing `((p ++ q) ++ r)` via
`repCompIso` and reassociating in `GeneratorBicategory` agrees with reassociating paths
and comparing `(p ++ (q ++ r))`. -/
theorem repCompIso_assoc {a b c d : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    R.repCompIso ⟨p.edge.comp q.edge⟩ r ≪≫
        Bicategory.whiskerRightIso (B := R.GeneratorBicategory)
          (a := ⟨a⟩) (b := ⟨c⟩) (c := ⟨d⟩) (R.repCompIso p q) (R.rep r.edge) ≪≫
        (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
          (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)) =
      @eqToIso (D.HorizontalGenerator a d) _ _ _
          (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≪≫
        R.repCompIso p ⟨q.edge.comp r.edge⟩ ≪≫
        Bicategory.whiskerLeftIso (B := R.GeneratorBicategory)
          (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨d⟩) (R.rep p.edge) (R.repCompIso q r) := by
  apply Iso.ext
  apply InducedCategory.hom_ext
  rw [singletonFunctor_map_repCompIso_whiskerRight, singletonFunctor_map_repCompIso_whiskerLeft]
  congr 1
  -- Push the strict associator of `D.HorizontalBicategory` left across all three `repIso`s.
  have hm := @CategoryTheory.Bicategory.associator_naturality_middle_assoc
    D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
    (HorizontalGlobular.mk (R.rep p.edge).toPath)
    (HorizontalGlobular.mk q.edge) (HorizontalGlobular.mk (R.rep q.edge).toPath)
    (R.repIso q.edge).hom (HorizontalGlobular.mk (R.rep r.edge).toPath)
  have hl := @CategoryTheory.Bicategory.associator_naturality_left_assoc
    D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
    (HorizontalGlobular.mk p.edge) (HorizontalGlobular.mk (R.rep p.edge).toPath)
    (R.repIso p.edge).hom (HorizontalGlobular.mk q.edge)
      (HorizontalGlobular.mk (R.rep r.edge).toPath)
  have hr := @CategoryTheory.Bicategory.associator_naturality_right_assoc
    D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
    (HorizontalGlobular.mk p.edge) (HorizontalGlobular.mk q.edge)
    (HorizontalGlobular.mk r.edge) (HorizontalGlobular.mk (R.rep r.edge).toPath)
    (R.repIso r.edge).hom
  erw [hm, hl, hr, Bicategory.Strict.associator_eqToIso, eqToIso.hom]
  congr 1
  have hw1 := @CategoryTheory.Bicategory.whisker_exchange_assoc D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
    (HorizontalGlobular.mk p.edge) (HorizontalGlobular.mk (R.rep p.edge).toPath)
    (HorizontalGlobular.mk q.edge ≫ HorizontalGlobular.mk r.edge)
    (HorizontalGlobular.mk q.edge ≫ HorizontalGlobular.mk (R.rep r.edge).toPath)
    (R.repIso p.edge).hom
    (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨b⟩ ⟨c⟩ ⟨d⟩
      (HorizontalGlobular.mk q.edge) (HorizontalGlobular.mk r.edge)
      (HorizontalGlobular.mk (R.rep r.edge).toPath) (R.repIso r.edge).hom)
  erw [hw1]
  congr 1
  exact whiskerLeft_whisker_exchange_assoc (D := D)
    (R.repIso q.edge).hom (R.repIso r.edge).hom _

/-- The recursive comparison of a concatenation factors through the separate
path reductions and the binary comparison. The correction between the two
resulting generators is retained as an isomorphism. -/
theorem repIso_comp_trans_mapIso_repCompIso {a b c : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) :
    R.repIso (p.edge.comp q.edge) ≪≫
        (D.singletonFunctor a c).mapIso (R.repCompIso p q) =
      D.hCompIso (R.repIso p.edge) (R.repIso q.edge) ≪≫
        R.mulIso (R.rep p.edge) (R.rep q.edge) := by
  apply Iso.ext
  dsimp only [Iso.trans_hom]
  rw [Functor.mapIso_hom, inducedFunctor_map]
  rw [repCompIso_hom_hom, Iso.hom_inv_id_assoc]

/-- Changing the top of a horizontal pasting by the recursive comparison of the concatenated
path and then adjusting by `repCompIso` agrees with reducing both top factors first. -/
theorem changeTop_repIso_comp_repCompIso {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeTop ((D.singletonFunctor a c).mapIso (R.repCompIso ⟨p⟩ ⟨q⟩))
        (D.changeTop (R.repIso (p.comp q)) (D.hComp α β)) =
      D.changeTop (R.mulIso (R.rep p) (R.rep q))
        (D.hComp (D.changeTop (R.repIso p) α) (D.changeTop (R.repIso q) β)) := by
  rw [← D.changeTop_trans, R.repIso_comp_trans_mapIso_repCompIso, D.changeTop_trans,
    D.hComp_changeTop_changeTop]

/-- Changing the bottom of a horizontal pasting by the recursive comparison of the
concatenated path and then adjusting by `repCompIso` agrees with reducing both bottom
factors first. -/
theorem changeBottom_repIso_comp_repCompIso {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeBottom ((D.singletonFunctor d f).mapIso (R.repCompIso ⟨r⟩ ⟨t⟩))
        (D.changeBottom (R.repIso (r.comp t)) (D.hComp α β)) =
      D.changeBottom (R.mulIso (R.rep r) (R.rep t))
        (D.hComp (D.changeBottom (R.repIso r) α) (D.changeBottom (R.repIso t) β)) := by
  rw [← D.changeBottom_trans, R.repIso_comp_trans_mapIso_repCompIso, D.changeBottom_trans,
    D.hComp_changeBottom_changeBottom]

/-- Splitting a three-generator path after its first arrow gives exactly the
associator of the represented generator bicategory. -/
@[simp]
theorem repCompIso_singleton_pair {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    R.repCompIso ⟨f.toPath⟩ ⟨g.toPath.cons h⟩ =
      @Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h := by
  apply (D.singletonFunctor a d).mapIso_injective
  -- The induced associator uses bicategory composition; repCompIso uses rep and mul.
  erw [R.singletonFunctor_mapIso_associator f g h]
  apply Iso.ext
  dsimp only [Functor.mapIso_hom, singletonFunctor, inducedFunctor_map, Iso.trans_hom, Iso.symm_hom]
  rw [repCompIso_hom_hom]
  congr 1
  -- Normalize the explicit paths so both binary reductions have the same boundary.
  dsimp only [HorizontalGlobular.edge, Quiver.Hom.toPath, Quiver.Path.comp, rep, foldRep]
  rw [R.repIso_cons_cons_nil g h, R.repIso_cons_nil f]
  -- mulIso uses composed toPath boundaries, whereas the computed path uses cons.
  erw [D.hCompIso_def, rightReductionIso_hom]
  -- hWhiskerLeft.map in rightReductionIso is hCompFunctor.map with identity first factor.
  rfl

/-- Without strictness, reassociating binary generator composition conjugates the
binary comparison isomorphisms by the singleton image of the induced associator. -/
theorem hCompIso_mulIso_assoc {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (k : @Quiver.Hom O H c d) :
    D.hCompIso (R.mulIso f g) (Iso.refl _) ≪≫ R.mulIso (R.mul f g) k ≪≫
        (D.singletonFunctor a d).mapIso
          (@CategoryTheory.Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g k) =
      eqToIso (congrArg HorizontalGlobular.mk (Category.assoc (self := pathCategory O H) _ _ _)) ≪≫
        D.hCompIso (Iso.refl _) (R.mulIso g k) ≪≫ R.mulIso f (R.mul g k) := by
  erw [R.singletonFunctor_mapIso_associator f g k, R.repIso_triple f g k, D.hCompIso_refl_right,
    ← Iso.trans_assoc, ← Iso.trans_assoc _ ((_ ≪≫ _).symm)]
  apply Iso.ext
  erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id, Category.id_comp,
    Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp,
    rightReductionIso_hom, D.hCompIso_def]
  rfl

section Strict

variable [Bicategory.Strict R.GeneratorBicategory]

/-- When the represented generator bicategory is strict, the concatenation comparison
reduces to the equality isomorphism between the concatenated representative and the
binary composite. -/
theorem repCompIso_eq_eqToIso {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    R.repCompIso p q =
      @eqToIso (D.HorizontalGenerator a c) inferInstance _ _ (R.rep_comp p.edge q.edge) := by
  apply (D.singletonFunctor a c).mapIso_injective
  apply Iso.ext
  have h1 := congrArg Iso.hom (R.repIso_comp_trans_mapIso_repCompIso p q)
  have h2 := congrArg Iso.hom (R.repIso_comp p.edge q.edge)
  have h3 : (R.repIso (p.edge.comp q.edge)).hom ≫
      ((D.singletonFunctor a c).mapIso (R.repCompIso p q)).hom =
      (R.repIso (p.edge.comp q.edge)).hom ≫
        ((D.singletonFunctor a c).mapIso
          (@eqToIso (D.HorizontalGenerator a c) inferInstance _ _
            (R.rep_comp p.edge q.edge))).hom := by
    calc (R.repIso (p.edge.comp q.edge)).hom ≫
          ((D.singletonFunctor a c).mapIso (R.repCompIso p q)).hom
        = (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom ≫
            (R.mulIso (R.rep p.edge) (R.rep q.edge)).hom := h1
      _ = (R.repIso (p.edge.comp q.edge)).hom ≫
            (eqToIso (congrArg (fun x ↦ (⟨@Quiver.Hom.toPath O H a c x⟩ :
              D.HorizontalGlobular a c)) (R.rep_comp p.edge q.edge))).hom := h2
      _ = (R.repIso (p.edge.comp q.edge)).hom ≫
            ((D.singletonFunctor a c).mapIso
              (@eqToIso (D.HorizontalGenerator a c) inferInstance _ _
                (R.rep_comp p.edge q.edge))).hom := by
          simp only [eqToIso.hom, eqToIso_map]
  exact (cancel_epi (R.repIso (p.edge.comp q.edge)).hom).1 h3

end Strict

end HorizontalRepresentation

end TauCeti.StrictDoubleCategory
