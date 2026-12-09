/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Pasting
public import Mathlib.CategoryTheory.Whiskering

/-!
# Concatenation comparisons for represented paths

In a horizontal representation, the representative of a concatenation need not
equal the binary composite of the representatives. There is instead a canonical
isomorphism: expand the representative back to the concatenated path, reduce
its two factors separately, and apply the chosen binary comparison. The
comparison is natural in both globular cells and includes empty paths.

For arbitrary paths, `repCompIso` is unital and associative with respect to the
unitors and associator of `HorizontalRepresentation.GeneratorBicategory`
(`repCompIso_nil_left`, `repCompIso_nil_right`, `repCompIso_assoc`), and its
singleton and empty cases recover the binary comparison, associator, and unitors
directly. It also satisfies the non-strict horizontal boundary-change pasting
laws `changeTop_repIso_comp_repCompIso` and `changeBottom_repIso_comp_repCompIso`.
When the generator bicategory is strict, `repCompIso` collapses to `eqToIso`
(`repCompIso_eq_eqToIso`). Naturality uses Mathlib's product and whiskering of
natural isomorphisms.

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
    Iso.trans_inv, Functor.mapIso_inv, Functor.mapIso_hom, Category.assoc,
    ← (D.hWhiskerRight f.toPath).map_comp_assoc, Iso.inv_hom_id,
    (D.hWhiskerRight f.toPath).map_id, Category.id_comp]
  exact (R.mulIso (R.rep (p.cons g)) f).inv_hom_id

/-- Comparing an empty path followed by an arbitrary path inserts the inverse left
unitor of the represented generator bicategory after transporting along `nil_comp`. -/
theorem repCompIso_nil_left {a b : O} (p : D.HorizontalGlobular a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ p =
      @eqToIso (D.HorizontalGenerator a b) _ _ _ (congrArg R.rep (Quiver.Path.nil_comp p.edge)) ≪≫
        (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p.edge)).symm := by
  apply Iso.ext
  apply InducedCategory.hom_ext
  have hUnit :
      (@CategoryTheory.Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩
          (R.rep p.edge)).inv.hom =
        (@CategoryTheory.Bicategory.leftUnitor D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩
            (HorizontalGlobular.mk (R.rep p.edge).toPath)).inv ≫
          (@CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨a⟩ ⟨b⟩
            (𝟙 (⟨a⟩ : D.HorizontalBicategory)) (HorizontalGlobular.mk (R.unit a).toPath)
            (R.unitIso a).hom (HorizontalGlobular.mk (R.rep p.edge).toPath)) ≫
            (R.mulIso (R.unit a) (R.rep p.edge)).hom :=
    BicategoryInductionData.leftUnitor_inv_hom (I := R.inductionData) (R.rep p.edge)
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  erw [InducedCategory.comp_hom, repCompIso_hom_hom, eqToIso.hom,
    InducedCategory.eqToHom_hom, hUnit]
  dsimp only [HorizontalGlobular.edge, HorizontalRepresentation.rep]
  rw [R.repIso_nil a, D.hCompIso_hom_eq_whiskerLeft_comp_whiskerRight]
  erw [HorizontalBicategory.whiskerLeft_mk_edgeId, Bicategory.id_whiskerLeft]
  have hLeft :
      (@Bicategory.leftUnitor D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩
          (HorizontalGlobular.mk p.edge)).hom =
        eqToHom (congrArg HorizontalGlobular.mk (Quiver.Path.nil_comp p.edge)) := by
    rw [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom]
  simp only [hLeft, Category.assoc,
    eqToHom_iso_inv_naturality_assoc (fun x : @Quiver.Path O H a b ↦ R.repIso x)
      (Quiver.Path.nil_comp p.edge),
    Iso.inv_hom_id_assoc]

/-- Comparing an empty path followed by a singleton inserts the inverse left
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_singleton {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ ⟨f.toPath⟩ =
      (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  rw [R.repCompIso_nil_left ⟨f.toPath⟩]
  -- `Quiver.Path.nil_comp f.toPath` is `rfl` and `R.rep f.toPath` is `f`.
  erw [eqToIso_refl, Iso.refl_trans]
  rfl

/-- Comparing an arbitrary path followed by an empty path inserts the inverse right
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_right {a b : O} (p : D.HorizontalGlobular a b) :
    R.repCompIso p ⟨@Quiver.Path.nil O H b⟩ =
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p.edge)).symm := by
  apply Iso.ext
  apply InducedCategory.hom_ext
  have hUnit :
      (@CategoryTheory.Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩
          (R.rep p.edge)).inv.hom =
        (@CategoryTheory.Bicategory.rightUnitor D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩
            (HorizontalGlobular.mk (R.rep p.edge).toPath)).inv ≫
          (@CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨b⟩
            (HorizontalGlobular.mk (R.rep p.edge).toPath) (𝟙 (⟨b⟩ : D.HorizontalBicategory))
            (HorizontalGlobular.mk (R.unit b).toPath) (R.unitIso b).hom) ≫
            (R.mulIso (R.rep p.edge) (R.unit b)).hom :=
    BicategoryInductionData.rightUnitor_inv_hom (I := R.inductionData) (R.rep p.edge)
  dsimp only [Iso.symm_hom]
  rw [repCompIso_hom_hom]
  dsimp only [HorizontalGlobular.edge, HorizontalRepresentation.rep]
  rw [R.repIso_nil b, D.hCompIso_hom_eq_whiskerRight_comp_whiskerLeft]
  erw [hUnit, HorizontalBicategory.whiskerRight_mk_edgeId, Bicategory.whiskerRight_id]
  have hRight :
      (@Bicategory.rightUnitor D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩
          (HorizontalGlobular.mk p.edge)).hom =
        eqToHom (congrArg HorizontalGlobular.mk (Quiver.Path.comp_nil p.edge)) := by
    rw [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom]
    exact congrArg eqToHom (Subsingleton.elim _ _)
  dsimp only [Quiver.Path.comp_nil]
  erw [hRight, eqToHom_refl, Category.id_comp, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]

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

private theorem mulIso_trans_mapIso_whiskerRightIso {a b c : O}
    {f f' : @Quiver.Hom O H a b}
    (e : @Iso (D.HorizontalGenerator a b) inferInstance f f')
    (g : @Quiver.Hom O H b c) :
    R.mulIso f g ≪≫
        (D.singletonFunctor a c).mapIso
          (Bicategory.whiskerRightIso (B := R.GeneratorBicategory)
            (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) e g) =
      D.hCompIso ((D.singletonFunctor a b).mapIso e) (Iso.refl _) ≪≫ R.mulIso f' g := by
  apply Iso.ext
  have hwr := BicategoryInductionData.whiskerRight_hom (I := R.inductionData) e.hom g
  erw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, inducedFunctor_map,
    Bicategory.whiskerRightIso_hom, hwr, D.hCompIso_hom_eq_whiskerRight_comp_whiskerLeft,
    Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id, Iso.hom_inv_id_assoc]
  -- `HorizontalBicategory.homCategory` unfolds `D.instCategoryHorizontalGlobular`.
  rfl

private theorem mulIso_trans_mapIso_whiskerLeftIso {a b c : O}
    (f : @Quiver.Hom O H a b) {g g' : @Quiver.Hom O H b c}
    (e : @Iso (D.HorizontalGenerator b c) inferInstance g g') :
    R.mulIso f g ≪≫
        (D.singletonFunctor a c).mapIso
          (Bicategory.whiskerLeftIso (B := R.GeneratorBicategory)
            (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) f e) =
      D.hCompIso (Iso.refl _) ((D.singletonFunctor b c).mapIso e) ≪≫ R.mulIso f g' := by
  apply Iso.ext
  have hwl := BicategoryInductionData.whiskerLeft_hom (I := R.inductionData) f e.hom
  erw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, inducedFunctor_map,
    Bicategory.whiskerLeftIso_hom, hwl, D.hCompIso_hom_eq_whiskerRight_comp_whiskerLeft,
    Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc]
  -- `HorizontalBicategory.homCategory` unfolds `D.instCategoryHorizontalGlobular`.
  rfl

private theorem eqToIso_trans_repIso {a b : O} {p q : @Quiver.Path O H a b} (h : p = q) :
    eqToIso (congrArg HorizontalGlobular.mk h) ≪≫ R.repIso q =
      R.repIso p ≪≫
        (D.singletonFunctor a b).mapIso
          (@eqToIso (D.HorizontalGenerator a b) inferInstance _ _ (congrArg R.rep h)) := by
  subst h
  simp

private theorem hCompIso_repIso_trans_left {a b c d : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c)
    {r r' : @Quiver.Path O H c d} (er : D.HorizontalIso r r') :
    D.hCompIso (R.repIso (p.edge.comp q.edge)) er ≪≫
        D.hCompIso ((D.singletonFunctor a c).mapIso (R.repCompIso p q)) (Iso.refl _) =
      D.hCompIso (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)) er ≪≫
        D.hCompIso (R.mulIso (R.rep p.edge) (R.rep q.edge)) (Iso.refl _) := by
  rw [← D.hCompIso_trans, Iso.trans_refl, R.repIso_comp_trans_mapIso_repCompIso p q,
    ← Iso.trans_refl er, D.hCompIso_trans, Iso.trans_refl]

private theorem hCompIso_repIso_trans_right {a b c d : O}
    {p p' : @Quiver.Path O H a b} (ep : D.HorizontalIso p p')
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    D.hCompIso ep (R.repIso (q.edge.comp r.edge)) ≪≫
        D.hCompIso (Iso.refl _) ((D.singletonFunctor b d).mapIso (R.repCompIso q r)) =
      D.hCompIso ep (D.hCompIso (R.repIso q.edge) (R.repIso r.edge)) ≪≫
        D.hCompIso (Iso.refl _) (R.mulIso (R.rep q.edge) (R.rep r.edge)) := by
  rw [← D.hCompIso_trans, Iso.trans_refl, R.repIso_comp_trans_mapIso_repCompIso q r,
    ← Iso.trans_refl ep, D.hCompIso_trans, Iso.trans_refl]

private theorem repCompIso_assoc_left {a b c d : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    (R.repIso ((p.edge.comp q.edge).comp r.edge)).hom ≫
        ((R.repCompIso ⟨p.edge.comp q.edge⟩ r ≪≫
          Bicategory.whiskerRightIso (B := R.GeneratorBicategory)
            (a := ⟨a⟩) (b := ⟨c⟩) (c := ⟨d⟩) (R.repCompIso p q) (R.rep r.edge) ≪≫
          (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
            (R.rep p.edge) (R.rep q.edge) (R.rep r.edge))).hom).hom =
      (D.hCompIso (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)) (R.repIso r.edge)).hom ≫
        eqToHom (congrArg HorizontalGlobular.mk (Category.assoc (self := pathCategory O H)
          (R.rep p.edge).toPath (R.rep q.edge).toPath (R.rep r.edge).toPath)) ≫
        (D.hCompIso (Iso.refl _) (R.mulIso (R.rep q.edge) (R.rep r.edge))).hom ≫
        (R.mulIso (R.rep p.edge) (R.mul (R.rep q.edge) (R.rep r.edge))).hom := by
  have h1 := congrArg Iso.hom (R.repIso_comp_trans_mapIso_repCompIso ⟨p.edge.comp q.edge⟩ r)
  have h2 := congrArg Iso.hom
    (R.mulIso_trans_mapIso_whiskerRightIso (R.repCompIso p q) (R.rep r.edge))
  have h3 := congrArg Iso.hom (R.hCompIso_repIso_trans_left p q (R.repIso r.edge))
  have h4 := congrArg Iso.hom
    (R.hCompIso_mulIso_assoc (R.rep p.edge) (R.rep q.edge) (R.rep r.edge))
  simp only [Iso.trans_hom, Functor.mapIso_hom, inducedFunctor_map] at h1 h3
  simp only [Iso.trans_hom, eqToIso.hom] at h2 h4
  erw [Functor.mapIso_hom, inducedFunctor_map] at h2 h4
  erw [Iso.trans_hom, Iso.trans_hom, InducedCategory.comp_hom, InducedCategory.comp_hom]
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc ((R.mulIso _ _).hom)]
  erw [h2, Category.assoc, ← Category.assoc (D.hCompIso _ _).hom, h3, Category.assoc, h4]
  rfl

private theorem repCompIso_assoc_right {a b c d : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    (R.repIso ((p.edge.comp q.edge).comp r.edge)).hom ≫
        ((@eqToIso (D.HorizontalGenerator a d) _ _ _
            (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≪≫
          R.repCompIso p ⟨q.edge.comp r.edge⟩ ≪≫
          Bicategory.whiskerLeftIso (B := R.GeneratorBicategory)
            (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨d⟩) (R.rep p.edge) (R.repCompIso q r)).hom).hom =
      eqToHom (congrArg HorizontalGlobular.mk (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≫
        (D.hCompIso (R.repIso p.edge)
          (D.hCompIso (R.repIso q.edge) (R.repIso r.edge))).hom ≫
        (D.hCompIso (Iso.refl _) (R.mulIso (R.rep q.edge) (R.rep r.edge))).hom ≫
        (R.mulIso (R.rep p.edge) (R.mul (R.rep q.edge) (R.rep r.edge))).hom := by
  have h1 :=
    congrArg Iso.hom (R.eqToIso_trans_repIso (Quiver.Path.comp_assoc p.edge q.edge r.edge))
  have h2 := congrArg Iso.hom (R.repIso_comp_trans_mapIso_repCompIso p ⟨q.edge.comp r.edge⟩)
  have h3 :=
    congrArg Iso.hom (R.mulIso_trans_mapIso_whiskerLeftIso (R.rep p.edge) (R.repCompIso q r))
  have h4 := congrArg Iso.hom (R.hCompIso_repIso_trans_right (R.repIso p.edge) q r)
  simp only [Iso.trans_hom, Functor.mapIso_hom, inducedFunctor_map, eqToIso.hom,
    InducedCategory.eqToHom_hom] at h1 h2 h4
  simp only [Iso.trans_hom] at h3
  erw [Functor.mapIso_hom, inducedFunctor_map] at h3
  erw [Iso.trans_hom, Iso.trans_hom, InducedCategory.comp_hom, InducedCategory.comp_hom,
    eqToIso.hom, InducedCategory.eqToHom_hom]
  rw [← Category.assoc, ← h1, Category.assoc, ← Category.assoc (R.repIso _).hom, h2,
    Category.assoc]
  erw [h3, ← Category.assoc (D.hCompIso _ _).hom, h4, Category.assoc]
  rfl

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
  apply (cancel_epi (R.repIso ((p.edge.comp q.edge).comp r.edge)).hom).1
  erw [R.repCompIso_assoc_left p q r, R.repCompIso_assoc_right p q r]
  have ha :=
    congrArg Iso.hom (D.hCompIso_assoc (R.repIso p.edge) (R.repIso q.edge) (R.repIso r.edge))
  simp only [Iso.trans_hom, eqToIso.hom] at ha
  rw [ha]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- The two path associativity proofs agree by proof irrelevance.
  rfl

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
