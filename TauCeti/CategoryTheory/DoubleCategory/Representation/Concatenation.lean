/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory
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

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory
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
  rw [D.hCompIso_def]
  -- Evaluate the component of the whiskered product natural isomorphism.
  dsimp only [repCompIso, repCompComparison, NatIso.ofComponents, Iso.app,
    Functor.isoWhiskerRight, Functor.mapIso, Functor.whiskeringRight,
    Functor.whiskerRight, NatIso.prod, NatTrans.prod, Functor.comp_map]
  rw [repComparison_hom_app, repComparison_hom_app]
  erw [repFunctor_map_hom]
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
  rw [D.hCompIso_def]
  -- Evaluate the inverse component of the same natural isomorphism.
  dsimp only [repCompIso, repCompComparison, NatIso.ofComponents, Iso.app,
    Functor.isoWhiskerRight, Functor.mapIso, Functor.whiskeringRight,
    Functor.whiskerRight, NatIso.prod, NatTrans.prod, Functor.comp_map]
  rw [repComparison_inv_app, repComparison_inv_app]
  erw [repFunctor_map_hom]
  congr 1
  exact congrArg Iso.inv (R.repIso_cons_cons_nil _ _)

@[simp]
theorem repCompComparison_hom_app {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    (R.repCompComparison a b c).hom.app (p, q) = (R.repCompIso p q).hom := (rfl)

@[simp]
theorem repCompComparison_inv_app {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    (R.repCompComparison a b c).inv.app (p, q) = (R.repCompIso p q).inv := (rfl)

/-- The comparison for two singleton paths is the identity: their recursive
representation already uses precisely the chosen binary comparison. -/
@[simp]
theorem repCompIso_singleton {a b c : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) :
    R.repCompIso ⟨f.toPath⟩ ⟨g.toPath⟩ =
      @Iso.refl (D.HorizontalGenerator a c) inferInstance (R.mul f g) := by
  apply Iso.ext
  apply InducedCategory.hom_ext
  rw [repCompIso_hom_hom]
  -- Normalize the explicit singleton paths and their chosen representatives.
  dsimp only [HorizontalGlobular.edge, Quiver.Hom.toPath, Quiver.Path.comp, rep, foldRep]
  rw [R.repIso_cons_cons_nil f g, R.repIso_cons_nil f, R.repIso_cons_nil g,
    D.hCompIso_def]
  dsimp only [Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
  erw [Iso.prod_hom, Iso.refl_hom, Iso.refl_hom, ← prod_id, D.hCompFunctor.map_id]
  erw [Category.id_comp]
  exact (R.mulIso f g).inv_hom_id

/-- Comparing an empty path followed by a singleton inserts the inverse left
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_singleton {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ ⟨f.toPath⟩ =
      (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  apply Iso.ext
  apply InducedCategory.hom_ext
  rw [repCompIso_hom_hom]
  -- Compute only the empty and singleton paths, leaving the chosen comparisons intact.
  dsimp only [HorizontalGlobular.edge, Quiver.Hom.toPath, Quiver.Path.comp, rep, foldRep]
  rw [R.repIso_cons_nil f, R.repIso_nil a]
  erw [Iso.symm_hom, BicategoryInductionData.leftUnitor_inv_hom]
  dsimp only [inductionData, Iso.symm_inv]
  erw [D.hCompIso_refl_right]
  simp only [Iso.refl_inv, Category.id_comp,
    Bicategory.Strict.leftUnitor_eqToIso, eqToIso.inv]
  -- Normalize the generator identity and the strict path unitor transport.
  erw [eqToHom_refl, Category.id_comp]
  rfl

/-- Comparing a singleton followed by an empty path inserts the inverse right
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_singleton_nil {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨f.toPath⟩ ⟨@Quiver.Path.nil O H b⟩ =
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  apply Iso.ext
  apply InducedCategory.hom_ext
  rw [repCompIso_hom_hom]
  -- The right empty concatenation computes to the singleton path.
  dsimp only [HorizontalGlobular.edge, Quiver.Hom.toPath, Quiver.Path.comp, rep, foldRep]
  rw [R.repIso_cons_nil f, R.repIso_nil b]
  erw [Iso.symm_hom, BicategoryInductionData.rightUnitor_inv_hom]
  dsimp only [inductionData, Iso.symm_inv]
  erw [D.hCompIso_def]
  simp only [Iso.refl_inv, Category.id_comp, Functor.mapIso_hom,
    Bicategory.Strict.rightUnitor_eqToIso, eqToIso.inv]
  -- Normalize the generator identity and the strict path unitor transport.
  erw [eqToHom_refl, Category.id_comp]
  rfl

/-- The recursive comparison of a concatenation factors through the separate
path reductions and the binary comparison. The correction between the two
resulting generators is retained as an isomorphism. -/
theorem repIso_concat {a b c : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) :
    R.repIso (p.edge.comp q.edge) ≪≫
        (D.singletonFunctor a c).mapIso (R.repCompIso p q) =
      D.hCompIso (R.repIso p.edge) (R.repIso q.edge) ≪≫
        R.mulIso (R.rep p.edge) (R.rep q.edge) := by
  apply Iso.ext
  dsimp only [Iso.trans_hom]
  erw [Functor.mapIso_hom, inducedFunctor_map]
  rw [repCompIso_hom_hom, Iso.hom_inv_id_assoc]

/-- Splitting a three-generator path after its first arrow gives exactly the
associator of the represented generator bicategory. -/
@[simp]
theorem repCompIso_singleton_pair {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    R.repCompIso ⟨f.toPath⟩ ⟨g.toPath.cons h⟩ =
      @Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h := by
  apply (D.singletonFunctor a d).mapIso_injective
  erw [R.singletonFunctor_mapIso_associator f g h]
  apply Iso.ext
  dsimp only [Functor.mapIso_hom, singletonFunctor, inducedFunctor_map, Iso.trans_hom, Iso.symm_hom]
  rw [repCompIso_hom_hom]
  congr 1
  -- Normalize the explicit paths so both binary reductions have the same boundary.
  dsimp only [HorizontalGlobular.edge, Quiver.Hom.toPath, Quiver.Path.comp, rep, foldRep]
  rw [R.repIso_cons_cons_nil g h, R.repIso_cons_nil f]
  erw [D.hCompIso_def, rightReductionIso_hom]
  rfl

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
