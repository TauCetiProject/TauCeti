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
empty, singleton, and associative laws recover the unitors, identities, and
associator of the represented generator bicategory, and express boundary changes
along concatenated paths without assuming strictness. Naturality uses Mathlib's
product and whiskering of natural isomorphisms.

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

/-- Mapping `repCompIso` by `singletonFunctor` reverses `repIso (p.comp q)` and applies
the separate reductions and binary comparison. -/
theorem singletonFunctor_mapIso_repCompIso {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    (D.singletonFunctor a c).mapIso (R.repCompIso p q) =
      (R.repIso (p.edge.comp q.edge)).symm ≪≫
        D.hCompIso (R.repIso p.edge) (R.repIso q.edge) ≪≫
          R.mulIso (R.rep p.edge) (R.rep q.edge) :=
  Iso.ext (R.repCompIso_hom_hom p q)

/-- The inverse comparison reverses the same three boundary changes. -/
@[simp]
theorem repCompIso_inv_hom {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    (R.repCompIso p q).inv.hom =
      (R.mulIso (R.rep p.edge) (R.rep q.edge)).inv ≫
        (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).inv ≫
          (R.repIso (p.edge.comp q.edge)).hom := by
  simpa only [Functor.mapIso_inv, inducedFunctor_map, Iso.trans_inv, Iso.symm_inv,
    Category.assoc] using congrArg Iso.inv (R.singletonFunctor_mapIso_repCompIso p q)

@[simp]
theorem repCompComparison_hom_app {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    (R.repCompComparison a b c).hom.app (p, q) = (R.repCompIso p q).hom := (rfl)

@[simp]
theorem repCompComparison_inv_app {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c) :
    (R.repCompComparison a b c).inv.app (p, q) = (R.repCompIso p q).inv := (rfl)

/-- Transporting `R.repIso` along equal paths agrees with conjugating by the equality
isomorphisms on the path and its representative. -/
theorem repIso_congr {a b : O} {p p' : @Quiver.Path O H a b} (hp : p = p') :
    R.repIso p =
      eqToIso (HorizontalGlobular.ext hp) ≪≫ R.repIso p' ≪≫
        eqToIso (HorizontalGlobular.ext
          (congrArg (@Quiver.Hom.toPath O H a b) (congrArg R.rep hp))).symm := by
  subst hp
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Iso.trans_hom, eqToIso.hom, HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  exact eq_of_heq (DoubleCategoryStruct.Cell.cast_heq _ _ _ _ _).symm

/-- Transporting `R.mulIso` along equal generators agrees with conjugating by the equality
isomorphisms on the factors and their chosen composite. -/
theorem mulIso_congr {a b c : O} {f f' : @Quiver.Hom O H a b} {g g' : @Quiver.Hom O H b c}
    (hf : f = f') (hg : g = g') :
    R.mulIso f g =
      D.hCompIso (eqToIso (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H a b) hf)))
          (eqToIso (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H b c) hg))) ≪≫
        R.mulIso f' g' ≪≫
        eqToIso (HorizontalGlobular.ext
          (congrArg (@Quiver.Hom.toPath O H a c) (congrArg₂ R.mul hf hg))).symm := by
  subst hf
  subst hg
  have hl1 : eqToIso
      (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H a b) (rfl : f = f))) =
      Iso.refl (⟨f.toPath⟩ : D.HorizontalGlobular a b) :=
    eqToIso_refl _
  have hl2 : eqToIso
      (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H b c) (rfl : g = g))) =
      Iso.refl (⟨g.toPath⟩ : D.HorizontalGlobular b c) :=
    eqToIso_refl _
  have hr : eqToIso (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H a c)
      (congrArg₂ R.mul (rfl : f = f) (rfl : g = g)))).symm =
      Iso.refl (⟨(R.mul f g).toPath⟩ : D.HorizontalGlobular a c) :=
    eqToIso_refl _
  -- Fold `Quiver.Hom.toPath` vs `Quiver.Path.nil.cons` inside `eqToIso_refl`.
  erw [hl1, hl2, hr, D.hCompIso_refl_right, Functor.mapIso_refl, Iso.refl_trans, Iso.trans_refl]

/-- The recursive comparison of a concatenation factors through the separate
path reductions and the binary comparison. The correction between the two
resulting generators is retained as an isomorphism. -/
theorem repIso_comp_trans_mapIso_repCompIso {a b c : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) :
    R.repIso (p.edge.comp q.edge) ≪≫
        (D.singletonFunctor a c).mapIso (R.repCompIso p q) =
      D.hCompIso (R.repIso p.edge) (R.repIso q.edge) ≪≫
        R.mulIso (R.rep p.edge) (R.rep q.edge) := by
  rw [R.singletonFunctor_mapIso_repCompIso, ← Iso.trans_assoc, Iso.self_symm_id,
    Iso.refl_trans]

/-- Appending a singleton onto a nonempty path already computes its representative via `R.mul`,
so its concatenation comparison is the identity. -/
@[simp]
theorem repCompIso_cons_singleton {a b c d : O} (p : @Quiver.Path O H a b)
    (f : @Quiver.Hom O H b c) (g : @Quiver.Hom O H c d) :
    R.repCompIso ⟨p.cons f⟩ ⟨g.toPath⟩ =
      @Iso.refl (D.HorizontalGenerator a d) inferInstance (R.mul (R.rep (p.cons f)) g) := by
  apply (D.singletonFunctor a d).mapIso_injective
  apply Iso.ext
  rw [← cancel_epi (R.repIso ((p.cons f).comp g.toPath)).hom]
  have h1 := congrArg Iso.hom (R.repIso_comp_trans_mapIso_repCompIso ⟨p.cons f⟩ ⟨g.toPath⟩)
  rw [Iso.trans_hom] at h1
  dsimp only [HorizontalGlobular.edge, Quiver.Hom.toPath, Quiver.Path.comp, rep, foldRep]
    at h1 ⊢
  rw [h1, R.repIso_cons_cons, R.repIso_cons_nil]
  -- Unfold `singletonFunctor.obj` after simplifying `repIso_cons_nil`.
  erw [Functor.mapIso_refl, Iso.refl_hom, Category.comp_id, D.hCompIso_refl_right, Iso.trans_hom]

/-- Concatenating an empty path on the left inserts the inverse left unitor of the
represented generator bicategory, after transporting along `Quiver.Path.nil_comp`. -/
theorem repCompIso_nil_left {a b : O} (q : D.HorizontalGlobular a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ q =
      @eqToIso (D.HorizontalGenerator a b) inferInstance _ _
          (congrArg R.rep (Quiver.Path.nil_comp q.edge)) ≪≫
        (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep q.edge)).symm := by
  apply (D.singletonFunctor a b).mapIso_injective
  apply Iso.ext
  -- Cancel `repIso` and `leftUnitor` modulo `singletonFunctor.obj` and `Bicategory` instances.
  erw [← cancel_epi (R.repIso ((@Quiver.Path.nil O H a).comp q.edge)).hom,
    ← cancel_mono ((D.singletonFunctor a b).mapIso
      (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep q.edge))).hom]
  have h1 := congrArg Iso.hom
    (R.repIso_comp_trans_mapIso_repCompIso ⟨@Quiver.Path.nil O H a⟩ q)
  have h2 := congrArg Iso.hom (R.singletonFunctor_mapIso_leftUnitor (R.rep q.edge))
  have h3 := congrArg Iso.hom (R.repIso_congr (Quiver.Path.nil_comp q.edge))
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom] at h1 h2 h3
  conv_rhs =>
    -- Normalize `singletonFunctor.mapIso` and cancel the right-hand `leftUnitor` factor.
    erw [Functor.mapIso_trans, Functor.mapIso_symm, eqToIso_map (D.singletonFunctor a b),
      Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  conv_lhs =>
    -- Expand via `repIso_comp_trans_mapIso_repCompIso` and simplify `hCompIso` with `unitIso`.
    erw [h1, Category.assoc, h2, ← Category.assoc (R.mulIso (R.unit a) (R.rep q.edge)).hom,
      Iso.hom_inv_id, Category.id_comp, R.repIso_nil,
      ← Category.assoc (D.hCompIso (R.unitIso a) (R.repIso q.edge)).hom,
      ← Iso.trans_hom, ← D.hCompIso_trans, Iso.self_symm_id, Iso.trans_refl,
      congrArg Iso.hom (D.hCompIso_id_left (R.repIso q.edge))]
  -- Normalize remaining boundary `eqToHom`s on both sides.
  erw [h3]
  conv_lhs =>
    erw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, Category.assoc, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  conv_rhs =>
    erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Comparing an empty path followed by a singleton inserts the inverse left
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_singleton {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ ⟨f.toPath⟩ =
      (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  have h := R.repCompIso_nil_left ⟨f.toPath⟩
  dsimp only [HorizontalGlobular.edge, Quiver.Path.comp, Quiver.Hom.toPath, rep, foldRep] at h
  -- Unfold `Bicategory.homCategory` to cancel the reflexive `eqToIso`.
  erw [eqToIso_refl, Iso.refl_trans] at h
  exact h

/-- Concatenating an empty path on the right inserts the inverse right unitor of the
represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_right {a b : O} (p : D.HorizontalGlobular a b) :
    R.repCompIso p ⟨@Quiver.Path.nil O H b⟩ =
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p.edge)).symm := by
  apply (D.singletonFunctor a b).mapIso_injective
  apply Iso.ext
  -- Cancel `repIso` and `rightUnitor` modulo `singletonFunctor.obj` and `Bicategory` instances.
  erw [← cancel_epi (R.repIso (p.edge.comp (@Quiver.Path.nil O H b))).hom,
    ← cancel_mono ((D.singletonFunctor a b).mapIso
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p.edge))).hom]
  have h1 := congrArg Iso.hom
    (R.repIso_comp_trans_mapIso_repCompIso p ⟨@Quiver.Path.nil O H b⟩)
  have h2 := congrArg Iso.hom (R.singletonFunctor_mapIso_rightUnitor (R.rep p.edge))
  simp only [Iso.trans_hom, Iso.symm_hom] at h1 h2
  conv_rhs =>
    -- Normalize `singletonFunctor.mapIso` and cancel the right-hand `rightUnitor` factor.
    erw [Functor.mapIso_symm, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  conv_lhs =>
    -- Expand via `repIso_comp_trans_mapIso_repCompIso` and simplify `hCompIso` with `unitIso`.
    erw [h1, Category.assoc, h2, ← Category.assoc (R.mulIso (R.rep p.edge) (R.unit b)).hom,
      Iso.hom_inv_id, Category.id_comp, R.repIso_nil,
      ← Category.assoc (D.hCompIso (R.repIso p.edge) (R.unitIso b)).hom,
      ← Iso.trans_hom, ← D.hCompIso_trans, Iso.trans_refl, Iso.self_symm_id,
      congrArg Iso.hom (D.hCompIso_id_right (R.repIso p.edge))]
  -- Collapse trailing `eqToHom`s arising from `hCompIso_id_right`.
  erw [Iso.trans_hom, eqToIso.hom, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.id_comp]
  all_goals rfl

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

private theorem repCompIso_assoc_lhs {a b c d : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    (R.repIso ((p.edge.comp q.edge).comp r.edge)).hom ≫
        ((D.singletonFunctor a d).mapIso
          (R.repCompIso ⟨p.edge.comp q.edge⟩ r ≪≫
            (@Bicategory.whiskerRightIso R.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩ _ _
              (R.repCompIso p q) (R.rep r.edge)) ≪≫
            (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
              (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)))).hom =
      (D.hCompIso (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)) (R.repIso r.edge)).hom ≫
        (R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)).hom := by
  have h1 := congrArg Iso.hom (R.repIso_comp_trans_mapIso_repCompIso ⟨p.edge.comp q.edge⟩ r)
  have h3 := congrArg Iso.hom (R.singletonFunctor_mapIso_whiskerRightIso
    (R.repCompIso p q) (R.rep r.edge))
  have h4 := congrArg Iso.hom (R.singletonFunctor_mapIso_associator
    (R.rep p.edge) (R.rep q.edge) (R.rep r.edge))
  have h5 := congrArg Iso.inv (R.repIso_triple (R.rep p.edge) (R.rep q.edge) (R.rep r.edge))
  -- Unfold `Bicategory.homCategory` and `Iso.trans` wrappers to compose morphisms directly.
  simp only [Iso.trans_hom, Iso.symm_hom] at h1 h3 h4 h5
  -- Unfold `singletonFunctor.obj` to compose `repCompIso`, `whiskerRightIso`, and `associator`.
  erw [Functor.mapIso_trans, Functor.mapIso_trans, Iso.trans_hom, Iso.trans_hom, h4, h5,
    ← Category.assoc, ← Category.assoc, h1, Category.assoc, h3]
  -- Absorb `repIso_comp_trans_mapIso_repCompIso p q` into the left `hCompIso` factor.
  erw [Category.assoc (D.hCompIso (R.repIso (p.edge.comp q.edge)) (R.repIso r.edge)).hom,
    Category.assoc (R.mulIso (R.rep (p.edge.comp q.edge)) (R.rep r.edge)).inv,
    Iso.hom_inv_id_assoc,
    ← Category.assoc (D.hCompIso (R.repIso (p.edge.comp q.edge)) (R.repIso r.edge)).hom,
    ← Category.assoc (D.hCompIso (R.repIso (p.edge.comp q.edge)) (R.repIso r.edge)).hom,
    ← Iso.trans_hom, ← D.hCompIso_trans,
    R.repIso_comp_trans_mapIso_repCompIso p q, ← Iso.trans_refl (R.repIso r.edge),
    D.hCompIso_trans, Iso.trans_hom]
  -- Cancel the remaining `mulIso` / `mulIso.inv` pair after `hCompIso_refl_right`.
  erw [Iso.trans_inv, Category.assoc, Category.assoc,
    Category.assoc (R.mulIso (R.mul (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge)).inv,
    Iso.hom_inv_id_assoc, D.hCompIso_refl_right, Iso.hom_inv_id_assoc]
  rfl

private theorem repCompIso_assoc_rhs {a b c d : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    (R.repIso ((p.edge.comp q.edge).comp r.edge)).hom ≫
        ((D.singletonFunctor a d).mapIso
          (@eqToIso (D.HorizontalGenerator a d) inferInstance _ _
              (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≪≫
            R.repCompIso p ⟨q.edge.comp r.edge⟩ ≪≫
            (@Bicategory.whiskerLeftIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
              (R.rep p.edge) _ _ (R.repCompIso q r)))).hom =
      eqToHom (HorizontalGlobular.ext (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≫
        (D.hCompIso (R.repIso p.edge) (D.hCompIso (R.repIso q.edge) (R.repIso r.edge))).hom ≫
          (R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)).hom := by
  have h1 := congrArg Iso.hom (R.repIso_congr (Quiver.Path.comp_assoc p.edge q.edge r.edge))
  have h2 := congrArg Iso.hom (R.repIso_comp_trans_mapIso_repCompIso p ⟨q.edge.comp r.edge⟩)
  have h4 := congrArg Iso.hom (R.singletonFunctor_mapIso_whiskerLeftIso
    (R.rep p.edge) (R.repCompIso q r))
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom] at h1 h2 h4
  -- Unfold `Bicategory` / `singletonFunctor` wrappers over `eqToIso`, `repCompIso`, `whiskerLeft`.
  erw [Functor.mapIso_trans, Functor.mapIso_trans, eqToIso_map (D.singletonFunctor a d),
    Iso.trans_hom, Iso.trans_hom, eqToIso.hom, h1, Category.assoc, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Category.assoc _ ((D.singletonFunctor a d).mapIso _).hom, h2, Category.assoc, h4]
  -- Absorb `repIso_comp_trans_mapIso_repCompIso q r` into the right `hCompIso` factor.
  erw [Iso.hom_inv_id_assoc,
    ← Category.assoc (D.hCompIso (R.repIso p.edge) (R.repIso (q.edge.comp r.edge))).hom,
    ← Iso.trans_hom, ← D.hCompIso_trans,
    R.repIso_comp_trans_mapIso_repCompIso q r, ← Iso.trans_refl (R.repIso p.edge),
    D.hCompIso_trans, Iso.trans_hom, Iso.trans_refl, Category.assoc,
    R.rightReductionIso_hom, D.hCompIso_refl_left]
  rfl

/-- Associativity of `repCompIso` identifies the two parenthesized comparisons of a
triple path concatenation via the associator of the represented generator bicategory. -/
theorem repCompIso_assoc {a b c d : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    R.repCompIso ⟨p.edge.comp q.edge⟩ r ≪≫
        (@Bicategory.whiskerRightIso R.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩ _ _
          (R.repCompIso p q) (R.rep r.edge)) ≪≫
        (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
          (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)) =
      @eqToIso (D.HorizontalGenerator a d) inferInstance _ _
          (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≪≫
        R.repCompIso p ⟨q.edge.comp r.edge⟩ ≪≫
        (@Bicategory.whiskerLeftIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
          (R.rep p.edge) _ _ (R.repCompIso q r)) := by
  apply (D.singletonFunctor a d).mapIso_injective
  apply Iso.ext
  rw [← cancel_epi (R.repIso ((p.edge.comp q.edge).comp r.edge)).hom]
  -- Unfold `singletonFunctor.obj` to match the left/right reductions via `hCompIso_assoc`.
  erw [R.repCompIso_assoc_lhs p q r, R.repCompIso_assoc_rhs p q r,
    congrArg Iso.hom (D.hCompIso_assoc _ _ _)]
  simp only [Iso.trans_hom, eqToIso.hom]
  -- Cancel the reflexive `eqToHom` pair introduced by `hCompIso_assoc`.
  erw [Category.assoc, Category.assoc, eqToHom_refl, Category.id_comp]

/-- Changing a pasted top boundary to the representative of the concatenation factors through
reducing both top boundaries, applying `R.mulIso`, and applying `repCompIso.symm`. -/
theorem changeTop_repIso_hComp {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeTop (R.repIso (p.comp q)) (D.hComp α β) =
      D.changeTop ((D.singletonFunctor a c).mapIso (R.repCompIso ⟨p⟩ ⟨q⟩)).symm
        (D.changeTop (R.mulIso (R.rep p) (R.rep q))
          (D.hComp (D.changeTop (R.repIso p) α) (D.changeTop (R.repIso q) β))) := by
  have h := R.repIso_comp_trans_mapIso_repCompIso ⟨p⟩ ⟨q⟩
  dsimp only [HorizontalGlobular.edge] at h
  rw [D.hComp_changeTop_changeTop, ← D.changeTop_trans, ← D.changeTop_trans,
    ← Iso.trans_assoc, ← h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- Changing a pasted bottom boundary to the representative of the concatenation factors through
reducing both bottom boundaries, applying `R.mulIso`, and applying `repCompIso.symm`. -/
theorem changeBottom_repIso_hComp {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeBottom (R.repIso (r.comp t)) (D.hComp α β) =
      D.changeBottom ((D.singletonFunctor d f).mapIso (R.repCompIso ⟨r⟩ ⟨t⟩)).symm
        (D.changeBottom (R.mulIso (R.rep r) (R.rep t))
          (D.hComp (D.changeBottom (R.repIso r) α) (D.changeBottom (R.repIso t) β))) := by
  have h := R.repIso_comp_trans_mapIso_repCompIso ⟨r⟩ ⟨t⟩
  dsimp only [HorizontalGlobular.edge] at h
  rw [D.hComp_changeBottom_changeBottom, ← D.changeBottom_trans, ← D.changeBottom_trans,
    ← Iso.trans_assoc, ← h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
