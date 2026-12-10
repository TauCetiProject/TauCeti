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

/-- Characterize `R.repCompIso p q = e` by factoring the recursive comparison of the
concatenation through the separate path reductions and the binary comparison. -/
theorem repCompIso_eq_iff {a b c : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c)
    (e : @Iso (D.HorizontalGenerator a c) inferInstance
      (R.rep (p.edge.comp q.edge)) (R.mul (R.rep p.edge) (R.rep q.edge))) :
    R.repCompIso p q = e ↔
      R.repIso (p.edge.comp q.edge) ≪≫ (D.singletonFunctor a c).mapIso e =
        D.hCompIso (R.repIso p.edge) (R.repIso q.edge) ≪≫
          R.mulIso (R.rep p.edge) (R.rep q.edge) := by
  constructor
  · rintro rfl
    exact R.repIso_comp_trans_mapIso_repCompIso p q
  · intro h
    apply (D.singletonFunctor a c).mapIso_injective
    apply Iso.ext
    exact (cancel_epi (R.repIso (p.edge.comp q.edge)).hom).1
      (congrArg Iso.hom ((R.repIso_comp_trans_mapIso_repCompIso p q).trans h.symm))

/-- Appending a single generator to a nonempty path has identity concatenation comparison. -/
@[simp]
theorem repCompIso_cons_singleton {a b c d : O} (p : @Quiver.Path O H a b)
    (f : @Quiver.Hom O H b c) (g : @Quiver.Hom O H c d) :
    R.repCompIso ⟨p.cons f⟩ ⟨g.toPath⟩ =
      @Iso.refl (D.HorizontalGenerator a d) inferInstance (R.mul (R.rep (p.cons f)) g) := by
  -- `R.repCompIso` has path-concatenation endpoints that reduce definitionally on singletons.
  erw [R.repCompIso_eq_iff]
  dsimp only [HorizontalGlobular.edge, Quiver.Hom.toPath, Quiver.Path.comp, rep, foldRep]
  rw [R.repIso_cons_nil g, R.repIso_cons_cons p f g]
  erw [D.hCompIso_refl_right]
  simp only [Functor.mapIso_refl]
  -- `((D.singletonFunctor a d).obj ...)` and `g.toPath` reduce definitionally to the RHS.
  erw [Iso.trans_refl]
  rfl

/-- The comparison for two singleton paths is the identity: their recursive
representation already uses precisely the chosen binary comparison. -/
@[simp]
theorem repCompIso_singleton {a b c : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) :
    R.repCompIso ⟨f.toPath⟩ ⟨g.toPath⟩ =
      @Iso.refl (D.HorizontalGenerator a c) inferInstance (R.mul f g) :=
  R.repCompIso_cons_singleton (@Quiver.Path.nil O H a) f g

private theorem mapIso_trans_generator {a b : O}
    {x y z : (⟨a⟩ : R.GeneratorBicategory) ⟶ ⟨b⟩} (e₁ : x ≅ y) (e₂ : y ≅ z) :
    (D.singletonFunctor a b).mapIso (e₁ ≪≫ e₂) =
      (D.singletonFunctor a b).mapIso e₁ ≪≫ (D.singletonFunctor a b).mapIso e₂ :=
  Functor.mapIso_trans _ _ _

private theorem eqToIso_map_generator {a b : O}
    {x y : (⟨a⟩ : R.GeneratorBicategory) ⟶ ⟨b⟩} (h : x = y) :
    (D.singletonFunctor a b).mapIso (eqToIso h) =
      eqToIso (congrArg (D.singletonFunctor a b).obj h) :=
  eqToIso_map _ _

private theorem repCompIso_eq_trans_symm {a b c : O}
    (p : @Quiver.Path O H a b) (q : @Quiver.Path O H b c)
    {f : D.HorizontalGenerator a c}
    (e : @Iso ((⟨a⟩ : R.GeneratorBicategory) ⟶ ⟨c⟩) _ (R.rep (p.comp q)) f)
    (u : @Iso ((⟨a⟩ : R.GeneratorBicategory) ⟶ ⟨c⟩) _ (R.mul (R.rep p) (R.rep q)) f)
    (h : (D.hCompIso (R.repIso p) (R.repIso q) ≪≫ R.mulIso (R.rep p) (R.rep q)) ≪≫
        (D.singletonFunctor a c).mapIso u =
      R.repIso (p.comp q) ≪≫ (D.singletonFunctor a c).mapIso e) :
    R.repCompIso ⟨p⟩ ⟨q⟩ = e ≪≫ u.symm := by
  have hmul :
      (D.singletonFunctor a c).mapIso (R.repCompIso ⟨p⟩ ⟨q⟩ ≪≫ u) =
        (D.singletonFunctor a c).mapIso e := by
    have hpre :
        R.repIso (p.comp q) ≪≫ (D.singletonFunctor a c).mapIso (R.repCompIso ⟨p⟩ ⟨q⟩ ≪≫ u) =
          R.repIso (p.comp q) ≪≫ (D.singletonFunctor a c).mapIso e := by
      erw [R.mapIso_trans_generator, ← Iso.trans_assoc,
        R.repIso_comp_trans_mapIso_repCompIso ⟨p⟩ ⟨q⟩]
      exact h
    apply Iso.ext
    exact (cancel_epi (R.repIso (p.comp q)).hom).1 (congrArg Iso.hom hpre)
  have hcomp := (D.singletonFunctor a c).mapIso_injective hmul
  have hsymm := congrArg
    (fun k : @Iso ((⟨a⟩ : R.GeneratorBicategory) ⟶ ⟨c⟩) _ (R.rep (p.comp q)) f ↦ k ≪≫ u.symm)
    hcomp
  dsimp only at hsymm
  -- `≪≫` in `hsymm` uses `Bicategory.homCategory`; `erw` cancels `u`.
  erw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at hsymm
  exact hsymm

/-- Concatenating an empty path on the left inserts the inverse left unitor of the
represented generator bicategory, transported along `nil_comp`. -/
theorem repCompIso_nil_left {a b : O} (p : @Quiver.Path O H a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ ⟨p⟩ =
      @eqToIso (D.HorizontalGenerator a b) inferInstance _ _
          (congrArg R.rep (Quiver.Path.nil_comp p)) ≪≫
        (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p)).symm := by
  refine R.repCompIso_eq_trans_symm (@Quiver.Path.nil O H a) p
    (@eqToIso (D.HorizontalGenerator a b) inferInstance _ _
      (congrArg R.rep (Quiver.Path.nil_comp p)))
    (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p)) ?_
  erw [R.singletonFunctor_mapIso_leftUnitor]
  rw [R.repIso_nil]
  dsimp only [HorizontalGlobular.edge, rep_nil, singletonFunctor, inducedFunctor_obj]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (R.mulIso (R.unit a) (R.rep p)), Iso.self_symm_id, Iso.refl_trans]
  have hid : D.hCompIso (R.unitIso a) (R.repIso p) =
      D.hCompIso (Iso.refl _) (R.repIso p) ≪≫ D.hCompIso (R.unitIso a) (Iso.refl _) := by
    rw [← D.hCompIso_trans, Iso.refl_trans, Iso.trans_refl]
  rw [hid, Iso.trans_assoc]
  have hcancel :
      D.hCompIso (R.unitIso a) (Iso.refl (⟨(R.rep p).toPath⟩ : D.HorizontalGlobular a b)) ≪≫
        D.hCompIso (R.unitIso a).symm
          (Iso.refl (⟨(R.rep p).toPath⟩ : D.HorizontalGlobular a b)) =
        Iso.refl _ := by
    rw [← D.hCompIso_trans, Iso.self_symm_id, Iso.refl_trans, D.hCompIso_refl]
  rw [← Iso.trans_assoc
      (D.hCompIso (R.unitIso a) (Iso.refl (⟨(R.rep p).toPath⟩ : D.HorizontalGlobular a b))),
    hcancel, Iso.refl_trans, D.hCompIso_id_left, eqToIso_map,
    R.repIso_congr (Quiver.Path.nil_comp p)]
  -- Cancel the inverse `eqToIso` pairs across `toPath` and `edgeId`/`edgeComp` wrappers.
  simp only [Iso.trans_assoc]
  erw [eqToIso_trans, eqToIso_refl, Iso.trans_refl, eqToIso_trans, eqToIso_refl,
    Iso.trans_refl]

/-- Comparing an empty path followed by a singleton inserts the inverse left
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_singleton {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ ⟨f.toPath⟩ =
      (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  rw [R.repCompIso_nil_left]
  -- `R.rep (nil.comp f.toPath)` and `R.rep f.toPath` reduce definitionally to `f`.
  erw [eqToIso_refl, Iso.refl_trans]
  rfl

/-- Concatenating an empty path on the right inserts the inverse right unitor of the
represented generator bicategory. -/
-- Not `@[simp]`: keeping `repCompIso_singleton_nil` as `@[simp]` avoids leaving `R.rep f.toPath`
-- unsimplified when rewriting a singleton-nil concatenation.
theorem repCompIso_nil_right {a b : O} (p : @Quiver.Path O H a b) :
    R.repCompIso ⟨p⟩ ⟨@Quiver.Path.nil O H b⟩ =
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p)).symm := by
  have h :
      R.repCompIso ⟨p⟩ ⟨@Quiver.Path.nil O H b⟩ =
        @eqToIso (D.HorizontalGenerator a b) inferInstance _ _
            (congrArg R.rep (Quiver.Path.comp_nil p)) ≪≫
          (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p)).symm := by
    refine R.repCompIso_eq_trans_symm p (@Quiver.Path.nil O H b)
      (@eqToIso (D.HorizontalGenerator a b) inferInstance _ _
        (congrArg R.rep (Quiver.Path.comp_nil p)))
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p)) ?_
    erw [R.singletonFunctor_mapIso_rightUnitor]
    rw [R.repIso_nil]
    dsimp only [HorizontalGlobular.edge, rep_nil, singletonFunctor, inducedFunctor_obj]
    simp only [Iso.trans_assoc]
    rw [← Iso.trans_assoc (R.mulIso (R.rep p) (R.unit b)), Iso.self_symm_id, Iso.refl_trans]
    have hid : D.hCompIso (R.repIso p) (R.unitIso b) =
        D.hCompIso (R.repIso p) (Iso.refl _) ≪≫ D.hCompIso (Iso.refl _) (R.unitIso b) := by
      rw [← D.hCompIso_trans, Iso.trans_refl, Iso.refl_trans]
    rw [hid, Iso.trans_assoc]
    have hcancel :
        D.hCompIso (Iso.refl (⟨(R.rep p).toPath⟩ : D.HorizontalGlobular a b)) (R.unitIso b) ≪≫
          D.hCompIso (Iso.refl (⟨(R.rep p).toPath⟩ : D.HorizontalGlobular a b))
            (R.unitIso b).symm = Iso.refl _ := by
      rw [← D.hCompIso_trans, Iso.self_symm_id, Iso.refl_trans, D.hCompIso_refl]
    rw [← Iso.trans_assoc
        (D.hCompIso (Iso.refl (⟨(R.rep p).toPath⟩ : D.HorizontalGlobular a b)) (R.unitIso b)),
      hcancel, Iso.refl_trans, D.hCompIso_id_right, eqToIso_map,
      R.repIso_congr (Quiver.Path.comp_nil p)]
    -- Cancel the inverse `eqToIso` pairs across `toPath` and `edgeId`/`edgeComp` wrappers.
    simp only [Iso.trans_assoc]
    erw [eqToIso_trans, eqToIso_refl, Iso.trans_refl]
  -- `R.rep (p.comp nil)` reduces definitionally to `R.rep p`; `≪≫` is in `GeneratorBicategory`.
  erw [eqToIso_refl, Iso.refl_trans] at h
  exact h

/-- Comparing a singleton followed by an empty path inserts the inverse right
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_singleton_nil {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨f.toPath⟩ ⟨@Quiver.Path.nil O H b⟩ =
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm :=
  R.repCompIso_nil_right f.toPath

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

private theorem repIso_comp_assoc_lhs {a b c d : O} (p : @Quiver.Path O H a b)
    (q : @Quiver.Path O H b c) (r : @Quiver.Path O H c d) :
    R.repIso ((p.comp q).comp r) ≪≫
        (D.singletonFunctor a d).mapIso
          (R.repCompIso ⟨p.comp q⟩ ⟨r⟩ ≪≫
            @Bicategory.whiskerRightIso R.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩ _ _
              (R.repCompIso ⟨p⟩ ⟨q⟩) (R.rep r) ≪≫
            @Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
              (R.rep p) (R.rep q) (R.rep r)) =
      eqToIso (congrArg HorizontalGlobular.mk (Quiver.Path.comp_assoc p q r)) ≪≫
        D.hCompIso (R.repIso p) (D.hCompIso (R.repIso q) (R.repIso r)) ≪≫
        D.hCompIso (Iso.refl _) (R.mulIso (R.rep q) (R.rep r)) ≪≫
        R.mulIso (R.rep p) (R.mul (R.rep q) (R.rep r)) := by
  erw [R.mapIso_trans_generator, R.mapIso_trans_generator,
    ← Iso.trans_assoc, ← Iso.trans_assoc,
    R.repIso_comp_trans_mapIso_repCompIso ⟨p.comp q⟩ ⟨r⟩,
    R.singletonFunctor_mapIso_whiskerRightIso,
    R.singletonFunctor_mapIso_associator_eq_hCompIso]
  dsimp only [HorizontalGlobular.edge, singletonFunctor, inducedFunctor_obj,
    CategoryStruct.comp, BicategoryInductionData.comp_eq, inductionData]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (R.mulIso (R.rep (p.comp q)) (R.rep r)), Iso.self_symm_id,
    Iso.refl_trans, ← Iso.trans_assoc (D.hCompIso (R.repIso (p.comp q)) (R.repIso r)),
    ← D.hCompIso_trans, Iso.trans_refl, R.repIso_comp_trans_mapIso_repCompIso ⟨p⟩ ⟨q⟩]
  have hsplit : D.hCompIso (D.hCompIso (R.repIso p) (R.repIso q) ≪≫ R.mulIso (R.rep p) (R.rep q))
      (R.repIso r) =
      D.hCompIso (D.hCompIso (R.repIso p) (R.repIso q)) (R.repIso r) ≪≫
        D.hCompIso (R.mulIso (R.rep p) (R.rep q)) (Iso.refl _) := by
    rw [← D.hCompIso_trans, Iso.trans_refl]
  rw [hsplit]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (R.mulIso (R.mul (R.rep p) (R.rep q)) (R.rep r)), Iso.self_symm_id,
    Iso.refl_trans]
  have hcancel :
      D.hCompIso (R.mulIso (R.rep p) (R.rep q))
          (Iso.refl (⟨(R.rep r).toPath⟩ : D.HorizontalGlobular c d)) ≪≫
        D.hCompIso (R.mulIso (R.rep p) (R.rep q)).symm
          (Iso.refl (⟨(R.rep r).toPath⟩ : D.HorizontalGlobular c d)) = Iso.refl _ := by
    rw [← D.hCompIso_trans, Iso.self_symm_id, Iso.refl_trans, D.hCompIso_refl]
  rw [← Iso.trans_assoc
    (D.hCompIso (R.mulIso (R.rep p) (R.rep q))
      (Iso.refl (⟨(R.rep r).toPath⟩ : D.HorizontalGlobular c d))),
    hcancel, Iso.refl_trans, D.hCompIso_assoc]
  simp only [Iso.trans_assoc]
  -- Cancel the inverse associativity transports across `edgeComp` and `toPath` wrappers.
  congr 2
  erw [← Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.refl_trans]

private theorem repIso_comp_assoc_rhs {a b c d : O} (p : @Quiver.Path O H a b)
    (q : @Quiver.Path O H b c) (r : @Quiver.Path O H c d) :
    R.repIso ((p.comp q).comp r) ≪≫
        (D.singletonFunctor a d).mapIso
          (@eqToIso (D.HorizontalGenerator a d) inferInstance _ _
              (congrArg R.rep (Quiver.Path.comp_assoc p q r)) ≪≫
            R.repCompIso ⟨p⟩ ⟨q.comp r⟩ ≪≫
            @Bicategory.whiskerLeftIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩ (R.rep p) _ _
              (R.repCompIso ⟨q⟩ ⟨r⟩)) =
      eqToIso (congrArg HorizontalGlobular.mk (Quiver.Path.comp_assoc p q r)) ≪≫
        D.hCompIso (R.repIso p) (D.hCompIso (R.repIso q) (R.repIso r)) ≪≫
        D.hCompIso (Iso.refl _) (R.mulIso (R.rep q) (R.rep r)) ≪≫
        R.mulIso (R.rep p) (R.mul (R.rep q) (R.rep r)) := by
  erw [R.mapIso_trans_generator, R.mapIso_trans_generator, R.eqToIso_map_generator,
    ← Iso.trans_assoc, ← Iso.trans_assoc, R.repIso_congr (Quiver.Path.comp_assoc p q r)]
  simp only [Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.trans_refl]
  rw [← Iso.trans_assoc (R.repIso (p.comp (q.comp r))),
    R.repIso_comp_trans_mapIso_repCompIso ⟨p⟩ ⟨q.comp r⟩]
  erw [R.singletonFunctor_mapIso_whiskerLeftIso]
  dsimp only [HorizontalGlobular.edge, singletonFunctor, inducedFunctor_obj,
    CategoryStruct.comp, BicategoryInductionData.comp_eq, inductionData]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (R.mulIso (R.rep p) (R.rep (q.comp r))), Iso.self_symm_id,
    Iso.refl_trans, ← Iso.trans_assoc (D.hCompIso (R.repIso p) (R.repIso (q.comp r))),
    ← D.hCompIso_trans, Iso.trans_refl, R.repIso_comp_trans_mapIso_repCompIso ⟨q⟩ ⟨r⟩]
  have hsplit : D.hCompIso (R.repIso p)
      (D.hCompIso (R.repIso q) (R.repIso r) ≪≫ R.mulIso (R.rep q) (R.rep r)) =
      D.hCompIso (R.repIso p) (D.hCompIso (R.repIso q) (R.repIso r)) ≪≫
        D.hCompIso (Iso.refl _) (R.mulIso (R.rep q) (R.rep r)) := by
    rw [← D.hCompIso_trans, Iso.trans_refl]
  rw [hsplit, Iso.trans_assoc]

/-- Associativity of path-concatenation comparisons in a non-strict horizontal representation,
identifying the two reductions of a triple concatenation through the generator associator. -/
theorem repCompIso_assoc {a b c d : O} (p : @Quiver.Path O H a b)
    (q : @Quiver.Path O H b c) (r : @Quiver.Path O H c d) :
    R.repCompIso ⟨p.comp q⟩ ⟨r⟩ ≪≫
        @Bicategory.whiskerRightIso R.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩ _ _
          (R.repCompIso ⟨p⟩ ⟨q⟩) (R.rep r) ≪≫
        @Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
          (R.rep p) (R.rep q) (R.rep r) =
      @eqToIso (D.HorizontalGenerator a d) inferInstance _ _
          (congrArg R.rep (Quiver.Path.comp_assoc p q r)) ≪≫
        R.repCompIso ⟨p⟩ ⟨q.comp r⟩ ≪≫
        @Bicategory.whiskerLeftIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩ (R.rep p) _ _
          (R.repCompIso ⟨q⟩ ⟨r⟩) := by
  have heq :
      (D.singletonFunctor a d).mapIso
          (R.repCompIso ⟨p.comp q⟩ ⟨r⟩ ≪≫
            @Bicategory.whiskerRightIso R.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩ _ _
              (R.repCompIso ⟨p⟩ ⟨q⟩) (R.rep r) ≪≫
            @Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
              (R.rep p) (R.rep q) (R.rep r)) =
        (D.singletonFunctor a d).mapIso
          (@eqToIso (D.HorizontalGenerator a d) inferInstance _ _
              (congrArg R.rep (Quiver.Path.comp_assoc p q r)) ≪≫
            R.repCompIso ⟨p⟩ ⟨q.comp r⟩ ≪≫
            @Bicategory.whiskerLeftIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩ (R.rep p) _ _
              (R.repCompIso ⟨q⟩ ⟨r⟩)) := by
    apply Iso.ext
    exact (cancel_epi (R.repIso ((p.comp q).comp r)).hom).1
      (congrArg Iso.hom ((R.repIso_comp_assoc_lhs p q r).trans
        (R.repIso_comp_assoc_rhs p q r).symm))
  exact (D.singletonFunctor a d).mapIso_injective heq

/-- Changing a concatenated top boundary along `repIso` and then along `repCompIso` agrees
with changing each factor's top boundary separately before pasting and applying `mulIso`. -/
theorem changeTop_repCompIso_changeTop_repIso {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeTop ((D.singletonFunctor a c).mapIso (R.repCompIso ⟨p⟩ ⟨q⟩))
        (D.changeTop (R.repIso (p.comp q)) (D.hComp α β)) =
      D.changeTop (R.mulIso (R.rep p) (R.rep q))
        (D.hComp (D.changeTop (R.repIso p) α) (D.changeTop (R.repIso q) β)) := by
  rw [D.hComp_changeTop_changeTop, ← D.changeTop_trans, ← D.changeTop_trans,
    R.repIso_comp_trans_mapIso_repCompIso ⟨p⟩ ⟨q⟩]

/-- Changing a concatenated bottom boundary along `repIso` and then along `repCompIso` agrees
with changing each factor's bottom boundary separately before pasting and applying `mulIso`. -/
theorem changeBottom_repCompIso_changeBottom_repIso {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeBottom ((D.singletonFunctor d f).mapIso (R.repCompIso ⟨r⟩ ⟨t⟩))
        (D.changeBottom (R.repIso (r.comp t)) (D.hComp α β)) =
      D.changeBottom (R.mulIso (R.rep r) (R.rep t))
        (D.hComp (D.changeBottom (R.repIso r) α) (D.changeBottom (R.repIso t) β)) := by
  rw [D.hComp_changeBottom_changeBottom, ← D.changeBottom_trans, ← D.changeBottom_trans,
    R.repIso_comp_trans_mapIso_repCompIso ⟨r⟩ ⟨t⟩]

/-- Changing a concatenated top boundary along `repIso` factors through changing each factor's
top boundary separately, applying `mulIso`, and undoing `repCompIso`. -/
theorem changeTop_repIso_comp_eq_changeTop_repCompIso_symm {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeTop (R.repIso (p.comp q)) (D.hComp α β) =
      D.changeTop ((D.singletonFunctor a c).mapIso (R.repCompIso ⟨p⟩ ⟨q⟩)).symm
        (D.changeTop (R.mulIso (R.rep p) (R.rep q))
          (D.hComp (D.changeTop (R.repIso p) α) (D.changeTop (R.repIso q) β))) := by
  rw [← R.changeTop_repCompIso_changeTop_repIso α β, D.changeTop_symm_changeTop]

/-- Changing a concatenated bottom boundary along `repIso` factors through changing each
factor's bottom boundary separately, applying `mulIso`, and undoing `repCompIso`. -/
theorem changeBottom_repIso_comp_eq_changeBottom_repCompIso_symm {a b c d e f : O}
    {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.changeBottom (R.repIso (r.comp t)) (D.hComp α β) =
      D.changeBottom ((D.singletonFunctor d f).mapIso (R.repCompIso ⟨r⟩ ⟨t⟩)).symm
        (D.changeBottom (R.mulIso (R.rep r) (R.rep t))
          (D.hComp (D.changeBottom (R.repIso r) α) (D.changeBottom (R.repIso t) β))) := by
  rw [← R.changeBottom_repCompIso_changeBottom_repIso α β, D.changeBottom_symm_changeBottom]

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
