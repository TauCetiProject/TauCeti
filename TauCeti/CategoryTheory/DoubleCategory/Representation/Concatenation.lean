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
isomorphism (`repCompIso`): expand the representative back to the concatenated
path, reduce its two factors separately, and apply the chosen binary comparison.
The comparison is natural in both globular cells (constructed using Mathlib's
product and whiskering of natural isomorphisms) and includes empty paths.

Without assuming strictness, `repCompIso` is uniquely characterized by factoring
`repIso` of a concatenation through the separate factor reductions and the binary
comparison (`repCompIso_eq_iff`). For arbitrary paths it satisfies left and right
unit laws (`repCompIso_nil_left`, `repCompIso_nil_right`) and an associativity
coherence law (`repCompIso_assoc`) with the unitors and associator of the
represented generator bicategory, recovering those structure isomorphisms and the
binary comparison on empty and singleton paths. It also governs how changing the
top or bottom boundary of a horizontal pasting along `repIso` interacts with
reducing each factor separately (`changeTop_repCompIso_changeTop_repIso`,
`changeBottom_repCompIso_changeBottom_repIso`). In addition, the two binary reductions of a
length-three path (`repIso` and `rightReductionIso`) are identified through the induced
generator associator, and the left- and right-unit reductions of a singleton path are identified
through the induced generator unitors, together with the corresponding cell boundary-change
formulas.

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

private theorem eq_of_repIso_trans_mapIso_eq {a b : O} (p : @Quiver.Path O H a b)
    {f : D.HorizontalGenerator a b}
    {e e' : @Iso (D.HorizontalGenerator a b) inferInstance (R.rep p) f}
    (h : R.repIso p ≪≫ (D.singletonFunctor a b).mapIso e =
      R.repIso p ≪≫ (D.singletonFunctor a b).mapIso e') :
    e = e' :=
  (D.singletonFunctor a b).mapIso_injective
    (Iso.ext ((cancel_epi (R.repIso p).hom).1 (congrArg Iso.hom h)))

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
    exact R.eq_of_repIso_trans_mapIso_eq (p.edge.comp q.edge)
      ((R.repIso_comp_trans_mapIso_repCompIso p q).trans h.symm)

/-- Appending a single generator to a nonempty path has identity concatenation comparison. -/
@[simp]
theorem repCompIso_cons_singleton {a b c d : O} (p : @Quiver.Path O H a b)
    (f : @Quiver.Hom O H b c) (g : @Quiver.Hom O H c d) :
    R.repCompIso ⟨p.cons f⟩ ⟨g.toPath⟩ =
      @Iso.refl (D.HorizontalGenerator a d) inferInstance (R.mul (R.rep (p.cons f)) g) := by
  refine (R.repCompIso_eq_iff ⟨p.cons f⟩ ⟨g.toPath⟩ _).mpr ?_
  dsimp only [HorizontalGlobular.edge, Quiver.Hom.toPath]
  -- `(p.cons f).comp (nil.cons g)` is defeq to `(p.cons f).cons g`, whose `R.rep` is defeq to
  -- `R.mul (R.rep (p.cons f)) g`, and `R.rep (nil.cons g)` is defeq to `g`.
  erw [Functor.mapIso_refl, Iso.trans_refl]
  rw [R.repIso_cons_nil]
  -- `hCompIso_refl_right` and `repIso_cons_cons` match across the same path-comp defeq.
  erw [D.hCompIso_refl_right, R.repIso_cons_cons]
  rfl

/-- The comparison for two singleton paths is the identity: their recursive
representation already uses precisely the chosen binary comparison. -/
@[simp]
theorem repCompIso_singleton {a b c : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) :
    R.repCompIso ⟨f.toPath⟩ ⟨g.toPath⟩ =
      @Iso.refl (D.HorizontalGenerator a c) inferInstance (R.mul f g) :=
  R.repCompIso_cons_singleton (@Quiver.Path.nil O H a) f g

private theorem repIso_comp_trans_mapIso_repCompIso_assoc {a b c : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c)
    {s : D.HorizontalGlobular a c}
    (e : (⟨@Quiver.Hom.toPath O H a c (R.mul (R.rep p.edge) (R.rep q.edge))⟩ :
      D.HorizontalGlobular a c) ≅ s) :
    R.repIso (p.edge.comp q.edge) ≪≫
        (D.singletonFunctor a c).mapIso (R.repCompIso p q) ≪≫ e =
      D.hCompIso (R.repIso p.edge) (R.repIso q.edge) ≪≫
        R.mulIso (R.rep p.edge) (R.rep q.edge) ≪≫ e := by
  rw [← Iso.trans_assoc, R.repIso_comp_trans_mapIso_repCompIso p q, Iso.trans_assoc]

private theorem repCompIso_eq_trans_symm {a b c : O}
    (p : @Quiver.Path O H a b) (q : @Quiver.Path O H b c)
    {f : D.HorizontalGenerator a c}
    (e : @Iso ((⟨a⟩ : R.GeneratorBicategory) ⟶ ⟨c⟩) _ (R.rep (p.comp q)) f)
    (u : @Iso ((⟨a⟩ : R.GeneratorBicategory) ⟶ ⟨c⟩) _ (R.mul (R.rep p) (R.rep q)) f)
    (h : D.hCompIso (R.repIso p) (R.repIso q) ≪≫ R.mulIso (R.rep p) (R.rep q) ≪≫
        (D.singletonFunctor a c).mapIso u =
      R.repIso (p.comp q) ≪≫ (D.singletonFunctor a c).mapIso e) :
    R.repCompIso ⟨p⟩ ⟨q⟩ = e ≪≫ u.symm := by
  have hcomp : R.repCompIso ⟨p⟩ ⟨q⟩ ≪≫ u = e := by
    refine R.eq_of_repIso_trans_mapIso_eq (p.comp q) ?_
    -- Bridge `GeneratorBicategory` vs `HorizontalGenerator` category instances on `≪≫`.
    erw [(D.singletonFunctor a c).mapIso_trans,
      R.repIso_comp_trans_mapIso_repCompIso_assoc ⟨p⟩ ⟨q⟩]
    exact h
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
  -- Unfold `leftUnitor` across the `GeneratorBicategory` wrapper and cancel `mulIso`.
  erw [R.singletonFunctor_mapIso_leftUnitor]
  rw [R.repIso_nil]
  dsimp only [HorizontalGlobular.edge, rep_nil, singletonFunctor, inducedFunctor_obj]
  simp only [Iso.self_symm_id_assoc]
  -- Combine `unitIso` with `(unitIso).symm`; `@Quiver.Path.nil O H a` is defeq to `edgeId`.
  rw [← D.hCompIso_trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  erw [D.hCompIso_id_left]
  rw [eqToIso_map, R.repIso_congr (Quiver.Path.nil_comp p)]
  simp only [Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.trans_refl]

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
  refine (R.repCompIso_eq_trans_symm p (@Quiver.Path.nil O H b)
    (@eqToIso (D.HorizontalGenerator a b) inferInstance _ _
      (congrArg R.rep (Quiver.Path.comp_nil p)))
    (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p)) ?_).trans ?_
  · -- Unfold `rightUnitor` across the `GeneratorBicategory` wrapper and cancel `mulIso`.
    erw [R.singletonFunctor_mapIso_rightUnitor]
    rw [R.repIso_nil]
    dsimp only [HorizontalGlobular.edge, rep_nil, singletonFunctor, inducedFunctor_obj]
    simp only [Iso.self_symm_id_assoc]
    -- Combine `unitIso` with `(unitIso).symm`; `@Quiver.Path.nil O H b` is defeq to `edgeId`.
    rw [← D.hCompIso_trans_assoc, Iso.trans_refl, Iso.self_symm_id]
    erw [D.hCompIso_id_right]
    rw [eqToIso_map, R.repIso_congr (Quiver.Path.comp_nil p)]
    simp only [Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.trans_refl]
  · -- `R.rep (p.comp nil)` reduces definitionally to `R.rep p`; `≪≫` is in `GeneratorBicategory`.
    erw [eqToIso_refl, Iso.refl_trans]
    rfl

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
  refine (R.repCompIso_eq_iff ⟨f.toPath⟩ ⟨g.toPath.cons h⟩ _).mpr ?_
  -- `associator` lives in `GeneratorBicategory` (hom-category defeq to `HorizontalGenerator`).
  erw [R.singletonFunctor_mapIso_associator f g h]
  dsimp only [HorizontalGlobular.edge, edgeComp, pathCategory, Paths.categoryPaths,
    Quiver.Path.comp]
  -- `R.rep` of singletons and length-2/3 paths reduces definitionally, `(D.hWhiskerRight _).obj`
  -- is defeq to `edgeComp`, and `Category.assoc` on singleton paths reduces to `rfl`.
  erw [R.repIso_triple, R.repIso_cons_cons_nil]
  dsimp only [Quiver.Hom.toPath]
  rw [R.repIso_cons_nil]
  erw [Iso.trans_assoc, Iso.self_symm_id_assoc, D.hCompIso_refl_right,
    Functor.mapIso_symm, Iso.self_symm_id_assoc, eqToIso_refl, Iso.refl_trans]
  rfl

/-! ### Direct unit and triple binary reductions -/

/-- Reducing the left-identity path `[] ++ [f]` through the nullary and binary comparisons
equals the inverse of the induced left unitor on generators. -/
theorem hWhiskerRight_unitIso_trans_mulIso {a b : O} (f : @Quiver.Hom O H a b) :
    (D.hWhiskerRight (@Quiver.Hom.toPath O H a b f)).mapIso (R.unitIso a) ≪≫
        R.mulIso (R.unit a) f =
      (D.singletonFunctor a b).mapIso
        (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  have h := R.repIso_comp_trans_mapIso_repCompIso
    ⟨@Quiver.Path.nil O H a⟩ ⟨@Quiver.Hom.toPath O H a b f⟩
  dsimp only [HorizontalGlobular.edge] at h
  -- `Quiver.Hom.toPath` and `GeneratorBicategory` hom-categories need default transparency.
  erw [R.repIso_cons_nil, Iso.refl_trans, R.repIso_nil, R.repCompIso_nil_singleton f,
    Functor.mapIso_symm, D.hCompIso_refl_right] at h
  exact h.symm

/-- Comparing the left-unit reduction of `[f]` back to `[f]` recovers the induced left unitor
of `R.GeneratorBicategory`. -/
theorem hWhiskerRight_unitIso_trans_mulIso_symm {a b : O} (f : @Quiver.Hom O H a b) :
    ((D.hWhiskerRight (@Quiver.Hom.toPath O H a b f)).mapIso (R.unitIso a) ≪≫
        R.mulIso (R.unit a) f).symm =
      (D.singletonFunctor a b).mapIso
        (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f) := by
  rw [R.hWhiskerRight_unitIso_trans_mulIso]
  -- Unfold `GeneratorBicategory` hom-category instance to cancel `Iso.symm` inside `mapIso`.
  erw [Functor.mapIso_symm]
  rfl

/-- Reducing the right-identity path `[f] ++ []` through the nullary and binary comparisons
equals the inverse of the induced right unitor on generators. -/
theorem hWhiskerLeft_unitIso_trans_mulIso {a b : O} (f : @Quiver.Hom O H a b) :
    (D.hWhiskerLeft (@Quiver.Hom.toPath O H a b f)).mapIso (R.unitIso b) ≪≫
        R.mulIso f (R.unit b) =
      (D.singletonFunctor a b).mapIso
        (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  have h := R.repIso_comp_trans_mapIso_repCompIso
    ⟨@Quiver.Hom.toPath O H a b f⟩ ⟨@Quiver.Path.nil O H b⟩
  dsimp only [HorizontalGlobular.edge] at h
  -- `Quiver.Hom.toPath` and `GeneratorBicategory` hom-categories need default transparency.
  erw [R.repIso_cons_nil, Iso.refl_trans, R.repIso_nil, R.repCompIso_singleton_nil f,
    Functor.mapIso_symm, D.hCompIso_refl_left] at h
  exact h.symm

/-- Comparing the right-unit reduction of `[f]` back to `[f]` recovers the induced right unitor
of `R.GeneratorBicategory`. -/
theorem hWhiskerLeft_unitIso_trans_mulIso_symm {a b : O} (f : @Quiver.Hom O H a b) :
    ((D.hWhiskerLeft (@Quiver.Hom.toPath O H a b f)).mapIso (R.unitIso b) ≪≫
        R.mulIso f (R.unit b)).symm =
      (D.singletonFunctor a b).mapIso
        (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f) := by
  rw [R.hWhiskerLeft_unitIso_trans_mulIso]
  -- Unfold `GeneratorBicategory` hom-category instance to cancel `Iso.symm` inside `mapIso`.
  erw [Functor.mapIso_symm]
  rfl

/-- The left-associated binary reduction of `[f, g, h]` followed by the induced associator
equals the right-associated binary reduction `R.rightReductionIso f g h`. -/
theorem repIso_triple_trans_mapIso_associator {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    R.repIso (((@Quiver.Hom.toPath O H a b f).cons g).cons h) ≪≫
        (D.singletonFunctor a d).mapIso
          (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h) =
      R.rightReductionIso f g h := by
  have hcomp := R.repIso_comp_trans_mapIso_repCompIso
    ⟨@Quiver.Hom.toPath O H a b f⟩ ⟨(@Quiver.Hom.toPath O H b c g).cons h⟩
  dsimp only [HorizontalGlobular.edge] at hcomp
  -- `Quiver.Hom.toPath` and `GeneratorBicategory` hom-categories need default transparency.
  erw [R.repIso_cons_nil, R.repIso_cons_cons_nil, R.repCompIso_singleton_pair f g h,
    D.hCompIso_refl_left] at hcomp
  exact hcomp.trans (R.rightReductionIso_def f g h).symm

/-- Comparing the left-associated and right-associated reductions of `[f, g, h]` recovers the
induced associator of `R.GeneratorBicategory`. -/
theorem repIso_triple_symm_trans_rightReductionIso {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    (R.repIso (((@Quiver.Hom.toPath O H a b f).cons g).cons h)).symm ≪≫
        R.rightReductionIso f g h =
      (D.singletonFunctor a d).mapIso
        (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h) := by
  -- `GeneratorBicategory` hom-category vs `HorizontalGenerator` requires `erw`.
  erw [← R.repIso_triple_trans_mapIso_associator f g h, ← Iso.trans_assoc,
    Iso.symm_self_id, Iso.refl_trans]
  rfl

/-- The right-associated binary reduction of `[f, g, h]` followed by the inverse induced
associator recovers the left-associated binary reduction `R.repIso`. -/
theorem rightReductionIso_trans_mapIso_associator_symm {a b c d : O}
    (f : @Quiver.Hom O H a b) (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    R.rightReductionIso f g h ≪≫
        (D.singletonFunctor a d).mapIso
          (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).symm =
      R.repIso (((@Quiver.Hom.toPath O H a b f).cons g).cons h) := by
  rw [← R.repIso_triple_trans_mapIso_associator f g h]
  -- Unfold `GeneratorBicategory` hom-category instance to cancel `associator` with its inverse.
  erw [Functor.mapIso_symm, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- Comparing the explicit left- and right-associated binary reductions of `[f, g, h]`
recovers the induced associator of `R.GeneratorBicategory`. -/
theorem binaryReductions_associator {a b c d : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d) :
    ((D.hWhiskerRight (@Quiver.Hom.toPath O H c d h)).mapIso (R.mulIso f g) ≪≫
        R.mulIso (R.mul f g) h).symm ≪≫
      ((D.hWhiskerLeft (@Quiver.Hom.toPath O H a b f)).mapIso (R.mulIso g h) ≪≫
        R.mulIso f (R.mul g h)) =
      (D.singletonFunctor a d).mapIso
        (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h) := by
  -- `repIso_triple` and `rightReductionIso_def` unify across `Quiver.Hom.toPath` at default
  -- transparency.
  erw [← R.repIso_triple f g h, ← R.rightReductionIso_def f g h]
  exact R.repIso_triple_symm_trans_rightReductionIso f g h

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
  -- Stage 1: expand `repCompIso ⟨p.comp q⟩ ⟨r⟩`, `whiskerRightIso`, and `associator` across the
  -- `GeneratorBicategory`/`HorizontalGenerator` hom-category bridge, then cancel `mulIso` pairs.
  erw [(D.singletonFunctor a d).mapIso_trans, (D.singletonFunctor a d).mapIso_trans,
    R.repIso_comp_trans_mapIso_repCompIso_assoc ⟨p.comp q⟩ ⟨r⟩,
    R.singletonFunctor_mapIso_whiskerRightIso,
    R.singletonFunctor_mapIso_associator]
  dsimp only [HorizontalGlobular.edge, singletonFunctor, inducedFunctor_obj,
    CategoryStruct.comp, BicategoryInductionData.comp_eq, inductionData]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]
  -- Stage 2: combine `repIso (p.comp q)` with `repCompIso ⟨p⟩ ⟨q⟩` and split off `mulIso`.
  rw [← D.hCompIso_trans_assoc, Iso.trans_refl,
    R.repIso_comp_trans_mapIso_repCompIso ⟨p⟩ ⟨q⟩, D.hCompIso_trans_left]
  dsimp only [HorizontalGlobular.edge]
  -- Stage 3: cancel the pasted `mulIso` pair, reassociate with `hCompIso_assoc`, and cancel the
  -- inverse associativity transports.
  -- `hWhiskerRight.obj` computes to `edgeComp`; `erw` matches the mapped endpoints.
  erw [Iso.trans_assoc, D.hCompIso_refl_right, D.hCompIso_refl_right,
    Functor.mapIso_symm, Iso.self_symm_id_assoc]
  rw [D.hCompIso_assoc]
  simp only [Iso.trans_assoc]
  conv_lhs =>
    rhs
    rhs
    rw [← Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.refl_trans]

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
  -- Stage 1: transport `repIso` along `comp_assoc` across the `GeneratorBicategory` hom-category
  -- bridge and cancel the `eqToIso` pair.
  erw [(D.singletonFunctor a d).mapIso_trans, (D.singletonFunctor a d).mapIso_trans,
    eqToIso_map (D.singletonFunctor a d), ← Iso.trans_assoc, ← Iso.trans_assoc,
    R.repIso_congr (Quiver.Path.comp_assoc p q r)]
  simp only [Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.trans_refl]
  -- Stage 2: expand `repCompIso ⟨p⟩ ⟨q.comp r⟩` and `whiskerLeftIso` (bridging
  -- `GeneratorBicategory`), then cancel `mulIso`.
  rw [R.repIso_comp_trans_mapIso_repCompIso_assoc ⟨p⟩ ⟨q.comp r⟩]
  erw [R.singletonFunctor_mapIso_whiskerLeftIso]
  dsimp only [HorizontalGlobular.edge, singletonFunctor, inducedFunctor_obj,
    CategoryStruct.comp, BicategoryInductionData.comp_eq, inductionData]
  simp only [Iso.self_symm_id_assoc]
  -- Stage 3: combine `repIso (q.comp r)` with `repCompIso ⟨q⟩ ⟨r⟩` and split off `mulIso`.
  rw [← D.hCompIso_trans_assoc, Iso.trans_refl,
    R.repIso_comp_trans_mapIso_repCompIso ⟨q⟩ ⟨r⟩, D.hCompIso_trans_right, Iso.trans_assoc]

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
          (R.repCompIso ⟨q⟩ ⟨r⟩) :=
  R.eq_of_repIso_trans_mapIso_eq ((p.comp q).comp r)
    ((R.repIso_comp_assoc_lhs p q r).trans (R.repIso_comp_assoc_rhs p q r).symm)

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

/-- Changing a length-three top path via `repIso` and then the induced associator agrees with
changing it via `rightReductionIso`. -/
theorem changeTop_associator_changeTop_repIso_triple {a b c d e i : O}
    (f : @Quiver.Hom O H a b) (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d)
    {q : @Quiver.Path O H e i} {l : Edge V a e} {r : Edge V d i}
    (α : D.Cell (((@Quiver.Hom.toPath O H a b f).cons g).cons h) q l r) :
    D.changeTop ((D.singletonFunctor a d).mapIso
        (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h))
        (D.changeTop (R.repIso (((@Quiver.Hom.toPath O H a b f).cons g).cons h)) α) =
      D.changeTop (R.rightReductionIso f g h) α := by
  -- `GeneratorBicategory` hom-category vs `HorizontalGenerator` requires `erw`.
  erw [← D.changeTop_trans, R.repIso_triple_trans_mapIso_associator]
  rfl

/-- Changing a length-three top path via `rightReductionIso` and then the inverse induced
associator agrees with changing it via `repIso`. -/
theorem changeTop_associator_symm_changeTop_rightReductionIso {a b c d e i : O}
    (f : @Quiver.Hom O H a b) (g : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d)
    {q : @Quiver.Path O H e i} {l : Edge V a e} {r : Edge V d i}
    (α : D.Cell (((@Quiver.Hom.toPath O H a b f).cons g).cons h) q l r) :
    D.changeTop ((D.singletonFunctor a d).mapIso
        (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).symm)
        (D.changeTop (R.rightReductionIso f g h) α) =
      D.changeTop (R.repIso (((@Quiver.Hom.toPath O H a b f).cons g).cons h)) α := by
  -- `GeneratorBicategory` hom-category vs `HorizontalGenerator` requires `erw`.
  erw [← D.changeTop_trans, R.rightReductionIso_trans_mapIso_associator_symm]
  rfl

/-- Changing a length-three bottom path via `repIso` and then the induced associator agrees with
changing it via `rightReductionIso`. -/
theorem changeBottom_associator_changeBottom_repIso_triple {a b c d e i : O}
    {p : @Quiver.Path O H a b}
    (f : @Quiver.Hom O H c d) (g : @Quiver.Hom O H d e) (h : @Quiver.Hom O H e i)
    {l : Edge V a c} {r : Edge V b i}
    (α : D.Cell p (((@Quiver.Hom.toPath O H c d f).cons g).cons h) l r) :
    D.changeBottom ((D.singletonFunctor c i).mapIso
        (@Bicategory.associator R.GeneratorBicategory _ ⟨c⟩ ⟨d⟩ ⟨e⟩ ⟨i⟩ f g h))
        (D.changeBottom (R.repIso (((@Quiver.Hom.toPath O H c d f).cons g).cons h)) α) =
      D.changeBottom (R.rightReductionIso f g h) α := by
  -- `GeneratorBicategory` hom-category vs `HorizontalGenerator` requires `erw`.
  erw [← D.changeBottom_trans, R.repIso_triple_trans_mapIso_associator]
  rfl

/-- Changing a length-three bottom path via `rightReductionIso` and then the inverse induced
associator agrees with changing it via `repIso`. -/
theorem changeBottom_associator_symm_changeBottom_rightReductionIso {a b c d e i : O}
    {p : @Quiver.Path O H a b}
    (f : @Quiver.Hom O H c d) (g : @Quiver.Hom O H d e) (h : @Quiver.Hom O H e i)
    {l : Edge V a c} {r : Edge V b i}
    (α : D.Cell p (((@Quiver.Hom.toPath O H c d f).cons g).cons h) l r) :
    D.changeBottom ((D.singletonFunctor c i).mapIso
        (@Bicategory.associator R.GeneratorBicategory _ ⟨c⟩ ⟨d⟩ ⟨e⟩ ⟨i⟩ f g h).symm)
        (D.changeBottom (R.rightReductionIso f g h) α) =
      D.changeBottom (R.repIso (((@Quiver.Hom.toPath O H c d f).cons g).cons h)) α := by
  -- `GeneratorBicategory` hom-category vs `HorizontalGenerator` requires `erw`.
  erw [← D.changeBottom_trans, R.rightReductionIso_trans_mapIso_associator_symm]
  rfl

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
