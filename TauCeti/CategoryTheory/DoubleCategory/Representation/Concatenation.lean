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
  exact ((Iso.refl_trans _).trans (Iso.trans_refl _)).symm.trans
    (congrArg₂ (· ≪≫ ·) (D.hCompIso_eqToIso _ _).symm (congrArg (_ ≪≫ ·) (eqToIso_refl _).symm))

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

/-- Factoring the left `repIso` in a horizontal pasting through `repCompIso` splits the left
path reduction and moves the binary comparison onto the right factor's identity. -/
theorem repIso_hCompIso_singletonFunctor_repCompIso_left {a b c d : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c)
    {r r' : @Quiver.Path O H c d} (er : D.HorizontalIso r r') :
    D.hCompIso (R.repIso (p.edge.comp q.edge)) er ≪≫
        D.hCompIso ((D.singletonFunctor a c).mapIso (R.repCompIso p q))
          (Iso.refl (⟨r'⟩ : D.HorizontalGlobular c d)) =
      D.hCompIso (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)) er ≪≫
        D.hCompIso (R.mulIso (R.rep p.edge) (R.rep q.edge))
          (Iso.refl (⟨r'⟩ : D.HorizontalGlobular c d)) := by
  rw [← D.hCompIso_trans, Iso.trans_refl, R.repIso_comp_trans_mapIso_repCompIso p q,
    ← D.hCompIso_trans, Iso.trans_refl]

/-- Factoring the right `repIso` in a horizontal pasting through `repCompIso` splits the right
path reduction and moves the binary comparison onto the left factor's identity. -/
theorem repIso_hCompIso_singletonFunctor_repCompIso_right {a b c d : O}
    {p p' : @Quiver.Path O H a b} (ep : D.HorizontalIso p p')
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    D.hCompIso ep (R.repIso (q.edge.comp r.edge)) ≪≫
        D.hCompIso (Iso.refl (⟨p'⟩ : D.HorizontalGlobular a b))
          ((D.singletonFunctor b d).mapIso (R.repCompIso q r)) =
      D.hCompIso ep (D.hCompIso (R.repIso q.edge) (R.repIso r.edge)) ≪≫
        D.hCompIso (Iso.refl (⟨p'⟩ : D.HorizontalGlobular a b))
          (R.mulIso (R.rep q.edge) (R.rep r.edge)) := by
  rw [← D.hCompIso_trans, Iso.trans_refl, R.repIso_comp_trans_mapIso_repCompIso q r,
    ← D.hCompIso_trans, Iso.trans_refl]

/-- An isomorphism `R.repCompIso p q ≪≫ e` equals `e'` if and only if, after applying
`singletonFunctor` and precomposing with `R.repIso (p.comp q)`, the factorization through
`D.hCompIso` and `R.mulIso` matches `e'`. -/
theorem repCompIso_trans_eq_iff {a b c : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) {f : D.HorizontalGenerator a c}
    (e : @Iso (D.HorizontalGenerator a c) inferInstance
      (R.mul (R.rep p.edge) (R.rep q.edge)) f)
    (e' : @Iso (D.HorizontalGenerator a c) inferInstance
      (R.rep (p.edge.comp q.edge)) f) :
    R.repCompIso p q ≪≫ e = e' ↔
      D.hCompIso (R.repIso p.edge) (R.repIso q.edge) ≪≫
          R.mulIso (R.rep p.edge) (R.rep q.edge) ≪≫
          (D.singletonFunctor a c).mapIso e =
        R.repIso (p.edge.comp q.edge) ≪≫ (D.singletonFunctor a c).mapIso e' := by
  constructor
  · rintro rfl
    rw [Functor.mapIso_trans, ← Iso.trans_assoc (R.repIso _),
      R.repIso_comp_trans_mapIso_repCompIso, Iso.trans_assoc]
  · intro h
    apply (D.singletonFunctor a c).mapIso_injective
    apply Iso.ext
    rw [← cancel_epi (R.repIso (p.edge.comp q.edge)).hom]
    have h' := congrArg Iso.hom h
    simp only [Iso.trans_hom, Functor.mapIso_trans] at h' ⊢
    rwa [← Category.assoc, ← Iso.trans_hom, ← R.repIso_comp_trans_mapIso_repCompIso,
      Iso.trans_hom, Category.assoc] at h'

/-- `R.repCompIso p q` is uniquely characterized among isomorphisms of representing generators
by factoring `D.hCompIso (R.repIso p) (R.repIso q) ≪≫ R.mulIso (R.rep p) (R.rep q)` through
`R.repIso (p.comp q)`. -/
theorem repCompIso_eq_iff {a b c : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c)
    (e : @Iso (D.HorizontalGenerator a c) inferInstance
      (R.rep (p.edge.comp q.edge)) (R.mul (R.rep p.edge) (R.rep q.edge))) :
    R.repCompIso p q = e ↔
      R.repIso (p.edge.comp q.edge) ≪≫ (D.singletonFunctor a c).mapIso e =
        D.hCompIso (R.repIso p.edge) (R.repIso q.edge) ≪≫
          R.mulIso (R.rep p.edge) (R.rep q.edge) := by
  have h := R.repCompIso_trans_eq_iff p q
    (@Iso.refl (D.HorizontalGenerator a c) inferInstance (R.mul (R.rep p.edge) (R.rep q.edge))) e
  simp only [Iso.trans_refl, Functor.mapIso_refl, inducedFunctor_obj] at h
  exact h.trans eq_comm

/-- Appending a singleton onto a nonempty path already computes its representative via `R.mul`,
so its concatenation comparison is the identity. -/
@[simp]
theorem repCompIso_cons_singleton {a b c d : O} (p : @Quiver.Path O H a b)
    (f : @Quiver.Hom O H b c) (g : @Quiver.Hom O H c d) :
    R.repCompIso ⟨p.cons f⟩ ⟨g.toPath⟩ =
      @Iso.refl (D.HorizontalGenerator a d) inferInstance (R.mul (R.rep (p.cons f)) g) := by
  refine (R.repCompIso_eq_iff ⟨p.cons f⟩ ⟨g.toPath⟩ _).mpr ?_
  have hrefl : (D.singletonFunctor a d).mapIso
      (@Iso.refl (D.HorizontalGenerator a d) inferInstance (R.mul (R.rep (p.cons f)) g)) =
      Iso.refl (⟨(R.mul (R.rep (p.cons f)) g).toPath⟩ : D.HorizontalGlobular a d) :=
    (D.singletonFunctor a d).mapIso_refl _
  refine Eq.trans (congrArg (R.repIso _ ≪≫ ·) hrefl) ((Iso.trans_refl _).trans ?_)
  have h1 : R.repIso ((p.cons f).comp g.toPath) =
      (D.hWhiskerRight g.toPath).mapIso (R.repIso (p.cons f)) ≪≫
        R.mulIso (R.rep (p.cons f)) g :=
    R.repIso_cons_cons p f g
  have h2 : D.hCompIso (R.repIso (p.cons f)) (R.repIso g.toPath) =
      (D.hWhiskerRight g.toPath).mapIso (R.repIso (p.cons f)) :=
    (congrArg (D.hCompIso (R.repIso (p.cons f))) (R.repIso_cons_nil g)).trans
      (D.hCompIso_refl_right (R.repIso (p.cons f)) g.toPath)
  exact h1.trans (congrArg (· ≪≫ R.mulIso (R.rep (p.cons f)) g) h2.symm)

/-- The comparison for two singleton paths is the identity: their recursive
representation already uses precisely the chosen binary comparison. -/
@[simp]
theorem repCompIso_singleton {a b c : O} (f : @Quiver.Hom O H a b)
    (g : @Quiver.Hom O H b c) :
    R.repCompIso ⟨f.toPath⟩ ⟨g.toPath⟩ =
      @Iso.refl (D.HorizontalGenerator a c) inferInstance (R.mul f g) :=
  R.repCompIso_cons_singleton (@Quiver.Path.nil O H a) f g

private theorem singletonFunctor_mapIso_leftUnitor_symm {a b : O} (f : @Quiver.Hom O H a b) :
    (D.singletonFunctor a b).mapIso
        (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm =
      (eqToIso (HorizontalGlobular.ext
          (Category.id_comp (self := pathCategory O H) f.toPath))).symm ≪≫
        D.hCompIso (R.unitIso a)
          (Iso.refl (⟨f.toPath⟩ : D.HorizontalGlobular a b)) ≪≫
        R.mulIso (R.unit a) f := by
  have hsymm := ((D.singletonFunctor a b).mapIso_symm
      (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f)).trans
    (congrArg Iso.symm (R.singletonFunctor_mapIso_leftUnitor f))
  refine hsymm.trans ((Iso.trans_symm _ _).trans ?_)
  refine (congrArg (· ≪≫ _) (Iso.trans_symm _ _)).trans ((Iso.trans_assoc _ _ _).trans ?_)
  exact congrArg (_ ≪≫ ·) (congrArg₂ (· ≪≫ ·)
    ((D.hCompIso_symm _ _).trans (congrArg (D.hCompIso (R.unitIso a)) (Iso.refl_symm _))) rfl)

private theorem singletonFunctor_mapIso_rightUnitor_symm {a b : O} (f : @Quiver.Hom O H a b) :
    (D.singletonFunctor a b).mapIso
        (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm =
      (eqToIso (HorizontalGlobular.ext
          (Category.comp_id (self := pathCategory O H) f.toPath))).symm ≪≫
        D.hCompIso (Iso.refl (⟨f.toPath⟩ : D.HorizontalGlobular a b))
          (R.unitIso b) ≪≫
        R.mulIso f (R.unit b) := by
  have hsymm := ((D.singletonFunctor a b).mapIso_symm
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f)).trans
    (congrArg Iso.symm (R.singletonFunctor_mapIso_rightUnitor f))
  refine hsymm.trans ((Iso.trans_symm _ _).trans ?_)
  refine (congrArg (· ≪≫ _) (Iso.trans_symm _ _)).trans ((Iso.trans_assoc _ _ _).trans ?_)
  exact congrArg (_ ≪≫ ·) (congrArg₂ (· ≪≫ ·)
    ((D.hCompIso_symm _ _).trans (congrArg (D.hCompIso · (R.unitIso b)) (Iso.refl_symm _))) rfl)

/-- Concatenating an empty path on the left inserts the inverse left unitor of the
represented generator bicategory, after transporting along `Quiver.Path.nil_comp`. -/
theorem repCompIso_nil_left {a b : O} (q : D.HorizontalGlobular a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ q =
      @eqToIso (D.HorizontalGenerator a b) inferInstance _ _
          (congrArg R.rep (Quiver.Path.nil_comp q.edge)) ≪≫
        (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep q.edge)).symm := by
  refine (R.repCompIso_eq_iff ⟨@Quiver.Path.nil O H a⟩ q _).mpr ?_
  have h1 := (D.singletonFunctor a b).mapIso_trans
    (@eqToIso (D.HorizontalGenerator a b) inferInstance _ _
      (congrArg R.rep (Quiver.Path.nil_comp q.edge)))
    ((@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep q.edge)).symm :
      @Iso (D.HorizontalGenerator a b) inferInstance _ _)
  have h2 := D.singletonFunctor_mapIso_eqToIso (congrArg R.rep (Quiver.Path.nil_comp q.edge))
  have hmap := h1.trans (congrArg₂ (· ≪≫ ·) h2
    (R.singletonFunctor_mapIso_leftUnitor_symm (R.rep q.edge)))
  refine Eq.trans (congrArg (R.repIso _ ≪≫ ·) hmap) ?_
  have hpref :
      R.repIso (Quiver.Path.nil.comp q.edge) ≪≫
          eqToIso (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H a b)
            (congrArg R.rep (Quiver.Path.nil_comp q.edge)))) ≪≫
          (eqToIso (HorizontalGlobular.ext
            (Category.id_comp (self := pathCategory O H) (R.rep q.edge).toPath))).symm =
        D.hCompIso (Iso.refl (⟨edgeId (pathCategory O H) a⟩ : D.HorizontalGlobular a a))
          (R.repIso q.edge) := by
    rw [R.repIso_congr (Quiver.Path.nil_comp q.edge), D.hCompIso_id_left (R.repIso q.edge)]
    refine (Iso.trans_assoc _ _ _).trans
      (congrArg₂ (· ≪≫ ·) (by apply Iso.ext; rfl) ?_)
    refine (Iso.trans_assoc _ _ _).trans (congrArg (R.repIso q.edge ≪≫ ·) ?_)
    refine (Iso.trans_assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≪≫ _) ((eqToIso_trans _ _).trans (eqToIso_refl _))).trans
      ((Iso.refl_trans _).trans (by apply Iso.ext; rfl))
  have hsplit : D.hCompIso (R.unitIso a) (R.repIso q.edge) =
      D.hCompIso (Iso.refl (⟨edgeId (pathCategory O H) a⟩ : D.HorizontalGlobular a a))
          (R.repIso q.edge) ≪≫
        D.hCompIso (R.unitIso a)
          (Iso.refl (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular a b)) := by
    rw [← D.hCompIso_trans, Iso.refl_trans, Iso.trans_refl]
  have hrhs :
      D.hCompIso (R.repIso (@Quiver.Path.nil O H a)) (R.repIso q.edge) ≪≫
          R.mulIso (R.rep (@Quiver.Path.nil O H a)) (R.rep q.edge) =
        D.hCompIso (R.unitIso a) (R.repIso q.edge) ≪≫ R.mulIso (R.unit a) (R.rep q.edge) :=
    congrArg (· ≪≫ R.mulIso _ _) (congrArg (D.hCompIso · _) (R.repIso_nil a))
  dsimp only [HorizontalGlobular.edge] at hrhs ⊢
  rw [hrhs, hsplit, ← hpref]
  simp only [Iso.trans_assoc]
  rfl

/-- Comparing an empty path followed by a singleton inserts the inverse left
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_singleton {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ ⟨f.toPath⟩ =
      (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  have h := R.repCompIso_nil_left ⟨f.toPath⟩
  dsimp only [HorizontalGlobular.edge, Quiver.Path.comp, Quiver.Hom.toPath, rep, foldRep] at h
  exact h.trans ((congrArg (· ≪≫ _) (eqToIso_refl _)).trans (Iso.refl_trans _))

/-- Concatenating an empty path on the right inserts the inverse right unitor of the
represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_right {a b : O} (p : D.HorizontalGlobular a b) :
    R.repCompIso p ⟨@Quiver.Path.nil O H b⟩ =
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p.edge)).symm := by
  refine (R.repCompIso_eq_iff p ⟨@Quiver.Path.nil O H b⟩ _).mpr ?_
  refine Eq.trans (congrArg (R.repIso _ ≪≫ ·)
    (R.singletonFunctor_mapIso_rightUnitor_symm (R.rep p.edge))) ?_
  have hpref :
      R.repIso (p.edge.comp (@Quiver.Path.nil O H b)) ≪≫
          (eqToIso (HorizontalGlobular.ext
            (Category.comp_id (self := pathCategory O H) (R.rep p.edge).toPath))).symm =
        D.hCompIso (R.repIso p.edge)
          (Iso.refl (⟨edgeId (pathCategory O H) b⟩ : D.HorizontalGlobular b b)) := by
    rw [D.hCompIso_id_right (R.repIso p.edge)]
    have hid0 : eqToIso (congrArg HorizontalGlobular.mk
        (Category.comp_id (self := pathCategory O H) p.edge)) =
        Iso.refl (⟨p.edge⟩ : D.HorizontalGlobular a b) :=
      eqToIso_refl _
    exact (Iso.refl_trans _).symm.trans (congrArg₂ (· ≪≫ ·) hid0.symm
      (congrArg (R.repIso p.edge ≪≫ ·) (by apply Iso.ext; rfl)))
  have hsplit : D.hCompIso (R.repIso p.edge) (R.unitIso b) =
      D.hCompIso (R.repIso p.edge)
          (Iso.refl (⟨edgeId (pathCategory O H) b⟩ : D.HorizontalGlobular b b)) ≪≫
        D.hCompIso (Iso.refl (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a b))
          (R.unitIso b) := by
    rw [← D.hCompIso_trans, Iso.refl_trans, Iso.trans_refl]
  have hrhs :
      D.hCompIso (R.repIso p.edge) (R.repIso (@Quiver.Path.nil O H b)) ≪≫
          R.mulIso (R.rep p.edge) (R.rep (@Quiver.Path.nil O H b)) =
        D.hCompIso (R.repIso p.edge) (R.unitIso b) ≪≫ R.mulIso (R.rep p.edge) (R.unit b) :=
    congrArg (· ≪≫ R.mulIso _ _) (congrArg (D.hCompIso _) (R.repIso_nil b))
  dsimp only [HorizontalGlobular.edge] at hrhs ⊢
  rw [hrhs, hsplit, ← hpref]
  simp only [Iso.trans_assoc]
  rfl

/-- Comparing a singleton followed by an empty path inserts the inverse right
unitor of the represented generator bicategory. -/
-- Not `@[simp]`: `repCompIso_nil_right` already matches this LHS (which would fail `simpNF`).
theorem repCompIso_singleton_nil {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨f.toPath⟩ ⟨@Quiver.Path.nil O H b⟩ =
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm :=
  R.repCompIso_nil_right ⟨f.toPath⟩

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

private theorem singletonFunctor_mapIso_whiskerRightIso_assoc {a b c d : O}
    (p : D.HorizontalGlobular a b) (q : D.HorizontalGlobular b c)
    (r : D.HorizontalGlobular c d) :
    (D.singletonFunctor a d).mapIso
        ((@Bicategory.whiskerRightIso R.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩ _ _
            (R.repCompIso p q) (R.rep r.edge)) ≪≫
          (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
            (R.rep p.edge) (R.rep q.edge) (R.rep r.edge))) =
      (R.mulIso (R.rep (p.edge.comp q.edge)) (R.rep r.edge)).symm ≪≫
        D.hCompIso ((D.singletonFunctor a c).mapIso (R.repCompIso p q))
          (Iso.refl (⟨(R.rep r.edge).toPath⟩ : D.HorizontalGlobular c d)) ≪≫
        R.mulIso (R.mul (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge) ≪≫
        (R.mulIso (R.mul (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge)).symm ≪≫
        ((D.hWhiskerRight (@Quiver.Hom.toPath O H _ _ (R.rep r.edge))).mapIso
            (R.mulIso (R.rep p.edge) (R.rep q.edge))).symm ≪≫
        R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge) := by
  refine ((D.singletonFunctor a d).mapIso_trans _ _).trans ?_
  have hassoc := (R.singletonFunctor_mapIso_associator (R.rep p.edge) (R.rep q.edge)
    (R.rep r.edge)).trans (congrArg (· ≪≫ R.rightReductionIso _ _ _)
      ((congrArg Iso.symm (R.repIso_triple _ _ _)).trans (Iso.trans_symm _ _)))
  refine (congrArg₂ (· ≪≫ ·)
    (R.singletonFunctor_mapIso_whiskerRightIso (R.repCompIso p q) (R.rep r.edge)) hassoc).trans ?_
  refine (Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·) ?_)
  refine (Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·) ?_)
  exact congrArg (R.mulIso (R.mul (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge) ≪≫ ·)
    (Iso.trans_assoc _ _ _)

private theorem repCompIso_assoc_lhs {a b c d : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    D.hCompIso (R.repIso (p.edge.comp q.edge)) (R.repIso r.edge) ≪≫
        R.mulIso (R.rep (p.edge.comp q.edge)) (R.rep r.edge) ≪≫
        (D.singletonFunctor a d).mapIso
          ((@Bicategory.whiskerRightIso R.GeneratorBicategory _ ⟨a⟩ ⟨c⟩ ⟨d⟩ _ _
              (R.repCompIso p q) (R.rep r.edge)) ≪≫
            (@Bicategory.associator R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
              (R.rep p.edge) (R.rep q.edge) (R.rep r.edge))) =
      D.hCompIso (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)) (R.repIso r.edge) ≪≫
        R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge) := by
  refine Eq.trans (congrArg (D.hCompIso _ _ ≪≫ R.mulIso _ _ ≪≫ ·)
    (R.singletonFunctor_mapIso_whiskerRightIso_assoc p q r)) ?_
  have hmerge := congrArg Iso.hom
    (R.repIso_hCompIso_singletonFunctor_repCompIso_left p q (R.repIso r.edge))
  have hrefl := congrArg Iso.hom
    (D.hCompIso_refl_right (R.mulIso (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge).toPath)
  apply Iso.ext
  have hlhs :
      (D.hCompIso (R.repIso (p.edge.comp q.edge)) (R.repIso r.edge) ≪≫
        R.mulIso (R.rep (p.edge.comp q.edge)) (R.rep r.edge) ≪≫
        (R.mulIso (R.rep (p.edge.comp q.edge)) (R.rep r.edge)).symm ≪≫
        D.hCompIso ((D.singletonFunctor a c).mapIso (R.repCompIso p q))
          (Iso.refl (⟨(R.rep r.edge).toPath⟩ : D.HorizontalGlobular c d)) ≪≫
        R.mulIso (R.mul (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge) ≪≫
        (R.mulIso (R.mul (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge)).symm ≪≫
        ((D.hWhiskerRight (@Quiver.Hom.toPath O H _ _ (R.rep r.edge))).mapIso
          (R.mulIso (R.rep p.edge) (R.rep q.edge))).symm ≪≫
        R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)).hom =
      (D.hCompIso (R.repIso (p.edge.comp q.edge)) (R.repIso r.edge)).hom ≫
        (R.mulIso (R.rep (p.edge.comp q.edge)) (R.rep r.edge)).hom ≫
        (R.mulIso (R.rep (p.edge.comp q.edge)) (R.rep r.edge)).inv ≫
        (D.hCompIso ((D.singletonFunctor a c).mapIso (R.repCompIso p q))
          (Iso.refl (⟨(R.rep r.edge).toPath⟩ : D.HorizontalGlobular c d))).hom ≫
        (R.mulIso (R.mul (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge)).hom ≫
        (R.mulIso (R.mul (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge)).inv ≫
        ((D.hWhiskerRight (@Quiver.Hom.toPath O H _ _ (R.rep r.edge))).mapIso
          (R.mulIso (R.rep p.edge) (R.rep q.edge))).inv ≫
        (R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)).hom :=
    rfl
  have hwhisk :
      (D.hCompIso (R.mulIso (R.rep p.edge) (R.rep q.edge))
          (Iso.refl (⟨(R.rep r.edge).toPath⟩ : D.HorizontalGlobular c d))).hom ≫
        ((D.hWhiskerRight (@Quiver.Hom.toPath O H _ _ (R.rep r.edge))).mapIso
          (R.mulIso (R.rep p.edge) (R.rep q.edge))).inv ≫
        (R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)).hom =
      (R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)).hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (R.rightReductionIso _ _ _).hom)
        ((congrArg (· ≫ _) hrefl).trans
          ((D.hWhiskerRight _).mapIso (R.mulIso (R.rep p.edge) (R.rep q.edge))).hom_inv_id)).trans
        (Category.id_comp _))
  refine hlhs.trans ?_
  simp only [Iso.trans_hom] at hmerge ⊢
  rw [Iso.hom_inv_id_assoc, ← Category.assoc (D.hCompIso (R.repIso (p.edge.comp q.edge)) _).hom,
    hmerge, Category.assoc, Iso.hom_inv_id_assoc, hwhisk]
  exact (Iso.trans_hom _ _).symm

private theorem singletonFunctor_mapIso_assoc_rhs {a b c d : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    (D.singletonFunctor a d).mapIso
        (@eqToIso (D.HorizontalGenerator a d) inferInstance _ _
            (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≪≫
          R.repCompIso p ⟨q.edge.comp r.edge⟩ ≪≫
          (@Bicategory.whiskerLeftIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
            (R.rep p.edge) _ _ (R.repCompIso q r))) =
      eqToIso (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H a d)
          (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)))) ≪≫
        (D.singletonFunctor a d).mapIso (R.repCompIso p ⟨q.edge.comp r.edge⟩) ≪≫
        (R.mulIso (R.rep p.edge) (R.rep (q.edge.comp r.edge))).symm ≪≫
        D.hCompIso (Iso.refl (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a b))
          ((D.singletonFunctor b d).mapIso (R.repCompIso q r)) ≪≫
        R.mulIso (R.rep p.edge) (R.mul (R.rep q.edge) (R.rep r.edge)) := by
  refine ((D.singletonFunctor a d).mapIso_trans _ _).trans ?_
  refine congrArg₂ (· ≪≫ ·) (D.singletonFunctor_mapIso_eqToIso _) ?_
  refine ((D.singletonFunctor a d).mapIso_trans _ _).trans ?_
  exact congrArg (_ ≪≫ ·)
    (R.singletonFunctor_mapIso_whiskerLeftIso (R.rep p.edge) (R.repCompIso q r))

private theorem repCompIso_assoc_rhs {a b c d : O} (p : D.HorizontalGlobular a b)
    (q : D.HorizontalGlobular b c) (r : D.HorizontalGlobular c d) :
    R.repIso ((p.edge.comp q.edge).comp r.edge) ≪≫
        (D.singletonFunctor a d).mapIso
          (@eqToIso (D.HorizontalGenerator a d) inferInstance _ _
              (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≪≫
            R.repCompIso p ⟨q.edge.comp r.edge⟩ ≪≫
            (@Bicategory.whiskerLeftIso R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
              (R.rep p.edge) _ _ (R.repCompIso q r))) =
      eqToIso (HorizontalGlobular.ext (Quiver.Path.comp_assoc p.edge q.edge r.edge)) ≪≫
        D.hCompIso (R.repIso p.edge) (D.hCompIso (R.repIso q.edge) (R.repIso r.edge)) ≪≫
          R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge) := by
  refine Eq.trans (congrArg (R.repIso _ ≪≫ ·) (R.singletonFunctor_mapIso_assoc_rhs p q r)) ?_
  rw [R.repIso_congr (Quiver.Path.comp_assoc p.edge q.edge r.edge)]
  refine (Iso.trans_assoc _ _ _).trans (congrArg (eqToIso _ ≪≫ ·) ?_)
  have hcancel :
      (R.repIso (p.edge.comp (q.edge.comp r.edge)) ≪≫
          eqToIso (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H a d)
            (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)))).symm) ≪≫
        eqToIso (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H a d)
          (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)))) =
        R.repIso (p.edge.comp (q.edge.comp r.edge)) := by
    refine (Iso.trans_assoc _ _ _).trans ?_
    exact (congrArg (fun x ↦ R.repIso (p.edge.comp (q.edge.comp r.edge)) ≪≫ x)
      ((eqToIso_trans _ _).trans (eqToIso_refl _))).trans (Iso.trans_refl _)
  refine Eq.trans (Iso.trans_assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≪≫ _) hcancel) ?_
  suffices hrest :
      R.repIso (p.edge.comp (q.edge.comp r.edge)) ≪≫
          (D.singletonFunctor a d).mapIso (R.repCompIso p ⟨q.edge.comp r.edge⟩) ≪≫
          (R.mulIso (R.rep p.edge) (R.rep (q.edge.comp r.edge))).symm ≪≫
          D.hCompIso (Iso.refl (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a b))
            ((D.singletonFunctor b d).mapIso (R.repCompIso q r)) ≪≫
          R.mulIso (R.rep p.edge) (R.mul (R.rep q.edge) (R.rep r.edge)) =
        D.hCompIso (R.repIso p.edge) (D.hCompIso (R.repIso q.edge) (R.repIso r.edge)) ≪≫
          R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge) by
    exact hrest
  have hcomp := congrArg Iso.hom
    (R.repIso_comp_trans_mapIso_repCompIso p ⟨q.edge.comp r.edge⟩)
  have hmerge := congrArg Iso.hom
    (R.repIso_hCompIso_singletonFunctor_repCompIso_right (R.repIso p.edge) q r)
  have hrefl := congrArg Iso.hom
    (D.hCompIso_refl_left (R.rep p.edge).toPath (R.mulIso (R.rep q.edge) (R.rep r.edge)))
  apply Iso.ext
  dsimp only [HorizontalGlobular.edge] at hcomp
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at hcomp hmerge hrefl ⊢
  rw [← Category.assoc (R.repIso _).hom, hcomp, Category.assoc,
    Iso.hom_inv_id_assoc, ← Category.assoc (D.hCompIso _ _).hom, hmerge, Category.assoc, hrefl]
  have hright :
      (D.hCompIso (R.repIso p.edge) (D.hCompIso (R.repIso q.edge) (R.repIso r.edge)) ≪≫
          R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)).hom =
        (D.hCompIso (R.repIso p.edge) (D.hCompIso (R.repIso q.edge) (R.repIso r.edge))).hom ≫
          (D.hWhiskerLeft (R.rep p.edge).toPath).map (R.mulIso (R.rep q.edge) (R.rep r.edge)).hom ≫
          (R.mulIso (R.rep p.edge) (R.mul (R.rep q.edge) (R.rep r.edge))).hom :=
    (Iso.trans_hom _ _).trans (congrArg (_ ≫ ·) (R.rightReductionIso_hom _ _ _))
  exact hright.symm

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
  refine (R.repCompIso_trans_eq_iff ⟨p.edge.comp q.edge⟩ r _ _).mpr ?_
  refine (R.repCompIso_assoc_lhs p q r).trans ?_
  refine Eq.trans ?_ (R.repCompIso_assoc_rhs p q r).symm
  refine (congrArg (· ≪≫ _)
    (D.hCompIso_assoc (R.repIso p.edge) (R.repIso q.edge) (R.repIso r.edge))).trans ?_
  refine (Iso.trans_assoc _ _ _).trans ?_
  refine congrArg₂ (· ≪≫ ·) (congrArg eqToIso (Subsingleton.elim _ _)) ?_
  refine (Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·) ?_)
  exact (congrArg (· ≪≫ _) (eqToIso_refl _)).trans (Iso.refl_trans _)

/-- Changing a pasted top boundary to the representative of the concatenation factors through
reducing both top boundaries, applying `R.mulIso`, and applying `repCompIso.symm`. -/
theorem changeTop_repIso_hComp_repCompIso {a b c d e f : O}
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
theorem changeBottom_repIso_hComp_repCompIso {a b c d e f : O}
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
