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
private theorem repIso_hCompIso_singletonFunctor_repCompIso_left {a b c d : O}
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
private theorem repIso_hCompIso_singletonFunctor_repCompIso_right {a b c d : O}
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
  have h1 := R.repIso_cons_cons p f g
  have h2 : D.hCompIso (R.repIso (p.cons f)) (R.repIso g.toPath) =
      (D.hWhiskerRight g.toPath).mapIso (R.repIso (p.cons f)) := by
    -- `g.toPath` unfolds definitionally to `Quiver.Path.nil.cons g`.
    change D.hCompIso (R.repIso (p.cons f)) (R.repIso (@Quiver.Path.cons O H c c d .nil g)) = _
    rw [R.repIso_cons_nil]
    exact D.hCompIso_refl_right _ _
  apply Iso.ext
  dsimp only [HorizontalGlobular.edge, Iso.trans, Iso.refl, Functor.mapIso,
    singletonFunctor, inducedFunctor, InducedCategory.instCategory, CategoryStruct.id]
  -- `(p.cons f).comp g.toPath` unfolds to `(p.cons f).cons g`, and `R.rep` of it to `R.mul`.
  change (R.repIso ((p.cons f).cons g)).hom ≫ 𝟙 _ =
    (D.hCompIso (R.repIso (p.cons f)) (R.repIso g.toPath)).hom ≫
      (R.mulIso (R.rep (p.cons f)) g).hom
  rw [Category.comp_id, h1, h2]
  -- Both sides are `(D.hWhiskerRight g.toPath).map (R.repIso (p.cons f)).hom ≫ (R.mulIso _ _).hom`.
  rfl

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
  apply Iso.ext
  have h := congrArg Iso.inv (R.singletonFunctor_mapIso_leftUnitor f)
  dsimp only [Iso.trans, Iso.symm, Iso.refl, Functor.mapIso] at h ⊢
  simp only [D.hCompIso_hom, D.hCompIso_inv, Category.assoc] at h ⊢
  exact h

private theorem singletonFunctor_mapIso_rightUnitor_symm {a b : O} (f : @Quiver.Hom O H a b) :
    (D.singletonFunctor a b).mapIso
        (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm =
      (eqToIso (HorizontalGlobular.ext
          (Category.comp_id (self := pathCategory O H) f.toPath))).symm ≪≫
        D.hCompIso (Iso.refl (⟨f.toPath⟩ : D.HorizontalGlobular a b))
          (R.unitIso b) ≪≫
        R.mulIso f (R.unit b) := by
  apply Iso.ext
  have h := congrArg Iso.inv (R.singletonFunctor_mapIso_rightUnitor f)
  dsimp only [Iso.trans, Iso.symm, Iso.refl, Functor.mapIso] at h ⊢
  simp only [D.hCompIso_hom, D.hCompIso_inv, Category.assoc] at h ⊢
  exact h

/-- Concatenating an empty path on the left inserts the inverse left unitor of the
represented generator bicategory, after transporting along `Quiver.Path.nil_comp`. -/
theorem repCompIso_nil_left {a b : O} (q : D.HorizontalGlobular a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ q =
      @eqToIso (D.HorizontalGenerator a b) inferInstance _ _
          (congrArg R.rep (Quiver.Path.nil_comp q.edge)) ≪≫
        (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep q.edge)).symm := by
  refine (R.repCompIso_eq_iff ⟨@Quiver.Path.nil O H a⟩ q _).mpr ?_
  have hmap :
      ((D.singletonFunctor a b).mapIso
        (@eqToIso (D.HorizontalGenerator a b) inferInstance _ _
            (congrArg R.rep (Quiver.Path.nil_comp q.edge)) ≪≫
          (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep q.edge)).symm)).hom =
        eqToHom (HorizontalGlobular.ext (congrArg (@Quiver.Hom.toPath O H a b)
            (congrArg R.rep (Quiver.Path.nil_comp q.edge)))) ≫
          eqToHom (HorizontalGlobular.ext
            (Category.id_comp (self := pathCategory O H) (R.rep q.edge).toPath)).symm ≫
          (D.hCompIso (R.unitIso a)
            (Iso.refl (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular a b))).hom ≫
          (R.mulIso (R.unit a) (R.rep q.edge)).hom := by
    have heq := congrArg Iso.hom
      (D.singletonFunctor_mapIso_eqToIso (congrArg R.rep (Quiver.Path.nil_comp q.edge)))
    have hlu := congrArg Iso.hom (R.singletonFunctor_mapIso_leftUnitor_symm (R.rep q.edge))
    dsimp only [Iso.trans, Iso.symm, eqToIso, Functor.mapIso,
      singletonFunctor, inducedFunctor] at heq hlu ⊢
    refine (InducedCategory.comp_hom ..).trans ?_
    rw [heq, hlu]
    -- `eqToHom` transports on identical endpoints agree by proof irrelevance.
    rfl
  have hrep := congrArg Iso.hom (R.repIso_congr (Quiver.Path.nil_comp q.edge))
  have hid := congrArg Iso.hom (D.hCompIso_id_left (R.repIso q.edge))
  have hsplit : (D.hCompIso (R.unitIso a) (R.repIso q.edge)).hom =
      (D.hCompIso (Iso.refl (⟨edgeId (pathCategory O H) a⟩ : D.HorizontalGlobular a a))
          (R.repIso q.edge)).hom ≫
        (D.hCompIso (R.unitIso a)
          (Iso.refl (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular a b))).hom := by
    simp only [D.hCompIso_hom, ← D.hCompHom_comp, Iso.refl_hom, Category.id_comp, Category.comp_id]
  apply Iso.ext
  dsimp only [HorizontalGlobular.edge, rep, Iso.trans, Iso.symm, eqToIso] at hrep hid ⊢
  refine (congrArg (_ ≫ ·) hmap).trans ?_
  rw [hrep, R.repIso_nil, hsplit, hid]
  -- Cancel the paired `eqToHom` transports and align `Category.id_comp` with `nil_comp`.
  exact (show ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : D.HorizontalGlobular a b}
      (h₁ : X₀ = X₁) (h₂ : X₂ = X₃) (h₃ : X₃ = X₄) (f : X₁ ⟶ X₃) (g : X₄ ⟶ X₅) (k : X₅ ⟶ X₆),
      (eqToHom h₁ ≫ f ≫ eqToHom h₂.symm) ≫ eqToHom h₂ ≫ eqToHom h₃ ≫ g ≫ k =
        ((eqToHom h₁ ≫ f ≫ eqToHom h₃) ≫ g) ≫ k by
    intro _ _ _ _ _ _ _ h₁ h₂ h₃ f g k
    subst h₁ h₂ h₃
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])
    _ _ _ _ _ _

/-- Comparing an empty path followed by a singleton inserts the inverse left
unitor of the represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_singleton {a b : O} (f : @Quiver.Hom O H a b) :
    R.repCompIso ⟨@Quiver.Path.nil O H a⟩ ⟨f.toPath⟩ =
      (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).symm := by
  have h := congrArg Iso.hom (R.repCompIso_nil_left ⟨f.toPath⟩)
  apply Iso.ext
  dsimp only [HorizontalGlobular.edge, Quiver.Path.comp, Quiver.Hom.toPath, rep, foldRep,
    Iso.trans, eqToIso] at h ⊢
  -- `Quiver.Path.nil.comp f.toPath` is definitionally `f.toPath`, so `eqToHom` is `𝟙`.
  change (R.repCompIso ⟨@Quiver.Path.nil O H a⟩ ⟨f.toPath⟩).hom =
    𝟙 _ ≫ (@Bicategory.leftUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).inv at h
  rwa [Category.id_comp] at h

/-- Concatenating an empty path on the right inserts the inverse right unitor of the
represented generator bicategory. -/
@[simp]
theorem repCompIso_nil_right {a b : O} (p : D.HorizontalGlobular a b) :
    R.repCompIso p ⟨@Quiver.Path.nil O H b⟩ =
      (@Bicategory.rightUnitor R.GeneratorBicategory _ ⟨a⟩ ⟨b⟩ (R.rep p.edge)).symm := by
  refine (R.repCompIso_eq_iff p ⟨@Quiver.Path.nil O H b⟩ _).mpr ?_
  have hru := congrArg Iso.hom (R.singletonFunctor_mapIso_rightUnitor_symm (R.rep p.edge))
  have hid := congrArg Iso.hom (D.hCompIso_id_right (R.repIso p.edge))
  have hsplit : (D.hCompIso (R.repIso p.edge) (R.unitIso b)).hom =
      (D.hCompIso (R.repIso p.edge)
          (Iso.refl (⟨edgeId (pathCategory O H) b⟩ : D.HorizontalGlobular b b))).hom ≫
        (D.hCompIso (Iso.refl (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a b))
          (R.unitIso b)).hom := by
    simp only [D.hCompIso_hom, ← D.hCompHom_comp, Iso.refl_hom, Category.id_comp, Category.comp_id]
  apply Iso.ext
  dsimp only [HorizontalGlobular.edge, Quiver.Path.comp, rep, Iso.trans, Iso.symm,
    eqToIso, Functor.mapIso, singletonFunctor, inducedFunctor] at hru hid ⊢
  rw [hru, R.repIso_nil, hsplit, hid]
  simp only [Category.assoc]
  -- `Category.comp_id` on `pathCategory` is definitionally `rfl`, so the leading `eqToHom` is `𝟙`.
  change _ = 𝟙 _ ≫ _
  rw [Category.id_comp]
  -- The remaining `eqToHom` transports have the same `Category.comp_id` endpoints.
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
      ((R.mulIso (R.rep (p.edge.comp q.edge)) (R.rep r.edge)).symm ≪≫
        D.hCompIso ((D.singletonFunctor a c).mapIso (R.repCompIso p q))
          (Iso.refl (⟨(R.rep r.edge).toPath⟩ : D.HorizontalGlobular c d)) ≪≫
        (D.hCompIso (R.mulIso (R.rep p.edge) (R.rep q.edge))
          (Iso.refl (⟨(R.rep r.edge).toPath⟩ : D.HorizontalGlobular c d))).symm) ≪≫
        R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge) := by
  apply Iso.ext
  have hw := congrArg Iso.hom
    (R.singletonFunctor_mapIso_whiskerRightIso (R.repCompIso p q) (R.rep r.edge))
  have ha := congrArg Iso.hom
    (R.singletonFunctor_mapIso_associator (R.rep p.edge) (R.rep q.edge) (R.rep r.edge))
  have ht := congrArg Iso.inv (R.repIso_triple (R.rep p.edge) (R.rep q.edge) (R.rep r.edge))
  have hr := congrArg Iso.inv
    (D.hCompIso_refl_right (R.mulIso (R.rep p.edge) (R.rep q.edge)) (R.rep r.edge).toPath)
  dsimp only [Iso.trans, Iso.symm, Functor.mapIso,
    singletonFunctor, inducedFunctor] at hw ha ht hr ⊢
  rw [InducedCategory.comp_hom, hw, ha, ht, ← hr]
  refine (Category.assoc _ _ _).symm.trans ?_
  congr 1
  -- Cancel the middle `mulIso.hom ≫ mulIso.inv` after aligning `GeneratorBicategory` composition.
  exact (show ∀ {W X Y Z U : D.HorizontalGlobular a d}
      (f : W ⟶ X) (g : X ⟶ Y) (e : Y ≅ Z) (k : Y ⟶ U),
      (f ≫ g ≫ e.hom) ≫ e.inv ≫ k = f ≫ g ≫ k by
    intros; simp only [Category.assoc, Iso.hom_inv_id_assoc]) _ _ _ _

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
  have hmerge := congrArg Iso.hom
    (R.repIso_hCompIso_singletonFunctor_repCompIso_left p q (R.repIso r.edge))
  have hw := congrArg Iso.hom (R.singletonFunctor_mapIso_whiskerRightIso_assoc p q r)
  apply Iso.ext
  dsimp only [Iso.trans, Iso.symm] at hmerge ⊢
  refine (congrArg (_ ≫ _ ≫ ·) hw).trans ?_
  dsimp only [Iso.trans, Iso.symm]
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  congr 1
  -- Cancel `mulIso`, apply `hmerge`, and cancel the right-whiskered `mulIso`.
  exact (show ∀ {W X Y Z U : D.HorizontalGlobular a d}
      (f : W ⟶ X) (e₁ : X ≅ Y) (g : X ⟶ Z) (e₂ : U ≅ Z) (h : W ⟶ U),
      f ≫ g = h ≫ e₂.hom → f ≫ e₁.hom ≫ e₁.inv ≫ g ≫ e₂.inv = h by
    intro _ _ _ _ _ f e₁ g e₂ h hm
    simp only [Iso.hom_inv_id_assoc]
    rw [← Category.assoc, hm, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    _ _ _ _ _ hmerge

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
  apply Iso.ext
  have heq := congrArg Iso.hom
    (D.singletonFunctor_mapIso_eqToIso
      (congrArg R.rep (Quiver.Path.comp_assoc p.edge q.edge r.edge)))
  have hwl := congrArg Iso.hom
    (R.singletonFunctor_mapIso_whiskerLeftIso (R.rep p.edge) (R.repCompIso q r))
  dsimp only [Iso.trans, Iso.symm, eqToIso, Functor.mapIso,
    singletonFunctor, inducedFunctor] at heq hwl ⊢
  rw [InducedCategory.comp_hom, InducedCategory.comp_hom, heq, hwl]
  -- `{ obj := b }.obj` in `GeneratorBicategory` reduces definitionally to `b`.
  rfl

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
  have hrhs := congrArg Iso.hom (R.singletonFunctor_mapIso_assoc_rhs p q r)
  have hrep := congrArg Iso.hom (R.repIso_congr (Quiver.Path.comp_assoc p.edge q.edge r.edge))
  have hcomp := congrArg Iso.hom
    (R.repIso_comp_trans_mapIso_repCompIso p ⟨q.edge.comp r.edge⟩)
  have hmerge := congrArg Iso.hom
    (R.repIso_hCompIso_singletonFunctor_repCompIso_right (R.repIso p.edge) q r)
  have hright :
      (D.hCompIso (Iso.refl (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a b))
          (R.mulIso (R.rep q.edge) (R.rep r.edge))).hom ≫
        (R.mulIso (R.rep p.edge) (R.mul (R.rep q.edge) (R.rep r.edge))).hom =
      (R.rightReductionIso (R.rep p.edge) (R.rep q.edge) (R.rep r.edge)).hom := by
    simp only [D.hCompIso_refl_left, Functor.mapIso_hom, R.rightReductionIso_hom]
    -- `edgeComp` of `toPath`s reduces definitionally to `cons`, matching `rightReductionIso`.
    rfl
  apply Iso.ext
  dsimp only [HorizontalGlobular.edge, Iso.trans, Iso.symm, eqToIso] at hrep hcomp hmerge ⊢
  refine (congrArg (_ ≫ ·) hrhs).trans ?_
  dsimp only [Iso.trans, Iso.symm, eqToIso]
  rw [hrep]
  refine (Category.assoc _ _ _).trans ?_
  congr 1
  -- Cancel the paired `eqToHom` transports, apply `hcomp`, cancel `mulIso`, then `hmerge`/`hright`.
  exact (show ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : D.HorizontalGlobular a d}
      (he : X₁ = X₂) (f : X₀ ⟶ X₂) (g : X₂ ⟶ X₃) (e : X₄ ≅ X₃) (k : X₄ ⟶ X₅) (m : X₅ ⟶ X₆)
      (a₁ : X₀ ⟶ X₄) (a₂ : X₀ ⟶ X₇) (b₁ : X₇ ⟶ X₅) (c : X₇ ⟶ X₆),
      f ≫ g = a₁ ≫ e.hom → a₁ ≫ k = a₂ ≫ b₁ → b₁ ≫ m = c →
      (f ≫ eqToHom he.symm) ≫ eqToHom he ≫ g ≫ e.inv ≫ k ≫ m = a₂ ≫ c by
    intro _ _ _ _ _ _ _ _ he f g e k m a₁ a₂ b₁ c h₁ h₂ h₃
    subst he
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rw [← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, h₂,
      Category.assoc, h₃]) _ _ _ _ _ _ _ _ _ _ hcomp hmerge hright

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
  refine (R.repCompIso_assoc_lhs p q r).trans (Eq.trans ?_ (R.repCompIso_assoc_rhs p q r).symm)
  apply Iso.ext
  have hassoc := congrArg Iso.hom
    (D.hCompIso_assoc (R.repIso p.edge) (R.repIso q.edge) (R.repIso r.edge))
  dsimp only [Iso.trans, eqToIso] at hassoc ⊢
  rw [hassoc, Category.assoc, Category.assoc]
  congr 1
  congr 1
  -- `Category.assoc` on `toPath`s is definitional, so the target `eqToHom` is `𝟙`.
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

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
