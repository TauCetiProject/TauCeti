/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsGerbe
public import TauCeti.CategoryTheory.Sites.Descent.PseudofunctorSheafOver
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

/-!
# The stack of torsors

Let `G` be a sheaf of groups on a site `(C, J)`, with values in a universe above those of `C`. This
file proves that the pseudofunctor of torsors `CategoryTheory.Sheaf.torsorPseudofunctor G`, whose
fibre over `U` is the groupoid of torsors under the restriction `G.over U` of `G` to the slice site
`J.over U` (`TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over`), is a stack for `J`
(`CategoryTheory.Sheaf.isStack_torsorPseudofunctor_of_large`), and indeed a gerbe
(`CategoryTheory.Sheaf.isGerbe_torsorPseudofunctor_of_large`): its fibres are groupoids, the
trivial torsor is an object over every `U`, and any two torsors over `U` are isomorphic over the
arrows of a covering sieve. This is the stack `BG` of torsors under `G`.

The proof deduces the descent of torsors from the descent of sheaves on slices
(`GrothendieckTopology.isStack_pseudofunctorOver`). Let `f i : X i ⟶ S` be a family generating a
covering sieve and `D` a descent datum of torsors along `f`. Forgetting the actions gives a
descent datum of sheaves (`torsorPseudofunctor.toSheafDescentData`), whose glued sheaf
(`GrothendieckTopology.pseudofunctorOver.glue`) has as sections over `T` the glued sections, that
is the compatible families of sections of the `D.obj i`.

* The sections of `G` over `T.left` act on the glued sections componentwise
  (`torsorPseudofunctor.smulGlueSection`), because the gluing morphisms of `D` are equivariant.
* The glued sections are locally nonempty, because the torsors `D.obj i` are, and the action is
  simply transitive: the differences of two glued sections at the components glue to a section of
  `G`, as `G` is a sheaf. So the glued sheaf is a torsor (`torsorPseudofunctor.glueTorsor`), whose
  descent datum is `D` (`torsorPseudofunctor.toDescentDataGlueTorsorIso`).
* Morphisms of torsors glue: a morphism of descent data of torsors glues to a morphism of the
  underlying sheaves, which is equivariant because it is so after restriction to the `X i` and a
  section of a sheaf is determined by its restrictions to the `X i`.

The explicit gluing construction uses families indexed by a type in universe `t` and groups in
`Type (max t u v w)`. The stack property, for groups in `Type (max u v w)`, gives descent along
covering families with any index universe by Mathlib's `Pseudofunctor.isEquivalence_toDescentData`.
For the big site `Over S` of a scheme `S : Scheme.{u}`, whose objects are in `Type (u + 1)` and
morphisms in `Type u`, this covers the sheaves of groups with values in `Type (u + 1)`. The case of
values in an arbitrary universe, `CategoryTheory.Sheaf.isStack_torsorPseudofunctor` and the instance
`CategoryTheory.Sheaf.isGerbe_torsorPseudofunctor`, is deduced in
`TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Gerbe`.

## Main declarations

* `CategoryTheory.Sheaf.torsorPseudofunctor.glueTorsor`: the torsor glued from a descent datum of
  torsors along a covering family.
* `CategoryTheory.Sheaf.isStack_torsorPseudofunctor_of_large`: torsors form a stack, for groups
  in `Type (max u v w)`.
* `CategoryTheory.Sheaf.isGerbe_torsorPseudofunctor_of_large`: the stack of torsors is a gerbe,
  for groups in `Type (max u v w)`.

The descent data, prestacks and stacks are Mathlib's `Pseudofunctor.DescentData`,
`Pseudofunctor.IsPrestack` and `Pseudofunctor.IsStack`, by Joël Riou and Christian Merten.

## References

* [Jean Giraud, *Cohomologie non abélienne*][giraud1971], Chapitre III, for the stack of torsors
  under a sheaf of groups.
-/

public section

universe w t v u

namespace CategoryTheory.Sheaf

open Opposite Bicategory Pseudofunctor GrothendieckTopology pseudofunctorOver

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace torsorPseudofunctor

variable {G : Sheaf J GrpCat.{w}} {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- Composing with endomorphisms equal to identities. It is applied by unification to naturality
isomorphisms of `torsorPseudofunctorForget`, whose sources and targets agree only up to
unfolding. -/
private lemma comp_comp_eq_of_eq_id {E : Type*} [Category* E] {M N : E} {a : M ⟶ M} {b : N ⟶ N}
    (ha : a = 𝟙 M) (hb : b = 𝟙 N) (φ : M ⟶ N) : a ≫ φ ≫ b = φ := by
  simp [ha, hb]

variable (f) in
/-- The descent datum of sheaves underlying a descent datum of torsors. -/
abbrev toSheafDescentData : (torsorPseudofunctor G).DescentData f ⥤
    (J.pseudofunctorOver (Type w)).DescentData f :=
  (torsorPseudofunctorForget G).mapDescentData f

/-- The gluing morphisms of the descent datum of sheaves underlying a descent datum of torsors
are those of the torsors. -/
@[simp]
lemma toSheafDescentData_obj_hom (D : (torsorPseudofunctor G).DescentData f) ⦃Y : C⦄
    (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q)
    (hf₂ : f₂ ≫ f i₂ = q) :
    ((toSheafDescentData f).obj D).hom q f₁ f₂ hf₁ hf₂ = (D.hom q f₁ f₂ hf₁ hf₂).hom := by
  rw [StrongTrans.mapDescentData_obj_hom, StrongTrans.mapPullHom_def]
  -- The forgetful transformation has identity naturality maps and sends maps to their sheaf maps.
  exact comp_comp_eq_of_eq_id
    (torsorPseudofunctorForget_naturality_inv_toNatTrans_app G f₁.op.toLoc (D.obj i₁))
    (torsorPseudofunctorForget_naturality_hom_toNatTrans_app G f₂.op.toLoc (D.obj i₂)) _

/-- Forgetting the actions commutes with taking descent data through identities. -/
private lemma toDescentDataCompMapDescentDataIso_hom_app_hom (P : Torsor (G.over S)) (i : ι) :
    (((torsorPseudofunctorForget G).toDescentDataCompMapDescentDataIso f).hom.app P).hom i =
      𝟙 ((J.overMapPullback (Type w) (f i)).obj P.sheaf) :=
  torsorPseudofunctorForget_naturality_hom_toNatTrans_app G (f i).op.toLoc P

/-- Forgetting the actions commutes with taking descent data through identities, for the
inverse. -/
private lemma toDescentDataCompMapDescentDataIso_inv_app_hom (P : Torsor (G.over S)) (i : ι) :
    (((torsorPseudofunctorForget G).toDescentDataCompMapDescentDataIso f).inv.app P).hom i =
      𝟙 ((J.overMapPullback (Type w) (f i)).obj P.sheaf) :=
  torsorPseudofunctorForget_naturality_inv_toNatTrans_app G (f i).op.toLoc P

section Glue

-- The values of a glued section of the descent datum of sheaves underlying `D` are typed by its
-- objects, which are the sheaves of the torsors `D.obj i` only by definition, and the sections of
-- `G.over (X i)` over `Z` are those of `G` over `Z.left` only by definition. Instance search does
-- not see through these identifications, so below the values and the group elements are retyped
-- with `show` before the action of the torsor `torsorObj D i` is applied to them, and
-- `Sheaf.over_obj_map_apply` identifies restrictions of sections of `G.over (X i)` with those of
-- `G`.

/-- The torsor `D.obj i` of a descent datum, as a torsor under `G.over (X i)`: its group of
sections over `Z` is then that of `G.over (X i)` on the nose, which the statements below use. -/
private abbrev torsorObj (D : (torsorPseudofunctor G).DescentData f) (i : ι) :
    Torsor (G.over (X i)) := D.obj i

variable {G : Sheaf J GrpCat.{max t u v w}} (D : (torsorPseudofunctor G).DescentData f)

/-- The action of a section `g` of `G` over `T.left` on a glued section of the descent datum of
sheaves underlying `D`: componentwise, by the restrictions of `g`. -/
def smulGlueSection {T : Over S} (g : (G.over S).obj.obj (op T))
    (s : GlueSection ((toSheafDescentData f).obj D) T) :
    GlueSection ((toSheafDescentData f).obj D) T where
  val i Z h hh := (show (G.over (X i)).obj.obj (op Z) from G.obj.map h.op g) •
    (show (torsorObj D i).sheaf.obj.obj (op Z) from s.val i Z h hh)
  map_val i Z Z' a h hh := by
    refine ((torsorObj D i).map_smul a.op _ _).trans
      (congrArg₂ (fun (y : (G.over (X i)).obj.obj (op Z'))
        (x : (torsorObj D i).sheaf.obj.obj (op Z')) ↦ y • x) ?_ (s.map_val a h hh))
    exact (over_obj_map_apply G a.op _).trans (Functor.map_comp_apply G.obj h.op a.left.op g).symm
  hom_val Y q i₁ i₂ f₁ f₂ hf₁ hf₂ Z h hh := by
    have e := s.hom_val q f₁ f₂ hf₁ hf₂ Z h hh
    rw [toSheafDescentData_obj_hom] at e ⊢
    exact ((D.hom q f₁ f₂ hf₁ hf₂).map_smul (op Z) _ _).trans
      (congrArg (fun x : (torsorObj D i₂).sheaf.obj.obj (op ((Over.map f₂).obj Z)) ↦
        (show (G.over (X i₂)).obj.obj (op ((Over.map f₂).obj Z)) from G.obj.map h.op g) • x) e)

/-- The action of a section of `G` on a glued section is componentwise. -/
@[simp]
lemma smulGlueSection_val {T : Over S} (g : (G.over S).obj.obj (op T))
    (s : GlueSection ((toSheafDescentData f).obj D) T) (i : ι) (Z : Over (X i))
    (h : Z.left ⟶ T.left) (hh : h ≫ T.hom = Z.hom ≫ f i) :
    (show (show Torsor (G.over (X i)) from D.obj i).sheaf.obj.obj (op Z) from
      (smulGlueSection D g s).val i Z h hh) =
      (show (G.over (X i)).obj.obj (op Z) from G.obj.map h.op g) •
        (show (show Torsor (G.over (X i)) from D.obj i).sheaf.obj.obj (op Z) from
          s.val i Z h hh) :=
  (rfl)

/-- The value at `(i, Z, h)` of the action of `g` on a glued section `s` is `y • x`, for `y` the
restriction of `g` along `h`, as a section of `G.over (X i)`, and `x` the value of `s`. -/
private lemma smulGlueSection_val_of_eq {T : Over S} {g : (G.over S).obj.obj (op T)}
    {s : GlueSection ((toSheafDescentData f).obj D) T} {i : ι} {Z : Over (X i)}
    {h : Z.left ⟶ T.left} (hh : h ≫ T.hom = Z.hom ≫ f i) {y : (G.over (X i)).obj.obj (op Z)}
    {x : (torsorObj D i).sheaf.obj.obj (op Z)} (hy : G.obj.map h.op g = y)
    (hx : s.val i Z h hh = x) : (smulGlueSection D g s).val i Z h hh = y • x := by
  subst hy hx
  exact smulGlueSection_val D g s i Z h hh

/-- For a covering family, the action of `G` on the glued sections over `T` is free: a section of
`G` over `T.left` fixing a glued section fixes its values, so its restrictions along the covering
family are trivial, and these restrictions determine it (`bijective_toGlue_app`, for the sheaf of
sets underlying `G.over S`). -/
private lemma smulGlueSection_left_injective (hf : Sieve.ofArrows X f ∈ J S) {T : Over S}
    (s : GlueSection ((toSheafDescentData f).obj D) T) :
    Function.Injective fun g : (G.over S).obj.obj (op T) ↦ smulGlueSection D g s := by
  intro g g' he
  apply (bijective_toGlue_app (M := (sheafCompose (J.over S) (forget GrpCat.{max t u v w})).obj
    (G.over S)) hf (op T)).1
  refine GlueSection.ext ?_
  funext i Z h hh
  simp only [toGlue_app_apply, toGlueSection_val]
  exact (torsorObj D i).smul_left_injective
    (show (torsorObj D i).sheaf.obj.obj (op Z) from s.val i Z h hh)
    (congrArg (fun z : GlueSection _ T ↦
      (show (torsorObj D i).sheaf.obj.obj (op Z) from z.val i Z h hh)) he)

/-- For a covering family, the action of `G` on the glued sections over `T` is transitive: two
glued sections differ, at each `(i, Z, h)`, by a unique section of `G` over `Z.left`, and these
differences form a glued section of the sheaf of sets underlying `G.over S`, which comes from a
section of `G` over `T.left` (`bijective_toGlue_app`). -/
private lemma exists_smulGlueSection_eq (hf : Sieve.ofArrows X f ∈ J S) {T : Over S}
    (s t : GlueSection ((toSheafDescentData f).obj D) T) :
    ∃ g : (G.over S).obj.obj (op T), smulGlueSection D g s = t := by
  let M := (sheafCompose (J.over S) (forget GrpCat.{max t u v w})).obj (G.over S)
  let x : GlueSection (((J.pseudofunctorOver (Type (max t u v w))).toDescentData f).obj M) T :=
    { val i Z h hh := (torsorObj D i).sdiv (U := op Z) (t.val i Z h hh) (s.val i Z h hh)
      map_val i Z Z' a h hh := by
        rw [← s.map_val a h hh, ← t.map_val a h hh]
        exact (torsorObj D i).map_sdiv a.op _ _
      hom_val Y q i₁ i₂ f₁ f₂ hf₁ hf₂ W h hh := by
        refine (ConcreteCategory.congr_hom
          (pseudofunctorOver_toDescentData_obj_hom_hom_app f M q f₁ f₂ hf₁ hf₂ W) _).trans ?_
        -- On the group sheaf the overlap map restricts along the identity of `W.left`.
        refine (Functor.map_id_apply G.obj _ _).trans ?_
        let g : (G.over (X i₂)).obj.obj (op ((Over.map f₂).obj W)) :=
          (torsorObj D i₁).sdiv (U := op ((Over.map f₁).obj W))
            (t.val i₁ ((Over.map f₁).obj W) h (by simp [hh, ← hf₁]))
            (s.val i₁ ((Over.map f₁).obj W) h (by simp [hh, ← hf₁]))
        refine (torsorObj D i₂).eq_sdiv_of_smul_eq
          (U := op ((Over.map f₂).obj W))
          (p := t.val i₂ ((Over.map f₂).obj W) h (by simp [hh, ← hf₂]))
          (q := s.val i₂ ((Over.map f₂).obj W) h (by simp [hh, ← hf₂]))
          (g := g) ?_
        have hs := s.hom_val q f₁ f₂ hf₁ hf₂ W h hh
        have ht := t.hom_val q f₁ f₂ hf₁ hf₂ W h hh
        rw [toSheafDescentData_obj_hom] at hs ht
        exact (congrArg (fun z : (torsorObj D i₂).sheaf.obj.obj
            (op ((Over.map f₂).obj W)) ↦ g • z) hs.symm).trans
          (((D.hom q f₁ f₂ hf₁ hf₂).map_smul (op W) _ _).symm.trans
            ((congrArg ((D.hom q f₁ f₂ hf₁ hf₂).hom.hom.app (op W))
              ((torsorObj D i₁).sdiv_smul _ _)).trans ht)) }
  obtain ⟨g, hg⟩ := (bijective_toGlue_app (M := M) hf (op T)).2 x
  refine ⟨g, GlueSection.ext ?_⟩
  funext i Z h hh
  -- The restriction of `g` to `(i, Z, h)` is the difference of the values of `t` and `s` there.
  have E := congrArg (fun y : GlueSection _ T ↦ y.val i Z h hh) hg
  simp only [toGlue_app_apply, toGlueSection_val] at E
  exact (smulGlueSection_val_of_eq D hh E rfl).trans (Torsor.sdiv_smul _ _ _)

/-- The unit section acts trivially on glued sections. -/
@[simp]
lemma smulGlueSection_one {T : Over S} (s : GlueSection ((toSheafDescentData f).obj D) T) :
    smulGlueSection D 1 s = s := by
  ext i Z h hh
  exact (smulGlueSection_val_of_eq D hh (map_one (G.obj.map h.op).hom) rfl).trans
    (((torsorObj D i).mulAction (op Z)).one_smul _)

/-- A product of sections of `G` acts on glued sections by the successive actions. -/
lemma smulGlueSection_mul {T : Over S} (g g' : (G.over S).obj.obj (op T))
    (s : GlueSection ((toSheafDescentData f).obj D) T) :
    smulGlueSection D (g * g') s = smulGlueSection D g (smulGlueSection D g' s) := by
  ext i Z h hh
  exact (smulGlueSection_val_of_eq D hh (map_mul (G.obj.map h.op).hom g g') rfl).trans
    (((torsorObj D i).mulAction (op Z)).mul_smul _ _ _)

/-- The action of `G` on glued sections commutes with restriction. -/
lemma gluePresheaf_map_smulGlueSection {T T' : (Over S)ᵒᵖ} (r : T ⟶ T')
    (g : (G.over S).obj.obj T) (s : GlueSection ((toSheafDescentData f).obj D) T.unop) :
    (gluePresheaf ((toSheafDescentData f).obj D)).map r (smulGlueSection D g s) =
      smulGlueSection D ((G.over S).obj.map r g)
        ((gluePresheaf ((toSheafDescentData f).obj D)).map r s) := by
  refine GlueSection.ext ?_
  funext i Z h hh
  exact (gluePresheaf_map_val _ r _ i Z h hh).trans
    ((smulGlueSection_val_of_eq D _ (Functor.map_comp_apply G.obj r.unop.left.op h.op g) rfl).trans
      (smulGlueSection_val_of_eq D hh rfl (gluePresheaf_map_val _ r s i Z h hh)).symm)

/-- **The glued torsor** of a descent datum `D` of torsors along a covering family: the glued
sheaf of the underlying descent datum of sheaves (`pseudofunctorOver.glue`), on which the
sections of `G` act componentwise.

The body is exposed so that the sections of the glued torsor are glued sections by definition,
as the statements of `glueTorsor_sheaf`, `glueTorsor_smul` and of the components of
`toDescentDataGlueTorsorIso` need. -/
@[expose] def glueTorsor (hf : Sieve.ofArrows X f ∈ J S) : Torsor (G.over S) where
  sheaf := (glue J f).obj ((toSheafDescentData f).obj D)
  mulAction T := {
    smul := smulGlueSection D
    one_smul := smulGlueSection_one D
    mul_smul := smulGlueSection_mul D }
  map_smul _ _ r g s := gluePresheaf_map_smulGlueSection D r g s
  coversTop := by
    exact pseudofunctorOver.coversTop_glue _ hf (fun i ↦ (torsorObj D i).coversTop)
  bijective T := by
    constructor
    · rintro ⟨g, s⟩ ⟨g', s'⟩ he
      obtain ⟨he₁, rfl⟩ := Prod.ext_iff.1 he
      exact Prod.ext (smulGlueSection_left_injective D hf s he₁) rfl
    · rintro ⟨t, s⟩
      obtain ⟨g, hg⟩ := exists_smulGlueSection_eq D hf s t
      exact ⟨(g, s), Prod.ext hg rfl⟩

/-- The sheaf of the glued torsor is the glued sheaf of the underlying descent datum of sheaves. -/
@[simp]
lemma glueTorsor_sheaf (hf : Sieve.ofArrows X f ∈ J S) :
    (glueTorsor D hf).sheaf = (glue J f).obj ((toSheafDescentData f).obj D) :=
  (rfl)

/-- The sections of `G` act on the sections of the glued torsor by `smulGlueSection`. -/
lemma glueTorsor_smul (hf : Sieve.ofArrows X f ∈ J S) {T : Over S}
    (g : (G.over S).obj.obj (op T)) (s : (glueTorsor D hf).sheaf.obj.obj (op T)) :
    g • s = smulGlueSection D g s :=
  (rfl)

end Glue

variable {G : Sheaf J GrpCat.{max t u v w}}

/-- A family of morphisms of torsors between the objects of two descent data whose underlying
morphisms of sheaves are the components of a morphism of the underlying descent data of sheaves
is compatible with the gluing morphisms. -/
private lemma comm_of_hom_eq {D₁ D₂ : (torsorPseudofunctor G).DescentData f}
    (φ : ∀ i, D₁.obj i ⟶ D₂.obj i)
    (ψ : (toSheafDescentData f).obj D₁ ⟶ (toSheafDescentData f).obj D₂)
    (h : ∀ i, ψ.hom i = (φ i).hom) ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁)
    (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    ((torsorPseudofunctor G).map f₁.op.toLoc).toFunctor.map (φ i₁) ≫ D₂.hom q f₁ f₂ hf₁ hf₂ =
      D₁.hom q f₁ f₂ hf₁ hf₂ ≫ ((torsorPseudofunctor G).map f₂.op.toLoc).toFunctor.map (φ i₂) :=
  Torsor.hom_ext (by
    have := ψ.comm q f₁ f₂ hf₁ hf₂
    rw [h, h, toSheafDescentData_obj_hom, toSheafDescentData_obj_hom] at this
    exact (congrArg (· ≫ (D₂.hom q f₁ f₂ hf₁ hf₂).hom)
      (torsorPseudofunctor_map_toFunctor_map_hom G f₁.op.toLoc (φ i₁))).trans (this.trans
        (congrArg ((D₁.hom q f₁ f₂ hf₁ hf₂).hom ≫ ·)
          (torsorPseudofunctor_map_toFunctor_map_hom G f₂.op.toLoc (φ i₂)).symm)))

variable (D : (torsorPseudofunctor G).DescentData f) (hf : Sieve.ofArrows X f ∈ J S)

/-- The descent datum of the glued torsor of `D` is `D`. -/
def toDescentDataGlueTorsorIso :
    ((torsorPseudofunctor G).toDescentData f).obj (glueTorsor D hf) ≅ D :=
  DescentData.isoMk (fun i ↦ Torsor.isoMk (glueRestrictIso ((toSheafDescentData f).obj D) i)
    (fun ⟨Z⟩ g s ↦ (glueRestrictIso_hom_hom_app_apply i (op Z) _).trans
      (smulGlueSection_val_of_eq D (by simp) (Functor.map_id_apply G.obj _ g)
        (glueRestrictIso_hom_hom_app_apply i (op Z) s).symm)))
    (comm_of_hom_eq _ (((torsorPseudofunctorForget G).toDescentDataCompMapDescentDataIso f).hom.app
      (glueTorsor D hf) ≫ (toDescentDataGlueIso ((toSheafDescentData f).obj D)).hom)
      (fun i ↦ by
        refine (DescentData.comp_hom _ _ i).trans ((congrArg (· ≫ _)
          (toDescentDataCompMapDescentDataIso_hom_app_hom (glueTorsor D hf) i)).trans
            ((Category.id_comp _).trans ?_))
        exact (toDescentDataGlueIso_hom_hom (D := (toSheafDescentData f).obj D) i).trans
          (Torsor.isoMk_hom_hom (P := (Torsor.overMapPullback (f i)).obj (glueTorsor D hf))
            (Q := torsorObj D i) (glueRestrictIso ((toSheafDescentData f).obj D) i) _).symm))

/-- The components of `toDescentDataGlueTorsorIso` lie over the isomorphisms
`pseudofunctorOver.glueRestrictIso` of the glued sheaf. -/
@[simp]
lemma toDescentDataGlueTorsorIso_hom_hom_hom (i : ι) :
    ((toDescentDataGlueTorsorIso D hf).hom.hom i).hom =
      (glueRestrictIso ((toSheafDescentData f).obj D) i).hom :=
  -- The components of the isomorphism of descent data are built by `Torsor.isoMk`.
  Torsor.isoMk_hom_hom _ _

/-- The components of the inverse of `toDescentDataGlueTorsorIso` lie over the inverses of the
isomorphisms `pseudofunctorOver.glueRestrictIso` of the glued sheaf. -/
@[simp]
lemma toDescentDataGlueTorsorIso_inv_hom_hom (i : ι) :
    ((toDescentDataGlueTorsorIso D hf).inv.hom i).hom =
      (glueRestrictIso ((toSheafDescentData f).obj D) i).inv :=
  -- The components of the isomorphism of descent data are built by `Torsor.isoMk`.
  Torsor.isoMk_inv_hom _ _

/-- For a covering family, the functor from torsors under `G.over S` to descent data of torsors is
faithful, because the functor from sheaves to descent data of sheaves is. -/
private lemma faithful_toDescentData (hf : Sieve.ofArrows X f ∈ J S) :
    ((torsorPseudofunctor G).toDescentData f).Faithful := by
  have := isStack_pseudofunctorOver.{max t w} J
  have := (J.pseudofunctorOver (Type (max t u v w))).isEquivalence_toDescentData f hf
  let : ((torsorPseudofunctorForget G).app (.mk (op S))).toFunctor.Faithful :=
    inferInstanceAs (Torsor.toSheaf (G.over S)).Faithful
  exact Functor.Faithful.of_comp_iso
    ((torsorPseudofunctorForget G).toDescentDataCompMapDescentDataIso f)

/-- A morphism of sheaves between torsors under `G.over S` is equivariant if it is so over the
objects `(Over.map (f i)).obj Z`, that is after restriction along a covering family `f`. -/
private lemma hom_map_smul_of_restrict (hf : Sieve.ofArrows X f ∈ J S) {P Q : Torsor (G.over S)}
    (ψ : P.sheaf ⟶ Q.sheaf)
    (hψ : ∀ (i : ι) (Z : Over (X i)) (g : (G.over S).obj.obj (op ((Over.map (f i)).obj Z)))
      (p : P.sheaf.obj.obj (op ((Over.map (f i)).obj Z))),
      ψ.hom.app _ (g • p) = g • ψ.hom.app _ p)
    (T : (Over S)ᵒᵖ) (g : (G.over S).obj.obj T) (p : P.sheaf.obj.obj T) :
    ψ.hom.app T (g • p) = g • ψ.hom.app T p := by
  apply (bijective_toGlue_app (M := Q.sheaf) hf T).1
  refine GlueSection.ext ?_
  funext i Z h hh
  rw [toGlue_app_apply, toGlue_app_apply, toGlueSection_val, toGlueSection_val, Q.map_smul,
    ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, P.map_smul, hψ]

/-- For a covering family, the functor from torsors under `G.over S` to descent data of torsors is
full: a morphism of descent data of torsors glues to a morphism of the underlying sheaves, which
is equivariant because it is so after restriction to the `X i`. -/
private lemma full_toDescentData (hf : Sieve.ofArrows X f ∈ J S) :
    ((torsorPseudofunctor G).toDescentData f).Full where
  map_surjective {P Q} Φ := by
    -- `P'` and `Q'` are `P` and `Q` typed as torsors, so that instance search finds their actions.
    let P' : Torsor (G.over S) := P
    let Q' : Torsor (G.over S) := Q
    let e := (torsorPseudofunctorForget G).toDescentDataCompMapDescentDataIso f
    have := isStack_pseudofunctorOver.{max t w} J
    have := (J.pseudofunctorOver (Type (max t u v w))).isEquivalence_toDescentData f hf
    -- Glue the underlying morphism of descent data of sheaves; its restrictions are the `Φ.hom i`.
    obtain ⟨ψ : P'.sheaf ⟶ Q'.sheaf, hψ⟩ := ((J.pseudofunctorOver _).toDescentData f).map_surjective
      (e.inv.app P ≫ (toSheafDescentData f).map Φ ≫ e.hom.app Q)
    have hψ' (i : ι) : ((J.pseudofunctorOver _).map (f i).op.toLoc).toFunctor.map ψ =
        (Φ.hom i).hom := by
      have h := congr(($hψ).hom i)
      rw [DescentData.comp_hom, DescentData.comp_hom] at h
      exact h.trans (comp_comp_eq_of_eq_id (toDescentDataCompMapDescentDataIso_inv_app_hom P' i)
        (toDescentDataCompMapDescentDataIso_hom_app_hom Q' i) _)
    have key (i : ι) (Z : Over (X i)) (x : P'.sheaf.obj.obj (op ((Over.map (f i)).obj Z))) :
        ψ.hom.app (op ((Over.map (f i)).obj Z)) x = (Φ.hom i).hom.hom.app (op Z) x :=
      congrArg (fun χ : (J.overMapPullback _ (f i)).obj P'.sheaf ⟶
        (J.overMapPullback _ (f i)).obj Q'.sheaf ↦ χ.hom.app (op Z) x) (hψ' i)
    -- The restrictions are equivariant, so the glued morphism is.
    refine ⟨⟨ψ, hom_map_smul_of_restrict (P := P') (Q := Q') hf ψ fun i Z g p ↦ ?_⟩,
      DescentData.hom_ext fun i ↦ Torsor.hom_ext
        ((torsorPseudofunctor_map_toFunctor_map_hom G (f i).op.toLoc _).trans (hψ' i))⟩
    exact (key i Z _).trans (((Φ.hom i).map_smul (op Z) g p).trans
      (congrArg (fun x : Q'.sheaf.obj.obj (op ((Over.map (f i)).obj Z)) ↦ g • x)
        (key i Z p).symm))

/-- **Descent of torsors.** For a family `f` generating a covering sieve, the functor from torsors
under `G.over S` to descent data of torsors along `f` is an equivalence: every descent datum of
torsors is effective, with the glued torsor `torsorPseudofunctor.glueTorsor`. -/
private theorem isEquivalence_toDescentData_aux (hf : Sieve.ofArrows X f ∈ J S) :
    ((torsorPseudofunctor G).toDescentData f).IsEquivalence :=
  have := faithful_toDescentData (G := G) hf
  have := full_toDescentData (G := G) hf
  { essSurj := ⟨fun D ↦ ⟨glueTorsor D hf, ⟨toDescentDataGlueTorsorIso D hf⟩⟩⟩ }

end torsorPseudofunctor

variable (G : Sheaf J GrpCat.{max u v w})

/-- **Torsors form a stack** (Giraud, *Cohomologie non abélienne*, Chapitre III): the
pseudofunctor `U ↦ Torsor (G.over U)` of torsors under the restrictions of a sheaf of groups `G`
to the slice sites is a stack for `J`. Morphisms of torsors glue along a covering sieve, and every
descent datum of torsors along a covering sieve is effective: the underlying descent datum of
sheaves is effective (`GrothendieckTopology.isStack_pseudofunctorOver`), and the action of `G`,
its simple transitivity and the local nonemptiness descend to the glued sheaf.

The gluing needs values in a universe above those of the site; `isStack_torsorPseudofunctor` has no
such restriction. -/
theorem isStack_torsorPseudofunctor_of_large : (torsorPseudofunctor G).IsStack J :=
  IsStack.of_isStackFor fun _ R hR ↦ ⟨torsorPseudofunctor.isEquivalence_toDescentData_aux (G := G)
    (f := fun (f : R.arrows.category) ↦ f.obj.hom) (by rwa [Sieve.ofArrows_category])⟩

/-- **The stack of torsors is a gerbe**: it is a stack (`isStack_torsorPseudofunctor_of_large`), its
fibres are groupoids (`Torsor.isIso_hom`), the trivial torsor is an object over every `U`, and any
two torsors over `U` become isomorphic, to the trivial torsor, over the arrows `V ⟶ U` over which
both have a section, which form a covering sieve.

The values of `G` are in a universe above those of the site; `isGerbe_torsorPseudofunctor` has no
such restriction. -/
theorem isGerbe_torsorPseudofunctor_of_large : (torsorPseudofunctor G).IsGerbe J where
  toIsStack := isStack_torsorPseudofunctor_of_large G
  isGroupoid _ := inferInstance
  exists_covering_nonempty U := ⟨⊤, J.top_mem U, fun V _ _ ↦ ⟨Torsor.trivial (G.over V)⟩⟩
  exists_covering_iso {U} P Q := by
    -- `P` and `Q` typed as torsors, so that their fields are found by elaboration.
    let P' : Torsor (G.over U) := P
    let Q' : Torsor (G.over U) := Q
    refine ⟨Sieve.overEquiv (Over.mk (𝟙 U)) (Sieve.ofObjects _ _ ⊓ Sieve.ofObjects _ _),
      ((J.over U).intersection_covering (P'.coversTop (Over.mk (𝟙 U)))
        (Q'.coversTop (Over.mk (𝟙 U)))),
      fun V a ha ↦ ?_⟩
    rw [Sieve.overEquiv_iff] at ha
    obtain ⟨⟨⟨Z₁, ⟨p⟩⟩, ⟨b₁⟩⟩, ⟨⟨Z₂, ⟨q⟩⟩, ⟨b₂⟩⟩⟩ := ha
    let c : (Over.map a).obj (Over.mk (𝟙 V)) ⟶ Over.mk (a ≫ (Over.mk (𝟙 U)).hom) :=
      Over.homMk (𝟙 V) (by simp)
    obtain ⟨eP⟩ := Torsor.nonempty_trivial_iso_of_isTerminal_of_section
      ((Torsor.overMapPullback a).obj P') Over.mkIdTerminal (P'.sheaf.obj.map (c ≫ b₁).op p)
    obtain ⟨eQ⟩ := Torsor.nonempty_trivial_iso_of_isTerminal_of_section
      ((Torsor.overMapPullback a).obj Q') Over.mkIdTerminal (Q'.sheaf.obj.map (c ≫ b₂).op q)
    exact ⟨eP.symm ≪≫ eQ⟩

end CategoryTheory.Sheaf
