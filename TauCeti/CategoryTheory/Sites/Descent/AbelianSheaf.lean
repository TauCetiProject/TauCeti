/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import TauCeti.CategoryTheory.Sites.Descent.PseudofunctorSheafOver
public import TauCeti.CategoryTheory.Sites.Descent.SheafCompose

/-!
# Sheaves of abelian groups on slices form a stack

Let `(C, J)` be a site. This file proves that the pseudofunctor `U ↦ Sh(J.over U, Ab)` of sheaves
of abelian groups on the slice sites, Mathlib's `J.pseudofunctorOver AddCommGrpCat`, is a stack
for `J` (`CategoryTheory.GrothendieckTopology.isStack_pseudofunctorOver_addCommGrpCat`), as
`CategoryTheory.GrothendieckTopology.isStack_pseudofunctorOver` does for sheaves of types.

The proof glues a descent datum `D` of sheaves of abelian groups along a family `f` through its
underlying descent datum of sheaves of types
(`GrothendieckTopology.pseudofunctorOver.forgetDescentData`, obtained from
`pseudofunctorOver.sheafComposeDescentData` for the forgetful functor). The glued sections of the
latter (`pseudofunctorOver.GlueSection`) are families of sections of the sheaves `D.obj i`, and
the conditions on them are preserved by sums, negatives and zero, since the restriction maps and
gluing morphisms of `D` are additive. So glued sections form abelian groups, and the glued
presheaf of `D` is a presheaf of abelian groups (`pseudofunctorOver.gluePresheafAddCommGrp`)
whose underlying presheaf of types is the glued sheaf of types; as the forgetful functor of
abelian groups preserves limits and reflects isomorphisms, it is a sheaf
(`pseudofunctorOver.glueAddCommGrp`). The bijections that make the glued sheaf of types an
inverse to taking descent data are additive, which gives the equivalence
`pseudofunctorOver.descentDataEquivalenceAddCommGrp` between sheaves of abelian groups on
`J.over S` and descent data of such sheaves along a covering family `f`.

The pseudofunctor `pseudofunctorOver` is Joël Riou's, and the descent data and stacks are
Mathlib's `Pseudofunctor.DescentData` and `Pseudofunctor.IsStack`, by Joël Riou and Christian
Merten.

## Main declarations

* `CategoryTheory.GrothendieckTopology.pseudofunctorOver.glueAddCommGrp`: the glued sheaf of
  abelian groups of a descent datum.
* `CategoryTheory.GrothendieckTopology.pseudofunctorOver.descentDataEquivalenceAddCommGrp`: for a
  covering family, sheaves of abelian groups are equivalent to descent data of such sheaves.
* `CategoryTheory.GrothendieckTopology.isStack_pseudofunctorOver_addCommGrpCat`: sheaves of
  abelian groups on slices form a stack.

## References

* [The Stacks Project, Lemma 7.26.5, Tag 04TS][stacks-project], which shows that sheaves on a
  slice are equivalent to glueing data compatibly with finite products, so that the stack of
  sheaves of sets restricts to sheaves of abelian groups.

Adapted from the formalizations by roed-math and loefflerd in TauCetiProject/TauCeti
#48796 and #63209.
-/

public section

universe w t v u

namespace CategoryTheory.GrothendieckTopology

open Opposite Pseudofunctor Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace pseudofunctorOver

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (D : (J.pseudofunctorOver AddCommGrpCat.{max t u v w}).DescentData f)

/-- The descent datum of sheaves of types underlying `D`. -/
abbrev forgetDescentData : (J.pseudofunctorOver (Type (max t u v w))).DescentData f :=
  (sheafComposeDescentData (forget AddCommGrpCat.{max t u v w}) f).obj D

/-- The sections of the sheaves of `forgetDescentData D` are those of the sheaves of `D`, so
they form abelian groups. -/
instance (i : ι) (Z : Over (X i)) :
    AddCommGroup ((sheafObj (forgetDescentData D) i).obj.obj (op Z)) :=
  inferInstanceAs (AddCommGroup ((D.obj i).obj.obj (op Z)))

namespace GlueSection

variable {D} {T : Over S}

/-- The zero glued section, whose values are the zero sections. -/
instance : Zero (GlueSection (forgetDescentData D) T) where
  zero :=
    { val _ _ _ _ := 0
      -- After composition with forget, restriction is the underlying function of D’s restriction.
      map_val i _ _ a _ _ := map_zero ((D.obj i).obj.map a.op).hom
      -- The overlap map likewise reduces to the underlying function of D.hom at W.
      hom_val _ q _ _ f₁ f₂ hf₁ hf₂ W _ _ :=
        map_zero ((D.hom q f₁ f₂ hf₁ hf₂).hom.app (op W)).hom }

/-- The sum of two glued sections, computed value by value. -/
instance : Add (GlueSection (forgetDescentData D) T) where
  add s s' :=
    { val i Z g hg := s.val i Z g hg + s'.val i Z g hg
      -- Forgetting leaves the restriction function unchanged, so map_add applies before map_val.
      map_val i _ _ a g hg := (map_add ((D.obj i).obj.map a.op).hom _ _).trans
        (congrArg₂ (· + ·) (s.map_val a g hg) (s'.map_val a g hg))
      -- On overlaps, sheafCompose with forget acts by the component of D.hom at W.
      hom_val _ q _ _ f₁ f₂ hf₁ hf₂ W g hg :=
        (map_add ((D.hom q f₁ f₂ hf₁ hf₂).hom.app (op W)).hom _ _).trans
          (congrArg₂ (· + ·) (s.hom_val q f₁ f₂ hf₁ hf₂ W g hg)
            (s'.hom_val q f₁ f₂ hf₁ hf₂ W g hg)) }

/-- The negative of a glued section, computed value by value. -/
instance : Neg (GlueSection (forgetDescentData D) T) where
  neg s :=
    { val i Z g hg := -s.val i Z g hg
      -- Restriction in forgetDescentData is definitionally D’s restriction on elements.
      map_val i _ _ a g hg := (map_neg ((D.obj i).obj.map a.op).hom _).trans
        (congrArg (- ·) (s.map_val a g hg))
      -- The forgotten overlap map evaluates by definition as D.hom at W.
      hom_val _ q _ _ f₁ f₂ hf₁ hf₂ W g hg :=
        (map_neg ((D.hom q f₁ f₂ hf₁ hf₂).hom.app (op W)).hom _).trans
          (congrArg (- ·) (s.hom_val q f₁ f₂ hf₁ hf₂ W g hg)) }

@[simp]
lemma zero_val (i : ι) (Z : Over (X i)) (g : Z.left ⟶ T.left) (hg : g ≫ T.hom = Z.hom ≫ f i) :
    (0 : GlueSection (forgetDescentData D) T).val i Z g hg = 0 := (rfl)

@[simp]
lemma add_val (s s' : GlueSection (forgetDescentData D) T) (i : ι) (Z : Over (X i))
    (g : Z.left ⟶ T.left) (hg : g ≫ T.hom = Z.hom ≫ f i) :
    (s + s').val i Z g hg = s.val i Z g hg + s'.val i Z g hg := (rfl)

@[simp]
lemma neg_val (s : GlueSection (forgetDescentData D) T) (i : ι) (Z : Over (X i))
    (g : Z.left ⟶ T.left) (hg : g ≫ T.hom = Z.hom ≫ f i) :
    (-s).val i Z g hg = -s.val i Z g hg := (rfl)

/-- Glued sections of a descent datum of sheaves of abelian groups form an abelian group. -/
instance : AddCommGroup (GlueSection (forgetDescentData D) T) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Evaluation of a glued section at an arrow over the base, as an additive map. -/
def evalAddMonoidHom (D : (J.pseudofunctorOver AddCommGrpCat.{max t u v w}).DescentData f)
    (i : ι) (Z : Over (X i)) (g : Z.left ⟶ T.left) (hg : g ≫ T.hom = Z.hom ≫ f i) :
    GlueSection (forgetDescentData D) T →+ (sheafObj (forgetDescentData D) i).obj.obj (op Z) where
  toFun s := s.val i Z g hg
  map_zero' := zero_val i Z g hg
  map_add' s s' := add_val s s' i Z g hg

@[simp]
lemma evalAddMonoidHom_apply (i : ι) (Z : Over (X i)) (g : Z.left ⟶ T.left)
    (hg : g ≫ T.hom = Z.hom ≫ f i) (s : GlueSection (forgetDescentData D) T) :
    evalAddMonoidHom D i Z g hg s = s.val i Z g hg := (rfl)

@[simp]
lemma sub_val (s s' : GlueSection (forgetDescentData D) T) (i : ι) (Z : Over (X i))
    (g : Z.left ⟶ T.left) (hg : g ≫ T.hom = Z.hom ≫ f i) :
    (s - s').val i Z g hg = s.val i Z g hg - s'.val i Z g hg :=
  map_sub (evalAddMonoidHom D i Z g hg) s s'

@[simp]
lemma nsmul_val (n : ℕ) (s : GlueSection (forgetDescentData D) T) (i : ι) (Z : Over (X i))
    (g : Z.left ⟶ T.left) (hg : g ≫ T.hom = Z.hom ≫ f i) :
    (n • s).val i Z g hg = n • s.val i Z g hg :=
  map_nsmul (evalAddMonoidHom D i Z g hg) n s

@[simp]
lemma zsmul_val (k : ℤ) (s : GlueSection (forgetDescentData D) T) (i : ι) (Z : Over (X i))
    (g : Z.left ⟶ T.left) (hg : g ≫ T.hom = Z.hom ≫ f i) :
    (k • s).val i Z g hg = k • s.val i Z g hg :=
  map_zsmul (evalAddMonoidHom D i Z g hg) k s

end GlueSection

/-- The restriction of glued sections along a morphism of `Over S` is additive. -/
-- Exposed, like `gluePresheafAddCommGrp`, whose restriction maps it gives.
@[expose, simps]
def GlueSection.restrictAddMonoidHom {T T' : Over S} (r : T' ⟶ T) :
    GlueSection (forgetDescentData D) T →+ GlueSection (forgetDescentData D) T' where
  toFun s := s.restrict r
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- The presheaf of abelian groups on `Over S` of glued sections of `D`. -/
-- Exposed, like `gluePresheaf`, so that its sections are glued sections by definition.
-- Keep the map formula available for rewriting. Simplify evaluations with the value lemma below.
@[expose, simps obj, simps -isSimp map]
def gluePresheafAddCommGrp : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{max t u v w} where
  obj T := AddCommGrpCat.of (GlueSection (forgetDescentData D) T.unop)
  map r := AddCommGrpCat.ofHom (GlueSection.restrictAddMonoidHom D r.unop)
  map_id T := AddCommGrpCat.ext fun s ↦ by
    ext i Z g hg
    simp
  map_comp r r' := AddCommGrpCat.ext fun s ↦ by
    ext i Z g hg
    simp

/-- Restriction postcomposes each indexing arrow with the map to the original slice object. -/
@[simp]
lemma gluePresheafAddCommGrp_map_val {T T' : (Over S)ᵒᵖ} (r : T ⟶ T')
    (s : GlueSection (forgetDescentData D) T.unop) (i : ι) (Z : Over (X i))
    (g : Z.left ⟶ T'.unop.left) (hg : g ≫ T'.unop.hom = Z.hom ≫ f i) :
    ((gluePresheafAddCommGrp D).map r s).val i Z g hg =
      s.val i Z (g ≫ r.unop.left) (by simp [hg]) :=
  s.restrict_val r.unop i Z g hg

/-- The underlying presheaf of types of `gluePresheafAddCommGrp D` is `gluePresheaf` of the
underlying descent datum of sheaves of types. -/
@[simp]
lemma gluePresheafAddCommGrp_comp_forget :
    gluePresheafAddCommGrp D ⋙ forget _ = gluePresheaf (forgetDescentData D) := (rfl)

/-- The glued presheaf of abelian groups of a descent datum is a sheaf, for any family `f`: its
underlying presheaf of types is the glued sheaf of types. -/
theorem isSheaf_gluePresheafAddCommGrp :
    Presheaf.IsSheaf (J.over S) (gluePresheafAddCommGrp D) :=
  -- Instance search for this size in `isSheaf_iff_isSheaf_comp` stops at `AddCommGrpCat.hasLimits`,
  -- whose universe levels do not match, so the instance is supplied first.
  have : HasLimitsOfSize.{v, max u v} AddCommGrpCat.{max t u v w} := inferInstance
  (Presheaf.isSheaf_iff_isSheaf_comp (J.over S) (gluePresheafAddCommGrp D)
    (forget AddCommGrpCat.{max t u v w})).2
    (by rw [gluePresheafAddCommGrp_comp_forget]; exact isSheaf_gluePresheaf _)

variable {D} in
/-- The image of a glued section under a morphism of descent data is additive. -/
-- Exposed, like `glueAddCommGrp`, whose morphisms have it as components.
@[expose, simps]
def GlueSection.mapAddMonoidHom
    {D' : (J.pseudofunctorOver AddCommGrpCat.{max t u v w}).DescentData f} (φ : D ⟶ D')
    (T : Over S) :
    GlueSection (forgetDescentData D) T →+ GlueSection (forgetDescentData D') T where
  toFun s := s.map ((sheafComposeDescentData (forget _) f).map φ)
  map_zero' := by
    ext i Z g hg
    rw [GlueSection.val_map]
    -- Composing φ with forget gives the underlying function of φ.hom i at Z.
    exact map_zero ((φ.hom i).hom.app (op Z)).hom
  map_add' s s' := by
    ext i Z g hg
    simp only [GlueSection.val_map, GlueSection.add_val]
    -- The component after sheafCompose with forget still acts by φ.hom i at Z.
    exact map_add ((φ.hom i).hom.app (op Z)).hom _ _

variable (J f) in
/-- **The glued sheaf of abelian groups of a descent datum**: the sheaf on `J.over S` of glued
sections. -/
-- Exposed, like `glue`, so that the sections of the glued sheaf are glued sections.
@[expose, simps! obj_obj map_hom]
def glueAddCommGrp : (J.pseudofunctorOver AddCommGrpCat.{max t u v w}).DescentData f ⥤
    Sheaf (J.over S) AddCommGrpCat.{max t u v w} :=
  let F := sheafComposeDescentData (forget AddCommGrpCat.{max t u v w}) (J := J) f
  ObjectProperty.lift _
    { obj := gluePresheafAddCommGrp
      map φ :=
        { app T := AddCommGrpCat.ofHom (GlueSection.mapAddMonoidHom φ T.unop)
          naturality _ _ r := AddCommGrpCat.ext fun s ↦ by
            -- Unbundle the additive maps to use the value formulas for restrict and map.
            dsimp [gluePresheafAddCommGrp] at s
            change (s.restrict r.unop).map (F.map φ) = (s.map (F.map φ)).restrict r.unop
            ext i Z g hg
            simp }
      -- Expose the underlying GlueSection.map to rewrite by functoriality of F.
      -- Identities and composites of sheaf morphisms then act componentwise by definition.
      map_id X := NatTrans.ext (funext fun T ↦ AddCommGrpCat.ext fun s ↦ by
        dsimp [gluePresheafAddCommGrp] at s
        change s.map (F.map (𝟙 X)) = s
        ext i Z g hg
        simp only [Functor.map_id, GlueSection.val_map]
        rfl)
      map_comp φ ψ := NatTrans.ext (funext fun T ↦ AddCommGrpCat.ext fun s ↦ by
        dsimp [gluePresheafAddCommGrp] at s
        change s.map (F.map (φ ≫ ψ)) = (s.map (F.map φ)).map (F.map ψ)
        ext i Z g hg
        simp only [Functor.map_comp, GlueSection.val_map]
        rfl) }
    isSheaf_gluePresheafAddCommGrp

/-- The additive equivalence given by evaluating a glued section over `X i` at the identity. -/
def restrictAddEquiv (i : ι) (Z : Over (X i)) :
    GlueSection (forgetDescentData D) ((Over.map (f i)).obj Z) ≃+
      (sheafObj (forgetDescentData D) i).obj.obj (op Z) :=
  { toEquiv := restrictEquiv (forgetDescentData D) i Z
    map_add' s t := by
      -- Unfold the forward map of the additive equivalence to expose `restrictEquiv`
      -- so that `simp` can use `restrictEquiv_apply` and pointwise addition.
      change restrictEquiv (forgetDescentData D) i Z (s + t) =
        restrictEquiv (forgetDescentData D) i Z s + restrictEquiv (forgetDescentData D) i Z t
      simp }

@[simp]
lemma restrictAddEquiv_apply (i : ι) (Z : Over (X i))
    (s : GlueSection (forgetDescentData D) ((Over.map (f i)).obj Z)) :
    restrictAddEquiv D i Z s = s.val i Z (𝟙 _) (by simp) :=
  restrictEquiv_apply (D := forgetDescentData D) i Z s

@[simp]
lemma restrictAddEquiv_symm_apply (i : ι) (Z : Over (X i))
    (d : (sheafObj (forgetDescentData D) i).obj.obj (op Z)) :
    (restrictAddEquiv D i Z).symm d = (restrictEquiv (forgetDescentData D) i Z).symm d := (rfl)

/-- The restriction of the glued sheaf of abelian groups of `D` to `X i` is `D.obj i`. -/
def glueAddCommGrpRestrictIso (i : ι) :
    ((J.pseudofunctorOver _).map (f i).op.toLoc).toFunctor.obj ((glueAddCommGrp J f).obj D) ≅
      D.obj i :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun Z ↦ AddEquiv.toAddCommGrpIso (restrictAddEquiv D i Z.unop))
    (fun a ↦ AddCommGrpCat.ext fun s ↦
      GlueSection.restrictEquiv_restrict (D := forgetDescentData D) i a.unop s))

@[simp]
lemma glueAddCommGrpRestrictIso_hom_hom_app_apply (i : ι) (Z : (Over (X i))ᵒᵖ)
    (s : GlueSection (forgetDescentData D) ((Over.map (f i)).obj Z.unop)) :
    (glueAddCommGrpRestrictIso D i).hom.hom.app Z s = s.val i Z.unop (𝟙 _) (by simp) :=
  restrictAddEquiv_apply D i Z.unop s

@[simp]
lemma glueAddCommGrpRestrictIso_inv_hom_app_apply (i : ι) (Z : (Over (X i))ᵒᵖ)
    (d : (D.obj i).obj.obj Z) :
    (glueAddCommGrpRestrictIso D i).inv.hom.app Z d =
      (restrictEquiv (forgetDescentData D) i Z.unop).symm d :=
  restrictAddEquiv_symm_apply D i Z.unop d

/-- The descent datum of the glued sheaf of abelian groups of `D` is `D`. -/
def toDescentDataGlueAddCommGrpIso :
    ((J.pseudofunctorOver _).toDescentData f).obj ((glueAddCommGrp J f).obj D) ≅ D :=
  DescentData.isoMk (fun i ↦ glueAddCommGrpRestrictIso D i) (fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦
    toDescentData_comm_of_app (E := D) (fun i ↦ (glueAddCommGrpRestrictIso D i).hom)
      q f₁ f₂ hf₁ hf₂ fun W ↦ AddCommGrpCat.ext fun s ↦
        GlueSection.hom_app_restrictEquiv (D := forgetDescentData D) q f₁ f₂ hf₁ hf₂ W s)

@[simp]
lemma toDescentDataGlueAddCommGrpIso_hom_hom (i : ι) :
    (toDescentDataGlueAddCommGrpIso D).hom.hom i = (glueAddCommGrpRestrictIso D i).hom := (rfl)

@[simp]
lemma toDescentDataGlueAddCommGrpIso_inv_hom (i : ι) :
    (toDescentDataGlueAddCommGrpIso D).inv.hom i = (glueAddCommGrpRestrictIso D i).inv := (rfl)

section Unit

variable (M : Sheaf (J.over S) AddCommGrpCat.{max t u v w})

private lemma map_toGlueSection_val (T : Over S) (m : M.obj.obj (op T)) (i : ι)
    (Z : Over (X i)) (g : Z.left ⟶ T.left) (hg : g ≫ T.hom = Z.hom ≫ f i) :
    ((toGlueSection (f := f) (T := T)
      ((sheafCompose _ (forget AddCommGrpCat.{max t u v w})).obj M) m).map
        ((toDescentDataCompSheafComposeDescentDataIso
          (forget AddCommGrpCat.{max t u v w}) f).inv.app M)).val i Z g hg =
      M.obj.map (Over.homMk g (by simpa using hg) : (Over.map (f i)).obj Z ⟶ T).op m := by
  simp only [GlueSection.val_map, toGlueSection_val,
    toDescentDataCompSheafComposeDescentDataIso_inv_app_hom (J := J) (forget _) f M i]
  -- Forgetting the group structure leaves the restriction map of M unchanged.
  rfl

/-- The glued section of the descent datum of `M` determined by a section of `M`, as an additive
map: its value at `(i, Z, g)` is the restriction of the section along `g`
(`toGlueSectionAddMonoidHom_apply_val`). It is `toGlueSection` for the underlying sheaf of types,
read through `toDescentDataCompSheafComposeDescentDataIso`. -/
def toGlueSectionAddMonoidHom (T : Over S) :
    M.obj.obj (op T) →+
      GlueSection (forgetDescentData (((J.pseudofunctorOver _).toDescentData f).obj M)) T where
  toFun m :=
    (toGlueSection (f := f) (T := T) ((sheafCompose _ (forget AddCommGrpCat.{max t u v w})).obj M)
      m).map ((toDescentDataCompSheafComposeDescentDataIso
        (forget AddCommGrpCat.{max t u v w}) f).inv.app M)
  map_zero' := by
    ext i Z g hg
    rw [map_toGlueSection_val, GlueSection.zero_val]
    -- The zero in the forgotten slice sheaf is definitionally zero in M over the image of Z.
    exact map_zero (M.obj.map _).hom
  map_add' m m' := by
    ext i Z g hg
    simp only [GlueSection.add_val, map_toGlueSection_val]
    -- Addition in the forgotten slice sheaf is inherited from M over the image of Z.
    exact map_add (M.obj.map _).hom _ _

/-- The values of the glued section of a section of `M` are its restrictions. -/
@[simp]
lemma toGlueSectionAddMonoidHom_apply_val (T : Over S) (m : M.obj.obj (op T)) (i : ι)
    (Z : Over (X i)) (g : Z.left ⟶ T.left) (hg : g ≫ T.hom = Z.hom ≫ f i) :
    (toGlueSectionAddMonoidHom M T m).val i Z g hg =
      M.obj.map (Over.homMk g (by simpa using hg) : (Over.map (f i)).obj Z ⟶ T).op m :=
  map_toGlueSection_val M T m i Z g hg

variable {M} in
/-- For a covering family, a section of `M` is determined by its glued section, and every glued
section comes from a section of `M`. -/
lemma bijective_toGlueSectionAddMonoidHom (hf : Sieve.ofArrows X f ∈ J S) (T : Over S) :
    Function.Bijective (toGlueSectionAddMonoidHom (f := f) M T) := by
  let e := (toDescentDataCompSheafComposeDescentDataIso
    (forget AddCommGrpCat.{max t u v w}) f).app M
  have h : Function.Bijective (GlueSection.map (T := T) e.inv) :=
    (((gluePresheafFunctor J f).mapIso e.symm).app (op T)).toEquiv.bijective
  have h' := bijective_toGlue_app
    (M := (sheafCompose _ (forget AddCommGrpCat.{max t u v w})).obj M) hf (op T)
  -- Bijectivity concerns the whole function, so pass from the evaluation formula
  -- for the underlying unit to equality of functions before composing.
  exact h.comp ((funext (toGlue_app_apply (f := f) (T := op T)
    ((sheafCompose _ (forget AddCommGrpCat.{max t u v w})).obj M))) ▸ h')

variable {M} in
/-- For a covering family, a sheaf of abelian groups on `J.over S` is the glued sheaf of its
descent datum. -/
noncomputable def isoGlueAddCommGrp (hf : Sieve.ofArrows X f ∈ J S) :
    M ≅ (glueAddCommGrp J f).obj (((J.pseudofunctorOver _).toDescentData f).obj M) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun T ↦ AddEquiv.toAddCommGrpIso
    (AddEquiv.ofBijective _ (bijective_toGlueSectionAddMonoidHom hf T.unop)))
    (fun {T T'} r ↦ AddCommGrpCat.ext fun m ↦ by
      -- The bundled target hides GlueSection from ext. Evaluate both sides before
      -- combining the two restrictions along the composite arrow.
      change toGlueSectionAddMonoidHom (f := f) M T'.unop (M.obj.map r m) =
        (toGlueSectionAddMonoidHom M T.unop m).restrict r.unop
      ext i Z g hg
      simp only [GlueSection.restrict_val]
      rw [toGlueSectionAddMonoidHom_apply_val M T'.unop,
        toGlueSectionAddMonoidHom_apply_val M T.unop,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      apply congrArg (fun a ↦ M.obj.map a m)
      apply Quiver.Hom.unop_inj
      ext
      simp))

variable {M} in
@[simp]
lemma isoGlueAddCommGrp_hom_hom_app_apply (hf : Sieve.ofArrows X f ∈ J S) (T : (Over S)ᵒᵖ)
    (m : M.obj.obj T) :
    (isoGlueAddCommGrp hf).hom.hom.app T m = toGlueSectionAddMonoidHom M T.unop m := (rfl)

end Unit

variable (J f) in
/-- The descent datum of the glued sheaf of abelian groups is the given descent datum,
naturally. -/
def glueAddCommGrpCompToDescentDataIso :
    glueAddCommGrp J f ⋙ (J.pseudofunctorOver AddCommGrpCat.{max t u v w}).toDescentData f ≅
      𝟭 _ :=
  NatIso.ofComponents toDescentDataGlueAddCommGrpIso (fun φ ↦ by
    ext i : 1
    simp only [Functor.id_map, DescentData.comp_hom,
      toDescentDataGlueAddCommGrpIso_hom_hom]
    apply ObjectProperty.hom_ext
    ext Z : 2
    -- Forgetting the additive maps gives the section map and evaluation by definition.
    exact AddCommGrpCat.ext fun s ↦ GlueSection.restrictEquiv_map
      ((sheafComposeDescentData (forget _) f).map φ) i Z.unop s)

@[simp]
lemma glueAddCommGrpCompToDescentDataIso_hom_app :
    (glueAddCommGrpCompToDescentDataIso J f).hom.app D = (toDescentDataGlueAddCommGrpIso D).hom :=
  (rfl)

@[simp]
lemma glueAddCommGrpCompToDescentDataIso_inv_app :
    (glueAddCommGrpCompToDescentDataIso J f).inv.app D = (toDescentDataGlueAddCommGrpIso D).inv :=
  (rfl)

variable (f) in
/-- For a covering family, a sheaf of abelian groups on `J.over S` is the glued sheaf of its
descent datum, naturally. -/
noncomputable def toDescentDataCompGlueAddCommGrpIso (hf : Sieve.ofArrows X f ∈ J S) :
    𝟭 _ ≅ (J.pseudofunctorOver AddCommGrpCat.{max t u v w}).toDescentData f ⋙
      glueAddCommGrp J f :=
  NatIso.ofComponents (fun M ↦ isoGlueAddCommGrp hf) (fun {M N} φ ↦ by
    apply ObjectProperty.hom_ext
    ext T : 2
    refine AddCommGrpCat.ext fun m ↦ ?_
    -- Expose GlueSection for ext. The comparison acts by the underlying component
    -- of φ, so after evaluation the goal is naturality along the indexing arrow.
    change toGlueSectionAddMonoidHom (f := f) N T.unop (φ.hom.app T m) =
      (toGlueSectionAddMonoidHom M T.unop m).map
        ((sheafComposeDescentData (forget _) f).map
          (((J.pseudofunctorOver _).toDescentData f).map φ))
    ext i Z g hg
    simp only [GlueSection.val_map]
    rw [toGlueSectionAddMonoidHom_apply_val N T.unop,
      toGlueSectionAddMonoidHom_apply_val M T.unop]
    exact (NatTrans.naturality_apply φ.hom _ m).symm)

@[simp]
lemma toDescentDataCompGlueAddCommGrpIso_hom_app (hf : Sieve.ofArrows X f ∈ J S)
    (M : Sheaf (J.over S) AddCommGrpCat.{max t u v w}) :
    (toDescentDataCompGlueAddCommGrpIso f hf).hom.app M = (isoGlueAddCommGrp hf).hom := (rfl)

variable (f) in
/-- **Descent of sheaves of abelian groups.** For a family `f` generating a covering sieve,
sheaves of abelian groups on `J.over S` are equivalent to descent data of such sheaves along
`f`. -/
noncomputable def descentDataEquivalenceAddCommGrp (hf : Sieve.ofArrows X f ∈ J S) :
    (J.pseudofunctorOver AddCommGrpCat.{max t u v w}).obj (.mk (op S)) ≌
      (J.pseudofunctorOver AddCommGrpCat.{max t u v w}).DescentData f :=
  Equivalence.mk _ (glueAddCommGrp J f) (toDescentDataCompGlueAddCommGrpIso f hf)
    (glueAddCommGrpCompToDescentDataIso J f)

@[simp]
lemma descentDataEquivalenceAddCommGrp_functor (hf : Sieve.ofArrows X f ∈ J S) :
    (descentDataEquivalenceAddCommGrp f hf).functor =
      (J.pseudofunctorOver AddCommGrpCat.{max t u v w}).toDescentData f := (rfl)

@[simp]
lemma descentDataEquivalenceAddCommGrp_inverse (hf : Sieve.ofArrows X f ∈ J S) :
    (descentDataEquivalenceAddCommGrp f hf).inverse = glueAddCommGrp J f := (rfl)

end pseudofunctorOver

variable (J)

/-- **Sheaves of abelian groups on slices form a stack** (Stacks Project, Lemmas 7.26.4 and
7.26.5, Tags 04TR and 04TS): the pseudofunctor `U ↦ Sh(J.over U, Ab)` of sheaves of abelian groups
on the slice sites is a stack for `J`. Morphisms of sheaves of abelian groups glue along a covering
sieve, and every descent datum of such sheaves along a covering sieve is effective. -/
theorem isStack_pseudofunctorOver_addCommGrpCat :
    (J.pseudofunctorOver AddCommGrpCat.{max u v w}).IsStack J :=
  IsStack.of_isStackFor fun _ R hR ↦ ⟨(pseudofunctorOver.descentDataEquivalenceAddCommGrp _
    (by rwa [Sieve.ofArrows_category])).isEquivalence_functor⟩

/-- `isStack_pseudofunctorOver_addCommGrpCat` for sheaves with values in `AddCommGrpCat.{max u v}`,
as an instance: for the big site of a scheme `S : Scheme.{u}`, this is the stack of sheaves of
abelian groups in `AddCommGrpCat.{u + 1}`. -/
instance : (J.pseudofunctorOver AddCommGrpCat.{max u v}).IsStack J :=
  isStack_pseudofunctorOver_addCommGrpCat.{0} J

end CategoryTheory.GrothendieckTopology
