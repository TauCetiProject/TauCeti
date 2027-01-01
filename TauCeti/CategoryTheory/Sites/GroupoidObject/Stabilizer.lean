/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Constructions
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Restriction
public import TauCeti.CategoryTheory.Subfunctor.Equalizer

import Mathlib.Algebra.Group.MinimalAxioms
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Sites.GroupoidObject.Comp

/-!
# The stabilizer of a groupoid object

Let `G = (X, R, s, t, e, i, c)` be a groupoid object in presheaves of sets. Its *stabilizer* is the
presheaf of arrows `r` with `s r = t r`, with the morphism to `X` which sends `r` to `s r = t r`. It
is the fibre product of `(t, s) : R ⟶ X × X` and the diagonal of `X` (Stacks, Definition 78.16.2
(0448)), and it is a group object of the category of presheaves over `X` under composition.

The product of `r` and `r'` is the composite of `r'` followed by `r`, that is `c r' r`, since the
composition of a groupoid object takes the arrow which is applied first as its first argument. With
this convention the stabilizer of an action groupoid multiplies as the group does.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.stabilizer G`: the stabilizer, as an object over `G.X`,
  with its inclusion `stabilizerι G` in `G.R`. Its presheaf is Mathlib's
  `CategoryTheory.Subfunctor.equalizer` of the source and the target.
* `TauCeti.CategoryTheory.GroupoidObject.isPullback_stabilizer`,
  `TauCeti.CategoryTheory.GroupoidObject.exists_comp_stabilizerι_iff`: it is the fibre product, and
  a morphism to `R` factors through it if and only if its composites with `s` and `t` agree.
  `TauCeti.CategoryTheory.GroupoidObject.stabilizerHomEquiv` describes its points over `X`, and
  `TauCeti.CategoryTheory.GroupoidObject.stabilizer_hom_ext` says that they are determined by the
  arrows which they define on sections.
* `TauCeti.CategoryTheory.GroupoidObject.grpObjStabilizer`: the group law, computed on sections by
  `coe_stabilizer_mul_app`, `coe_stabilizer_one_app` and `coe_stabilizer_inv_app`.
* `TauCeti.CategoryTheory.GroupoidObject.isIso_stabilizer_hom_iff`,
  `TauCeti.CategoryTheory.GroupoidObject.mono_lift_iff_isIso_stabilizer_hom`: the stabilizer is
  trivial if and only if the only arrows with equal source and target are the identities, or
  equivalently if `(s, t) : R ⟶ X × X` is a monomorphism.
  `TauCeti.CategoryTheory.GroupoidObject.isIso_stabilizer_ofIsEquivalenceRelation_hom`: this holds
  for the groupoid object of an internal equivalence relation.
* `TauCeti.CategoryTheory.GroupoidObject.Hom.stabilizerComparison`: the homomorphism from the
  stabilizer of `G` to the base change of the stabilizer of `G'` given by a morphism `G ⟶ G'`.
* `TauCeti.CategoryTheory.GroupoidObject.Hom.IsRestriction.isPullback_stabilizerMap`,
  `TauCeti.CategoryTheory.GroupoidObject.Hom.IsRestriction.isIso_stabilizerComparison`: the
  stabilizer of a restriction is the base change of the stabilizer, as a group object. See also
  `TauCeti.CategoryTheory.GroupoidObject.isPullback_stabilizerMap_baseChangeHom` and
  `TauCeti.CategoryTheory.GroupoidObject.isIso_stabilizerComparison_baseChangeHom`.

## References

* [Stacks Project, Definition 78.16.2](https://stacks.math.columbia.edu/tag/0448)
* [Stacks Project, Definition 78.11.1](https://stacks.math.columbia.edu/tag/043W)
-/

public section

universe w' w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C]

section

variable (G : GroupoidObject.{w} C)

/-- The presheaf of arrows of `G` whose source and target agree: the equalizer of the source and the
target, as a subfunctor of the presheaf of arrows. -/
abbrev stabilizerPresheaf : Cᵒᵖ ⥤ Type w :=
  (Subfunctor.equalizer ((⊤ : Subfunctor G.R).ι ≫ G.s) ((⊤ : Subfunctor G.R).ι ≫ G.t)).toFunctor

/-- The inclusion of the stabilizer in the presheaf of arrows. -/
abbrev stabilizerι : G.stabilizerPresheaf ⟶ G.R :=
  Subfunctor.ι _

variable {G} in
/-- The source and the target of a section of the stabilizer agree. -/
lemma s_app_eq_t_app {U : Cᵒᵖ} (r : G.stabilizerPresheaf.obj U) :
    G.s.app U r.val = G.t.app U r.val :=
  (Subfunctor.mem_equalizer_top_iff _).1 r.property

variable {G} in
/-- The section of the stabilizer given by an arrow whose source and target agree. -/
abbrev stabilizerMk {U : Cᵒᵖ} (r : G.R.obj U) (h : G.s.app U r = G.t.app U r) :
    G.stabilizerPresheaf.obj U :=
  ⟨r, (Subfunctor.mem_equalizer_top_iff _).2 h⟩

/-- The source and the target agree on the stabilizer. -/
@[reassoc]
lemma stabilizerι_s_eq_t : G.stabilizerι ≫ G.s = G.stabilizerι ≫ G.t := by
  ext U r
  exact s_app_eq_t_app r

/-- The **stabilizer** of a groupoid object `G = (X, R)`: the presheaf of arrows `r` with
`s r = t r`, over `X` (Stacks, Definition 78.16.2 (0448)). -/
@[expose, simps! left]
def stabilizer : Over G.X :=
  Over.mk (G.stabilizerι ≫ G.s)

/-- The structure morphism of the stabilizer is the source, or equivalently the target. -/
lemma stabilizer_hom : G.stabilizer.hom = G.stabilizerι ≫ G.s :=
  rfl

variable {G} in
/-- The structure morphism of the stabilizer sends an arrow to its source. -/
@[simp]
lemma stabilizer_hom_app_apply {U : Cᵒᵖ} (r : G.stabilizerPresheaf.obj U) :
    G.stabilizer.hom.app U r = G.s.app U r.val :=
  rfl

variable {G} in
/-- The image of a morphism to the presheaf of arrows whose composites with the source and the
target agree is contained in the stabilizer. -/
private lemma range_le_equalizer {T : Cᵒᵖ ⥤ Type w} {r : T ⟶ G.R} (h : r ≫ G.s = r ≫ G.t) :
    Subfunctor.range r ≤
      Subfunctor.equalizer ((⊤ : Subfunctor G.R).ι ≫ G.s) ((⊤ : Subfunctor G.R).ι ≫ G.t) := by
  rintro U _ ⟨x, rfl⟩
  exact (Subfunctor.mem_equalizer_top_iff _).2 congr($(h).app U x)

/-- The factorization through the stabilizer of a morphism `r` to the presheaf of arrows whose
composites with the source and the target agree. -/
abbrev stabilizerLift {T : Cᵒᵖ ⥤ Type w} (r : T ⟶ G.R) (h : r ≫ G.s = r ≫ G.t) :
    T ⟶ G.stabilizerPresheaf :=
  Subfunctor.lift r (by exact range_le_equalizer h)

/-- **Points of the stabilizer**: a morphism `r` to the presheaf of arrows factors through the
stabilizer if and only if its composites with the source and the target agree. -/
lemma exists_comp_stabilizerι_iff {T : Cᵒᵖ ⥤ Type w} (r : T ⟶ G.R) :
    (∃ r' : T ⟶ G.stabilizerPresheaf, r' ≫ G.stabilizerι = r) ↔ r ≫ G.s = r ≫ G.t := by
  refine ⟨?_, fun h ↦ ⟨G.stabilizerLift r h, Subfunctor.lift_ι _ (range_le_equalizer h)⟩⟩
  rintro ⟨r', rfl⟩
  rw [Category.assoc, Category.assoc, stabilizerι_s_eq_t]

/-- The morphisms over `X` from `a : T ⟶ X` to the stabilizer are the morphisms `r` from `T` to the
presheaf of arrows whose composites with the source and the target are both `a`. -/
def stabilizerHomEquiv {T : Cᵒᵖ ⥤ Type w} (a : T ⟶ G.X) :
    (Over.mk a ⟶ G.stabilizer) ≃ {r : T ⟶ G.R // r ≫ G.s = a ∧ r ≫ G.t = a} where
  toFun φ := ⟨φ.left ≫ G.stabilizerι, (Category.assoc _ _ _).trans (Over.w φ),
    (Category.assoc _ _ _).trans
      ((congrArg (φ.left ≫ ·) G.stabilizerι_s_eq_t.symm).trans (Over.w φ))⟩
  -- `G.stabilizer.hom` is `G.stabilizerι ≫ G.s`, by definition (`stabilizer_hom`)
  invFun r := Over.homMk (G.stabilizerLift r.val (r.property.1.trans r.property.2.symm))
    ((Subfunctor.lift_ι_assoc r.val
      (range_le_equalizer (r.property.1.trans r.property.2.symm)) G.s).trans r.property.1)
  left_inv φ := Over.OverMorphism.ext ((cancel_mono G.stabilizerι).1
    (Subfunctor.lift_ι _ (range_le_equalizer
      ((G.exists_comp_stabilizerι_iff (φ.left ≫ G.stabilizerι)).1 ⟨φ.left, rfl⟩))))
  right_inv r := Subtype.ext
    (Subfunctor.lift_ι _ (range_le_equalizer (r.property.1.trans r.property.2.symm)))

/-- The morphism to the presheaf of arrows given by a morphism to the stabilizer is its composite
with the inclusion. -/
@[simp]
lemma stabilizerHomEquiv_apply_coe {T : Cᵒᵖ ⥤ Type w} (a : T ⟶ G.X)
    (φ : Over.mk a ⟶ G.stabilizer) :
    (G.stabilizerHomEquiv a φ).val = φ.left ≫ G.stabilizerι :=
  (rfl)

/-- The morphism to the stabilizer given by `r` is the factorization of `r`. -/
@[reassoc, simp]
lemma stabilizerHomEquiv_symm_apply_left_comp {T : Cᵒᵖ ⥤ Type w} (a : T ⟶ G.X)
    (r : {r : T ⟶ G.R // r ≫ G.s = a ∧ r ≫ G.t = a}) :
    ((G.stabilizerHomEquiv a).symm r).left ≫ G.stabilizerι = r.val :=
  Subfunctor.lift_ι _ (range_le_equalizer (r.property.1.trans r.property.2.symm))

/-- **The stabilizer is the fibre product of `(t, s) : R ⟶ X × X` and the diagonal** (Stacks,
Definition 78.16.2 (0448)). -/
theorem isPullback_stabilizer :
    IsPullback G.stabilizerι G.stabilizer.hom (lift G.t G.s) (lift (𝟙 G.X) (𝟙 G.X)) := by
  have key (k : PullbackCone (lift G.t G.s) (lift (𝟙 G.X) (𝟙 G.X))) :
      k.fst ≫ G.t = k.snd ∧ k.fst ≫ G.s = k.snd := by
    have h₁ := congr($(k.condition) ≫ fst _ _)
    have h₂ := congr($(k.condition) ≫ snd _ _)
    simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id] at h₁ h₂
    exact ⟨h₁, h₂⟩
  choose l hl using fun k : PullbackCone (lift G.t G.s) (lift (𝟙 G.X) (𝟙 G.X)) ↦
    (G.exists_comp_stabilizerι_iff k.fst).2 ((key k).2.trans (key k).1.symm)
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ l hl (fun k ↦ ?_) fun k m h₁ _ ↦ ?_⟩⟩
  · rw [stabilizer_hom, comp_lift, comp_lift, Category.comp_id, G.stabilizerι_s_eq_t]
  · rw [stabilizer_hom, ← Category.assoc, hl k]
    exact (key k).2
  · exact (cancel_mono G.stabilizerι).1 (h₁.trans (hl k).symm)

/-- The sections of the stabilizer over a section `x` of `X` are the endomorphisms of `x` in the
groupoid of sections. -/
def stabilizerFiberEquiv {U : Cᵒᵖ} (x : Fiber.{w'} G U) :
    (x ⟶ x) ≃ {r : G.stabilizer.left.obj U // G.stabilizer.hom.app U r = x.as} where
  toFun φ := ⟨stabilizerMk φ.arr (φ.s_arr.trans φ.t_arr.symm),
    (stabilizer_hom_app_apply _).trans φ.s_arr⟩
  invFun r := ⟨r.val.val, (stabilizer_hom_app_apply _).symm.trans r.property,
    (s_app_eq_t_app r.val).symm.trans ((stabilizer_hom_app_apply _).symm.trans r.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The section of the stabilizer given by an endomorphism has the same underlying arrow. -/
@[simp]
lemma stabilizerFiberEquiv_apply_coe_coe {U : Cᵒᵖ} (x : Fiber.{w'} G U) (φ : x ⟶ x) :
    Subtype.val (G.stabilizerFiberEquiv x φ).val = φ.arr :=
  (rfl)

/-- The endomorphism of `x` given by a section of the stabilizer has the underlying arrow of the
section. -/
@[simp]
lemma stabilizerFiberEquiv_symm_apply_arr {U : Cᵒᵖ} (x : Fiber.{w'} G U)
    (r : {r : G.stabilizer.left.obj U // G.stabilizer.hom.app U r = x.as}) :
    ((G.stabilizerFiberEquiv x).symm r).arr = r.val.val :=
  (rfl)

end

/-! ### The group law -/

section GrpObj

variable {G : GroupoidObject.{w} C} {U V : Cᵒᵖ}

variable {A : Over G.X}

private lemma left_comp_s (a : A ⟶ G.stabilizer) : (a.left ≫ G.stabilizerι) ≫ G.s = A.hom :=
  (Category.assoc _ _ _).trans (Over.w a)

private lemma left_comp_t (a : A ⟶ G.stabilizer) : (a.left ≫ G.stabilizerι) ≫ G.t = A.hom :=
  (Category.assoc _ _ _).trans
    ((congrArg (a.left ≫ ·) G.stabilizerι_s_eq_t.symm).trans (Over.w a))

/-- The source of the arrow defined by a section of `A` and a point of the stabilizer. -/
private lemma s_left_app (a : A ⟶ G.stabilizer) (y : A.left.obj U) :
    G.s.app U (Subtype.val (a.left.app U y)) = A.hom.app U y :=
  congr($(left_comp_s a).app U y)

/-- The target of the arrow defined by a section of `A` and a point of the stabilizer. -/
private lemma t_left_app (a : A ⟶ G.stabilizer) (y : A.left.obj U) :
    G.t.app U (Subtype.val (a.left.app U y)) = A.hom.app U y :=
  congr($(left_comp_t a).app U y)

/-- Two morphisms over `X` to the stabilizer are equal if they define the same arrows on
sections. -/
lemma stabilizer_hom_ext {a b : A ⟶ G.stabilizer}
    (h : ∀ (U : Cᵒᵖ) (y : A.left.obj U), Subtype.val (a.left.app U y) =
      Subtype.val (b.left.app U y)) : a = b := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun U ↦ ?_))
  ext y
  exact Subtype.ext (h U y)

variable (G A) in
/-- The unit of the group of morphisms over `X` to the stabilizer. -/
private def homOne : A ⟶ G.stabilizer :=
  (G.stabilizerHomEquiv A.hom).symm ⟨A.hom ≫ G.e, by ext U y; exact G.s_e _,
    by ext U y; exact G.t_e _⟩

/-- The product of two morphisms over `X` to the stabilizer. -/
private def homMul (a b : A ⟶ G.stabilizer) : A ⟶ G.stabilizer :=
  (G.stabilizerHomEquiv A.hom).symm
    ⟨G.compArrows (b.left ≫ G.stabilizerι) (a.left ≫ G.stabilizerι)
        ((left_comp_t b).trans (left_comp_s a).symm),
      (G.compArrows_comp_s _ _ _).trans (left_comp_s b),
      (G.compArrows_comp_t _ _ _).trans (left_comp_t a)⟩

/-- The inverse of a morphism over `X` to the stabilizer. -/
private def homInv (a : A ⟶ G.stabilizer) : A ⟶ G.stabilizer :=
  (G.stabilizerHomEquiv A.hom).symm ⟨(a.left ≫ G.stabilizerι) ≫ G.i,
    by ext U y; exact (G.s_i _).trans (t_left_app a y),
    by ext U y; exact (G.t_i _).trans (s_left_app a y)⟩

/-! The arrows defined by `homOne`, `homMul` and `homInv` on sections. The laws below use only these
three equations and not the definitions themselves. The arrow defined by a section of the stabilizer
is its value under `G.stabilizerι`, by definition, so the equations are
`stabilizerHomEquiv_symm_apply_left_comp` on sections. -/

private lemma coe_homOne_app (y : A.left.obj U) :
    Subtype.val ((homOne G A).left.app U y) = G.e.app U (A.hom.app U y) := by
  have h : (homOne G A).left ≫ G.stabilizerι = A.hom ≫ G.e :=
    G.stabilizerHomEquiv_symm_apply_left_comp A.hom _
  exact congr($(h).app U y)

private lemma coe_homMul_app (a b : A ⟶ G.stabilizer) (y : A.left.obj U) :
    Subtype.val ((homMul a b).left.app U y) =
      G.c (Subtype.val (b.left.app U y)) (Subtype.val (a.left.app U y))
        ((t_left_app b y).trans (s_left_app a y).symm) := by
  have h : (homMul a b).left ≫ G.stabilizerι =
      G.compArrows (b.left ≫ G.stabilizerι) (a.left ≫ G.stabilizerι)
        ((left_comp_t b).trans (left_comp_s a).symm) :=
    G.stabilizerHomEquiv_symm_apply_left_comp A.hom _
  exact congr($(h).app U y).trans (G.compArrows_app_apply _ _ _ y)

private lemma coe_homInv_app (a : A ⟶ G.stabilizer) (y : A.left.obj U) :
    Subtype.val ((homInv a).left.app U y) = G.i.app U (Subtype.val (a.left.app U y)) := by
  have h : (homInv a).left ≫ G.stabilizerι = (a.left ≫ G.stabilizerι) ≫ G.i :=
    G.stabilizerHomEquiv_symm_apply_left_comp A.hom _
  exact congr($(h).app U y)

/-- The arrow defined by the composite of a point of the stabilizer with a morphism over `X`. -/
private lemma coe_comp_left_app {A' : Over G.X} (f : A' ⟶ A) (a : A ⟶ G.stabilizer)
    (y : A'.left.obj U) : Subtype.val ((f ≫ a).left.app U y) =
      Subtype.val (a.left.app U (f.left.app U y)) := by
  rw [Over.comp_left, NatTrans.comp_app, ConcreteCategory.comp_apply]

private lemma homOne_homMul (a : A ⟶ G.stabilizer) : homMul (homOne G A) a = a :=
  stabilizer_hom_ext fun U y ↦ by
    simp only [coe_homMul_app, coe_homOne_app]
    exact G.c_e' _ _ _

private lemma homInv_homMul (a : A ⟶ G.stabilizer) : homMul (homInv a) a = homOne G A :=
  stabilizer_hom_ext fun U y ↦ by
    simp only [coe_homMul_app, coe_homInv_app, coe_homOne_app, G.c_i, s_left_app]

private lemma homMul_assoc (a b c : A ⟶ G.stabilizer) :
    homMul (homMul a b) c = homMul a (homMul b c) :=
  stabilizer_hom_ext fun U y ↦ by
    simp only [coe_homMul_app]
    exact (G.c_assoc _ _ _ _ _).symm

variable (G A) in
/-- The group of morphisms over `X` to the stabilizer, used only to construct `grpObjStabilizer`. -/
@[instance_reducible]
private def homGroup : Group (A ⟶ G.stabilizer) :=
  letI : Mul (A ⟶ G.stabilizer) := ⟨homMul⟩
  letI : One (A ⟶ G.stabilizer) := ⟨homOne G A⟩
  letI : Inv (A ⟶ G.stabilizer) := ⟨homInv⟩
  Group.ofLeftAxioms homMul_assoc homOne_homMul homInv_homMul

private lemma comp_homOne {A' : Over G.X} (f : A' ⟶ A) : f ≫ homOne G A = homOne G A' :=
  stabilizer_hom_ext fun U y ↦ by
    rw [coe_comp_left_app, coe_homOne_app, coe_homOne_app]
    exact congrArg (G.e.app U) congr($(Over.w f).app U y)

private lemma comp_homMul {A' : Over G.X} (f : A' ⟶ A) (a b : A ⟶ G.stabilizer) :
    f ≫ homMul a b = homMul (f ≫ a) (f ≫ b) :=
  stabilizer_hom_ext fun U y ↦ by
    simp only [coe_comp_left_app, coe_homMul_app]

variable (G) in
/-- The presheaf of groups on `Over X` represented by the stabilizer. -/
private def homGrp : (Over G.X)ᵒᵖ ⥤ GrpCat.{max u w} where
  obj A := @GrpCat.of _ (homGroup G A.unop)
  map {A B} f :=
    letI := homGroup G A.unop
    letI := homGroup G B.unop
    GrpCat.ofHom
      { toFun a := f.unop ≫ a
        map_one' := comp_homOne f.unop
        map_mul' := comp_homMul f.unop }

variable (G) in
private def homGrpRepresentableBy :
    (homGrp G ⋙ CategoryTheory.forget GrpCat).RepresentableBy G.stabilizer where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

attribute [local instance] Over.cartesianMonoidalCategory

open scoped MonObj

variable (G) in
/-- **The stabilizer is a group object over `X`** under composition: the product of two arrows `r`
and `r'` with the same source and target is `r'` followed by `r` (`coe_stabilizer_mul_app`). -/
@[no_expose]
noncomputable instance grpObjStabilizer : GrpObj G.stabilizer :=
  .ofRepresentableBy _ (homGrp G) (homGrpRepresentableBy G)

private lemma mul_eq_homMul (a b : A ⟶ G.stabilizer) : a * b = homMul a b :=
  (homGrpRepresentableBy G).homEquiv'_mul (F := homGrp G ⋙ forget₂ GrpCat MonCat) a b

private lemma homOne_eq_one : homOne G A = 1 :=
  mul_eq_left.1 ((mul_eq_homMul _ _).trans (homOne_homMul _))

/-- The product of two points of the stabilizer is computed by composition. -/
@[simp]
lemma coe_stabilizer_mul_app (a b : A ⟶ G.stabilizer) (y : A.left.obj U) :
    Subtype.val ((a * b).left.app U y) = G.c (Subtype.val (b.left.app U y))
      (Subtype.val (a.left.app U y)) ((s_app_eq_t_app (b.left.app U y)).symm.trans
        (congr($(Over.w b).app U y).trans congr($(Over.w a).app U y).symm)) :=
  (congrArg Subtype.val congr($(mul_eq_homMul a b).left.app U y)).trans (coe_homMul_app a b y)

/-- The unit point of the stabilizer is given by the identities. -/
@[simp]
lemma coe_stabilizer_one_app (y : A.left.obj U) :
    Subtype.val ((1 : A ⟶ G.stabilizer).left.app U y) = G.e.app U (A.hom.app U y) :=
  (congrArg Subtype.val congr($((homOne_eq_one (G := G) (A := A)).symm).left.app U y)).trans
    (coe_homOne_app y)

/-- The inverse of a point of the stabilizer is given by the inverses of arrows. -/
@[simp]
lemma coe_stabilizer_inv_app (a : A ⟶ G.stabilizer) (y : A.left.obj U) :
    Subtype.val (a⁻¹.left.app U y) = G.i.app U (Subtype.val (a.left.app U y)) := by
  have h : homInv a = a⁻¹ := eq_inv_of_mul_eq_one_left
    ((mul_eq_homMul _ _).trans ((homInv_homMul a).trans homOne_eq_one))
  exact (congrArg Subtype.val congr($(h.symm).left.app U y)).trans (coe_homInv_app a y)

/-! The next three lemmas restate the preceding ones for `stabilizerHomEquiv`. The value of
`a.left ≫ G.stabilizerι` at a section `y` is the underlying arrow of `a.left.app U y`, by
definition. -/

/-- The product of two points of the stabilizer, as a morphism to the presheaf of arrows, evaluated
on sections: the arrow of `b` followed by the arrow of `a`. -/
lemma stabilizerHomEquiv_mul_app {T : Cᵒᵖ ⥤ Type w} (x : T ⟶ G.X) (a b : Over.mk x ⟶ G.stabilizer)
    (y : T.obj U) : (G.stabilizerHomEquiv x (a * b)).val.app U y =
      G.c ((G.stabilizerHomEquiv x b).val.app U y) ((G.stabilizerHomEquiv x a).val.app U y)
        (congr($((G.stabilizerHomEquiv x b).property.2).app U y).trans
          congr($((G.stabilizerHomEquiv x a).property.1).app U y).symm) :=
  coe_stabilizer_mul_app a b y

/-- The unit point of the stabilizer, as a morphism to the presheaf of arrows, is given by the
identities. This is not a `simp` lemma because
`stabilizerHomEquiv_apply_coe` rewrites its left-hand side. -/
lemma stabilizerHomEquiv_one {T : Cᵒᵖ ⥤ Type w} (x : T ⟶ G.X) :
    (G.stabilizerHomEquiv x 1).val = x ≫ G.e := by
  ext U y
  exact coe_stabilizer_one_app (A := Over.mk x) y

/-- The inverse of a point of the stabilizer, as a morphism to the presheaf of arrows, is its
composite with the inverse. This is not a `simp` lemma because
`stabilizerHomEquiv_apply_coe` rewrites its left-hand side. -/
lemma stabilizerHomEquiv_inv {T : Cᵒᵖ ⥤ Type w} (x : T ⟶ G.X) (a : Over.mk x ⟶ G.stabilizer) :
    (G.stabilizerHomEquiv x a⁻¹).val = (G.stabilizerHomEquiv x a).val ≫ G.i := by
  ext U y
  exact coe_stabilizer_inv_app a y

end GrpObj

/-! ### Trivial stabilizers -/

section Trivial

variable (G : GroupoidObject.{w} C)

/-- The stabilizer is trivial, that is, equal to `X`, if and only if the only arrows whose source
and target agree are the identities. -/
theorem isIso_stabilizer_hom_iff : IsIso G.stabilizer.hom ↔
    ∀ ⦃U : Cᵒᵖ⦄ (r : G.R.obj U), G.s.app U r = G.t.app U r → r = G.e.app U (G.s.app U r) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine forall_congr' fun U ↦ (isIso_iff_bijective _).trans ⟨fun h r hr ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · refine congrArg Subtype.val (@h.1 (stabilizerMk r hr)
      (stabilizerMk (G.e.app U (G.s.app U r)) (by rw [G.s_e, G.t_e])) ?_)
    rw [stabilizer_hom_app_apply, stabilizer_hom_app_apply, G.s_e]
  · intro a b hab
    have hab := (stabilizer_hom_app_apply a).symm.trans (hab.trans (stabilizer_hom_app_apply b))
    exact Subtype.ext ((h a.val (s_app_eq_t_app a)).trans
      ((congrArg _ hab).trans (h b.val (s_app_eq_t_app b)).symm))
  · exact fun x ↦ ⟨stabilizerMk (G.e.app U x) (by rw [G.s_e, G.t_e]),
      (stabilizer_hom_app_apply _).trans (G.s_e x)⟩

/-- The stabilizer is trivial if and only if `(s, t) : R ⟶ X × X` is a monomorphism, that is, if `R`
is an equivalence relation on `X`. -/
theorem mono_lift_iff_isIso_stabilizer_hom :
    Mono (lift G.s G.t) ↔ IsIso G.stabilizer.hom := by
  rw [isIso_stabilizer_hom_iff, NatTrans.mono_iff_mono_app]
  refine forall_congr' fun U ↦ (mono_iff_injective _).trans ⟨fun h r hr ↦ h ?_, fun h f g hfg ↦ ?_⟩
  · exact (Functor.Monoidal.lift_app_apply_eq_iff _ _).2
      ⟨(G.s_e _).symm, hr.symm.trans (G.t_e _).symm⟩
  · obtain ⟨hs, ht⟩ := (Functor.Monoidal.lift_app_apply_eq_iff _ _).1 hfg
    -- `f` followed by the inverse of `g` is an arrow from the source of `f` to itself
    let φ : (⟨G.s.app U f⟩ : Fiber.{w} G U) ⟶ ⟨G.t.app U f⟩ := ⟨f, rfl, rfl⟩
    let ψ : (⟨G.s.app U f⟩ : Fiber.{w} G U) ⟶ ⟨G.t.app U f⟩ := ⟨g, hs.symm, ht.symm⟩
    have h' : φ ≫ inv ψ = 𝟙 _ := Fiber.hom_ext ((h _ ((φ ≫ inv ψ).s_arr.trans
      (φ ≫ inv ψ).t_arr.symm)).trans (congrArg _ (φ ≫ inv ψ).s_arr))
    exact congrArg Fiber.Hom.arr ((IsIso.comp_inv_eq (α := ψ)).1 h' |>.trans (Category.id_comp ψ))

/-- The stabilizer of the groupoid object of an internal equivalence relation is trivial. -/
theorem isIso_stabilizer_ofIsEquivalenceRelation_hom {R X : Cᵒᵖ ⥤ Type w} {s t : R ⟶ X}
    (h : IsEquivalenceRelation t s) : IsIso (ofIsEquivalenceRelation h).stabilizer.hom :=
  have : JointlyMono₂ s t := IsEquivalenceRelation.jointlyMono₂ (h := h.swap)
  (mono_lift_iff_isIso_stabilizer_hom _).1 (JointlyMono₂.mono_lift s t)

/-- The stabilizer is all of `R` if and only if the source and the target agree. -/
theorem isIso_stabilizerι_iff : IsIso G.stabilizerι ↔ G.s = G.t := by
  refine ⟨fun _ ↦ (cancel_epi G.stabilizerι).1 G.stabilizerι_s_eq_t, fun h ↦ ?_⟩
  obtain ⟨l, hl⟩ := (G.exists_comp_stabilizerι_iff (𝟙 _)).2 (by rw [h])
  exact ⟨l, (cancel_mono G.stabilizerι).1 (by simp [hl]), hl⟩

end Trivial

/-! ### Functoriality -/

namespace Hom

variable {G G' : GroupoidObject.{w} C} (F : Hom G G')

/-- A morphism of groupoid objects sends arrows whose source and target agree to such arrows. -/
private lemma stabilizerι_comp_homR_s_eq_t :
    (G.stabilizerι ≫ F.homR) ≫ G'.s = (G.stabilizerι ≫ F.homR) ≫ G'.t := by
  ext U r
  exact (F.s_homR r.val).trans ((congrArg _ (s_app_eq_t_app r)).trans (F.t_homR r.val).symm)

/-- The morphism of stabilizers induced by a morphism of groupoid objects. -/
def stabilizerMap : G.stabilizerPresheaf ⟶ G'.stabilizerPresheaf :=
  G'.stabilizerLift (G.stabilizerι ≫ F.homR) F.stabilizerι_comp_homR_s_eq_t

/-- The morphism of stabilizers is the restriction of the morphism on arrows. -/
@[reassoc (attr := simp)]
lemma stabilizerMap_comp_stabilizerι :
    F.stabilizerMap ≫ G'.stabilizerι = G.stabilizerι ≫ F.homR :=
  Subfunctor.lift_ι _ (range_le_equalizer F.stabilizerι_comp_homR_s_eq_t)

/-- On sections, the morphism of stabilizers is the morphism on arrows. This is not a `simp` lemma
because `simp` first rewrites the type of the section with `Subfunctor.toFunctor_obj`. -/
lemma coe_stabilizerMap_app {U : Cᵒᵖ} (r : G.stabilizerPresheaf.obj U) :
    Subtype.val (F.stabilizerMap.app U r) = F.homR.app U r.val :=
  (rfl)

/-- The morphism of stabilizers is compatible with the morphism on objects. -/
@[reassoc]
lemma stabilizerMap_comp_stabilizer_hom :
    F.stabilizerMap ≫ G'.stabilizer.hom = G.stabilizer.hom ≫ F.homX := by
  ext U r
  exact (stabilizer_hom_app_apply _).trans
    ((congrArg (G'.s.app U) (F.coe_stabilizerMap_app r)).trans
      ((F.s_homR r.val).trans (congrArg (F.homX.app U) (stabilizer_hom_app_apply r)).symm))

/-- The identity induces the identity on stabilizers. -/
@[simp]
lemma stabilizerMap_id (G : GroupoidObject.{w} C) :
    (Hom.id G).stabilizerMap = 𝟙 G.stabilizerPresheaf := by
  rw [← cancel_mono G.stabilizerι, stabilizerMap_comp_stabilizerι, id_homR, Category.comp_id,
    Category.id_comp]

/-- The morphism of stabilizers induced by a composite is the composite. -/
@[simp]
lemma stabilizerMap_comp {G'' : GroupoidObject.{w} C} (F' : Hom G' G'') :
    (F.comp F').stabilizerMap = F.stabilizerMap ≫ F'.stabilizerMap := by
  rw [← cancel_mono G''.stabilizerι, stabilizerMap_comp_stabilizerι, comp_homR, Category.assoc,
    stabilizerMap_comp_stabilizerι, stabilizerMap_comp_stabilizerι_assoc]

section Comparison

attribute [local instance] Over.cartesianMonoidalCategory

open scoped MonObj Obj

/-- The morphism of stabilizers induced by `F : G ⟶ G'`, as a morphism over the presheaf of objects
of `G'`. -/
private def overStabilizerMap : (Over.map F.homX).obj G.stabilizer ⟶ G'.stabilizer :=
  Over.homMk F.stabilizerMap F.stabilizerMap_comp_stabilizer_hom

/-- On sections, `overStabilizerMap` is `stabilizerMap`: the functor `Over.map F.homX` does not
change the underlying presheaf, by definition. -/
private lemma overStabilizerMap_left_app {U : Cᵒᵖ} (r : G.stabilizerPresheaf.obj U) :
    F.overStabilizerMap.left.app U r = F.stabilizerMap.app U r :=
  rfl

/-- The arrow of `G'` defined by the image of a point `a` of the stabilizer of `G` is the image of
the arrow defined by `a`. -/
private lemma coe_map_comp_overStabilizerMap {A : Over G.X} (a : A ⟶ G.stabilizer) {U : Cᵒᵖ}
    (y : A.left.obj U) :
    Subtype.val (((Over.map F.homX).map a ≫ F.overStabilizerMap).left.app U y) =
      F.homR.app U (Subtype.val (a.left.app U y)) := by
  rw [Over.comp_left, Over.map_map_left, NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact (congrArg Subtype.val (F.overStabilizerMap_left_app _)).trans (F.coe_stabilizerMap_app _)

private lemma map_one_comp_overStabilizerMap (A : Over G.X) :
    (Over.map F.homX).map (1 : A ⟶ G.stabilizer) ≫ F.overStabilizerMap = 1 :=
  stabilizer_hom_ext fun U y ↦ by
    refine (F.coe_map_comp_overStabilizerMap _ y).trans ?_
    rw [coe_stabilizer_one_app, F.homR_e, coe_stabilizer_one_app, Over.map_obj_hom,
      NatTrans.comp_app, ConcreteCategory.comp_apply]

private lemma map_mul_comp_overStabilizerMap {A : Over G.X} (a b : A ⟶ G.stabilizer) :
    (Over.map F.homX).map (a * b) ≫ F.overStabilizerMap =
      ((Over.map F.homX).map a ≫ F.overStabilizerMap) *
        ((Over.map F.homX).map b ≫ F.overStabilizerMap) :=
  stabilizer_hom_ext fun U y ↦ by
    refine (F.coe_map_comp_overStabilizerMap _ y).trans ?_
    rw [coe_stabilizer_mul_app, F.homR_c, coe_stabilizer_mul_app]
    exact G'.c_congr (F.coe_map_comp_overStabilizerMap b y).symm
      (F.coe_map_comp_overStabilizerMap a y).symm _

/-- The morphism from the stabilizer of `G` to the base change along `X ⟶ X'` of the stabilizer of
`G'` induced by a morphism `(X, R) ⟶ (X', R')` of groupoid objects. It is a homomorphism of group
objects over `X`. Its first component is `stabilizerMap` (`stabilizerComparison_left_fst`), so its
behaviour on identities and composites is given by `stabilizerMap_id` and `stabilizerMap_comp`. -/
noncomputable def stabilizerComparison :
    G.stabilizer ⟶ (Over.pullback F.homX).obj G'.stabilizer :=
  (Over.mapPullbackAdj F.homX).homEquiv _ _ F.overStabilizerMap

/-- The first component of the comparison morphism is the morphism of stabilizers. -/
@[reassoc (attr := simp)]
lemma stabilizerComparison_left_fst :
    F.stabilizerComparison.left ≫ pullback.fst G'.stabilizer.hom F.homX = F.stabilizerMap :=
  Over.mapPullbackAdj_homEquiv_left_fst _ _

/-- The second component of the comparison morphism is the structure morphism to `X`. -/
@[reassoc (attr := simp)]
lemma stabilizerComparison_left_snd :
    F.stabilizerComparison.left ≫ pullback.snd G'.stabilizer.hom F.homX = G.stabilizer.hom :=
  Over.mapPullbackAdj_homEquiv_left_snd _ _

/-- **The comparison of stabilizers is a homomorphism of group objects.** -/
instance isMonHom_stabilizerComparison : IsMonHom F.stabilizerComparison :=
  ((Over.mapPullbackAdj F.homX).isMonHom_homEquiv_iff_forall_map_comp _).2 fun A ↦
    ⟨F.map_one_comp_overStabilizerMap A, F.map_mul_comp_overStabilizerMap⟩

variable {F} in
/-- The comparison of stabilizers is an isomorphism if the square of stabilizers is cartesian. -/
lemma isIso_stabilizerComparison_of_isPullback
    (h : IsPullback F.stabilizerMap G.stabilizer.hom G'.stabilizer.hom F.homX) :
    IsIso F.stabilizerComparison :=
  (Over.isIso_mapPullbackAdj_homEquiv_iff _ _).2 h

end Comparison

variable {F}

/-- The square of stabilizers is cartesian if every arrow of `G'` from the image of `x` to itself is
the image of a unique arrow of `G` from `x` to itself. -/
private lemma isPullback_stabilizerMap_of_existsUnique
    (hF : ∀ ⦃U : Cᵒᵖ⦄ (x : G.X.obj U) (r : G'.R.obj U), G'.s.app U r = F.homX.app U x →
      G'.t.app U r = F.homX.app U x →
        ∃! q : G.R.obj U, F.homR.app U q = r ∧ G.s.app U q = x ∧ G.t.app U q = x) :
    IsPullback F.stabilizerMap G.stabilizer.hom G'.stabilizer.hom F.homX := by
  refine IsPullback.iff_app.2 fun U ↦ (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨congr($(F.stabilizerMap_comp_stabilizer_hom).app U), fun r r' ⟨h₁, h₂⟩ ↦ ?_, fun r x h ↦ ?_⟩
  · have h₂ := (stabilizer_hom_app_apply r).symm.trans (h₂.trans (stabilizer_hom_app_apply r'))
    exact Subtype.ext ((hF (G.s.app U r'.val) (F.homR.app U r'.val) (F.s_homR _)
      ((F.t_homR _).trans (congrArg _ (s_app_eq_t_app r').symm))).unique
        ⟨congrArg Subtype.val h₁, h₂, (s_app_eq_t_app r).symm.trans h₂⟩
        ⟨rfl, rfl, (s_app_eq_t_app r').symm⟩)
  · have h := (stabilizer_hom_app_apply r).symm.trans h
    obtain ⟨q, ⟨hq, hs, ht⟩, -⟩ := hF x r.val h ((s_app_eq_t_app r).symm.trans h)
    exact ⟨stabilizerMk q (hs.trans ht.symm), Subtype.ext hq,
      (stabilizer_hom_app_apply _).trans hs⟩

/-- **Base change of stabilizers**: the stabilizer of the restriction of `G'` along `X ⟶ X'` is the
base change of the stabilizer of `G'`. This is the statement on underlying presheaves; for the group
laws see `IsRestriction.isIso_stabilizerComparison`. -/
theorem IsRestriction.isPullback_stabilizerMap (hF : F.IsRestriction) :
    IsPullback F.stabilizerMap G.stabilizer.hom G'.stabilizer.hom F.homX :=
  isPullback_stabilizerMap_of_existsUnique fun _ x r ↦ (isRestriction_iff F).1 hF x x r

/-- **Base change of stabilizers, as group objects**: for the restriction of `G'` along `X ⟶ X'`,
the homomorphism from its stabilizer to the base change of the stabilizer of `G'` is an
isomorphism. -/
theorem IsRestriction.isIso_stabilizerComparison (hF : F.IsRestriction) :
    IsIso F.stabilizerComparison :=
  isIso_stabilizerComparison_of_isPullback hF.isPullback_stabilizerMap

end Hom

/-- **Base change of stabilizers**: the stabilizer of the base change of a groupoid object `G` over
`B` along `B' ⟶ B` is the base change along `X ×_B B' ⟶ X` of the stabilizer of `G`. -/
theorem isPullback_stabilizerMap_baseChangeHom (G : GroupoidObject.{w} C) {B B' : Cᵒᵖ ⥤ Type w}
    (π : G.X ⟶ B) (hπ : G.s ≫ π = G.t ≫ π) (f : B' ⟶ B) :
    IsPullback (G.baseChangeHom π hπ f).stabilizerMap (G.baseChange π hπ f).stabilizer.hom
      G.stabilizer.hom (G.baseChangeHom π hπ f).homX := by
  refine Hom.isPullback_stabilizerMap_of_existsUnique fun U x r hs ht ↦ ?_
  let q : (G.baseChange π hπ f).R.obj U := FunctorToTypes.pullbackMk r ((pullback.snd π f).app U x)
    ((congrArg (π.app U) hs).trans congr($(pullback.condition (f := π) (g := f)).app U x))
  have hq : (pullback.fst (G.s ≫ π) f).app U q = r := FunctorToTypes.fst_app_pullbackMk _ _ _
  have hq' : (pullback.snd (G.s ≫ π) f).app U q = (pullback.snd π f).app U x :=
    FunctorToTypes.snd_app_pullbackMk _ _ _
  refine ⟨q, ⟨hq, ?_, ?_⟩, fun q' ⟨h₁, h₂, _⟩ ↦ ?_⟩
  · exact FunctorToTypes.pullback_app_ext
      ((FunctorToTypes.fst_app_lift_app _ _ _ q).trans ((congrArg (G.s.app U) hq).trans hs))
      ((FunctorToTypes.snd_app_lift_app _ _ _ q).trans hq')
  · exact FunctorToTypes.pullback_app_ext
      ((FunctorToTypes.fst_app_lift_app _ _ _ q).trans ((congrArg (G.t.app U) hq).trans ht))
      ((FunctorToTypes.snd_app_lift_app _ _ _ q).trans hq')
  · -- the second component of an arrow of the base change is that of its source
    exact FunctorToTypes.pullback_app_ext (h₁.trans hq.symm)
      ((FunctorToTypes.snd_app_lift_app _ _ _ q').symm.trans
        ((congrArg ((pullback.snd π f).app U) h₂).trans hq'.symm))

/-- **Base change of stabilizers, as group objects**: for the base change of `G` along `B' ⟶ B`, the
homomorphism from its stabilizer to the base change of the stabilizer of `G` along `X ×_B B' ⟶ X` is
an isomorphism. -/
theorem isIso_stabilizerComparison_baseChangeHom (G : GroupoidObject.{w} C) {B B' : Cᵒᵖ ⥤ Type w}
    (π : G.X ⟶ B) (hπ : G.s ≫ π = G.t ≫ π) (f : B' ⟶ B) :
    IsIso (G.baseChangeHom π hπ f).stabilizerComparison :=
  Hom.isIso_stabilizerComparison_of_isPullback (G.isPullback_stabilizerMap_baseChangeHom π hπ f)

end TauCeti.CategoryTheory.GroupoidObject
