/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Gerbe.LocalCovers
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Base
public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Cohomology.Basic
public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Picard
public import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Isomorphism classes in the stack `h¹/h⁰` of a two-term complex

Let `K` be a presheaf of two-term complexes `d : E⁰ ⟶ E¹` of abelian groups whose quotient groupoids
form a prestack, and let `h¹/h⁰(K) = [E¹/E⁰]` be its stack. A map `g` from `E¹` to a sheaf of
abelian groups `G` which vanishes on the range of `d` attaches to every object `A` over `U` a
section of `G` over `U`, glued from the images of the local sections of `A`
(`TauCeti.Stack.quotientGroupoidStack.glueSection`). It depends only on the isomorphism class of
`A`, is additive, and is compatible with pullback, with maps of sheaves and with morphisms of
complexes.

For the projection `E¹ ⟶ H¹` to the cohomology sheaf this is the cohomology class of `A`. Two
objects have the same class exactly when they are locally isomorphic, and every section of `H¹` is
locally a class: `h¹/h⁰(K)` is a relative gerbe over `H¹`
(`TauCeti.Stack.quotientGroupoidStack.isRelativeGerbe_toCohomologyOne`). Hence `H¹` is the sheaf of
isomorphism classes of `h¹/h⁰(K)`, naturally in `K`
(`TauCeti.Stack.quotientGroupoidStack.moduliSheafIso`,
`TauCeti.Stack.quotientGroupoidStack.moduliSheafIso_hom_naturality`). When `d` is locally surjective
the stack is a gerbe (`TauCeti.Stack.quotientGroupoidStack.isGerbe_of_locallySurjective`).

## References

* P. Deligne, *La formule de dualité globale*, SGA 4, Exposé XVIII, §1.4.
* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §2.
-/

public section

noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor MonoidalCategory TauCeti.TwoTermComplex

namespace TauCeti.Stack.quotientGroupoidStack

open Stackification
open Stackification.Obj (toObjFunctor)
open Pseudofunctor.quotientGroupoid (objEquiv)

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K K' : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}} {U V : C}

section Glue

variable {G G' : Sheaf J AddCommGrpCat.{w}} (g : K ⋙ Arrow.rightFunc ⟶ G.obj)
  (hg : ∀ (U : Cᵒᵖ) (a : (K.obj U).left), (g.app U).hom ((K.obj U).hom.hom a) = 0)

/-- A map out of `E¹` commutes with restriction. -/
private lemma map_app_apply {U V : Cᵒᵖ} (q : U ⟶ V) (x : (K.obj U).right) :
    (G.obj.map q).hom ((g.app U).hom x) = (g.app V).hom ((K.map q).right.hom x) :=
  congr($(g.naturality q).hom x).symm

include hg in
/-- A map vanishing on the range of `d` does not see the difference of sections by a boundary. -/
private lemma app_eq_of_d_add_eq {U : Cᵒᵖ} {a : (K.obj U).left} {x y : (K.obj U).right}
    (h : (K.obj U).hom.hom a + x = y) : (g.app U).hom x = (g.app U).hom y := by
  rw [← h, map_add]
  exact ((congrArg (· + _) (hg U a)).trans (zero_add _)).symm

include hg in
/-- The images under `g` of the local sections of an object `A` glue to a unique section of `G`. -/
lemma existsUnique_glueSection (A : Obj.{v} J (quotientGroupoid K) U) :
    ∃! s : G.obj.obj (op U), ∀ i, (G.obj.map (A.f i).op).hom s = (g.app _).hom (sec A i) := by
  have h := (Presieve.isSheafFor_arrows_iff (G.obj ⋙ forget AddCommGrpCat) A.f).1
    ((Presieve.isSheafFor_iff_generate _).2 (G.isSheaf_obj_comp (forget AddCommGrpCat) _ A.mem))
  exact h (fun i ↦ (g.app _).hom (sec A i)) fun i j T a b hab ↦
    (map_app_apply g a.op _).trans ((app_eq_of_d_add_eq g hg (d_transition_add A a b hab)).trans
      (map_app_apply g b.op _).symm)

/-- **The section of `G` attached to an object of `h¹/h⁰(K)`** by a map `g : E¹ ⟶ G` to a sheaf of
abelian groups which vanishes on the range of `d`. It is glued from the images under `g` of the
sections of `E¹` of the object. -/
def glueSection (A : Obj.{v} J (quotientGroupoid K) U) : G.obj.obj (op U) :=
  (existsUnique_glueSection g hg A).choose

variable (A B : Obj.{v} J (quotientGroupoid K) U)

/-- The section `glueSection g hg A` restricts to the image of `sec A i`. -/
@[simp]
lemma map_glueSection (i : A.ι) :
    (G.obj.map (A.f i).op).hom (glueSection g hg A) = (g.app _).hom (sec A i) :=
  (existsUnique_glueSection g hg A).choose_spec.1 i

/-- The restriction of `glueSection g hg A` along the base of a local section `a` of `A` is the
image of the corresponding section of `E¹`. -/
lemma map_comp_glueSection ⦃T : C⦄ ⦃i : A.ι⦄ (a : T ⟶ A.X i) :
    (G.obj.map (a ≫ A.f i).op).hom (glueSection g hg A) =
      (g.app _).hom ((K.map a.op).right.hom (sec A i)) := by
  rw [op_comp, Functor.map_comp, ← map_app_apply, ← map_glueSection g hg A i]
  rfl

variable {A} in
/-- The section `glueSection g hg A` is characterised by its restrictions to the covering family
of `A`. -/
lemma eq_glueSection {s : G.obj.obj (op U)}
    (h : ∀ i, (G.obj.map (A.f i).op).hom s = (g.app _).hom (sec A i)) :
    s = glueSection g hg A :=
  (existsUnique_glueSection g hg A).choose_spec.2 s h

/-- A map of sheaves `ψ : G ⟶ G'` sends the section attached by `g` to that attached by
`g ≫ ψ`. -/
lemma app_glueSection (ψ : G ⟶ G') :
    (ψ.hom.app _).hom (glueSection g hg A) =
      glueSection (g ≫ ψ.hom) (fun U a ↦ (congrArg (ψ.hom.app U).hom (hg U a)).trans
        (map_zero (ψ.hom.app U).hom)) A :=
  eq_glueSection _ _ fun i ↦ by
    refine (congr($(ψ.hom.naturality (A.f i).op).hom (glueSection g hg A))).symm.trans ?_
    exact congrArg (ψ.hom.app _).hom (map_glueSection g hg A i)

/-- The section attached to the image of an object under a morphism `φ` of complexes is attached to
the object by `φ¹ ≫ g`. -/
@[simp]
lemma glueSection_mapObj (φ : K' ⟶ K) (A : Obj.{v} J (quotientGroupoid K') U) :
    glueSection g hg (Obj.mapObj (quotientGroupoidMap φ) A) =
      glueSection (Functor.whiskerRight φ Arrow.rightFunc ≫ g)
        (fun U a ↦ (congrArg (g.app U).hom (app_right_apply_hom φ U a)).trans (hg U _)) A :=
  eq_glueSection _ _ fun i ↦ by
    refine (map_glueSection g hg (Obj.mapObj (quotientGroupoidMap φ) A) i).trans ?_
    rw [sec_mapObj]
    rfl

variable [HasPullbacks C]

/-- The attached sections are compatible with pullback. -/
@[simp]
lemma glueSection_pullObj (q : V ⟶ U) :
    glueSection g hg (Obj.pullObj q A) = (G.obj.map q.op).hom (glueSection g hg A) :=
  (eq_glueSection g hg fun i ↦ by
    rw [sec_pullObj, ← map_comp_glueSection g hg A, pullback.condition, op_comp, Functor.map_comp]
    rfl).symm

variable [(quotientGroupoid K).IsPrestack J]

/-- The section attached to the object of `h¹/h⁰(K)` given by a section `x` of `E¹` is `g x`. -/
lemma glueSection_toObjFunctor_obj (x : (K.obj (op U)).right) :
    glueSection g hg ((toObjFunctor.{v} J (quotientGroupoid K) U).obj (objEquiv (.mk (op U)) x)) =
      (g.app _).hom x :=
  -- The covering family of the object consists of the identity of `U`.
  (eq_glueSection g hg fun i ↦ (map_app_apply g (𝟙 U).op x).trans
    (congrArg (g.app _).hom ((by simp : (K.map (𝟙 U).op).right.hom x = x).trans
      (sec_toObjFunctor_obj (J := J) x i).symm))).symm

variable {A B} in
/-- The attached section depends only on the isomorphism class of the object. -/
lemma glueSection_eq_of_hom (φ : A ⟶ B) : glueSection g hg A = glueSection g hg B :=
  ((G.isSheaf_obj_comp (forget AddCommGrpCat)).isSeparated _
      (J.intersection_covering A.mem B.mem)).ext fun T q ⟨hA, hB⟩ ↦ by
    obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hA
    obtain ⟨j, b, h⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hB
    have hb := map_comp_glueSection g hg B b
    rw [← h] at hb
    exact (map_comp_glueSection g hg A a).trans
      ((app_eq_of_d_add_eq g hg (d_localLabel_add φ a b h)).trans hb.symm)

variable (J U) in
/-- The section attached to the unit of `h¹/h⁰(K)` is zero. -/
@[simp]
lemma glueSection_tensorUnit :
    glueSection g hg (𝟙_ (Obj.{v} J (quotientGroupoid K) U)) = 0 :=
  (eq_glueSection g hg fun i ↦ by rw [sec_tensorUnit, map_zero, map_zero]).symm

/-- The section attached to a sum of objects is the sum of the attached sections. -/
@[simp]
lemma glueSection_tensorObj :
    glueSection g hg (A ⊗ B) = glueSection g hg A + glueSection g hg B :=
  (eq_glueSection g hg fun p ↦ by
    rw [sec_tensorObj, map_add, map_add, ← map_comp_glueSection g hg A,
      ← map_comp_glueSection g hg B, tensorObj_f, pullback.condition]).symm

/-- The sheaf of sets underlying a sheaf of abelian groups, lifted to the universe of the morphisms
of the fibres of `h¹/h⁰(K)`. -/
abbrev sectionSheaf (G : Sheaf J AddCommGrpCat.{w}) : Sheaf J (Type (max w v)) :=
  (sheafCompose J uliftFunctor.{v, w}).obj ((sheafCompose J (forget AddCommGrpCat.{w})).obj G)

open scoped StrongTrans in
/-- The strong transformation from `h¹/h⁰(K)` to the discrete stack of a sheaf of abelian groups `G`
given by a map `g : E¹ ⟶ G` which vanishes on the range of `d`: it sends an object to the section
`glueSection g hg` of `G`. -/
def glueTrans : quotientGroupoidStack K J ⟶ ofPresheaf.{max (v + 1) u} (sectionSheaf.{w} G).obj :=
  ofPresheaf.strongTransMk (P := (sectionSheaf.{w} G).obj)
    (fun U A ↦ ULift.up (glueSection (U := U.unop) g hg A))
    (fun φ ↦ congrArg ULift.up (glueSection_eq_of_hom g hg φ))
    (fun q A ↦ congrArg ULift.up (glueSection_pullObj g hg A q.unop))

/-- The transformation `glueTrans g hg` sends an object to its attached section. -/
lemma objEquiv_glueTrans_app_obj :
    ofPresheaf.objEquiv (op U) (((glueTrans g hg).app (.mk (op U))).toFunctor.obj A) =
      ULift.up (glueSection g hg A) :=
  (rfl)

end Glue

section LocallyIsomorphic

variable [HasPullbacks C] [(quotientGroupoid K).IsPrestack J]
  (A B : Obj.{v} J (quotientGroupoid K) U)

/-- **A criterion for objects of `h¹/h⁰(K)` to be locally isomorphic**: it suffices that their
sections of `E¹` over a common refinement differ, locally, by sections in the range of `d`. -/
lemma isomCover_mem_of_exists_d_add_eq
    (h : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j), a ≫ A.f i = b ≫ B.f j →
      ∃ R ∈ J T, ∀ ⦃V : C⦄ (q : V ⟶ T), R q → ∃ c : (K.obj (op V)).left,
        (K.obj (op V)).hom.hom c + (K.map q.op).right.hom ((K.map a.op).right.hom (sec A i)) =
          (K.map q.op).right.hom ((K.map b.op).right.hom (sec B j))) :
    GerbeLocalCovers.isomCover (quotientGroupoidStack K J) (U := U) A B ∈ J U := by
  refine J.transitive (J.intersection_covering A.mem B.mem) _ fun T q ⟨hA, hB⟩ ↦ ?_
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hA
  obtain ⟨j, b, hab⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hB
  obtain ⟨R, hR, hc⟩ := h a b hab
  refine J.superset_covering (fun V q hq ↦ ?_) hR
  obtain ⟨c, hc⟩ := hc q hq
  -- Over `V` the pullbacks of `A` and `B` have global local sections, whose sections of `E¹`
  -- differ by the boundary of `c`.
  let p := q ≫ a ≫ A.f i
  let φ : Obj.pullObj p A ⟶ Obj.pullObj p B :=
    homOfGlobalSections (A := Obj.pullObj p A) (B := Obj.pullObj p B) (i := i) (j := j)
      (pullback.lift (q ≫ a) (𝟙 V) (by simp [p]))
      (pullback.lift (q ≫ b) (𝟙 V) (by simp [p, hab])) (pullback.lift_snd _ _ _)
      (pullback.lift_snd _ _ _) c (by
        rw [sec_pullObj, sec_pullObj, map_right_map_right, map_right_map_right, ← op_comp,
          ← op_comp, pullback.lift_fst, pullback.lift_fst]
        rwa [map_right_map_right, map_right_map_right, ← op_comp, ← op_comp] at hc)
  exact (GerbeLocalCovers.mem_isomCover_iff (F := quotientGroupoidStack K J) (U := U) A B p).2
    ⟨(asIso φ : Obj.pullObj p A ≅ Obj.pullObj p B)⟩

variable [J.HasCofinalSmallCovers.{v}] in
/-- **If `d` is locally surjective, `h¹/h⁰(K)` is a gerbe.** By
`TauCeti.Stack.quotientGroupoidStack.banding` it is banded by `H⁰ = ker d`. -/
theorem isGerbe_of_locallySurjective
    (h : ∀ ⦃T : C⦄ (x : (K.obj (op T)).right), ∃ R ∈ J T, ∀ ⦃V : C⦄ (q : V ⟶ T), R q →
      (K.map q.op).right.hom x ∈ (K.obj (op V)).hom.hom.range) :
    (quotientGroupoidStack K J).IsGerbe J where
  isGroupoid := inferInstance
  exists_covering_nonempty U := ⟨⊤, J.top_mem U, fun V _ _ ↦
    ⟨𝟙_ (Obj.{v} J (quotientGroupoid K) V)⟩⟩
  exists_covering_iso {U} A B := ⟨_, isomCover_mem_of_exists_d_add_eq (U := U) A B
    fun T i j a b _ ↦ by
      obtain ⟨R, hR, hc⟩ := h ((K.map b.op).right.hom (sec (U := U) B j) -
        (K.map a.op).right.hom (sec (U := U) A i))
      refine ⟨R, hR, fun V q hq ↦ ?_⟩
      obtain ⟨c, hc⟩ := hc q hq
      exact ⟨c, by rw [hc, map_sub, sub_add_cancel]⟩,
    fun _ q hq ↦ (GerbeLocalCovers.mem_isomCover_iff _ _ q).1 hq⟩

end LocallyIsomorphic

section CohomologyOne

variable [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The cohomology class in `H¹` of an object of `h¹/h⁰(K)`. -/
abbrev cohomologyClass (A : Obj.{v} J (quotientGroupoid K) U) :
    (cohomologySheafOne J K).obj.obj (op U) :=
  glueSection (toCohomologySheafOne J K) (fun _ ↦ toCohomologySheafOne_app_hom_apply_d J K) A

/-- A morphism `φ` of complexes sends the class of an object to the class of its image. -/
lemma cohomologySheafOneMap_cohomologyClass (φ : K ⟶ K') (A : Obj.{v} J (quotientGroupoid K) U) :
    ((cohomologySheafOneMap J φ).hom.app _).hom (cohomologyClass A) =
      cohomologyClass (Obj.mapObj (quotientGroupoidMap φ) A) := by
  rw [cohomologyClass, cohomologyClass, app_glueSection, glueSection_mapObj]
  congr 1
  exact toCohomologySheafOne_naturality J φ

variable (J K) [HasPullbacks C] [(quotientGroupoid K).IsPrestack J]
  [(quotientGroupoid K').IsPrestack J]

open scoped StrongTrans in
/-- The strong transformation from `h¹/h⁰(K)` to the discrete stack of the cohomology sheaf `H¹`,
sending an object to its cohomology class. -/
abbrev toCohomologyOneTrans :
    quotientGroupoidStack K J ⟶
      ofPresheaf.{max (v + 1) u} (sectionSheaf.{w} (cohomologySheafOne J K)).obj :=
  glueTrans (toCohomologySheafOne J K) (fun _ ↦ toCohomologySheafOne_app_hom_apply_d J K)

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {K} in
/-- **Objects of `h¹/h⁰(K)` are locally isomorphic exactly when they have the same class in
`H¹`.** -/
theorem isomCover_mem_iff_cohomologyClass_eq (A B : Obj.{v} J (quotientGroupoid K) U) :
    GerbeLocalCovers.isomCover (quotientGroupoidStack K J) (U := U) A B ∈ J U ↔
      cohomologyClass A = cohomologyClass B := by
  refine ⟨fun h ↦ (((cohomologySheafOne J K).isSheaf_obj_comp (forget AddCommGrpCat)).isSeparated _
    h).ext fun T q hq ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e⟩ := (GerbeLocalCovers.mem_isomCover_iff _ _ q).1 hq
    exact (glueSection_pullObj _ _ A q).symm.trans
      ((glueSection_eq_of_hom _ _ e.hom).trans (glueSection_pullObj _ _ B q))
  · refine isomCover_mem_of_exists_d_add_eq A B fun T i j a b hab ↦ ?_
    refine (toCohomologySheafOne_app_hom_eq_iff J _ _).1 ?_
    rw [← map_comp_glueSection _ (fun _ ↦ toCohomologySheafOne_app_hom_apply_d J K) A,
      ← map_comp_glueSection _ (fun _ ↦ toCohomologySheafOne_app_hom_apply_d J K) B, hab]
    exact congrArg _ h

/-- **`h¹/h⁰(K)` is a relative gerbe over `H¹`**: every section of `H¹` is locally the class of an
object, and objects with the same class are locally isomorphic. -/
instance isRelativeGerbe_toCohomologyOne :
    StrongTrans.IsRelativeGerbe (toCohomologyOneTrans J K) J where
  exists_covering_lift {U} y := by
    let s : (cohomologySheafOne J K).obj.obj (op U) := (ofPresheaf.objEquiv (op U) y).down
    refine ⟨_, Presheaf.imageSieve_mem J (toCohomologySheafOne J K) s, fun V q ⟨x, hx⟩ ↦
      ⟨(toObjFunctor.{v} J (quotientGroupoid K) V).obj (objEquiv _ x),
        ⟨ofPresheaf.isoMk (X := op V) ?_⟩⟩⟩
    refine (objEquiv_glueTrans_app_obj _ _ _).trans (congrArg ULift.up ?_)
    exact (glueSection_toObjFunctor_obj _ _ x).trans hx
  exists_covering_liftIso {U A B} b := by
    refine ⟨_, (isomCover_mem_iff_cohomologyClass_eq J (U := U) A B).2
      (congrArg ULift.down (ofPresheaf.eq_of_hom (X := op U) b.hom)), fun V q hq ↦ ?_⟩
    obtain ⟨e⟩ := (GerbeLocalCovers.mem_isomCover_iff _ _ q).1 hq
    exact ⟨e, Subsingleton.elim _ _⟩

section Moduli

variable [HasWeakSheafify J (Type (max u w (v + 1)))]

open scoped StrongTrans in
/-- **The sheaf of isomorphism classes of `h¹/h⁰(K)` is `H¹`.** The sheafification of the presheaf
of isomorphism classes of objects of `h¹/h⁰(K)` is the sheaf of sets underlying the cohomology
sheaf `H¹`, lifted to the universe of the objects of the fibres. -/
def moduliSheafIso :
    (quotientGroupoidStack K J).moduliSheaf J ≅
      (sheafCompose J uliftFunctor.{max (v + 1) u, max w v}).obj
        (sectionSheaf.{w} (cohomologySheafOne J K)) :=
  StrongTrans.moduliSheafIsoOfIsRelativeGerbe (toCohomologyOneTrans J K)

/-- The isomorphism `moduliSheafIso` sends the class of an object to its cohomology class. -/
lemma moduliSheafIso_hom_app_toSheafify_moduliClass (A : Obj.{v} J (quotientGroupoid K) U) :
    ConcreteCategory.hom (Y := ULift.{max (v + 1) u} (ULift.{v} _))
      ((moduliSheafIso J K).hom.hom.app (op U))
        ((toSheafify J (quotientGroupoidStack K J).moduliFunctor).app (op U)
          ((quotientGroupoidStack K J).moduliClass (U := op U) A)) =
      ULift.up (ULift.up (cohomologyClass A)) := by
  refine (ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app (op U))
    (StrongTrans.toSheafify_moduliSheafIsoOfIsRelativeGerbe_hom_hom (toCohomologyOneTrans J K)))
      _).trans ?_
  exact StrongTrans.moduliToPresheaf_app_moduliClass _ _

variable {K} in
open scoped StrongTrans in
/-- **Naturality of `H¹`.** For a morphism `φ : K ⟶ K'` of complexes, the map induced by `φ` on
sheaves of isomorphism classes is the map `H¹(K) ⟶ H¹(K')`. -/
theorem moduliSheafIso_hom_naturality (φ : K ⟶ K') :
    (quotientGroupoidStackMap φ J).moduliSheafMap J ≫ (moduliSheafIso J K').hom =
      (moduliSheafIso J K).hom ≫ (sheafCompose J uliftFunctor.{max (v + 1) u, max w v}).map
        ((sheafCompose J uliftFunctor.{v, w}).map
          ((sheafCompose J (forget AddCommGrpCat.{w})).map (cohomologySheafOneMap J φ))) := by
  refine Sheaf.hom_ext_iff.2 (sheafify_hom_ext J _ _ (ObjectProperty.FullSubcategory.property _) ?_)
  refine NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
  obtain ⟨A, rfl⟩ := (quotientGroupoidStack K J).moduliClass_surjective U c
  have h : (toSheafify J (quotientGroupoidStack K J).moduliFunctor) ≫
      ((quotientGroupoidStackMap φ J).moduliSheafMap J).hom =
        (quotientGroupoidStackMap φ J).moduliFunctorMap ≫ toSheafify J _ :=
    (toSheafify_naturality J _).symm
  have h₁ := (ConcreteCategory.congr_hom (congrArg
    (fun α : (quotientGroupoidStack K J).moduliFunctor ⟶
      ((quotientGroupoidStack K' J).moduliSheaf J).obj ↦ α.app U) h)
    ((quotientGroupoidStack K J).moduliClass (U := U) A)).trans
      (congrArg ((toSheafify J (quotientGroupoidStack K' J).moduliFunctor).app U)
        (StrongTrans.moduliFunctorMap_app_moduliClass (quotientGroupoidStackMap φ J) (U := U) A))
  refine (congrArg ((moduliSheafIso J K').hom.hom.app U) h₁).trans ?_
  refine (moduliSheafIso_hom_app_toSheafify_moduliClass J K' (U := U.unop)
    (Obj.mapObj (quotientGroupoidMap φ) A)).trans ?_
  refine Eq.trans ?_ (congrArg (((sheafCompose J uliftFunctor.{max (v + 1) u, max w v}).map
    ((sheafCompose J uliftFunctor.{v, w}).map ((sheafCompose J (forget AddCommGrpCat.{w})).map
      (cohomologySheafOneMap J φ)))).hom.app U)
        (moduliSheafIso_hom_app_toSheafify_moduliClass J K (U := U.unop) A)).symm
  exact congrArg (fun s ↦ ULift.up (ULift.up s))
    (cohomologySheafOneMap_cohomologyClass φ (U := U.unop) A).symm

end Moduli

end CohomologyOne

end TauCeti.Stack.quotientGroupoidStack
