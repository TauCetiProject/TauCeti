/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Whiskering
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
import TauCeti.CategoryTheory.Limits.Types.Products

/-!
# Limits and the functor induced on sheaves

If a functor `F : A ⥤ B` preserves limits of shape `K`, then so does the induced functor
`sheafCompose J F : Sheaf J A ⥤ Sheaf J B`
(`CategoryTheory.Sheaf.preservesLimitsOfShape_sheafCompose`), since limits of sheaves are computed
on the underlying presheaves (Mathlib's `CategoryTheory.Sites.Limits`).
Dually, `sheafCompose J F` preserves those colimits of shape `K` that are computed sectionwise
and that `F` preserves (`CategoryTheory.Sheaf.preservesColimitsOfShape_sheafCompose`). If `F`
preserves sheafification, it is enough that `F` preserves colimits of shape `K`
(`CategoryTheory.Functor.preservesColimitsOfShape_sheafCompose_of_preservesSheafification`).

Sheafifying sectionwise composition also preserves finite limits when the coefficient functor
does (`CategoryTheory.Sheaf.preservesFiniteLimits_composeAndSheafify`), and so does the constant
sheaf functor when sheafification is left exact
(`CategoryTheory.Sheaf.preservesFiniteLimits_constantSheaf`). The constant sheaf functor
preserves all colimits (`CategoryTheory.Sheaf.preservesColimitsOfSize_constantSheaf`). A functor
out of a category of sheaves preserves colimits of a given shape as soon as its composite with
sheafification does (`CategoryTheory.Sheaf.preservesColimitsOfShape_of_presheafToSheaf_comp`).

For a diagram of sheaves of any shape, with values in any category, the map from the colimit of the
underlying presheaves to the colimit of the sheaves becomes an isomorphism after sheafification
(`CategoryTheory.Sheaf.W_isColimit_desc`). For concrete categories it is locally injective and
locally surjective (`CategoryTheory.Sheaf.isLocallyInjective_isColimit_desc`,
`CategoryTheory.Sheaf.isLocallySurjective_isColimit_desc`). On sections, a composite of morphisms of
sheaves applies the two morphisms in turn (`CategoryTheory.Sheaf.comp_hom_app_apply`).

For sheaves of types, the sections of a binary product `F ⨯ G` over `W` are pairs of sections:
any sections `a` of `F` and `b` of `G` over `W` are the projections of a section of `F ⨯ G`
(`CategoryTheory.Sheaf.exists_fst_eq_snd_eq`). On such pairs of sections, restriction, a tensor
product of morphisms, the braiding and the associator of the cartesian monoidal structure act
componentwise (`CategoryTheory.Sheaf.tensorObj_map_apply`,
`CategoryTheory.Sheaf.tensorHom_hom_app_apply`, `CategoryTheory.Sheaf.braiding_hom_app_apply`,
`CategoryTheory.Sheaf.associator_hom_app_apply`). For concrete coefficients, when evaluation
followed by forgetting preserves the product, the sections of a limit fan are families of
sections of its factors, via the
projections of the fan (`CategoryTheory.Sheaf.fanSectionsEquiv` and
`CategoryTheory.Sheaf.fanSectionsAddEquiv`).
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

universe w w' w'' t

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)

/-- Sheaves have a zero object when their coefficient category has zero morphisms and a
terminal object. No sheafification is required. -/
noncomputable instance hasZeroObject {A : Type*} [Category* A] [HasZeroMorphisms A]
    [HasTerminal A] : HasZeroObject (Sheaf J A) :=
  hasZeroObject_of_hasTerminal_object

/-- If `F` preserves limits of shape `K`, then so does the induced functor on sheaves, since limits
of sheaves are computed on the underlying presheaves. -/
instance preservesLimitsOfShape_sheafCompose {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [J.HasSheafCompose F] (K : Type*) [Category* K] [HasLimitsOfShape K A]
    [PreservesLimitsOfShape K F] :
    PreservesLimitsOfShape K (sheafCompose J F) := by
  -- `sheafCompose J F` is defined as `ObjectProperty.lift` of the composite
  -- `sheafToPresheaf J A ⋙ (whiskeringRight _ _ _).obj F`, so composing it with
  -- `sheafToPresheaf J B` gives that composite definitionally, as in Mathlib's
  -- `CategoryTheory.Sites.Whiskering`.
  have : PreservesLimitsOfShape K (sheafCompose J F ⋙ sheafToPresheaf J B) :=
    inferInstanceAs
      (PreservesLimitsOfShape K (sheafToPresheaf J A ⋙ (Functor.whiskeringRight _ _ _).obj F))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J B)

/-- If colimits of shape `K` of `A`-valued sheaves are computed sectionwise and `F` preserves
colimits of shape `K`, then so does the induced functor on sheaves. -/
theorem preservesColimitsOfShape_sheafCompose {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [J.HasSheafCompose F] (K : Type*) [Category* K]
    [∀ X : Cᵒᵖ, PreservesColimitsOfShape K (sheafToPresheaf J A ⋙ (evaluation _ _).obj X)]
    [PreservesColimitsOfShape K F] :
    PreservesColimitsOfShape K (sheafCompose J F) := by
  -- Sectionwise, `sheafCompose J F` is `F` applied to the sections over `X`.
  have (X : Cᵒᵖ) : PreservesColimitsOfShape K
      (sheafCompose J F ⋙ sheafToPresheaf J B ⋙ (evaluation _ _).obj X) :=
    inferInstanceAs
      (PreservesColimitsOfShape K ((sheafToPresheaf J A ⋙ (evaluation _ _).obj X) ⋙ F))
  have : PreservesColimitsOfShape K (sheafCompose J F ⋙ sheafToPresheaf J B) :=
    preservesColimitsOfShape_of_evaluation _ _ this
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J B)

/-- Applying a left exact functor `F` sectionwise to sheaves is left exact. -/
instance preservesFiniteLimits_sheafCompose {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [J.HasSheafCompose F] [HasFiniteLimits A] [PreservesFiniteLimits F] :
    PreservesFiniteLimits (sheafCompose J F) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- Sheafifying sectionwise composition with a finite-limit-preserving coefficient functor
preserves finite limits. -/
instance preservesFiniteLimits_composeAndSheafify {A B : Type*} [Category* A] [Category* B]
    [HasFiniteLimits A] (F : A ⥤ B) [PreservesFiniteLimits F] [HasSheafify J B] :
    PreservesFiniteLimits (composeAndSheafify J F) where
  preservesFiniteLimits K _ _ :=
    inferInstanceAs (PreservesLimitsOfShape K
      (sheafToPresheaf J A ⋙ (Functor.whiskeringRight _ _ _).obj F ⋙ presheafToSheaf J B))

/-- The constant sheaf functor preserves finite limits when sheafification is left exact. -/
instance preservesFiniteLimits_constantSheaf (A : Type*) [Category* A] [HasSheafify J A] :
    PreservesFiniteLimits (constantSheaf J A) :=
  comp_preservesFiniteLimits _ _

/-- The constant sheaf functor preserves all colimits: it is the constant presheaf functor, which
preserves colimits, followed by sheafification, which is a left adjoint. -/
instance preservesColimitsOfSize_constantSheaf (A : Type*) [Category* A] [HasWeakSheafify J A] :
    PreservesColimitsOfSize.{w', w''} (constantSheaf J A) :=
  inferInstanceAs (PreservesColimitsOfSize (Functor.const Cᵒᵖ ⋙ presheafToSheaf J A))

variable {J} in
/-- A functor out of a category of sheaves commutes with colimits of a given shape as soon as its
composite with sheafification does. -/
theorem preservesColimitsOfShape_of_presheafToSheaf_comp {A B K : Type*} [Category* A]
    [Category* B] [Category* K] [HasWeakSheafify J A] [HasColimitsOfShape K A]
    (T : Sheaf J A ⥤ B) [PreservesColimitsOfShape K (presheafToSheaf J A ⋙ T)] :
    PreservesColimitsOfShape K T where
  preservesColimit {D} := by
    let e : (D ⋙ sheafToPresheaf J A) ⋙ presheafToSheaf J A ≅ D :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D (sheafificationNatIso J A).symm ≪≫
        D.rightUnitor
    have : PreservesColimit ((D ⋙ sheafToPresheaf J A) ⋙ presheafToSheaf J A) T :=
      TauCeti.preservesColimit_comp_of_preservesColimit (presheafToSheaf J A) T
    exact preservesColimit_of_iso_diagram T e

variable {J} in
/-- If `F` preserves sheafification and colimits of shape `K`, then the induced functor on sheaves
preserves colimits of shape `K`. Unlike `preservesColimitsOfShape_sheafCompose`, this does not ask
that colimits of sheaves be computed sectionwise. -/
theorem
    _root_.CategoryTheory.Functor.preservesColimitsOfShape_sheafCompose_of_preservesSheafification
    {A B : Type*}
    [Category* A] [Category* B] [HasWeakSheafify J A] [HasWeakSheafify J B] (F : A ⥤ B)
    [J.PreservesSheafification F] [J.HasSheafCompose F] (K : Type*) [Category* K]
    [HasColimitsOfShape K A] [PreservesColimitsOfShape K F] :
    PreservesColimitsOfShape K (sheafCompose J F) := by
  have : PreservesColimitsOfShape K (presheafToSheaf J A ⋙ sheafCompose J F) :=
    preservesColimitsOfShape_of_natIso (sheafComposeNatIso J F
      (sheafificationAdjunction J A) (sheafificationAdjunction J B))
  exact preservesColimitsOfShape_of_presheafToSheaf_comp _

section ColimitComparison

variable {J} {I : Type*} [Category* I] {A : Type*} [Category* A] {FA : A → A → Type*}
  {CA : A → Type w} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]
  {K : I ⥤ Sheaf J A}

/-- A composite of morphisms of sheaves acts on sections by applying the two morphisms in turn. -/
lemma comp_hom_app_apply {F G H : Sheaf J A} (f : F ⟶ G) (g : G ⟶ H) {W : Cᵒᵖ}
    (s : ToType (F.obj.obj W)) : (f ≫ g).hom.app W s = g.hom.app W (f.hom.app W s) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]

/-- Moving a section along the diagram does not change its image in the cocone point. -/
lemma ι_app_map_app (c : Cocone K) {i j : I} (φ : i ⟶ j) {W : Cᵒᵖ}
    (s : ToType ((K.obj i).obj.obj W)) :
    (c.ι.app j).hom.app W ((K.map φ).hom.app W s) = (c.ι.app i).hom.app W s := by
  rw [← c.w φ, comp_hom_app_apply]

variable [HasWeakSheafify J A] {c : Cocone K} {E : Cocone (K ⋙ sheafToPresheaf J A)}

omit [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] in
/-- The comparison map from the colimit of the presheaves underlying a diagram of sheaves to the
colimit of the diagram becomes an isomorphism after sheafification. The diagram can have any
shape. -/
lemma W_isColimit_desc (hE : IsColimit E) (hc : IsColimit c) :
    J.W (hE.desc ((sheafToPresheaf J A).mapCocone c)) := by
  have hE' := Sheaf.isColimitSheafifyCocone E hE
  let e : (Sheaf.sheafifyCocone E).pt ≅ c.pt := hE'.coconePointUniqueUpToIso hc
  let u : sheafify J E.pt ≅ c.pt.obj := (sheafToPresheaf J A).mapIso e
  have h : hE.desc ((sheafToPresheaf J A).mapCocone c) = toSheafify J E.pt ≫ u.hom := by
    refine (hE.uniq ((sheafToPresheaf J A).mapCocone c) _ fun i ↦ ?_).symm
    -- `sheafify J E.pt` is the presheaf underlying `(Sheaf.sheafifyCocone E).pt` only by unfolding,
    -- so the two composites are compared as terms, not by rewriting.
    have h : (E.ι.app i ≫ toSheafify J E.pt) ≫ u.hom = (c.ι.app i).hom :=
      (congrArg (· ≫ u.hom) (Sheaf.sheafifyCocone_ι_app_val E i).symm).trans
        (congrArg (·.hom) (hE'.comp_coconePointUniqueUpToIso_hom hc i))
    rwa [Category.assoc] at h
  rw [h]
  exact J.W.comp_mem _ _ (J.W_toSheafify E.pt) (MorphismProperty.of_isIso J.W u.hom)

variable [J.WEqualsLocallyBijective A]

/-- The comparison map from the colimit of the presheaves underlying a diagram of sheaves to the
colimit of the diagram is locally injective. -/
lemma isLocallyInjective_isColimit_desc (hE : IsColimit E) (hc : IsColimit c) :
    Presheaf.IsLocallyInjective J (hE.desc ((sheafToPresheaf J A).mapCocone c)) :=
  ((J.W_iff_isLocallyBijective _).1 (W_isColimit_desc hE hc)).1

/-- The comparison map from the colimit of the presheaves underlying a diagram of sheaves to the
colimit of the diagram is locally surjective. -/
lemma isLocallySurjective_isColimit_desc (hE : IsColimit E) (hc : IsColimit c) :
    Presheaf.IsLocallySurjective J (hE.desc ((sheafToPresheaf J A).mapCocone c)) :=
  ((J.W_iff_isLocallyBijective _).1 (W_isColimit_desc hE hc)).2

end ColimitComparison

variable {J} in
/-- Sections `a` of `F` and `b` of `G` over `W` are the projections of a section of `F ⨯ G`. -/
theorem exists_fst_eq_snd_eq {F G : Sheaf J (Type w)} {W : C} (a : F.obj.obj (op W))
    (b : G.obj.obj (op W)) : ∃ e : (F ⨯ G).obj.obj (op W),
      (prod.fst : F ⨯ G ⟶ F).hom.app (op W) e = a ∧
        (prod.snd : F ⨯ G ⟶ G).hom.app (op W) e = b := by
  let E := sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj (op W)
  let e₀ := (Types.binaryProductIso _ _).inv (a, b)
  refine ⟨(PreservesLimitPair.iso E F G).inv e₀, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (PreservesLimitPair.iso_inv_fst E F G) e₀).trans
      (Types.binaryProductIso_inv_comp_fst_apply _ _ _)
  · exact (ConcreteCategory.congr_hom (PreservesLimitPair.iso_inv_snd E F G) e₀).trans
      (Types.binaryProductIso_inv_comp_snd_apply _ _ _)

section CartesianSections

variable {J} {F F' K K' L : Sheaf J (Type w)}

/-- Restricting a pair of sections restricts both components. -/
lemma tensorObj_map_apply (F K : Sheaf J (Type w)) {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : (F ⊗ K).obj.obj U) :
    (F ⊗ K).obj.map f x = (F.obj.map f x.1, K.obj.map f x.2) :=
  rfl

/-- Pairing two morphisms of sheaves of sets pairs their values on each section. -/
lemma lift_hom_app_apply (f : F ⟶ K) (g : F ⟶ L) {U : Cᵒᵖ} (x : F.obj.obj U) :
    (lift f g).hom.app U x = (f.hom.app U x, g.hom.app U x) := by
  apply Prod.ext
  · exact congrArg (fun k ↦ k.hom.app U x) (lift_fst f g)
  · exact congrArg (fun k ↦ k.hom.app U x) (lift_snd f g)

/-- A tensor product of morphisms of sheaves of sets acts componentwise on sections. -/
lemma tensorHom_hom_app_apply (f : F ⟶ F') (g : K ⟶ K') {U : Cᵒᵖ}
    (x : (F ⊗ K).obj.obj U) :
    (f ⊗ₘ g).hom.app U x = (f.hom.app U x.1, g.hom.app U x.2) := by
  apply Prod.ext
  · exact congrArg (fun k ↦ k.hom.app U x) (tensorHom_fst f g)
  · exact congrArg (fun k ↦ k.hom.app U x) (tensorHom_snd f g)

/-- The braiding of sheaves of sets swaps the two sections. -/
lemma braiding_hom_app_apply (F K : Sheaf J (Type w)) {U : Cᵒᵖ}
    (x : (F ⊗ K).obj.obj U) : (β_ F K).hom.hom.app U x = (x.2, x.1) := by
  apply Prod.ext
  · exact congrArg (fun k ↦ k.app U x) (braiding_hom_fst F.obj K.obj)
  · exact congrArg (fun k ↦ k.app U x) (braiding_hom_snd F.obj K.obj)

/-- The associator of sheaves of sets rebrackets three sections. -/
lemma associator_hom_app_apply (F K L : Sheaf J (Type w)) {U : Cᵒᵖ}
    (x : ((F ⊗ K) ⊗ L).obj.obj U) :
    (α_ F K L).hom.hom.app U x = (x.1.1, x.1.2, x.2) := by
  apply Prod.ext
  · exact congrArg (fun k ↦ k.hom.app U x) (associator_hom_fst F K L)
  · apply Prod.ext
    · exact congrArg (fun k ↦ k.hom.app U x) (associator_hom_snd_fst F K L)
    · exact congrArg (fun k ↦ k.hom.app U x) (associator_hom_snd_snd F K L)

end CartesianSections

section concreteFanSections

variable {J} {I : Type*} {A : Type*} [Category* A] {FA : A → A → Type*}
  {CA : A → Type w} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]
  {F : I → Sheaf J A} {c : Fan F} (hc : IsLimit c) (U : Cᵒᵖ)
  [PreservesLimit (Discrete.functor F) (sheafToPresheaf J A ⋙ (evaluation _ _).obj U ⋙ forget A)]

/-- Evaluating a limiting fan of sheaves at `U` identifies sections of its point
with tuples of sections of its factors if evaluation followed by forgetting preserves the limit. -/
noncomputable def fanSectionsEquiv :
    ToType (c.pt.obj.obj U) ≃ ∀ i, ToType ((F i).obj.obj U) :=
  Equiv.ofBijective (fun s i ↦ (c.proj i).hom.app U s) (by
    let E := sheafToPresheaf J A ⋙ (evaluation _ _).obj U ⋙ forget A
    -- The mapped fan projects by the underlying functions of (c.proj i).hom.app U.
    exact (Types.nonempty_isLimit_fan_iff_bijective _).mp
      ⟨Fan.isLimitMapConeEquiv E F c (isLimitOfPreserves E hc)⟩)

/-- Each component is the image under the corresponding projection. -/
@[simp]
lemma fanSectionsEquiv_apply
    (s : ToType (c.pt.obj.obj U)) (i : I) :
    fanSectionsEquiv hc U s i = (c.proj i).hom.app U s :=
  (rfl)

/-- Projecting the assembled section recovers the given component. -/
@[simp]
lemma proj_app_fanSectionsEquiv_symm
    (a : ∀ i, ToType ((F i).obj.obj U))
    (i : I) : (c.proj i).hom.app U ((fanSectionsEquiv hc U).symm a) = a i := by
  rw [← fanSectionsEquiv_apply, Equiv.apply_symm_apply]

end concreteFanSections

section fanSections

variable {J} {I : Type w} {A : I → Sheaf J AddCommGrpCat.{max w t}} {c : Fan A}

/-- The sections over `U` of the point of a limit fan `c` of sheaves of abelian groups are the
families of sections of the factors over `U`: a section goes to the family of its images under the
projections of `c`. -/
noncomputable def fanSectionsAddEquiv (hc : IsLimit c) (U : Cᵒᵖ) :
    c.pt.obj.obj U ≃+ ∀ i, (A i).obj.obj U :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun i ↦ ((c.proj i).hom.app U).hom)
    (by
      have h : ⇑(AddMonoidHom.pi fun i ↦ ((c.proj i).hom.app U).hom) =
          ⇑(fanSectionsEquiv hc U) := by
        funext s i
        exact (fanSectionsEquiv_apply hc U s i).symm
      rw [h]
      exact (fanSectionsEquiv hc U).bijective)

/-- The components of the family of sections of a section are its projections. -/
@[simp]
lemma fanSectionsAddEquiv_apply (hc : IsLimit c) (U : Cᵒᵖ) (s : c.pt.obj.obj U) (i : I) :
    fanSectionsAddEquiv hc U s i = (c.proj i).hom.app U s :=
  (rfl)

/-- The projections of the section with a given family of sections are the members of the
family. -/
@[simp]
lemma proj_app_fanSectionsAddEquiv_symm (hc : IsLimit c) (U : Cᵒᵖ) (a : ∀ i, (A i).obj.obj U)
    (i : I) : (c.proj i).hom.app U ((fanSectionsAddEquiv hc U).symm a) = a i := by
  rw [← fanSectionsAddEquiv_apply, AddEquiv.apply_symm_apply]

end fanSections

end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf

/-- Sections preserve limits of any shape for which the coefficient category has limits. -/
instance preservesLimitsOfShape_sheafSections {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {A : Type*} [Category* A] {K : Type*} [Category* K]
    [HasLimitsOfShape K A] (V : Cᵒᵖ) :
    PreservesLimitsOfShape K ((sheafSections J A).obj V) :=
  inferInstanceAs (PreservesLimitsOfShape K (sheafToPresheaf J A ⋙
    (evaluation Cᵒᵖ A).obj V))

end CategoryTheory.Sheaf
