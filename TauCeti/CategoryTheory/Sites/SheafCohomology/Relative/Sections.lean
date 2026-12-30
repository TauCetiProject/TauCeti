/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Relative
public import TauCeti.CategoryTheory.Sites.GlobalSections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeSheafSections
import TauCeti.CategoryTheory.Yoneda

/-!
# Relative free sheaves and sections vanishing along a morphism

Let `Φ : C ⥤ Sheaf J Ab` be a functor of free abelian sheaves on a site: morphisms `Φ U ⟶ F` are the
sections of `F` over `U`, by a natural identification `TauCeti.CategoryTheory.FreeSheafSections Φ`.

For `i : U ⟶ V`, morphisms out of the relative free sheaf `coker (Φ U ⟶ Φ V)` are then the sections
over `V` whose restriction along `i` vanishes. This computes the relative cohomology
`Extⁿ(coker (Φ i), F)` of `TauCeti.RelativeExt` in degree zero, and gives a criterion for a
commutative square to induce an isomorphism of relative free sheaves.

The sections over `V` whose restriction along `i` vanishes form a functor `Γ(V, U; -)` of the sheaf,
corepresented by `coker (Φ i)`. If `Φ i` is a monomorphism, sections of an injective sheaf extend
along `i`, so `0 ⟶ Γ(V, U; F) ⟶ F(V) ⟶ F(U) ⟶ 0` is exact for injective `F`.

## Main declarations

* `TauCeti.CategoryTheory.sectionsVanishingAlong J i`: the functor `Γ(V, U; -)`, corepresented by
  `coker (Φ i)` through
  `TauCeti.CategoryTheory.FreeSheafSections.sectionsVanishingAlongCorepresentableBy`;
* `TauCeti.CategoryTheory.sectionsVanishingAlongShortComplex J i`: the complex
  `Γ(V, U; -) ⟶ Γ(V, -) ⟶ Γ(U, -)`, short exact on injective sheaves by
  `TauCeti.CategoryTheory.FreeSheafSections.shortExact_sectionsVanishingAlongShortComplex`;
* `TauCeti.CategoryTheory.sectionsVanishingAlongMap` and
  `TauCeti.CategoryTheory.sectionsVanishingAlongShortComplexMap`: the functoriality of `Γ(V, U; -)`
  and of this complex in commutative squares;
* `TauCeti.CategoryTheory.FreeSheafSections.relativeHomEquiv`: morphisms `coker (Φ i) ⟶ F` are the
  sections of `F` over `V` restricting to zero along `i`;
* `TauCeti.CategoryTheory.FreeSheafSections.isIso_relativeCokernelMap_iff`: the criterion, in terms
  of sections restricting to zero, for a commutative square to induce an isomorphism;
* `TauCeti.CategoryTheory.FreeSheafSections.relativeExtZeroEquiv`: `Ext⁰(coker (Φ i), F)` is the
  kernel of `F(V) ⟶ F(U)`.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w' w v u

namespace TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section SectionsVanishingAlong

noncomputable section

/-- In a commutative square of abelian groups, an element killed by one side has an image killed by
the opposite side. -/
private lemma apply_eq_zero_of_comm {A B A' B' : AddCommGrpCat.{w}} {r : A ⟶ B} {r' : A' ⟶ B'}
    {t : A ⟶ A'} {t' : B ⟶ B'} (h : t ≫ r' = r ≫ t') {s : A} (hs : r s = 0) : r' (t s) = 0 := by
  rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply, hs, map_zero]

variable (J)

/-- The functor `Γ(V, U; -)` sending an abelian sheaf `F` to the group of its sections over `V`
whose restriction along `i : U ⟶ V` vanishes. -/
@[expose]
def sectionsVanishingAlong {U V : C} (i : U ⟶ V) :
    Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj F := .of (F.obj.map i.op).hom.ker
  map {F G} f := AddCommGrpCat.ofHom <|
    ((f.hom.app (op V)).hom.comp (AddSubgroup.subtype _)).codRestrict _ fun s ↦ by
      exact AddMonoidHom.mem_ker.2 (apply_eq_zero_of_comm (f.hom.naturality i.op).symm
        (AddMonoidHom.mem_ker.1 s.property))

lemma sectionsVanishingAlong_obj {U V : C} (i : U ⟶ V) (F : Sheaf J AddCommGrpCat.{w}) :
    (sectionsVanishingAlong J i).obj F = .of (F.obj.map i.op).hom.ker :=
  rfl

/-- The functor `Γ(V, U; -)` sends a morphism `f` of sheaves to `f` on sections over `V`. -/
@[simp]
lemma coe_sectionsVanishingAlong_map_apply {U V : C} (i : U ⟶ V) {F G : Sheaf J AddCommGrpCat.{w}}
    (f : F ⟶ G) (s : (sectionsVanishingAlong J i).obj F) :
    ((sectionsVanishingAlong J i).map f s).val = f.hom.app (op V) s.val :=
  rfl

/-- The restriction along `i` of an element of `Γ(V, U; F)` vanishes. -/
@[simp]
lemma map_coe_sectionsVanishingAlong {U V : C} (i : U ⟶ V) {F : Sheaf J AddCommGrpCat.{w}}
    (s : (sectionsVanishingAlong J i).obj F) : F.obj.map i.op s.val = 0 :=
  (AddMonoidHom.mem_ker).1 s.property

instance {U V : C} (i : U ⟶ V) : (sectionsVanishingAlong.{w} J i).Additive where
  map_add := by
    intro F G f g
    ext s
    -- both sides have underlying section `f s + g s` over `V`, as addition of morphisms of sheaves
    -- and addition in the kernel are defined on sections
    exact Subtype.ext rfl

/-- The inclusion of the sections over `V` vanishing along `i : U ⟶ V` in all sections over `V`. -/
@[expose, simps]
def sectionsVanishingAlongι {U V : C} (i : U ⟶ V) :
    sectionsVanishingAlong.{w} J i ⟶ (sheafSections J AddCommGrpCat.{w}).obj (op V) where
  app F := AddCommGrpCat.ofHom (AddSubgroup.subtype _)

/-- The complex `Γ(V, U; -) ⟶ Γ(V, -) ⟶ Γ(U, -)` of functors on abelian sheaves, for a morphism
`i : U ⟶ V` of a site. -/
@[expose, simps]
def sectionsVanishingAlongShortComplex {U V : C} (i : U ⟶ V) :
    ShortComplex (Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w}) where
  X₁ := sectionsVanishingAlong J i
  X₂ := (sheafSections J _).obj (op V)
  X₃ := (sheafSections J _).obj (op U)
  f := sectionsVanishingAlongι J i
  g := (sheafSections J _).map i.op
  zero := by
    ext F s
    exact map_coe_sectionsVanishingAlong J i s

instance {U V : C} (i : U ⟶ V) :
    (sectionsVanishingAlongShortComplex.{w} J i).X₁.Additive :=
  inferInstanceAs (sectionsVanishingAlong J i).Additive

instance {U V : C} (i : U ⟶ V) :
    (sectionsVanishingAlongShortComplex.{w} J i).X₂.Additive :=
  inferInstanceAs ((sheafSections J _).obj (op V)).Additive

instance {U V : C} (i : U ⟶ V) :
    (sectionsVanishingAlongShortComplex.{w} J i).X₃.Additive :=
  inferInstanceAs ((sheafSections J _).obj (op U)).Additive

/-- A commutative square of a site induces a natural transformation `Γ(V, U; -) ⟶ Γ(V', U'; -)`, the
restriction of sections along `b : V' ⟶ V`. -/
@[expose]
def sectionsVanishingAlongMap {U' V' U V : C} (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U)
    (b : V' ⟶ V) (w : i' ≫ b = a ≫ i) :
    sectionsVanishingAlong.{w} J i ⟶ sectionsVanishingAlong J i' where
  app F := AddCommGrpCat.ofHom <|
    ((F.obj.map b.op).hom.comp (AddSubgroup.subtype _)).codRestrict _ fun s ↦ by
      exact AddMonoidHom.mem_ker.2 (apply_eq_zero_of_comm (t' := F.obj.map a.op)
        (by rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, w])
        (AddMonoidHom.mem_ker.1 s.property))
  naturality F G f := by
    ext s
    -- on underlying sections over `V'` this is the naturality of `f` along `b`
    exact Subtype.ext (ConcreteCategory.congr_hom (f.hom.naturality b.op) s.val).symm

/-- The transformation `sectionsVanishingAlongMap` is the restriction of sections along `b`. -/
@[simp]
lemma coe_sectionsVanishingAlongMap_app_apply {U' V' U V : C} (i' : U' ⟶ V') (i : U ⟶ V)
    (a : U' ⟶ U) (b : V' ⟶ V) (w : i' ≫ b = a ≫ i) (F : Sheaf J AddCommGrpCat.{w})
    (s : (sectionsVanishingAlong J i).obj F) :
    ((sectionsVanishingAlongMap J i' i a b w).app F s).val = F.obj.map b.op s.val :=
  rfl

/-- The identity square induces the identity of `Γ(V, U; -)`. -/
@[simp]
lemma sectionsVanishingAlongMap_id {U V : C} (i : U ⟶ V) :
    sectionsVanishingAlongMap.{w} J i i (𝟙 U) (𝟙 V) (by simp) = 𝟙 _ := by
  refine NatTrans.ext (funext fun F ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_)
  rw [coe_sectionsVanishingAlongMap_app_apply, op_id, CategoryTheory.Functor.map_id]
  simp

/-- The transformations induced by commutative squares compose. -/
@[reassoc (attr := simp)]
lemma sectionsVanishingAlongMap_comp {U'' V'' U' V' U V : C} (i'' : U'' ⟶ V'')
    (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V) (w : i' ≫ b = a ≫ i) (a' : U'' ⟶ U')
    (b' : V'' ⟶ V') (w' : i'' ≫ b' = a' ≫ i') :
    sectionsVanishingAlongMap.{w} J i' i a b w ≫ sectionsVanishingAlongMap J i'' i' a' b' w' =
      sectionsVanishingAlongMap J i'' i (a' ≫ a) (b' ≫ b)
        (by rw [reassoc_of% w', w, Category.assoc]) := by
  refine NatTrans.ext (funext fun F ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, coe_sectionsVanishingAlongMap_app_apply,
    coe_sectionsVanishingAlongMap_app_apply, coe_sectionsVanishingAlongMap_app_apply, op_comp,
    Functor.map_comp, ConcreteCategory.comp_apply]

/-- A commutative square of a site induces a morphism of the complexes
`Γ(V, U; -) ⟶ Γ(V, -) ⟶ Γ(U, -)`, given by restriction of sections. -/
@[expose, simps]
def sectionsVanishingAlongShortComplexMap {U' V' U V : C} (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U)
    (b : V' ⟶ V) (w : i' ≫ b = a ≫ i) :
    sectionsVanishingAlongShortComplex.{w} J i ⟶ sectionsVanishingAlongShortComplex J i' where
  τ₁ := sectionsVanishingAlongMap J i' i a b w
  τ₂ := (sheafSections J _).map b.op
  τ₃ := (sheafSections J _).map a.op
  comm₁₂ := rfl
  comm₂₃ := by
    dsimp only [sectionsVanishingAlongShortComplex]
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, w]

/-- The identity square induces the identity of the complex `Γ(V, U; -) ⟶ Γ(V, -) ⟶ Γ(U, -)`. -/
@[simp]
lemma sectionsVanishingAlongShortComplexMap_id {U V : C} (i : U ⟶ V) :
    sectionsVanishingAlongShortComplexMap.{w} J i i (𝟙 U) (𝟙 V) (by simp) = 𝟙 _ :=
  ShortComplex.hom_ext _ _ (sectionsVanishingAlongMap_id J i)
    ((sheafSections J _).map_id (op V)) ((sheafSections J _).map_id (op U))

/-- The morphisms of complexes induced by commutative squares compose. -/
@[reassoc (attr := simp)]
lemma sectionsVanishingAlongShortComplexMap_comp {U'' V'' U' V' U V : C} (i'' : U'' ⟶ V'')
    (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V) (w : i' ≫ b = a ≫ i) (a' : U'' ⟶ U')
    (b' : V'' ⟶ V') (w' : i'' ≫ b' = a' ≫ i') :
    sectionsVanishingAlongShortComplexMap.{w} J i' i a b w ≫
        sectionsVanishingAlongShortComplexMap J i'' i' a' b' w' =
      sectionsVanishingAlongShortComplexMap J i'' i (a' ≫ a) (b' ≫ b)
        (by rw [reassoc_of% w', w, Category.assoc]) :=
  ShortComplex.hom_ext _ _ (sectionsVanishingAlongMap_comp J i'' i' i a b w a' b' w')
    ((sheafSections J _).map_comp b.op b'.op).symm ((sheafSections J _).map_comp a.op a'.op).symm

end

end SectionsVanishingAlong

namespace FreeSheafSections

noncomputable section

variable [HasSheafify J AddCommGrpCat.{w}] {Φ : C ⥤ Sheaf J AddCommGrpCat.{w}}
  (e : FreeSheafSections Φ)

/-- Morphisms from the relative free sheaf of `i : U ⟶ V` to an abelian sheaf `F` are additively
equivalent to the sections of `F` over `V` whose restriction along `i` vanishes. -/
def relativeHomEquiv {U V : C} (i : U ⟶ V) (F : Sheaf J AddCommGrpCat.{w}) :
    (relativeCokernel Φ i ⟶ F) ≃+ (F.obj.map i.op).hom.ker where
  toFun g := ⟨e.equiv V F (cokernel.π _ ≫ g), by
    -- `AddCommGrpCat.Hom.hom` unfolds to the `ConcreteCategory.hom` coercion used in
    -- `equiv_map_comp`
    rw [AddMonoidHom.mem_ker, AddCommGrpCat.Hom.hom, ← e.equiv_map_comp,
      cokernel.condition_assoc, zero_comp, map_zero]⟩
  invFun s := cokernel.desc _ ((e.equiv V F).symm s) <| by
    apply (e.equiv U F).injective
    rw [e.equiv_map_comp, AddEquiv.apply_symm_apply, map_zero]
    exact s.property
  left_inv g := by
    refine (cancel_epi (cokernel.π _)).1 ?_
    exact (cokernel.π_desc _ _ _).trans (AddEquiv.symm_apply_apply _ _)
  right_inv s := by
    apply Subtype.ext
    simp
  map_add' g h := by
    apply Subtype.ext
    simp

@[simp]
lemma coe_relativeHomEquiv_apply {U V : C} (i : U ⟶ V) (F : Sheaf J AddCommGrpCat.{w})
    (g : relativeCokernel Φ i ⟶ F) :
    (e.relativeHomEquiv i F g : F.obj.obj (op V)) = e.equiv V F (cokernel.π _ ≫ g) :=
  (rfl)

@[simp]
lemma cokernel_π_comp_relativeHomEquiv_symm_apply {U V : C} (i : U ⟶ V)
    (F : Sheaf J AddCommGrpCat.{w}) (s : (F.obj.map i.op).hom.ker) :
    cokernel.π _ ≫ (e.relativeHomEquiv i F).symm s = (e.equiv V F).symm s :=
  cokernel.π_desc _ _ _

/-- The equivalence `relativeHomEquiv` is natural in the coefficient sheaf. -/
lemma relativeHomEquiv_naturality_right {U V : C} (i : U ⟶ V) {F G : Sheaf J AddCommGrpCat.{w}}
    (g : relativeCokernel Φ i ⟶ F) (f : F ⟶ G) :
    (e.relativeHomEquiv i G (g ≫ f) : G.obj.obj (op V)) =
      f.hom.app (op V) (e.relativeHomEquiv i F g) := by
  rw [coe_relativeHomEquiv_apply, coe_relativeHomEquiv_apply, ← Category.assoc, e.equiv_comp]

section Corepresentable

variable {U V : C} (i : U ⟶ V)

/-- The relative free sheaf `coker (Φ i)` corepresents the sections over `V` vanishing along
`i : U ⟶ V`. -/
def sectionsVanishingAlongCorepresentableBy :
    (sectionsVanishingAlong J i ⋙ forget AddCommGrpCat).CorepresentableBy
      (relativeCokernel Φ i) where
  homEquiv {F} := (e.relativeHomEquiv i F).toEquiv
  homEquiv_comp g f := Subtype.ext (e.relativeHomEquiv_naturality_right i f g)

/-- The universal property `sectionsVanishingAlongCorepresentableBy` is the equivalence
`relativeHomEquiv`. -/
lemma sectionsVanishingAlongCorepresentableBy_homEquiv_apply {F : Sheaf J AddCommGrpCat.{w}}
    (g : relativeCokernel Φ i ⟶ F) :
    (e.sectionsVanishingAlongCorepresentableBy i).homEquiv g = e.relativeHomEquiv i F g :=
  (rfl)

/-- Under the universal property of `Γ(V, U; -)`, the inclusion `Γ(V, U; -) ⟶ Γ(V, -)` is
precomposition with the projection `Φ V ⟶ coker (Φ i)`. -/
lemma sectionsVanishingAlongι_app_homEquiv {F : Sheaf J AddCommGrpCat.{w}}
    (g : relativeCokernel Φ i ⟶ F) :
    (sectionsVanishingAlongι J i).app F
        ((e.sectionsVanishingAlongCorepresentableBy i).homEquiv g) =
      e.equiv V F (cokernel.π _ ≫ g) := by
  rw [sectionsVanishingAlongCorepresentableBy_homEquiv_apply]
  exact e.coe_relativeHomEquiv_apply i F g

omit [HasSheafify J AddCommGrpCat.{w}] in
include e in
/-- If `Φ i` is a monomorphism, then sections of an injective sheaf extend along `i : U ⟶ V`, and
`0 ⟶ Γ(V, U; F) ⟶ Γ(V, F) ⟶ Γ(U, F) ⟶ 0` is exact for every injective abelian sheaf `F`. -/
theorem shortExact_sectionsVanishingAlongShortComplex [Mono (Φ.map i)]
    (F : Sheaf J AddCommGrpCat.{w}) (hF : Injective F) :
    ((sectionsVanishingAlongShortComplex J i).map ((evaluation _ _).obj F)).ShortExact where
  exact := (ShortComplex.ab_exact_iff _).2 fun s hs ↦ ⟨⟨s, AddMonoidHom.mem_ker.2 hs⟩, rfl⟩
  mono_f := (AddCommGrpCat.mono_iff_injective _).2 Subtype.val_injective
  epi_g := (AddCommGrpCat.epi_iff_surjective _).2 fun (s : F.obj.obj (op U)) ↦
    ⟨e.equiv V F (Injective.factorThru ((e.equiv U F).symm s) (Φ.map i)),
      (e.equiv_map_comp i _).symm.trans (by
        rw [Injective.comp_factorThru, AddEquiv.apply_symm_apply])⟩

end Corepresentable

section Map

variable {U' V' U V : C} (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V)
  (w : i' ≫ b = a ≫ i)

/-- Under `relativeHomEquiv`, precomposition with `TauCeti.relativeCokernelMap` is the restriction
of sections along `b`. -/
lemma coe_relativeHomEquiv_map_comp (F : Sheaf J AddCommGrpCat.{w})
    (g : relativeCokernel Φ i ⟶ F) :
    (e.relativeHomEquiv i' F (relativeCokernelMap Φ i' i a b w ≫ g) : F.obj.obj (op V')) =
      F.obj.map b.op (e.relativeHomEquiv i F g) := by
  rw [coe_relativeHomEquiv_apply, coe_relativeHomEquiv_apply,
    cokernel_π_relativeCokernelMap_assoc, e.equiv_map_comp]

/-- Under the universal property of `Γ(V, U; -)`, precomposition with `TauCeti.relativeCokernelMap`
is the transformation `sectionsVanishingAlongMap`. -/
lemma sectionsVanishingAlongCorepresentableBy_homEquiv_map_comp {F : Sheaf J AddCommGrpCat.{w}}
    (g : relativeCokernel Φ i ⟶ F) :
    (e.sectionsVanishingAlongCorepresentableBy i').homEquiv
        (relativeCokernelMap Φ i' i a b w ≫ g) =
      (sectionsVanishingAlongMap J i' i a b w).app F
        ((e.sectionsVanishingAlongCorepresentableBy i).homEquiv g) := by
  rw [sectionsVanishingAlongCorepresentableBy_homEquiv_apply,
    sectionsVanishingAlongCorepresentableBy_homEquiv_apply]
  -- the group `Γ(V, U; F)` is the kernel in `relativeHomEquiv` by `sectionsVanishingAlong_obj`
  exact Subtype.ext ((e.coe_relativeHomEquiv_map_comp i' i a b w F g).trans
    (coe_sectionsVanishingAlongMap_app_apply J i' i a b w F _).symm)

include e in
/-- The map of relative free sheaves induced by a commutative square is an isomorphism if and only
if, for every abelian sheaf `F`, restriction along `b` is a bijection from the sections over `V`
vanishing along `i` to the sections over `V'` vanishing along `i'`. -/
theorem isIso_relativeCokernelMap_iff :
    IsIso (relativeCokernelMap Φ i' i a b w) ↔
      ∀ (F : Sheaf J AddCommGrpCat.{w}) (s : F.obj.obj (op V')),
        s ∈ (F.obj.map i'.op).hom.ker →
          ∃! t : F.obj.obj (op V), t ∈ (F.obj.map i.op).hom.ker ∧ F.obj.map b.op t = s :=
  isIso_iff_existsUnique_of_homEquiv _ (fun F ↦ F.obj.map b.op)
    (fun F ↦ (e.relativeHomEquiv i F).toEquiv) (fun F ↦ (e.relativeHomEquiv i' F).toEquiv)
    (e.coe_relativeHomEquiv_map_comp i' i a b w)

end Map

section Ext

variable [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] (F : Sheaf J AddCommGrpCat.{w}) {U V : C}
  (i : U ⟶ V)

/-- Degree-zero relative cohomology is the group of sections over `V` whose restriction along `i`
vanishes. -/
def relativeExtZeroEquiv : RelativeExt.{w'} Φ i F 0 ≃+ (F.obj.map i.op).hom.ker :=
  Ext.addEquiv₀.trans (e.relativeHomEquiv i F)

@[simp]
lemma coe_relativeExtZeroEquiv_apply (x : RelativeExt.{w'} Φ i F 0) :
    (e.relativeExtZeroEquiv F i x : F.obj.obj (op V)) =
      e.equiv V F (cokernel.π _ ≫ Ext.addEquiv₀ x) :=
  (rfl)

/-- The degree-zero class of a section `s` over `V` whose restriction along `i` vanishes is the
`Ext` class of the morphism `coker (Φ i) ⟶ F` that corresponds to `s`. -/
lemma relativeExtZeroEquiv_symm_apply (s : (F.obj.map i.op).hom.ker) :
    (e.relativeExtZeroEquiv F i).symm s =
      (Ext.mk₀ ((e.relativeHomEquiv i F).symm s) : RelativeExt.{w'} Φ i F 0) :=
  (AddEquiv.symm_trans_apply _ _ s).trans (Ext.addEquiv₀_symm_apply _)

/-- The equivalence `relativeExtZeroEquiv` is natural in the coefficient sheaf. -/
lemma coe_relativeExtZeroEquiv_naturality_right {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G)
    (x : RelativeExt.{w'} Φ i F 0) :
    (e.relativeExtZeroEquiv G i (x.comp (Ext.mk₀ f) (add_zero 0)) : G.obj.obj (op V)) =
      f.hom.app (op V) (e.relativeExtZeroEquiv F i x) := by
  rw [coe_relativeExtZeroEquiv_apply, coe_relativeExtZeroEquiv_apply, ext_addEquiv₀_comp_mk₀,
    ← Category.assoc, e.equiv_comp]

/-- Under `relativeExtZeroEquiv` and the identification of `Ext⁰(Φ V, F)` with sections, the map
`TauCeti.RelativeExt.toExt` is the inclusion of the sections restricting to zero. -/
lemma equiv_addEquiv₀_toExt (x : RelativeExt.{w'} Φ i F 0) :
    e.equiv V F (Ext.addEquiv₀ (RelativeExt.toExt Φ F i 0 x)) = e.relativeExtZeroEquiv F i x := by
  rw [RelativeExt.toExt_apply, ext_addEquiv₀_mk₀_comp, coe_relativeExtZeroEquiv_apply]

/-- Under `relativeExtZeroEquiv`, the map induced by a commutative square is the restriction of
sections along `b`. -/
lemma coe_relativeExtZeroEquiv_map {U' V' : C} (i' : U' ⟶ V') (a : U' ⟶ U) (b : V' ⟶ V)
    (w : i' ≫ b = a ≫ i) (x : RelativeExt.{w'} Φ i F 0) :
    (e.relativeExtZeroEquiv F i' (RelativeExt.map Φ F i i' a b w 0 x) : F.obj.obj (op V')) =
      F.obj.map b.op (e.relativeExtZeroEquiv F i x) := by
  rw [coe_relativeExtZeroEquiv_apply, coe_relativeExtZeroEquiv_apply, RelativeExt.map_apply,
    ext_addEquiv₀_mk₀_comp, cokernel_π_relativeCokernelMap_assoc, e.equiv_map_comp]

include e in
/-- If restriction of sections along `i` is surjective and `Ext¹(Φ V, F)` vanishes, then so does the
relative cohomology `Ext¹(coker (Φ i), F)`. -/
theorem subsingleton_relativeExt_one [Mono (Φ.map i)]
    (hF : Function.Surjective (F.obj.map i.op)) (hV : Subsingleton (Ext.{w'} (Φ.obj V) F 1)) :
    Subsingleton (RelativeExt.{w'} Φ i F 1) :=
  RelativeExt.subsingleton_of_surjective Φ F i (add_zero 1) (e.surjective_precomp_zero F i hF) hV

end Ext

end

end FreeSheafSections

end CategoryTheory

end TauCeti
