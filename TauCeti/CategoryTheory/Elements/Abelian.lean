/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact left Kan extension along the projection from a category of elements

For a set-valued functor `X : C ⥤ Type w`, let `π := Functor.Elements.π X : X.Elements ⥤ C` be the
projection from its category of elements. Restriction of abelian-group-valued functors along `π`
admits an exact left adjoint `CategoryTheory.Functor.elementsLeftKan X`, sending
`M : X.Elements ⥤ AddCommGrpCat.{w}` to the functor `c ↦ ⨁ x : X.obj c, M.obj (c, x)`.

We establish:
* `CategoryTheory.Functor.elementsLeftKan`: the left Kan extension functor, together with its
  summand inclusions `elementsLeftKan.ι`, universal property `elementsLeftKan.desc`, extensionality
  `elementsLeftKan.hom_ext`, and objectwise direct-sum identification
  `elementsLeftKan.objIsoDirectSum`.
* `CategoryTheory.Functor.elementsLeftKanAdjunction`: the adjunction
  `elementsLeftKan X ⊣ (whiskeringLeft _ _ _).obj (Elements.π X)`, together with `[simp]` formulas
  for its unit and counit.
* Exactness instances: `(elementsLeftKan X).Additive`,
  `PreservesFiniteColimits (elementsLeftKan X)`, and `PreservesFiniteLimits (elementsLeftKan X)`.
-/

public section

open CategoryTheory Abelian Limits

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (X : C ⥤ Type w)

open Classical in
/-- Auxiliary morphism on direct sums induced by `f : c ⟶ c'` for `elementsLeftKan`. -/
private noncomputable def elementsLeftKanObjMap (M : X.Elements ⥤ AddCommGrpCat.{w}) {c c' : C}
    (f : c ⟶ c') :
    AddCommGrpCat.of (DirectSum (X.obj c) fun x : X.obj c ↦ M.obj (X.elementsMk c x)) ⟶
      AddCommGrpCat.of (DirectSum (X.obj c') fun y : X.obj c' ↦ M.obj (X.elementsMk c' y)) :=
  AddCommGrpCat.ofHom <| DirectSum.toAddMonoid fun x ↦
    (DirectSum.of (fun y : X.obj c' ↦ M.obj (X.elementsMk c' y)) (X.map f x)).comp
      (M.map ⟨f, rfl⟩).hom

open Classical in
private lemma directSum_of_map_eq {M : X.Elements ⥤ AddCommGrpCat.{w}} {c c' : C}
    {x : X.obj c} {y y' : X.obj c'} (f : c ⟶ c') (hy : X.map f x = y) (heq : y = y')
    (m : M.obj (X.elementsMk c x)) :
    DirectSum.of (fun z : X.obj c' ↦ M.obj (X.elementsMk c' z)) y (M.map ⟨f, hy⟩ m) =
      DirectSum.of (fun z : X.obj c' ↦ M.obj (X.elementsMk c' z)) y'
        (M.map ⟨f, hy.trans heq⟩ m) := by
  subst heq
  rfl

open Classical in
private lemma elementsLeftKanObjMap_id (M : X.Elements ⥤ AddCommGrpCat.{w}) (c : C) :
    elementsLeftKanObjMap X M (𝟙 c) = 𝟙 _ := by
  apply AddCommGrpCat.hom_ext
  apply DirectSum.addHom_ext
  intro x m
  simp only [elementsLeftKanObjMap, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
    DirectSum.toAddMonoid_of, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
  rw [directSum_of_map_eq X (𝟙 c) rfl (X.map_id_apply c x) m]
  exact congrArg (DirectSum.of (fun z : X.obj c ↦ M.obj (X.elementsMk c z)) x)
    (ConcreteCategory.congr_hom (M.map_id (X.elementsMk c x)) m)

open Classical in
private lemma elementsLeftKanObjMap_comp (M : X.Elements ⥤ AddCommGrpCat.{w}) {c₁ c₂ c₃ : C}
    (f : c₁ ⟶ c₂) (g : c₂ ⟶ c₃) :
    elementsLeftKanObjMap X M (f ≫ g) =
      elementsLeftKanObjMap X M f ≫ elementsLeftKanObjMap X M g := by
  apply AddCommGrpCat.hom_ext
  apply DirectSum.addHom_ext
  intro x m
  simp only [elementsLeftKanObjMap, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom,
    AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
  let u : X.elementsMk c₁ x ⟶ X.elementsMk c₂ (X.map f x) := ⟨f, rfl⟩
  let v : X.elementsMk c₂ (X.map f x) ⟶ X.elementsMk c₃ (X.map g (X.map f x)) := ⟨g, rfl⟩
  rw [directSum_of_map_eq X (f ≫ g) rfl (X.map_comp_apply f g x) m]
  exact congrArg
    (DirectSum.of (fun z : X.obj c₃ ↦ M.obj (X.elementsMk c₃ z)) (X.map g (X.map f x)))
    (ConcreteCategory.congr_hom (M.map_comp u v) m)

open Classical in
/-- The exact left adjoint to restriction along `Functor.Elements.π X : X.Elements ⥤ C` on
abelian-group-valued functors: it sends `M` to `c ↦ ⨁ x : X.obj c, M.obj (c, x)`. -/
noncomputable def elementsLeftKan :
    (X.Elements ⥤ AddCommGrpCat.{w}) ⥤ (C ⥤ AddCommGrpCat.{w}) where
  obj M :=
    { obj c := AddCommGrpCat.of (DirectSum (X.obj c) fun x : X.obj c ↦ M.obj (X.elementsMk c x))
      map f := elementsLeftKanObjMap X M f
      map_id := elementsLeftKanObjMap_id X M
      map_comp := elementsLeftKanObjMap_comp X M }
  map {M N} α :=
    { app c := AddCommGrpCat.ofHom (DirectSum.map fun x : X.obj c ↦ (α.app (X.elementsMk c x)).hom)
      naturality {c c'} f := by
        apply AddCommGrpCat.hom_ext
        apply DirectSum.addHom_ext
        intro x m
        simp only [elementsLeftKanObjMap, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom,
          AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, DirectSum.map_of]
        let u : X.elementsMk c x ⟶ X.elementsMk c' (X.map f x) := ⟨f, rfl⟩
        exact congrArg (DirectSum.of (fun y : X.obj c' ↦ N.obj (X.elementsMk c' y)) (X.map f x))
          (NatTrans.naturality_apply α u m) }
  map_id M := by
    refine NatTrans.ext (funext fun c ↦ AddCommGrpCat.hom_ext ?_)
    exact DirectSum.map_id
  map_comp α β := by
    refine NatTrans.ext (funext fun c ↦ AddCommGrpCat.hom_ext ?_)
    exact DirectSum.addHom_ext fun x m ↦ by simp [DirectSum.map_of]

open Classical in
/-- Inclusion of the `x`-th summand into `((elementsLeftKan X).obj M).obj c`. -/
noncomputable def elementsLeftKan.ι (M : X.Elements ⥤ AddCommGrpCat.{w}) (c : C) (x : X.obj c) :
    M.obj (X.elementsMk c x) ⟶ ((elementsLeftKan X).obj M).obj c :=
  AddCommGrpCat.ofHom (DirectSum.of (fun z : X.obj c ↦ M.obj (X.elementsMk c z)) x)

open Classical in
/-- Objectwise identification of `((elementsLeftKan X).obj M).obj c` with the direct sum over
`X.obj c`. -/
noncomputable def elementsLeftKan.objIsoDirectSum (M : X.Elements ⥤ AddCommGrpCat.{w}) (c : C) :
    ((elementsLeftKan X).obj M).obj c ≅
      AddCommGrpCat.of (DirectSum (X.obj c) fun x : X.obj c ↦ M.obj (X.elementsMk c x)) :=
  Iso.refl _

open Classical in
/-- Compatibility of `elementsLeftKan.objIsoDirectSum` with the summand inclusion
`elementsLeftKan.ι`. -/
@[reassoc (attr := simp)]
lemma elementsLeftKan.ι_comp_objIsoDirectSum_hom (M : X.Elements ⥤ AddCommGrpCat.{w}) (c : C)
    (x : X.obj c) :
    elementsLeftKan.ι X M c x ≫ (elementsLeftKan.objIsoDirectSum X M c).hom =
      AddCommGrpCat.ofHom (DirectSum.of (fun z : X.obj c ↦ M.obj (X.elementsMk c z)) x) :=
  Category.comp_id _

/-- Extensionality for morphisms out of `((elementsLeftKan X).obj M).obj c`. -/
lemma elementsLeftKan.hom_ext {M : X.Elements ⥤ AddCommGrpCat.{w}} {A : AddCommGrpCat.{w}} {c : C}
    {f g : ((elementsLeftKan X).obj M).obj c ⟶ A}
    (h : ∀ x : X.obj c, elementsLeftKan.ι X M c x ≫ f = elementsLeftKan.ι X M c x ≫ g) :
    f = g := by
  classical
  apply AddCommGrpCat.hom_ext
  apply DirectSum.addHom_ext
  intro x m
  exact ConcreteCategory.congr_hom (h x) m

open Classical in
/-- Action of `((elementsLeftKan X).obj M).map f` on the summand inclusion `elementsLeftKan.ι`. -/
@[reassoc]
lemma elementsLeftKan.ι_comp_map (M : X.Elements ⥤ AddCommGrpCat.{w}) {c c' : C}
    (f : c ⟶ c') (x : X.obj c) (y : X.obj c') (h : X.map f x = y) :
    elementsLeftKan.ι X M c x ≫ ((elementsLeftKan X).obj M).map f =
      M.map ⟨f, h⟩ ≫ elementsLeftKan.ι X M c' y := by
  subst h
  dsimp only [elementsLeftKan, elementsLeftKanObjMap, elementsLeftKan.ι]
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ ?_)
  simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
    DirectSum.toAddMonoid_of]

open Classical in
/-- Action of `((elementsLeftKan X).obj M).map f` on `elementsLeftKan.ι X M c x`. -/
@[reassoc (attr := simp)]
lemma elementsLeftKan.ι_comp_map_apply (M : X.Elements ⥤ AddCommGrpCat.{w}) {c c' : C}
    (f : c ⟶ c') (x : X.obj c) :
    elementsLeftKan.ι X M c x ≫ ((elementsLeftKan X).obj M).map f =
      M.map (⟨f, rfl⟩ : X.elementsMk c x ⟶ X.elementsMk c' (X.map f x)) ≫
        elementsLeftKan.ι X M c' (X.map f x) :=
  elementsLeftKan.ι_comp_map X M f x (X.map f x) rfl

open Classical in
/-- Action of `((elementsLeftKan X).map α).app c` on the summand inclusion `elementsLeftKan.ι`. -/
@[reassoc (attr := simp)]
lemma elementsLeftKan.ι_comp_map_app {M N : X.Elements ⥤ AddCommGrpCat.{w}} (α : M ⟶ N)
    (c : C) (x : X.obj c) :
    elementsLeftKan.ι X M c x ≫ ((elementsLeftKan X).map α).app c =
      α.app (X.elementsMk c x) ≫ elementsLeftKan.ι X N c x := by
  dsimp only [elementsLeftKan, elementsLeftKan.ι]
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ ?_)
  simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
    DirectSum.map_of]

open Classical in
/-- Universal morphism out of `((elementsLeftKan X).obj M).obj c` given by a family of morphisms on
summands. -/
noncomputable def elementsLeftKan.desc {M : X.Elements ⥤ AddCommGrpCat.{w}} {A : AddCommGrpCat.{w}}
    {c : C} (φ : ∀ x : X.obj c, M.obj (X.elementsMk c x) ⟶ A) :
    ((elementsLeftKan X).obj M).obj c ⟶ A :=
  AddCommGrpCat.ofHom (DirectSum.toAddMonoid fun x ↦ (φ x).hom)

open Classical in
@[reassoc (attr := simp)]
lemma elementsLeftKan.ι_comp_desc {M : X.Elements ⥤ AddCommGrpCat.{w}} {A : AddCommGrpCat.{w}}
    {c : C} (φ : ∀ x : X.obj c, M.obj (X.elementsMk c x) ⟶ A) (x : X.obj c) :
    elementsLeftKan.ι X M c x ≫ elementsLeftKan.desc X φ = φ x := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ ?_)
  simp only [elementsLeftKan, elementsLeftKan.ι, elementsLeftKan.desc, AddCommGrpCat.hom_comp,
    AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]

/-- `elementsLeftKan X` is left adjoint to restriction along `Functor.Elements.π X`. -/
noncomputable def elementsLeftKanAdjunction :
    elementsLeftKan X ⊣ (whiskeringLeft X.Elements C AddCommGrpCat.{w}).obj (Elements.π X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv M G :=
        { toFun α :=
            { app a := elementsLeftKan.ι X M a.obj a.val ≫ α.app a.obj
              naturality a b f := by
                rcases f with ⟨f, hf⟩
                rw [← Category.assoc, ← elementsLeftKan.ι_comp_map X M f a.val b.val hf,
                  Category.assoc, α.naturality f]
                simp only [whiskeringLeft_obj_obj, Functor.comp_map, Elements.π_map,
                  Category.assoc] }
          invFun β :=
            { app c := elementsLeftKan.desc X fun x ↦ β.app (X.elementsMk c x)
              naturality c c' f := elementsLeftKan.hom_ext X fun x ↦ by
                simp }
          left_inv α := NatTrans.ext (funext fun c ↦ elementsLeftKan.hom_ext X fun x ↦ by simp)
          right_inv β := NatTrans.ext (funext fun a ↦ by simp) }
      homEquiv_naturality_left_symm α β :=
        NatTrans.ext (funext fun c ↦ elementsLeftKan.hom_ext X fun x ↦ by simp)
      homEquiv_naturality_right α γ := NatTrans.ext (funext fun a ↦ by simp) }

/-- The component of the unit of `elementsLeftKanAdjunction X` at `a : X.Elements` is the summand
inclusion `elementsLeftKan.ι`. -/
@[simp]
lemma elementsLeftKanAdjunction_unit_app_app (M : X.Elements ⥤ AddCommGrpCat.{w})
    (a : X.Elements) :
    ((elementsLeftKanAdjunction X).unit.app M).app a = elementsLeftKan.ι X M a.obj a.val := by
  simp [elementsLeftKanAdjunction, Adjunction.mkOfHomEquiv_unit_app]

/-- The component of the counit of `elementsLeftKanAdjunction X` at `c : C` is the descent of the
identity morphisms on all fibers over `c`. -/
@[simp]
lemma elementsLeftKanAdjunction_counit_app_app (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    ((elementsLeftKanAdjunction X).counit.app G).app c =
      elementsLeftKan.desc X (M := Elements.π X ⋙ G) fun _ ↦ 𝟙 (G.obj c) := by
  simp [elementsLeftKanAdjunction, Adjunction.mkOfHomEquiv_counit_app]

instance : (elementsLeftKan X).Additive where
  map_add {M N} α β := by
    refine NatTrans.ext (funext fun c ↦ elementsLeftKan.hom_ext X fun x ↦ ?_)
    simp [Preadditive.comp_add, Preadditive.add_comp]

noncomputable instance : PreservesFiniteColimits (elementsLeftKan X) := by
  have : (elementsLeftKan X).IsLeftAdjoint := (elementsLeftKanAdjunction X).isLeftAdjoint
  infer_instance

open Classical in
noncomputable instance : PreservesFiniteLimits (elementsLeftKan X) := by
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (elementsLeftKan X)).mpr
    fun S hS ↦ ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
      (elementsLeftKan X)).mp inferInstance S hS).left, ?_⟩
  have : Mono S.f := hS.mono_f
  have hmono : ∀ c : C, Mono (((elementsLeftKan X).map S.f).app c) := fun c ↦ by
    rw [AddCommGrpCat.mono_iff_injective]
    exact (DirectSum.map_injective (fun x ↦ (S.f.app (X.elementsMk c x)).hom)).mpr fun x ↦
      (AddCommGrpCat.mono_iff_injective (S.f.app (X.elementsMk c x))).mp inferInstance
  exact NatTrans.mono_of_mono_app _

end CategoryTheory.Functor
