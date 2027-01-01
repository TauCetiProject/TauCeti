/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.Continuous
import TauCeti.CategoryTheory.Adjunction.Linear
import TauCeti.CategoryTheory.Adjunction.Mates
import TauCeti.CategoryTheory.Adjunction.Representable
import TauCeti.CategoryTheory.Adjunction.Unique

/-!
# Functoriality, exactness, and existence of sheaf pullback

This file develops basic properties of Mathlib's `CategoryTheory.Functor.sheafPullback`:

* **Sheafified left Kan extensions**: `sheafifiedLeftKanExtensionHomEquiv` combines the two
  universal properties and is natural in the receiving sheaf.
* **Colimits, additivity and linearity**: `isLeftAdjoint_sheafPullback`, `sheafPullback_additive`
  and `sheafPullback_linear`.
* **Functoriality**: mate transport yields `sheafPullbackId`, `sheafPullbackComp`,
  `sheafPullbackIso`, `sheafPullbackId'`, `sheafPullbackComp'`, and the coherence laws
  `sheafPullback_id_comp`, `sheafPullback_comp_id`, and `sheafPullback_assoc`, with
  `sheafPullbackComp'_assoc`, `sheafPullbackComp'_eq_isoWhiskerLeft_sheafPullbackId'` and
  `sheafPullbackComp'_eq_isoWhiskerRight_sheafPullbackId'` for arbitrary composites;
  `sheafPullbackId'_hom_app_constantSheaf` identifies `sheafPullbackId'` on a constant sheaf with
  the constant-sheaf comparison `sheafPullbackConstantSheafHom`, and
  `sheafPullbackComp'_hom_app_constantSheaf` shows that these comparisons are compatible with
  `sheafPullbackComp'`;
  `sheafAdjunctionContinuous_comp_unit_app` writes the unit of the adjunction for a composite
  through `sheafPullbackComp`.
* **Representables**: for a continuous functor `u : C ⥤ D` between subcanonical sites whose
  sheaf pushforward `u.sheafPushforwardContinuous (Type v) J K` admits a left adjoint
  (so `u.sheafPullback (Type v) J K` exists), `yonedaCompSheafPullbackIso` identifies
  `J.yoneda ⋙ u.sheafPullback (Type v) J K` with `u ⋙ K.yoneda`.
* **Adjoint continuous functors**: an adjunction `adj : F ⊣ G` between continuous functors yields
  `CategoryTheory.Adjunction.sheafPullbackIso : G.sheafPullback A K J ≅
  F.sheafPushforwardContinuous A J K`, which on representable sheaves of sets reduces to
  `adj.compYonedaIso.symm` (`sheafPullbackIso_symm_trans_yonedaCompSheafPullbackIso_eq`) and
  pointwise to `adj.homEquiv`. It is compatible with the comparisons for identities and composites
  of functors (`sheafPullbackId'_hom_eq`, `sheafPullbackComp'_inv_comp_sheafPullbackIso_hom`).
* **Existence via essentially small subsites**: `u.sheafPushforwardContinuous A J K` is a right
  adjoint when `C` is `w`-essentially small, `D` is `w`-locally small, `A` has `w`-small colimits,
  and `(D, K)` has weak sheafification, and existence descends along continuous functors whose
  sheaf pushforward is an equivalence.
-/

public section

universe w v

namespace CategoryTheory

open Limits Opposite

namespace Functor

noncomputable section

section Exactness

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  (u : C ⥤ D) [u.IsContinuous J K]
  {A : Type*} [Category* A] [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]

/-- The pullback of sheaves along a continuous functor is a left adjoint (in particular it
preserves colimits of any size and finite colimits). -/
instance isLeftAdjoint_sheafPullback : (u.sheafPullback A J K).IsLeftAdjoint :=
  (u.sheafAdjunctionContinuous A J K).isLeftAdjoint

/-- The pullback of sheaves along a continuous functor into a preadditive category is additive. -/
instance sheafPullback_additive [Preadditive A] : (u.sheafPullback A J K).Additive :=
  (u.sheafAdjunctionContinuous A J K).left_adjoint_additive

/-- The pullback of sheaves along a continuous functor into a linear category is linear. -/
instance sheafPullback_linear (R : Type*) [Semiring R] [Preadditive A]
    [CategoryTheory.Linear R A] : (u.sheafPullback A J K).Linear R :=
  (u.sheafAdjunctionContinuous A J K).left_adjoint_linear R

end Exactness

section SheafifiedLeftKanExtension

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [F.IsContinuous J K] [HasWeakSheafify K A]
variable (P : Sheaf J A) (G : Dᵒᵖ ⥤ A) (η : P.obj ⟶ F.op ⋙ G)
variable [G.IsLeftKanExtension η]

/-- The combined universal property of left Kan extension and sheafification. -/
def sheafifiedLeftKanExtensionHomEquiv (Q : Sheaf K A) :
    ((presheafToSheaf K A).obj G ⟶ Q) ≃ (P ⟶ (F.sheafPushforwardContinuous A J K).obj Q) :=
  ((sheafificationAdjunction K A).homEquiv G Q).trans <|
    (G.homEquivOfIsLeftKanExtension η Q.obj).trans
      (Sheaf.homEquiv (X := P) (Y := (F.sheafPushforwardContinuous A J K).obj Q)).symm

/-- On the underlying presheaves the equivalence restricts along the two units. -/
@[simp]
theorem sheafifiedLeftKanExtensionHomEquiv_apply_hom {Q : Sheaf K A}
    (f : (presheafToSheaf K A).obj G ⟶ Q) :
    (F.sheafifiedLeftKanExtensionHomEquiv J K P G η Q f).hom =
      η ≫ whiskerLeft F.op (toSheafify K G ≫ f.hom) := by
  unfold sheafifiedLeftKanExtensionHomEquiv
  rfl

/-- The combined universal property is natural in the receiving sheaf. -/
@[reassoc]
theorem sheafifiedLeftKanExtensionHomEquiv_naturality {Q Q' : Sheaf K A}
    (f : (presheafToSheaf K A).obj G ⟶ Q) (g : Q ⟶ Q') :
    F.sheafifiedLeftKanExtensionHomEquiv J K P G η Q' (f ≫ g) =
      F.sheafifiedLeftKanExtensionHomEquiv J K P G η Q f ≫
        (F.sheafPushforwardContinuous A J K).map g := by
  ext : 1
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    sheafifiedLeftKanExtensionHomEquiv_apply_hom]
  apply NatTrans.ext
  funext X
  -- Evaluate the two composites of presheaf maps at the same source object.
  change η.app X ≫ ((toSheafify K G).app (F.op.obj X) ≫
      (f.hom.app (F.op.obj X) ≫ g.hom.app (F.op.obj X))) =
    (η.app X ≫ (toSheafify K G).app (F.op.obj X) ≫ f.hom.app (F.op.obj X)) ≫
      ((F.sheafPushforwardContinuous A J K).map g).hom.app X
  have hg := Functor.sheafPushforwardContinuous_map_hom_app F A J K g X
  let e := η.app X ≫ (toSheafify K G).app (F.op.obj X) ≫ f.hom.app (F.op.obj X)
  calc
    _ = e ≫ g.hom.app (F.op.obj X) := by simp only [e, Category.assoc]
    _ = _ := congrArg (e ≫ ·) hg.symm

end SheafifiedLeftKanExtension

section Functoriality

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*} [Category* E]

section Id

variable (A : Type*) [Category* A] (J : GrothendieckTopology C)

instance isRightAdjoint_sheafPushforwardContinuous_id :
    ((𝟭 C).sheafPushforwardContinuous A J J).IsRightAdjoint :=
  isRightAdjoint_of_iso (sheafPushforwardContinuousId A J).symm

/-- The sheaf pullback along the identity functor identifies with the identity functor. -/
def sheafPullbackId : (𝟭 C).sheafPullback A J J ≅ 𝟭 (Sheaf J A) :=
  ((𝟭 C).sheafAdjunctionContinuous A J J).leftAdjointIdIso (sheafPushforwardContinuousId A J)

@[simp]
lemma conjugateEquiv_sheafPullbackId_hom :
    conjugateEquiv .id ((𝟭 C).sheafAdjunctionContinuous A J J) (sheafPullbackId A J).hom =
      (sheafPushforwardContinuousId A J).inv := by
  simp [sheafPullbackId]

end Id

section Iso

variable {u u' : C ⥤ D} (e : u ≅ u') (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [hu : u.IsContinuous J K] [u'.IsContinuous J K]
  [hRadj : (u.sheafPushforwardContinuous A J K).IsRightAdjoint]

include e hu hRadj in
/-- Existence of the sheaf pullback is invariant under natural isomorphism of continuous
functors. -/
lemma isRightAdjoint_sheafPushforwardContinuous_of_iso :
    (u'.sheafPushforwardContinuous A J K).IsRightAdjoint :=
  isRightAdjoint_of_iso (sheafPushforwardContinuousIso e A J K)

variable [(u'.sheafPushforwardContinuous A J K).IsRightAdjoint]

include e in
/-- Naturally isomorphic continuous functors induce naturally isomorphic sheaf pullbacks. -/
def sheafPullbackIso : u.sheafPullback A J K ≅ u'.sheafPullback A J K :=
  (conjugateIsoEquiv (u'.sheafAdjunctionContinuous A J K)
    (u.sheafAdjunctionContinuous A J K)).symm (sheafPushforwardContinuousIso e.symm A J K)

@[simp]
lemma conjugateEquiv_sheafPullbackIso_hom :
    conjugateEquiv (u'.sheafAdjunctionContinuous A J K) (u.sheafAdjunctionContinuous A J K)
      (sheafPullbackIso e A J K).hom = (sheafPushforwardContinuousIso e.symm A J K).hom := by
  simp [sheafPullbackIso]

@[simp]
lemma conjugateEquiv_sheafPullbackIso_inv :
    conjugateEquiv (u.sheafAdjunctionContinuous A J K) (u'.sheafAdjunctionContinuous A J K)
      (sheafPullbackIso e A J K).inv = (sheafPushforwardContinuousIso e.symm A J K).inv := by
  simp [sheafPullbackIso]

end Iso

section Id'

variable {u₀ : C ⥤ C} (e : u₀ ≅ 𝟭 C) (A : Type*) [Category* A] (J : GrothendieckTopology C)
  [u₀.IsContinuous J J] [(u₀.sheafPushforwardContinuous A J J).IsRightAdjoint]

include e in
/-- If a continuous endofunctor is naturally isomorphic to the identity, so is its sheaf
pullback. -/
def sheafPullbackId' : u₀.sheafPullback A J J ≅ 𝟭 (Sheaf J A) :=
  (u₀.sheafAdjunctionContinuous A J J).leftAdjointIdIso (sheafPushforwardContinuousId' e A J)

@[simp]
lemma conjugateEquiv_sheafPullbackId'_hom :
    conjugateEquiv .id (u₀.sheafAdjunctionContinuous A J J) (sheafPullbackId' e A J).hom =
      (sheafPushforwardContinuousId' e A J).inv := by
  simp [sheafPullbackId']

/-- On a constant sheaf, the isomorphism `u₀^* ≅ 𝟭` induced by `e : u₀ ≅ 𝟭 C` is the comparison
`sheafPullbackConstantSheafHom` of the pullback of a constant sheaf with the constant sheaf. -/
lemma sheafPullbackId'_hom_app_constantSheaf [HasWeakSheafify J A] (X : A) :
    (sheafPullbackId' e A J).hom.app ((presheafToSheaf J A).obj ((Functor.const Cᵒᵖ).obj X)) =
      u₀.sheafPullbackConstantSheafHom A J J X := by
  let adj := (sheafificationAdjunction J A).comp (u₀.sheafAdjunctionContinuous A J J)
  apply (adj.homEquiv _ _).injective
  rw [← Category.comp_id (u₀.sheafPullbackConstantSheafHom A J J X),
    homEquiv_sheafPullbackConstantSheafHom_comp, Adjunction.comp_homEquiv]
  dsimp only [Equiv.trans_apply]
  rw [sheafPullbackId', Adjunction.leftAdjointIdIso_hom_app, ← Adjunction.homEquiv_counit]
  -- The adjunction is stated for `𝟭.obj`, which `rw` does not match syntactically.
  erw [Equiv.apply_symm_apply]
  ext U
  simp only [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app, NatTrans.comp_app,
    whiskerLeft_app]
  -- The target is type-correct only after unfolding the `(𝟭 (Sheaf J A)).obj` objects coming from
  -- the adjunction, so plain `rw [Category.comp_id]` cannot match `_ ≫ 𝟙 _` here.
  erw [Functor.map_id, NatTrans.id_app, Category.comp_id]
  -- Restriction along `e` fixes the image of `X` in the constant sheaf.
  exact (congrArg ((toSheafify J ((Functor.const Cᵒᵖ).obj X)).app U ≫ ·)
    (sheafPushforwardContinuousId'_inv_app_hom_app e A J _ U)).trans
      (toSheafify_app_const_comp_map J X (e.hom.app U.unop).op)

end Id'

section AdjointPresheafMap

variable (A : Type*) [Category* A] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (p : C ⥤ D) [p.IsContinuous J K] [(p.sheafPushforwardContinuous A J K).IsRightAdjoint]

/-- The underlying presheaf map of an adjoint morphism of sheaves, with pushforward written as
precomposition by `p.op`. -/
def adjointPresheafMap {F : Sheaf J A} {G : Sheaf K A}
    (φ : (p.sheafPullback A J K).obj F ⟶ G) : F.obj ⟶ p.op ⋙ G.obj :=
  ((p.sheafAdjunctionContinuous A J K).homEquiv _ _ φ).hom

/-- The adjoint presheaf map is the underlying morphism of the adjunction's transpose. -/
lemma adjointPresheafMap_def {F : Sheaf J A} {G : Sheaf K A}
    (φ : (p.sheafPullback A J K).obj F ⟶ G) :
    adjointPresheafMap A p φ = ((p.sheafAdjunctionContinuous A J K).homEquiv _ _ φ).hom :=
  (rfl)

/-- Taking the underlying presheaf map after transposing back recovers the given morphism. -/
@[simp]
lemma adjointPresheafMap_homEquiv_symm {F : Sheaf J A} {G : Sheaf K A}
    (ψ : F ⟶ (p.sheafPushforwardContinuous A J K).obj G) :
    adjointPresheafMap A p (((p.sheafAdjunctionContinuous A J K).homEquiv F G).symm ψ) = ψ.hom := by
  rw [adjointPresheafMap_def, Equiv.apply_symm_apply]

/-- The adjoint presheaf map of the identity on a pullback is the underlying unit. -/
@[simp]
lemma adjointPresheafMap_id (F : Sheaf J A) :
    adjointPresheafMap A p (𝟙 ((p.sheafPullback A J K).obj F)) =
      ((p.sheafAdjunctionContinuous A J K).unit.app F).hom := by
  rw [adjointPresheafMap_def, Adjunction.homEquiv_id]

/-- The adjoint map on sections applies the adjunction unit followed by the coefficient map. -/
@[reassoc]
lemma adjointPresheafMap_app {F : Sheaf J A} {G : Sheaf K A}
    (φ : (p.sheafPullback A J K).obj F ⟶ G) (W : Cᵒᵖ) :
    (adjointPresheafMap A p φ).app W =
      ((p.sheafAdjunctionContinuous A J K).unit.app F).hom.app W ≫ φ.hom.app (p.op.obj W) := by
  unfold adjointPresheafMap
  rw [Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  exact congrArg (((p.sheafAdjunctionContinuous A J K).unit.app F).hom.app W ≫ ·)
    (sheafPushforwardContinuous_map_hom_app p A J K φ W)

/-- The adjoint presheaf maps commute with a square of coefficient morphisms. -/
@[reassoc]
lemma adjointPresheafMap_naturality {F F' : Sheaf J A} {G G' : Sheaf K A}
    {φ : (p.sheafPullback A J K).obj F ⟶ G} {ψ : (p.sheafPullback A J K).obj F' ⟶ G'}
    {f : F ⟶ F'} {g : G ⟶ G'} (h : (p.sheafPullback A J K).map f ≫ ψ = φ ≫ g) :
    f.hom ≫ adjointPresheafMap A p ψ = adjointPresheafMap A p φ ≫ whiskerLeft p.op g.hom :=
  congrArg (·.hom) ((p.sheafAdjunctionContinuous A J K).homEquiv_naturality_left_square f ψ φ g h)

private lemma mate_sheafPullbackId' {F G : Sheaf J A} (f : F ⟶ G) :
    ((𝟭 C).sheafAdjunctionContinuous A J J).homEquiv F G
      ((sheafPullbackId' (Iso.refl (𝟭 C)) A J).hom.app F ≫ f) =
      f ≫ (sheafPushforwardContinuousId' (Iso.refl (𝟭 C)) A J).inv.app G := by
  have h := Adjunction.homEquiv_conjugateEquiv Adjunction.id
    ((𝟭 C).sheafAdjunctionContinuous A J J) (sheafPullbackId' (Iso.refl (𝟭 C)) A J).hom f
  have hid : Adjunction.id.homEquiv F G f = f := by
    rw [Adjunction.homEquiv_unit, Adjunction.id_unit, NatTrans.id_app, Functor.id_map]
    exact Category.id_comp f
  rw [conjugateEquiv_sheafPullbackId'_hom, hid] at h
  exact h.symm

/-- The adjoint presheaf map along the identity site recovers the original morphism. -/
@[simp]
lemma adjointPresheafMap_sheafPullbackId'_hom_app_comp {F G : Sheaf J A} (f : F ⟶ G) :
    adjointPresheafMap A (𝟭 C)
      ((sheafPullbackId' (Iso.refl (𝟭 C)) A J).hom.app F ≫ f) = f.hom := by
  apply NatTrans.ext
  funext W
  have hw := congrArg (fun s ↦ s.hom.app W) (mate_sheafPullbackId' A f)
  have hr := (sheafPushforwardContinuousId'_inv_app_hom_app
    (Iso.refl (𝟭 C)) A J G W).trans (G.obj.map_id W)
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at hw
  unfold adjointPresheafMap
  exact hw.trans ((congrArg (f.hom.app W ≫ ·) hr).trans (Category.comp_id _))

end AdjointPresheafMap

section Comp

variable (u : C ⥤ D) (v : D ⥤ E) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
  [u.IsContinuous J K] [v.IsContinuous K L]
  [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [(v.sheafPushforwardContinuous A K L).IsRightAdjoint]

/-- Continuous functors admitting sheaf pullbacks compose to one admitting a sheaf pullback. -/
lemma isRightAdjoint_sheafPushforwardContinuous_comp :
    let := isContinuous_comp u v J K L
    ((u ⋙ v).sheafPushforwardContinuous A J L).IsRightAdjoint :=
  let := isContinuous_comp u v J K L
  isRightAdjoint_of_iso (sheafPushforwardContinuousComp u v A J K L)

/-- The composition of two sheaf pullbacks identifies with the sheaf pullback of the composite
functor. -/
def sheafPullbackComp :
    letI := isContinuous_comp u v J K L
    haveI := isRightAdjoint_sheafPushforwardContinuous_comp u v A J K L
    u.sheafPullback A J K ⋙ v.sheafPullback A K L ≅ (u ⋙ v).sheafPullback A J L :=
  letI := isContinuous_comp u v J K L
  haveI := isRightAdjoint_sheafPushforwardContinuous_comp u v A J K L
  Adjunction.leftAdjointCompIso
    (u.sheafAdjunctionContinuous A J K) (v.sheafAdjunctionContinuous A K L)
    ((u ⋙ v).sheafAdjunctionContinuous A J L)
    (sheafPushforwardContinuousComp u v A J K L)

@[simp]
lemma conjugateEquiv_sheafPullbackComp_inv :
    let := isContinuous_comp u v J K L
    have := isRightAdjoint_sheafPushforwardContinuous_comp u v A J K L
    conjugateEquiv ((u.sheafAdjunctionContinuous A J K).comp (v.sheafAdjunctionContinuous A K L))
      ((u ⋙ v).sheafAdjunctionContinuous A J L) (sheafPullbackComp u v A J K L).inv =
      (sheafPushforwardContinuousComp u v A J K L).hom := by
  let := isContinuous_comp u v J K L
  have := isRightAdjoint_sheafPushforwardContinuous_comp u v A J K L
  simp [sheafPullbackComp]

/-- The unit of `(u ⋙ v)^* ⊣ (u ⋙ v)_*` is the unit of `u^* ⊣ u_*`, followed by the unit of
`v^* ⊣ v_*` and the isomorphism `v^* u^* ≅ (u ⋙ v)^*` of `sheafPullbackComp`. -/
lemma sheafAdjunctionContinuous_comp_unit_app (G : Sheaf J A) :
    let := isContinuous_comp u v J K L
    have := isRightAdjoint_sheafPushforwardContinuous_comp u v A J K L
    ((u ⋙ v).sheafAdjunctionContinuous A J L).unit.app G =
      (u.sheafAdjunctionContinuous A J K).unit.app G ≫
        (u.sheafPushforwardContinuous A J K).map
          ((v.sheafAdjunctionContinuous A K L).unit.app _ ≫
            (v.sheafPushforwardContinuous A K L).map
              ((sheafPullbackComp u v A J K L).hom.app G)) := by
  intro _ _
  have h := unit_conjugateEquiv ((u.sheafAdjunctionContinuous A J K).comp
    (v.sheafAdjunctionContinuous A K L)) ((u ⋙ v).sheafAdjunctionContinuous A J L)
    (sheafPullbackComp u v A J K L).inv G
  rw [conjugateEquiv_sheafPullbackComp_inv, Adjunction.comp_unit_app] at h
  -- The isomorphism of pushforwards in `sheafPullbackComp` is the identity.
  have h' := congrArg (· ≫ ((u ⋙ v).sheafPushforwardContinuous A J L).map
    ((sheafPullbackComp u v A J K L).hom.app G)) h
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id] at h'
  refine (Category.comp_id _).symm.trans (h'.symm.trans ?_)
  rw [Functor.map_comp]
  simp only [sheafPushforwardContinuousComp, Iso.refl_hom, NatTrans.id_app]
  exact congrArg (fun φ ↦ _ ≫ _ ≫ φ) (Category.id_comp _)

end Comp

section Coherence

variable (u : C ⥤ D) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [u.IsContinuous J K] [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]

@[simp]
lemma sheafPullbackIso_refl : sheafPullbackIso (Iso.refl u) A J K = Iso.refl _ := by
  refine Iso.ext ((conjugateEquiv (u.sheafAdjunctionContinuous A J K)
    (u.sheafAdjunctionContinuous A J K)).injective ?_)
  ext F X
  simp only [conjugateEquiv_sheafPullbackIso_hom, Iso.refl_symm,
    sheafPushforwardContinuousIso_hom, sheafPushforwardContinuousNatTrans_app_hom,
    Iso.refl_inv, NatTrans.op_id, whiskerRight_id', Iso.refl_hom, conjugateEquiv_id,
    NatTrans.id_app]
  rfl

/-- Left-unit coherence for `sheafPullbackComp (𝟭 C) u`, `sheafPullbackId`, and `leftUnitor`. -/
lemma sheafPullback_id_comp :
    sheafPullbackComp (𝟭 C) u A J J K =
      Functor.isoWhiskerRight (sheafPullbackId A J) (u.sheafPullback A J K) ≪≫
        Functor.leftUnitor (u.sheafPullback A J K) :=
  Adjunction.leftAdjointCompIso_id_comp _ _ _ _ (by
    ext : 3
    simp only [comp_obj, Iso.trans_hom, isoWhiskerLeft_hom, NatTrans.comp_app, id_obj,
      whiskerLeft_app, rightUnitor_hom_app, Category.comp_id]
    rfl)

/-- Right-unit coherence for `sheafPullbackComp u (𝟭 D)`, `sheafPullbackId`, and `rightUnitor`. -/
lemma sheafPullback_comp_id :
    sheafPullbackComp u (𝟭 D) A J K K =
      Functor.isoWhiskerLeft (u.sheafPullback A J K) (sheafPullbackId A K) ≪≫
        Functor.rightUnitor (u.sheafPullback A J K) :=
  Adjunction.leftAdjointCompIso_comp_id _ _ _ _ (by
    ext : 3
    simp only [comp_obj, Iso.trans_hom, isoWhiskerRight_hom, NatTrans.comp_app, id_obj,
      whiskerRight_app, leftUnitor_hom_app, Category.comp_id]
    exact (Functor.map_id _ _).symm)

end Coherence

/-- Associativity coherence for `sheafPullbackComp` with respect to `Functor.associator`. -/
lemma sheafPullback_assoc {E' : Type*} [Category* E']
    (u : C ⥤ D) (v : D ⥤ E) (w : E ⥤ E') (A : Type*) [Category* A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (L : GrothendieckTopology E) (M : GrothendieckTopology E')
    [u.IsContinuous J K] [v.IsContinuous K L] [w.IsContinuous L M]
    [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [(v.sheafPushforwardContinuous A K L).IsRightAdjoint]
    [(w.sheafPushforwardContinuous A L M).IsRightAdjoint] :
    let := isContinuous_comp u v J K L
    let := isContinuous_comp v w K L M
    let := isContinuous_comp u (v ⋙ w) J K M
    have := isRightAdjoint_sheafPushforwardContinuous_comp u v A J K L
    have := isRightAdjoint_sheafPushforwardContinuous_comp v w A K L M
    Functor.isoWhiskerLeft (u.sheafPullback A J K) (sheafPullbackComp v w A K L M) ≪≫
        sheafPullbackComp u (v ⋙ w) A J K M =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (sheafPullbackComp u v A J K L) (w.sheafPullback A L M) ≪≫
          sheafPullbackComp (u ⋙ v) w A J L M := by
  let := isContinuous_comp u v J K L
  let := isContinuous_comp v w K L M
  let := isContinuous_comp u (v ⋙ w) J K M
  have := isRightAdjoint_sheafPushforwardContinuous_comp u v A J K L
  have := isRightAdjoint_sheafPushforwardContinuous_comp v w A K L M
  exact Adjunction.leftAdjointCompIso_assoc _ _ _ _ _ _ _ _ _ _ (by
    ext : 3
    simp only [comp_obj, Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom, Iso.symm_hom,
      NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_inv_app, Category.id_comp]
    exact (congrArg (· ≫ _) (Functor.map_id _ _)).symm)

section Comp'

variable {u : C ⥤ D} {v : D ⥤ E} {uv : C ⥤ E} (e : u ⋙ v ≅ uv) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
  [u.IsContinuous J K] [v.IsContinuous K L] [uv.IsContinuous J L]
  [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [(v.sheafPushforwardContinuous A K L).IsRightAdjoint]
  [(uv.sheafPushforwardContinuous A J L).IsRightAdjoint]

include e in
/-- When `u ⋙ v ≅ uv` is an isomorphism of continuous functors, the composite of the sheaf
pullbacks along `u` and `v` identifies with the sheaf pullback along `uv`. -/
def sheafPullbackComp' :
    u.sheafPullback A J K ⋙ v.sheafPullback A K L ≅ uv.sheafPullback A J L :=
  Adjunction.leftAdjointCompIso
    (u.sheafAdjunctionContinuous A J K) (v.sheafAdjunctionContinuous A K L)
    (uv.sheafAdjunctionContinuous A J L)
    (sheafPushforwardContinuousComp' e A J K L)

@[simp]
lemma conjugateEquiv_sheafPullbackComp'_inv :
    conjugateEquiv ((u.sheafAdjunctionContinuous A J K).comp (v.sheafAdjunctionContinuous A K L))
      (uv.sheafAdjunctionContinuous A J L) (sheafPullbackComp' e A J K L).inv =
      (sheafPushforwardContinuousComp' e A J K L).hom := by
  simp [sheafPullbackComp']

/-- **The constant-sheaf comparisons compose.** For `e : u ⋙ v ≅ uv`, the comparison
`uv^* (X_J) ⟶ X_L` after `sheafPullbackComp' e : v^* u^* (X_J) ≅ uv^* (X_J)` is `v^*` of the
comparison `u^* (X_J) ⟶ X_K` followed by the comparison `v^* (X_K) ⟶ X_L`. -/
theorem sheafPullbackComp'_hom_app_constantSheaf [HasWeakSheafify J A] [HasWeakSheafify K A]
    [HasWeakSheafify L A] (X : A) :
    (sheafPullbackComp' e A J K L).hom.app
        ((presheafToSheaf J A).obj ((Functor.const Cᵒᵖ).obj X)) ≫
        uv.sheafPullbackConstantSheafHom A J L X =
      (v.sheafPullback A K L).map (u.sheafPullbackConstantSheafHom A J K X) ≫
        v.sheafPullbackConstantSheafHom A K L X := by
  rw [← cancel_epi ((sheafPullbackComp' e A J K L).inv.app _), Iso.inv_hom_id_app_assoc]
  let adj := (sheafificationAdjunction J A).comp (uv.sheafAdjunctionContinuous A J L)
  apply (adj.homEquiv _ _).injective
  rw [homEquiv_sheafPullbackConstantSheafHom]
  dsimp only [adj]
  rw [Adjunction.comp_homEquiv]
  dsimp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_unit (uv.sheafAdjunctionContinuous A J L), Functor.map_comp,
    ← Category.assoc, ← unit_conjugateEquiv
      ((u.sheafAdjunctionContinuous A J K).comp (v.sheafAdjunctionContinuous A K L)),
    conjugateEquiv_sheafPullbackComp'_inv, Category.assoc, ← NatTrans.naturality,
    ← Category.assoc]
  -- The unit of the composite adjunction is stated for `(v_* ⋙ u_*).obj`, which `rw` does not
  -- match against the iterated pushforward syntactically.
  erw [← Adjunction.homEquiv_unit]
  rw [Adjunction.comp_homEquiv]
  dsimp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  have hu := homEquiv_sheafPullbackConstantSheafHom_comp u A J K X
    ((v.sheafAdjunctionContinuous A K L).homEquiv _ _ (v.sheafPullbackConstantSheafHom A K L X))
  have hv := homEquiv_sheafPullbackConstantSheafHom v A K L X
  rw [Adjunction.comp_homEquiv] at hu hv
  dsimp only [Equiv.trans_apply] at hu hv
  rw [hv] at hu
  -- As above, `hu` mentions the iterated pushforward only up to unfolding `Functor.comp_obj`.
  erw [hu]
  ext U
  simp only [whiskerLeft_app]
  refine (toSheafify_app_const_comp_map L X (e.inv.app U.unop).op).symm.trans ?_
  -- Restriction along `e` fixes the image of `X` in the constant sheaf; the composite of presheaf
  -- morphisms is again only matched up to unfolding the pushforward objects.
  erw [NatTrans.comp_app]
  congr 1
  exact (Category.id_comp _).symm

end Comp'

/-- Associativity coherence for `sheafPullbackComp'` along arbitrary composites: if the two
isomorphisms `u ⋙ v ⋙ w ≅ uvw` built from `e₁₂, e₁₃` and from `e₂₃, e₀` agree, so do the two
isomorphisms `u^* ⋙ v^* ⋙ w^* ≅ uvw^*` built from the corresponding `sheafPullbackComp'`. -/
lemma sheafPullbackComp'_assoc {E' : Type*} [Category* E']
    {u : C ⥤ D} {v : D ⥤ E} {w : E ⥤ E'} {uv : C ⥤ E} {vw : D ⥤ E'} {uvw : C ⥤ E'}
    (e₁₂ : u ⋙ v ≅ uv) (e₂₃ : v ⋙ w ≅ vw) (e₁₃ : uv ⋙ w ≅ uvw) (e₀ : u ⋙ vw ≅ uvw)
    (A : Type*) [Category* A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (L : GrothendieckTopology E) (M : GrothendieckTopology E')
    [u.IsContinuous J K] [v.IsContinuous K L] [w.IsContinuous L M]
    [uv.IsContinuous J L] [vw.IsContinuous K M] [uvw.IsContinuous J M]
    [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [(v.sheafPushforwardContinuous A K L).IsRightAdjoint]
    [(w.sheafPushforwardContinuous A L M).IsRightAdjoint]
    [(uv.sheafPushforwardContinuous A J L).IsRightAdjoint]
    [(vw.sheafPushforwardContinuous A K M).IsRightAdjoint]
    [(uvw.sheafPushforwardContinuous A J M).IsRightAdjoint]
    (h : ∀ X : C,
      e₁₃.inv.app X ≫ w.map (e₁₂.inv.app X) = e₀.inv.app X ≫ e₂₃.inv.app (u.obj X)) :
    isoWhiskerLeft (u.sheafPullback A J K) (sheafPullbackComp' e₂₃ A K L M) ≪≫
        sheafPullbackComp' e₀ A J K M =
      (associator _ _ _).symm ≪≫
        isoWhiskerRight (sheafPullbackComp' e₁₂ A J K L) (w.sheafPullback A L M) ≪≫
          sheafPullbackComp' e₁₃ A J L M :=
  Adjunction.leftAdjointCompIso_assoc _ _ _ _ _ _ _ _ _ _ (by
    ext F X
    simp only [comp_obj, Iso.trans_hom, isoWhiskerLeft_hom, NatTrans.comp_app, whiskerLeft_app,
      ObjectProperty.FullSubcategory.comp_hom, sheafPushforwardContinuousComp'_hom_app_hom_app,
      sheafPushforwardContinuous_obj_obj_map, Quiver.Hom.unop_op, Iso.symm_hom,
      isoWhiskerRight_hom, associator_inv_app, whiskerRight_app, Category.id_comp,
      sheafPushforwardContinuous_map_hom_app]
    have h' := congrArg (fun f ↦ F.obj.map f.op) (h X.unop)
    simp only [op_comp, Functor.map_comp] at h'
    exact h')

/-- Right-unit coherence for `sheafPullbackComp'`: if `e : u ⋙ v ≅ u` is induced by an
isomorphism `e' : v ≅ 𝟭 D`, then `sheafPullbackComp' e` is induced by `sheafPullbackId' e'`. -/
lemma sheafPullbackComp'_eq_isoWhiskerLeft_sheafPullbackId' {u : C ⥤ D} {v : D ⥤ D}
    (e : u ⋙ v ≅ u) (e' : v ≅ 𝟭 D) (A : Type*) [Category* A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] [v.IsContinuous K K]
    [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [(v.sheafPushforwardContinuous A K K).IsRightAdjoint]
    (h : ∀ X : C, e.inv.app X ≫ e'.hom.app (u.obj X) = 𝟙 _) :
    sheafPullbackComp' e A J K K =
      isoWhiskerLeft (u.sheafPullback A J K) (sheafPullbackId' e' A K) ≪≫ rightUnitor _ :=
  Adjunction.leftAdjointCompIso_comp_id _ _ _ _ (by
    ext F X
    simp only [comp_obj, sheafPushforwardContinuousComp'_hom_app_hom_app, Iso.trans_hom,
      isoWhiskerRight_hom, NatTrans.comp_app, id_obj, whiskerRight_app, leftUnitor_hom_app,
      Category.comp_id, sheafPushforwardContinuous_map_hom_app,
      sheafPushforwardContinuousId'_hom_app_hom_app]
    rw [(Iso.comp_hom_eq_id (e'.app _)).mp (h X.unop), Iso.app_inv])

/-- Left-unit coherence for `sheafPullbackComp'`: if `e : u ⋙ v ≅ v` is induced by an
isomorphism `e' : u ≅ 𝟭 C`, then `sheafPullbackComp' e` is induced by `sheafPullbackId' e'`. -/
lemma sheafPullbackComp'_eq_isoWhiskerRight_sheafPullbackId' {u : C ⥤ C} {v : C ⥤ D}
    (e : u ⋙ v ≅ v) (e' : u ≅ 𝟭 C) (A : Type*) [Category* A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J J] [v.IsContinuous J K]
    [(u.sheafPushforwardContinuous A J J).IsRightAdjoint]
    [(v.sheafPushforwardContinuous A J K).IsRightAdjoint]
    (h : ∀ X : C, e.inv.app X ≫ v.map (e'.hom.app X) = 𝟙 _) :
    sheafPullbackComp' e A J J K =
      isoWhiskerRight (sheafPullbackId' e' A J) (v.sheafPullback A J K) ≪≫ leftUnitor _ :=
  Adjunction.leftAdjointCompIso_id_comp _ _ _ _ (by
    ext F X
    simp only [comp_obj, sheafPushforwardContinuousComp'_hom_app_hom_app, Iso.trans_hom,
      isoWhiskerLeft_hom, NatTrans.comp_app, id_obj, whiskerLeft_app, rightUnitor_hom_app,
      Category.comp_id, sheafPushforwardContinuous_obj_obj_map,
      sheafPushforwardContinuousId'_hom_app_hom_app]
    have he : e.inv.app X.unop = v.map (e'.inv.app X.unop) :=
      (Iso.comp_hom_eq_id (v.mapIso (e'.app _))).mp (h X.unop)
    rw [he, Quiver.Hom.unop_op])

end Functoriality

section Existence

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  (u : C ⥤ D) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]

/-- If `C` is `w`-essentially small, `D` is `w`-locally small, `A` has `w`-small colimits, and
`(D, K)` admits weak sheafification in `A`, then `u.sheafPushforwardContinuous A J K` is a right
adjoint. -/
lemma isRightAdjoint_sheafPushforwardContinuous_of_essentiallySmall
    [EssentiallySmall.{w} C] [LocallySmall.{w} D]
    [HasColimitsOfSize.{w, w} A] [HasWeakSheafify K A] :
    (u.sheafPushforwardContinuous A J K).IsRightAdjoint := by
  have (F : Cᵒᵖ ⥤ A) : u.op.HasPointwiseLeftKanExtension F := fun Y ↦ by
    have := hasColimitsOfShape_of_essentiallySmall.{w} (CostructuredArrow u.op Y) A
    infer_instance
  infer_instance

/-- If `H : C₀ ⥤ C` is a continuous functor whose sheaf pushforward is an equivalence, and the
composite `H ⋙ u` admits a sheaf pullback, then `u` also admits a sheaf pullback. -/
lemma isRightAdjoint_sheafPushforwardContinuous_of_isEquivalence
    {C₀ : Type*} [Category* C₀] (J₀ : GrothendieckTopology C₀)
    (H : C₀ ⥤ C) [H.IsContinuous J₀ J]
    [(H.sheafPushforwardContinuous A J₀ J).IsEquivalence]
    [(H ⋙ u).IsContinuous J₀ K]
    [((H ⋙ u).sheafPushforwardContinuous A J₀ K).IsRightAdjoint] :
    (u.sheafPushforwardContinuous A J K).IsRightAdjoint :=
  (isRightAdjoint_comp_iff_left (u.sheafPushforwardContinuous A J K)
    (H.sheafPushforwardContinuous A J₀ J)).mp
    (isRightAdjoint_of_iso (sheafPushforwardContinuousComp H u A J₀ J K).symm)

end Existence

section Yoneda

variable {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D]
  (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.Subcanonical] [K.Subcanonical] [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous (Type v) J K).IsRightAdjoint]

private noncomputable def sheafPullbackYonedaCorepresentableBy (X : C) :
    (sheafToPresheaf K (Type v) ⋙
        (evaluation Dᵒᵖ (Type v)).obj (Opposite.op (u.obj X))).CorepresentableBy
      ((u.sheafPullback (Type v) J K).obj (J.yoneda.obj X)) where
  homEquiv {G} :=
    ((u.sheafAdjunctionContinuous (Type v) J K).homEquiv (J.yoneda.obj X) G).trans J.yonedaEquiv
  homEquiv_comp {G G'} g f := by
    -- `(u.sheafPushforwardContinuous ..).obj G` is definitionally `G.obj ⋙ u.op`.
    change J.yonedaEquiv ((u.sheafAdjunctionContinuous (Type v) J K).homEquiv _ _ (f ≫ g)) =
      g.hom.app (Opposite.op (u.obj X))
        (J.yonedaEquiv ((u.sheafAdjunctionContinuous (Type v) J K).homEquiv _ _ f))
    rw [Adjunction.homEquiv_naturality_right, J.yonedaEquiv_comp]
    -- `J.yonedaEquiv_comp` evaluates the pushed-forward morphism via `whiskerLeft u.op`.
    rfl

private noncomputable def yonedaCompCorepresentableBy (X : C) :
    (sheafToPresheaf K (Type v) ⋙
        (evaluation Dᵒᵖ (Type v)).obj (Opposite.op (u.obj X))).CorepresentableBy
      (K.yoneda.obj (u.obj X)) where
  homEquiv {_} := K.yonedaEquiv
  homEquiv_comp {_ _} g f := K.yonedaEquiv_comp f g

private noncomputable def yonedaCompSheafPullbackIsoComponent (X : C) :
    (u.sheafPullback (Type v) J K).obj (J.yoneda.obj X) ≅ K.yoneda.obj (u.obj X) :=
  (sheafPullbackYonedaCorepresentableBy u J K X).uniqueUpToIso
    (yonedaCompCorepresentableBy u K X)

private lemma homEquiv_yonedaCompSheafPullbackIsoComponent_hom (X : C) :
    (u.sheafAdjunctionContinuous (Type v) J K).homEquiv (J.yoneda.obj X)
        (K.yoneda.obj (u.obj X)) (yonedaCompSheafPullbackIsoComponent u J K X).hom =
      (J.yonedaEquiv (F := (u.sheafPushforwardContinuous (Type v) J K).obj
        (K.yoneda.obj (u.obj X)))).symm (𝟙 (u.obj X)) := by
  have h0 : (sheafPullbackYonedaCorepresentableBy u J K X).homEquiv
        (yonedaCompSheafPullbackIsoComponent u J K X).hom =
      (yonedaCompCorepresentableBy u K X).homEquiv (𝟙 (K.yoneda.obj (u.obj X))) := by
    rw [yonedaCompSheafPullbackIsoComponent, Functor.CorepresentableBy.uniqueUpToIso_hom]
    dsimp only [Coyoneda.fullyFaithful_preimage, NatIso.ofComponents_hom_app, unop_op,
      Functor.CorepresentableBy.homEquiv_eq]
    exact Equiv.apply_symm_apply _ _
  -- `(sheafPullbackYonedaCorepresentableBy ..).homEquiv` is `J.yonedaEquiv ∘ adj.homEquiv`.
  refine (Equiv.symm_apply_apply J.yonedaEquiv _).symm.trans ?_
  refine (congrArg J.yonedaEquiv.symm h0).trans ?_
  exact congrArg J.yonedaEquiv.symm (K.yonedaEquiv_apply (𝟙 (K.yoneda.obj (u.obj X))))

/-- When `u : C ⥤ D` is a continuous functor between subcanonical sites such that
`u.sheafPushforwardContinuous (Type v) J K` admits a left adjoint, pulling back a representable
sheaf of sets along `u` commutes with `u`:
`J.yoneda ⋙ u.sheafPullback (Type v) J K ≅ u ⋙ K.yoneda`. -/
def yonedaCompSheafPullbackIso :
    J.yoneda ⋙ u.sheafPullback (Type v) J K ≅ u ⋙ K.yoneda :=
  NatIso.ofComponents (yonedaCompSheafPullbackIsoComponent u J K) fun {X Y} g ↦ by
    dsimp only [Functor.comp_map]
    apply ((u.sheafAdjunctionContinuous (Type v) J K).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    dsimp only [Functor.comp_obj]
    rw [homEquiv_yonedaCompSheafPullbackIsoComponent_hom,
      homEquiv_yonedaCompSheafPullbackIsoComponent_hom]
    have hL := (J.yonedaEquiv_symm_naturality_left g
      ((u.sheafPushforwardContinuous (Type v) J K).obj (K.yoneda.obj (u.obj Y)))
      (𝟙 (u.obj Y))).trans (congrArg J.yonedaEquiv.symm (Category.comp_id (u.map g)))
    have hR := (J.yonedaEquiv_symm_naturality_right X
      ((u.sheafPushforwardContinuous (Type v) J K).map (K.yoneda.map (u.map g)))
      (𝟙 (u.obj X))).trans (congrArg J.yonedaEquiv.symm (Category.id_comp (u.map g)))
    exact hL.trans hR.symm

/-- The forward component of `yonedaCompSheafPullbackIso` is the adjunction transpose of the
identity section at `u.obj X`. -/
@[simp]
lemma yonedaCompSheafPullbackIso_hom_app (X : C) :
    (yonedaCompSheafPullbackIso u J K).hom.app X =
      ((u.sheafAdjunctionContinuous (Type v) J K).homEquiv (J.yoneda.obj X)
        (K.yoneda.obj (u.obj X))).symm
        ((J.yonedaEquiv (F := (u.sheafPushforwardContinuous (Type v) J K).obj
          (K.yoneda.obj (u.obj X)))).symm (𝟙 (u.obj X))) := by
  apply ((u.sheafAdjunctionContinuous (Type v) J K).homEquiv _ _).injective
  dsimp only [yonedaCompSheafPullbackIso, NatIso.ofComponents_hom_app, Functor.comp_obj]
  rw [homEquiv_yonedaCompSheafPullbackIsoComponent_hom, Equiv.apply_symm_apply]

/-- The inverse component of `yonedaCompSheafPullbackIso` classifies the Yoneda-unit section at
`u.obj X`. -/
@[simp]
lemma yonedaCompSheafPullbackIso_inv_app (X : C) :
    (yonedaCompSheafPullbackIso u J K).inv.app X =
      K.yonedaEquiv.symm (J.yonedaEquiv
        ((u.sheafAdjunctionContinuous (Type v) J K).unit.app (J.yoneda.obj X))) := by
  dsimp only [yonedaCompSheafPullbackIso, NatIso.ofComponents_inv_app, Functor.comp_obj,
    yonedaCompSheafPullbackIsoComponent]
  rw [Functor.CorepresentableBy.uniqueUpToIso_inv]
  dsimp only [Coyoneda.fullyFaithful_preimage, NatIso.ofComponents_inv_app, unop_op,
    sheafPullbackYonedaCorepresentableBy, yonedaCompCorepresentableBy, Equiv.trans_apply]
  have hunit : (u.sheafAdjunctionContinuous (Type v) J K).homEquiv (J.yoneda.obj X)
        ((u.sheafPullback (Type v) J K).obj (J.yoneda.obj X))
        (𝟙 ((u.sheafPullback (Type v) J K).obj (J.yoneda.obj X))) =
      (u.sheafAdjunctionContinuous (Type v) J K).unit.app (J.yoneda.obj X) := by
    simp [Adjunction.homEquiv_unit]
  exact congrArg (fun f ↦ K.yonedaEquiv.symm (J.yonedaEquiv f)) hunit

end Yoneda

end

end Functor

namespace Adjunction

noncomputable section

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [hF : F.IsContinuous J K] [G.IsContinuous K J]

include adj hF in
/-- When `F ⊣ G` is an adjunction between continuous functors, `G.sheafPushforwardContinuous A K J`
is a right adjoint. -/
lemma isRightAdjoint_sheafPushforwardContinuous :
    (G.sheafPushforwardContinuous A K J).IsRightAdjoint :=
  (adj.sheafPushforwardContinuous J K :
    F.sheafPushforwardContinuous A J K ⊣ G.sheafPushforwardContinuous A K J).isRightAdjoint

variable [(G.sheafPushforwardContinuous A K J).IsRightAdjoint]

include adj in
/-- When `F ⊣ G` is an adjunction between continuous functors, the sheaf pullback along `G` is
naturally isomorphic to the sheaf pushforward along `F`. -/
def sheafPullbackIso : G.sheafPullback A K J ≅ F.sheafPushforwardContinuous A J K :=
  leftAdjointUniq (G.sheafAdjunctionContinuous A K J) (adj.sheafPushforwardContinuous J K)

/-- This comparison is the canonical isomorphism between left adjoints to the same
continuous direct-image functor. -/
lemma sheafPullbackIso_eq_leftAdjointUniq :
    adj.sheafPullbackIso A J K =
      leftAdjointUniq (G.sheafAdjunctionContinuous A K J) (adj.sheafPushforwardContinuous J K) := by
  unfold sheafPullbackIso
  rfl

@[reassoc (attr := simp)]
lemma unit_sheafPullbackIso_hom :
    (G.sheafAdjunctionContinuous A K J).unit ≫
      Functor.whiskerRight (adj.sheafPullbackIso A J K).hom (G.sheafPushforwardContinuous A K J) =
      (adj.sheafPushforwardContinuous J K).unit :=
  unit_leftAdjointUniq_hom _ _

@[reassoc (attr := simp)]
lemma unit_sheafPullbackIso_hom_app (X : Sheaf K A) :
    (G.sheafAdjunctionContinuous A K J).unit.app X ≫
        (G.sheafPushforwardContinuous A K J).map ((adj.sheafPullbackIso A J K).hom.app X) =
      (adj.sheafPushforwardContinuous J K).unit.app X :=
  unit_leftAdjointUniq_hom_app _ _ X

@[reassoc (attr := simp)]
lemma sheafPullbackIso_hom_counit :
    Functor.whiskerLeft (G.sheafPushforwardContinuous A K J) (adj.sheafPullbackIso A J K).hom ≫
      (adj.sheafPushforwardContinuous J K).counit =
      (G.sheafAdjunctionContinuous A K J).counit :=
  leftAdjointUniq_hom_counit _ _

@[reassoc (attr := simp)]
lemma sheafPullbackIso_hom_app_counit (Y : Sheaf J A) :
    (adj.sheafPullbackIso A J K).hom.app ((G.sheafPushforwardContinuous A K J).obj Y) ≫
        (adj.sheafPushforwardContinuous J K).counit.app Y =
      (G.sheafAdjunctionContinuous A K J).counit.app Y :=
  leftAdjointUniq_hom_app_counit _ _ Y

/-- The identification of the sheaf pullback along `G` with the sheaf pushforward along `F` is
conjugate to the identity of the sheaf pushforward along `G`. -/
@[simp]
lemma conjugateEquiv_sheafPullbackIso_hom :
    conjugateEquiv (adj.sheafPushforwardContinuous J K) (G.sheafAdjunctionContinuous A K J)
      (adj.sheafPullbackIso A J K).hom = 𝟙 _ := by
  rw [sheafPullbackIso_eq_leftAdjointUniq, conjugateEquiv_leftAdjointUniq_hom]

/-- Let `F ⊣ G` be an adjunction of continuous endofunctors, with conjugate isomorphisms
`e : F ≅ 𝟭 C` and `e' : G ≅ 𝟭 C`. The comparison with `𝟭` of the sheaf pullback along `G` is its
identification with the sheaf pushforward along `F`, followed by the comparison of the latter with
`𝟭`. -/
lemma sheafPullbackId'_hom_eq {F G : C ⥤ C} (adj : F ⊣ G)
    [F.IsContinuous J J] [G.IsContinuous J J] [(G.sheafPushforwardContinuous A J J).IsRightAdjoint]
    (e : F ≅ 𝟭 C) (e' : G ≅ 𝟭 C) (h : conjugateEquiv adj .id e.inv = e'.hom) :
    (Functor.sheafPullbackId' e' A J).hom =
      (adj.sheafPullbackIso A J J).hom ≫ (Functor.sheafPushforwardContinuousId' e A J).hom := by
  apply (conjugateEquiv .id (G.sheafAdjunctionContinuous A J J)).injective
  rw [← conjugateEquiv_comp _ (adj.sheafPushforwardContinuous J J),
    conjugateEquiv_sheafPullbackIso_hom,
    conjugateEquiv_sheafPushforwardContinuousId'_hom adj A J e e' h,
    Functor.conjugateEquiv_sheafPullbackId'_hom, Category.comp_id]

/-- Let `F₁ ⊣ G₁`, `F₂ ⊣ G₂` and `F₁₂ ⊣ G₁₂` be adjunctions of continuous functors, with conjugate
isomorphisms `e : F₁ ⋙ F₂ ≅ F₁₂` and `e' : G₂ ⋙ G₁ ≅ G₁₂`. The comparison of the sheaf pullbacks
along `G₂`, `G₁` and `G₁₂` becomes that of the sheaf pushforwards along `F₂`, `F₁` and `F₁₂`,
once the three pullbacks are identified with pushforwards. -/
@[reassoc]
lemma sheafPullbackComp'_inv_comp_sheafPullbackIso_hom {E : Type*} [Category* E]
    (L : GrothendieckTopology E) {F₁ : C ⥤ D} {G₁ : D ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D}
    {F₁₂ : C ⥤ E} {G₁₂ : E ⥤ C} (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (adj₁₂ : F₁₂ ⊣ G₁₂)
    [F₁.IsContinuous J K] [G₁.IsContinuous K J] [F₂.IsContinuous K L] [G₂.IsContinuous L K]
    [F₁₂.IsContinuous J L] [G₁₂.IsContinuous L J]
    [(G₁.sheafPushforwardContinuous A K J).IsRightAdjoint]
    [(G₂.sheafPushforwardContinuous A L K).IsRightAdjoint]
    [(G₁₂.sheafPushforwardContinuous A L J).IsRightAdjoint]
    (e : F₁ ⋙ F₂ ≅ F₁₂) (e' : G₂ ⋙ G₁ ≅ G₁₂)
    (h : conjugateEquiv (adj₁.comp adj₂) adj₁₂ e.inv = e'.hom) :
    (Functor.sheafPullbackComp' e' A L K J).inv ≫
        Functor.whiskerRight (adj₂.sheafPullbackIso A K L).hom (G₁.sheafPullback A K J) ≫
          Functor.whiskerLeft _ (adj₁.sheafPullbackIso A J K).hom ≫
            (Functor.sheafPushforwardContinuousComp' e A J K L).hom =
      (adj₁₂.sheafPullbackIso A J L).hom := by
  let r₁ := adj₁.sheafPushforwardContinuous (E := A) J K
  let r₂ := adj₂.sheafPushforwardContinuous (E := A) K L
  let r₁₂ := adj₁₂.sheafPushforwardContinuous (E := A) J L
  apply (conjugateEquiv r₁₂ (G₁₂.sheafAdjunctionContinuous A L J)).injective
  rw [conjugateEquiv_sheafPullbackIso_hom,
    ← conjugateEquiv_comp r₁₂
      ((G₂.sheafAdjunctionContinuous A L K).comp (G₁.sheafAdjunctionContinuous A K J)),
    ← conjugateEquiv_comp r₁₂ (r₂.comp (G₁.sheafAdjunctionContinuous A K J)),
    ← conjugateEquiv_comp r₁₂ (r₂.comp r₁),
    conjugateEquiv_whiskerRight, conjugateEquiv_whiskerLeft,
    conjugateEquiv_sheafPullbackIso_hom, conjugateEquiv_sheafPullbackIso_hom,
    conjugateEquiv_sheafPushforwardContinuousComp'_hom adj₁ adj₂ adj₁₂ A J K L e e' h,
    Functor.conjugateEquiv_sheafPullbackComp'_inv]
  simp

section Yoneda

variable {C' : Type*} [Category.{v} C'] {D' : Type*} [Category.{v} D']
  {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : F' ⊣ G')
  (J' : GrothendieckTopology C') (K' : GrothendieckTopology D')
  [J'.Subcanonical] [K'.Subcanonical]
  [hF' : F'.IsContinuous J' K'] [hG' : G'.IsContinuous K' J']
  [(G'.sheafPushforwardContinuous (Type v) K' J').IsRightAdjoint]

omit [J'.Subcanonical] [(G'.sheafPushforwardContinuous (Type v) K' J').IsRightAdjoint] in
include adj' hF' in
private lemma sheafPushforwardContinuous_unit_app_yoneda_hom_app_id (X : D') :
    (((adj'.sheafPushforwardContinuous J' K').unit.app (K'.yoneda.obj X)).hom.app
        (Opposite.op X)) (𝟙 X) =
      adj'.counit.app X := by
  simp only [Functor.comp_obj, Functor.id_obj, GrothendieckTopology.yoneda_obj_obj,
    sheafPushforwardContinuous_unit_app_hom_app, yoneda_obj_map, Quiver.Hom.unop_op, yoneda_obj_obj]
  exact Category.comp_id _

include adj' hF' in
private lemma homEquiv_sheafPullbackIso_inv_comp_yonedaCompSheafPullbackIso_hom (X : D') :
    (adj'.sheafPushforwardContinuous J' K').homEquiv (K'.yoneda.obj X) (J'.yoneda.obj (G'.obj X))
        ((adj'.sheafPullbackIso (Type v) J' K').inv.app (K'.yoneda.obj X) ≫
          (Functor.yonedaCompSheafPullbackIso G' K' J').hom.app X) =
      (K'.yonedaEquiv
        (F := (G'.sheafPushforwardContinuous (Type v) K' J').obj (J'.yoneda.obj (G'.obj X)))).symm
        (𝟙 (G'.obj X)) := by
  let adj₁ := G'.sheafAdjunctionContinuous (Type v) K' J'
  rw [Adjunction.homEquiv_naturality_right, sheafPullbackIso,
    Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    ← adj₁.homEquiv_unit]
  dsimp only [adj₁, Functor.comp_obj]
  rw [Functor.yonedaCompSheafPullbackIso_hom_app, Equiv.apply_symm_apply]

omit [(G'.sheafPushforwardContinuous (Type v) K' J').IsRightAdjoint] in
include adj' hF' in
private lemma homEquiv_preimageIso_compYonedaIso_symm_hom (X : D') :
    (adj'.sheafPushforwardContinuous J' K').homEquiv (K'.yoneda.obj X) (J'.yoneda.obj (G'.obj X))
        ((fullyFaithfulSheafToPresheaf J' (Type v)).preimageIso
          (X := (F'.sheafPushforwardContinuous (Type v) J' K').obj (K'.yoneda.obj X))
          (Y := J'.yoneda.obj (G'.obj X))
          (adj'.compYonedaIso.app X).symm).hom =
      (K'.yonedaEquiv
        (F := (G'.sheafPushforwardContinuous (Type v) K' J').obj (J'.yoneda.obj (G'.obj X)))).symm
        (𝟙 (G'.obj X)) := by
  let adj₂ : F'.sheafPushforwardContinuous (Type v) J' K' ⊣
      G'.sheafPushforwardContinuous (Type v) K' J' :=
    adj'.sheafPushforwardContinuous J' K'
  let e : (sheafToPresheaf J' (Type v)).obj
        ((F'.sheafPushforwardContinuous (Type v) J' K').obj (K'.yoneda.obj X)) ≅
      (sheafToPresheaf J' (Type v)).obj (J'.yoneda.obj (G'.obj X)) :=
    (adj'.compYonedaIso.app X).symm
  have hφ : ((fullyFaithfulSheafToPresheaf J' (Type v)).preimageIso
        (X := (F'.sheafPushforwardContinuous (Type v) J' K').obj (K'.yoneda.obj X))
        (Y := J'.yoneda.obj (G'.obj X))
        (adj'.compYonedaIso.app X).symm).hom.hom =
      e.hom :=
    (fullyFaithfulSheafToPresheaf J' (Type v)).map_preimage e.hom
  apply K'.yonedaEquiv.injective
  refine .trans ?_ (Equiv.apply_symm_apply _ _).symm
  rw [adj₂.homEquiv_unit, K'.yonedaEquiv_comp, K'.yonedaEquiv_apply,
    Functor.sheafPushforwardContinuous_map_hom_app, hφ]
  have hunit : (e.hom.app (Opposite.op (G'.obj X)))
        (((adj₂.unit.app (K'.yoneda.obj X)).hom.app (Opposite.op X)) (𝟙 X)) =
      (e.hom.app (Opposite.op (G'.obj X))) (adj'.counit.app X) :=
    congrArg (e.hom.app (Opposite.op (G'.obj X)))
      (sheafPushforwardContinuous_unit_app_yoneda_hom_app_id adj' J' K' X)
  have he : (e.hom.app (Opposite.op (G'.obj X))) (adj'.counit.app X) =
      adj'.homEquiv (G'.obj X) X (adj'.counit.app X) := by
    dsimp only [e]
    rw [Iso.symm_hom, Iso.app_inv]
    exact adj'.compYonedaIso_inv_app_app_apply X (Opposite.op (G'.obj X)) (adj'.counit.app X)
  exact hunit.trans (he.trans ((adj'.homEquiv_unit _ _ _).trans (adj'.right_triangle_components X)))

include adj' hF' in
/-- On representable sheaves of sets, the composite of
`(adj'.sheafPullbackIso (Type v) J' K').symm` and `Functor.yonedaCompSheafPullbackIso G' K' J'`
agrees with `adj'.compYonedaIso.symm` on underlying presheaves. -/
lemma sheafPullbackIso_symm_trans_yonedaCompSheafPullbackIso_eq (X : D') :
    ((adj'.sheafPullbackIso (Type v) J' K').app (K'.yoneda.obj X)).symm ≪≫
        (Functor.yonedaCompSheafPullbackIso G' K' J').app X =
      (fullyFaithfulSheafToPresheaf J' (Type v)).preimageIso
        (X := (F'.sheafPushforwardContinuous (Type v) J' K').obj (K'.yoneda.obj X))
        (Y := J'.yoneda.obj (G'.obj X))
        (adj'.compYonedaIso.app X).symm := by
  -- Both sides represent the same adjunction transpose under `adj'.sheafPushforwardContinuous`.
  refine Iso.ext (((adj'.sheafPushforwardContinuous J' K').homEquiv
    (K'.yoneda.obj X) (J'.yoneda.obj (G'.obj X))).injective ?_)
  exact (homEquiv_sheafPullbackIso_inv_comp_yonedaCompSheafPullbackIso_hom adj' J' K' X).trans
    (homEquiv_preimageIso_compYonedaIso_symm_hom adj' J' K' X).symm

include adj' hF' in
/-- Under `adj' : F' ⊣ G'`, transferring a section of `(F'.sheafPushforwardContinuous ...).obj
(K'.yoneda.obj X)` along `(adj'.sheafPullbackIso (Type v) J' K').inv` and
`(Functor.yonedaCompSheafPullbackIso G' K' J').hom` applies `adj'.homEquiv`. -/
lemma sheafPullbackIso_inv_comp_yonedaCompSheafPullbackIso_hom_app_apply
    (X : D') (W : C') (s : F'.obj W ⟶ X) :
    (((adj'.sheafPullbackIso (Type v) J' K').inv.app (K'.yoneda.obj X) ≫
        (Functor.yonedaCompSheafPullbackIso G' K' J').hom.app X).hom.app (Opposite.op W)) s =
      adj'.homEquiv W X s :=
  congrArg (fun e ↦ (e.hom.hom.app (Opposite.op W)) s)
    (sheafPullbackIso_symm_trans_yonedaCompSheafPullbackIso_eq adj' J' K' X)

include adj' hF' in
/-- Inverse of `sheafPullbackIso_inv_comp_yonedaCompSheafPullbackIso_hom_app_apply`. -/
lemma yonedaCompSheafPullbackIso_inv_comp_sheafPullbackIso_hom_app_apply
    (X : D') (W : C') (t : W ⟶ G'.obj X) :
    (((Functor.yonedaCompSheafPullbackIso G' K' J').inv.app X ≫
        (adj'.sheafPullbackIso (Type v) J' K').hom.app (K'.yoneda.obj X)).hom.app
      (Opposite.op W)) t =
      (adj'.homEquiv W X).symm t :=
  congrArg (fun e ↦ (e.inv.hom.app (Opposite.op W)) t)
    (sheafPullbackIso_symm_trans_yonedaCompSheafPullbackIso_eq adj' J' K' X)

end Yoneda

end

end Adjunction

end CategoryTheory
