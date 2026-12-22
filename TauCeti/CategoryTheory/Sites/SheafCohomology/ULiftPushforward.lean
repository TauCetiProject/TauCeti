/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Over.Extension
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULiftFreeYoneda

import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Sites.Over.Abelian

/-!
# Cohomology with universe-lifted coefficients along a functor of sites

Let `(C, J)` and `(D, K)` be sites whose morphisms live in the universe `v`, and consider abelian
sheaves with values in a universe `max w v` for which sheafification exists. The cohomology of an
object `U` with coefficients in such a sheaf `F` is `Hⁿ(U, F) = Extⁿ(ℤ_U, F)`, where `ℤ_U` is the
free abelian sheaf `TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor`. This file compares these
groups along a functor of sites and with Mathlib's cohomology `CategoryTheory.Sheaf.H` of a site.

Let `u : C ⥤ D` be continuous and cocontinuous, so that restriction of sheaves
`u_* F = F(u(-))` is exact. There is a canonical morphism `ℤ_V ⟶ u_* ℤ_{u(V)}`, and restricting a
class along `u` and precomposing with it gives a map

`Hⁿ(u(V), F) ⟶ Hⁿ(V, u_* F)`

(`extUliftFreeYonedaSheafPushforward`), natural in `V` and in `F`, which in degree zero is the
identity of `F(u(V))`. It is bijective as soon as `u_*` has an exact left adjoint
(`bijective_extUliftFreeYonedaSheafPushforward`). This holds for the forgetful functor of a
localized site and for the functor `Over.map g : Over X ⥤ Over Y` of a morphism `g : X ⟶ Y`, so
the cohomology of an object may be computed on any localized site containing it.

Over a terminal object `T`, the free sheaf `ℤ_T` is the constant sheaf `ℤ`, so `Hⁿ(T, F)` is the
cohomology of the site.

These are the counterparts, for coefficients in a larger universe, of the comparisons in
`TauCeti.CategoryTheory.Sites.SheafCohomology.Over` and
`TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal`.

## Main declarations

* `TauCeti.CategoryTheory.uliftFreeYonedaSheafToPushforward`: the morphism `ℤ_V ⟶ u_* ℤ_{u(V)}`;
* `TauCeti.CategoryTheory.extUliftFreeYonedaSheafPushforward`: the map
  `Hⁿ(u(V), F) ⟶ Hⁿ(V, u_* F)`;
* `TauCeti.CategoryTheory.bijective_extUliftFreeYonedaSheafPushforward`: it is bijective when `u_*`
  has an exact left adjoint;
* `TauCeti.CategoryTheory.bijective_extUliftFreeYonedaSheafPushforward_overForget` and
  `TauCeti.CategoryTheory.bijective_extUliftFreeYonedaSheafPushforward_overMap`: the two cases of
  localized sites;
* `TauCeti.CategoryTheory.extUliftFreeYonedaSheafEquivH`: `Hⁿ(T, F) ≃+ Hⁿ(F)` for `T` terminal.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w₁ w₂ w v u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
  (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [u.IsContinuous J K] [u.IsCocontinuous J K]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]

/-- Restriction of abelian sheaves along a continuous and cocontinuous functor preserves finite
colimits: it preserves finite limits, and epimorphisms because they are locally surjective. -/
instance preservesFiniteColimits_sheafPushforwardContinuous_addCommGrpCat :
    PreservesFiniteColimits (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K) := by
  have : (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).PreservesEpimorphisms :=
    ⟨fun φ _ ↦ by
      have := Sheaf.isLocallySurjective_of_epi_addCommGrp φ
      infer_instance⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels
    (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end CategoryTheory.Functor

namespace TauCeti.CategoryTheory

noncomputable section

section pushforward

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
  (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]

section

variable [HasWeakSheafify J AddCommGrpCat.{max w v}] [HasWeakSheafify K AddCommGrpCat.{max w v}]

/-- The canonical morphism `ℤ_V ⟶ u_* ℤ_{u(V)}` of free abelian sheaves along a continuous functor
`u`. It corresponds to the canonical section of `ℤ_{u(V)}` over `u(V)`. -/
def uliftFreeYonedaSheafToPushforward (V : C) :
    (uliftFreeYonedaSheafFunctor.{w} J).obj V ⟶
      (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).obj
        ((uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj V)) :=
  (uliftFreeYonedaSheafSectionsEquiv J V _).symm
    (uliftFreeYonedaSheafSectionsEquiv K (u.obj V) _ (𝟙 _))

/-- The section of `u_* ℤ_{u(V)}` over `V` corresponding to the canonical morphism
`ℤ_V ⟶ u_* ℤ_{u(V)}` is the canonical section of `ℤ_{u(V)}` over `u(V)`. -/
lemma uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafToPushforward (V : C) :
    uliftFreeYonedaSheafSectionsEquiv J V _ (uliftFreeYonedaSheafToPushforward.{w} u J K V) =
      uliftFreeYonedaSheafSectionsEquiv K (u.obj V) _ (𝟙 _) :=
  (uliftFreeYonedaSheafSectionsEquiv J V _).apply_symm_apply _

/-- Restricting a morphism `ℤ_{u(V)} ⟶ F` along `u` and precomposing with the canonical morphism
`ℤ_V ⟶ u_* ℤ_{u(V)}` does not change the corresponding section of `F` over `u(V)`. -/
lemma uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafToPushforward_comp_map {V : C}
    {F : Sheaf K AddCommGrpCat.{max w v}}
    (f : (uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj V) ⟶ F) :
    uliftFreeYonedaSheafSectionsEquiv J V
        ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).obj F)
        (uliftFreeYonedaSheafToPushforward u J K V ≫
          (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).map f) =
      uliftFreeYonedaSheafSectionsEquiv K (u.obj V) F f := by
  rw [uliftFreeYonedaSheafSectionsEquiv_naturality_right,
    uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafToPushforward]
  exact (uliftFreeYonedaSheafSectionsEquiv_naturality_right K (𝟙 _) f).symm.trans
    (congrArg _ (Category.id_comp f))

/-- The canonical morphism `ℤ_V ⟶ u_* ℤ_{u(V)}` is natural in `V`. -/
@[reassoc]
lemma uliftFreeYonedaSheafToPushforward_naturality {V W : C} (i : V ⟶ W) :
    (uliftFreeYonedaSheafFunctor.{w} J).map i ≫ uliftFreeYonedaSheafToPushforward u J K W =
      uliftFreeYonedaSheafToPushforward u J K V ≫
        (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).map
          ((uliftFreeYonedaSheafFunctor.{w} K).map (u.map i)) := by
  apply (uliftFreeYonedaSheafSectionsEquiv J V _).injective
  rw [uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafToPushforward_comp_map,
    uliftFreeYonedaSheafSectionsEquiv_naturality_left,
    uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafToPushforward,
    ← Category.comp_id ((uliftFreeYonedaSheafFunctor.{w} K).map _),
    uliftFreeYonedaSheafSectionsEquiv_naturality_left]
  -- restriction in `u_* ℤ_{u(W)}` along `i` is restriction in `ℤ_{u(W)}` along `u(i)`
  rfl

end

variable [HasSheafify J AddCommGrpCat.{max w v}] [HasSheafify K AddCommGrpCat.{max w v}]
  [HasExt.{w₁} (Sheaf J AddCommGrpCat.{max w v})] [HasExt.{w₂} (Sheaf K AddCommGrpCat.{max w v})]
  [PreservesFiniteColimits (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K)]

/-- The map `Hⁿ(u(V), F) ⟶ Hⁿ(V, u_* F)` of cohomology with universe-lifted coefficients along a
continuous functor `u` for which restriction `u_*` of abelian sheaves is exact: restrict a class
along `u` and precompose with the canonical morphism `ℤ_V ⟶ u_* ℤ_{u(V)}`. -/
def extUliftFreeYonedaSheafPushforward (F : Sheaf K AddCommGrpCat.{max w v}) (V : C) (n : ℕ) :
    Ext.{w₂} ((uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj V)) F n →+
      Ext.{w₁} ((uliftFreeYonedaSheafFunctor.{w} J).obj V)
        ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).obj F) n :=
  ((Ext.mk₀ (uliftFreeYonedaSheafToPushforward u J K V)).precomp _ (zero_add n)).comp
    ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).mapExtAddHom _ F n)

lemma extUliftFreeYonedaSheafPushforward_apply {F : Sheaf K AddCommGrpCat.{max w v}} {V : C}
    {n : ℕ} (x : Ext.{w₂} ((uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj V)) F n) :
    extUliftFreeYonedaSheafPushforward.{w₁} u J K F V n x =
      (Ext.mk₀ (uliftFreeYonedaSheafToPushforward u J K V)).comp
        (x.mapExactFunctor (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K))
        (zero_add n) :=
  (rfl)

/-- The map `Hⁿ(u(V), F) ⟶ Hⁿ(V, u_* F)` commutes with restriction along morphisms `V ⟶ W`. -/
lemma extUliftFreeYonedaSheafPushforward_mk₀_map_comp {F : Sheaf K AddCommGrpCat.{max w v}}
    {V W : C} (i : V ⟶ W) {n : ℕ}
    (x : Ext.{w₂} ((uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj W)) F n) :
    extUliftFreeYonedaSheafPushforward.{w₁} u J K F V n
        ((Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} K).map (u.map i))).comp x (zero_add n)) =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map i)).comp
        (extUliftFreeYonedaSheafPushforward.{w₁} u J K F W n x) (zero_add n) := by
  rw [extUliftFreeYonedaSheafPushforward_apply, extUliftFreeYonedaSheafPushforward_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀_assoc, uliftFreeYonedaSheafToPushforward_naturality]

/-- The map `Hⁿ(u(V), F) ⟶ Hⁿ(V, u_* F)` commutes with composition with `Ext` classes of coefficient
sheaves, which are restricted along `u`. -/
lemma extUliftFreeYonedaSheafPushforward_comp {F G : Sheaf K AddCommGrpCat.{max w v}} {V : C}
    {n p m : ℕ} (x : Ext.{w₂} ((uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj V)) F n)
    (β : Ext.{w₂} F G p) (h : n + p = m) :
    extUliftFreeYonedaSheafPushforward.{w₁} u J K G V m (x.comp β h) =
      (extUliftFreeYonedaSheafPushforward.{w₁} u J K F V n x).comp
        (β.mapExactFunctor (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K)) h := by
  rw [extUliftFreeYonedaSheafPushforward_apply, extUliftFreeYonedaSheafPushforward_apply,
    Ext.mapExactFunctor_comp, Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

/-- In degree zero, the map `H⁰(u(V), F) ⟶ H⁰(V, u_* F)` is the identity of the sections of `F` over
`u(V)`. -/
lemma extZeroUliftFreeYonedaSheafEquiv_extUliftFreeYonedaSheafPushforward
    {F : Sheaf K AddCommGrpCat.{max w v}} {V : C}
    (x : Ext.{w₂} ((uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj V)) F 0) :
    extZeroUliftFreeYonedaSheafEquiv
        ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).obj F) V
        (extUliftFreeYonedaSheafPushforward.{w₁} u J K F V 0 x) =
      extZeroUliftFreeYonedaSheafEquiv F (u.obj V) x := by
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  rw [extZeroUliftFreeYonedaSheafEquiv_apply, extZeroUliftFreeYonedaSheafEquiv_apply,
    AddEquiv.apply_symm_apply, Ext.addEquiv₀_symm_apply, extUliftFreeYonedaSheafPushforward_apply,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, ← Ext.addEquiv₀_symm_apply,
    AddEquiv.apply_symm_apply,
    uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafToPushforward_comp_map]

variable {u J K} in
omit [HasExt.{w₁} (Sheaf J AddCommGrpCat.{max w v})]
  [HasExt.{w₂} (Sheaf K AddCommGrpCat.{max w v})]
  [PreservesFiniteColimits (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K)] in
/-- A left adjoint of restriction along `u` sends `ℤ_V` to `ℤ_{u(V)}`: both corepresent the
sections over `u(V)`. -/
private lemma isIso_homEquiv_symm_uliftFreeYonedaSheafToPushforward
    {L : Sheaf J AddCommGrpCat.{max w v} ⥤ Sheaf K AddCommGrpCat.{max w v}}
    (adj : L ⊣ u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K) (V : C) :
    IsIso ((adj.homEquiv _ _).symm (uliftFreeYonedaSheafToPushforward u J K V)) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro G
  -- read on sections over `u(V)`, precomposition with the morphism is the identity
  have h : ((adj.homEquiv _ _).trans (uliftFreeYonedaSheafSectionsEquiv J V
      ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).obj G)).toEquiv) ∘
      (fun g ↦ (adj.homEquiv _ _).symm (uliftFreeYonedaSheafToPushforward.{w} u J K V) ≫ g) =
      uliftFreeYonedaSheafSectionsEquiv K (u.obj V) G := by
    funext g
    refine Eq.trans ?_
      (uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafToPushforward_comp_map u J K g)
    exact congrArg (uliftFreeYonedaSheafSectionsEquiv J V _)
      ((adj.homEquiv_naturality_right _ g).trans
        (congrArg (· ≫ _) ((adj.homEquiv _ _).apply_symm_apply _)))
  exact (Function.Bijective.of_comp_iff' (Equiv.bijective _) _).1
    (h ▸ (uliftFreeYonedaSheafSectionsEquiv K (u.obj V) G).bijective)

variable {u J K} in
/-- **Cohomology along a functor of sites.** If restriction `u_*` of abelian sheaves along `u` is
exact and has an exact left adjoint, the map `Hⁿ(u(V), F) ⟶ Hⁿ(V, u_* F)` is bijective. -/
theorem bijective_extUliftFreeYonedaSheafPushforward
    {L : Sheaf J AddCommGrpCat.{max w v} ⥤ Sheaf K AddCommGrpCat.{max w v}}
    [PreservesFiniteLimits L]
    (adj : L ⊣ u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K)
    (F : Sheaf K AddCommGrpCat.{max w v}) (V : C) (n : ℕ) :
    Function.Bijective (extUliftFreeYonedaSheafPushforward.{w₁, w₂} u J K F V n) := by
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  have : L.Additive := adj.left_adjoint_additive
  have := isIso_homEquiv_symm_uliftFreeYonedaSheafToPushforward adj V
  let φ := asIso ((adj.homEquiv _ _).symm (uliftFreeYonedaSheafToPushforward u J K V))
  convert ((TauCeti.extAddEquivOfIso φ.symm (Iso.refl F) n).trans adj.extEquiv).bijective using 1
  ext x
  rw [AddEquiv.trans_apply, TauCeti.extAddEquivOfIso_apply, Iso.refl_hom, Ext.comp_mk₀_id,
    Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀_assoc, extUliftFreeYonedaSheafPushforward_apply]
  congr 2
  exact ((adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)).symm

end pushforward

/-! ### Localized sites -/

section over

variable {C : Type u₁} [Category.{v} C] (J : GrothendieckTopology C)

/-- `AddCommGrpCat.{max w v}` has exact coproducts indexed by types in the universe `v`. -/
local instance : AB4OfSize.{v} AddCommGrpCat.{max w v} :=
  AB4OfSize_shrink.{v, w} AddCommGrpCat.{max w v}

section forget

variable [HasSheafify J AddCommGrpCat.{max w v}] (X : C)
  [HasSheafify (J.over X) AddCommGrpCat.{max w v}]
  [HasExt.{w₁} (Sheaf (J.over X) AddCommGrpCat.{max w v})]
  [HasExt.{w₂} (Sheaf J AddCommGrpCat.{max w v})]

/-- **Cohomology on a localized site.** For `V : Over X`, the map
`Hⁿ(V.left, F) ⟶ Hⁿ(V, F.over X)` to the cohomology of the restricted sheaf on the localized site
is bijective. -/
theorem bijective_extUliftFreeYonedaSheafPushforward_overForget
    (F : Sheaf J AddCommGrpCat.{max w v}) (V : Over X) (n : ℕ) :
    Function.Bijective
      (extUliftFreeYonedaSheafPushforward.{w₁, w₂} (Over.forget X) (J.over X) J F V n) :=
  bijective_extUliftFreeYonedaSheafPushforward
    ((Over.forget X).sheafAdjunctionContinuous _ (J.over X) J) F V n

end forget

variable {X Y : C} (g : X ⟶ Y) [HasSheafify (J.over X) AddCommGrpCat.{max w v}]
  [HasSheafify (J.over Y) AddCommGrpCat.{max w v}]
  [HasExt.{w₁} (Sheaf (J.over X) AddCommGrpCat.{max w v})]
  [HasExt.{w₂} (Sheaf (J.over Y) AddCommGrpCat.{max w v})]

/-- **Independence of the base.** For a morphism `g : X ⟶ Y` and `V : Over X`, the map
`Hⁿ((Over.map g).obj V, F) ⟶ Hⁿ(V, (J.overMapPullback _ g).obj F)` from the cohomology of a sheaf
on the localized site at `Y` to the cohomology of its restriction to the localized site at `X` is
bijective. -/
theorem bijective_extUliftFreeYonedaSheafPushforward_overMap
    (F : Sheaf (J.over Y) AddCommGrpCat.{max w v}) (V : Over X) (n : ℕ) :
    Function.Bijective
      (extUliftFreeYonedaSheafPushforward.{w₁, w₂} (Over.map g) (J.over X) (J.over Y) F V n) := by
  -- `Over.map g` is an equivalence onto the slice of `Over Y` over `g`, followed by the forgetful
  -- functor of that slice.
  have : (Over.mk g).iteratedSliceEquiv.inverse.IsDenseSubsite (J.over X)
      ((J.over Y).over (Over.mk g)) :=
    inferInstanceAs ((Over.mk g).iteratedSliceEquiv.inverse.IsDenseSubsite
      (J.over (Over.mk g).left) _)
  let E := (Over.mk g).iteratedSliceEquiv.sheafCongr ((J.over Y).over (Over.mk g)) (J.over X)
    AddCommGrpCat.{max w v}
  let adj := (E.symm.toAdjunction.comp
    ((Over.forget (Over.mk g)).sheafAdjunctionContinuous AddCommGrpCat.{max w v}
      ((J.over Y).over (Over.mk g)) (J.over Y))).ofNatIsoRight
    (Iso.refl _ : _ ≅ (Over.map g).sheafPushforwardContinuous AddCommGrpCat.{max w v}
      (J.over X) (J.over Y))
  exact bijective_extUliftFreeYonedaSheafPushforward adj F V n

end over

/-! ### Terminal objects -/

section terminal

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{max w v}] {T : C} (hT : IsTerminal T)

/-- The constant sheaf `ℤ` corepresents the sections over a terminal object. -/
private def constantSheafCorepresentableBy :
    ((sheafSections J AddCommGrpCat.{max w v}).obj (op T) ⋙ forget AddCommGrpCat).CorepresentableBy
      ((constantSheaf J AddCommGrpCat.{max w v}).obj (AddCommGrpCat.of (ULift ℤ))) :=
  ((constantSheafAdj J AddCommGrpCat.{max w v} hT).corepresentableBy _).ofIso
    (Functor.isoWhiskerLeft _ AddCommGrpCat.coyonedaObjIsoForget)

/-- The free abelian sheaf on an object `U` corepresents the sections over `U`. -/
def uliftFreeYonedaSheafCorepresentableBy (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{max w v}] (U : C) :
    ((sheafSections J AddCommGrpCat.{max w v}).obj (op U) ⋙ forget AddCommGrpCat).CorepresentableBy
      ((uliftFreeYonedaSheafFunctor.{w} J).obj U) where
  homEquiv := (uliftFreeYonedaSheafSectionsEquiv J U _).toEquiv
  homEquiv_comp g f := uliftFreeYonedaSheafSectionsEquiv_naturality_right J f g

/-- The bijection of `uliftFreeYonedaSheafCorepresentableBy` is
`uliftFreeYonedaSheafSectionsEquiv`. -/
lemma uliftFreeYonedaSheafCorepresentableBy_homEquiv (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{max w v}] (U : C) {F : Sheaf J AddCommGrpCat.{max w v}}
    (f : (uliftFreeYonedaSheafFunctor.{w} J).obj U ⟶ F) :
    (uliftFreeYonedaSheafCorepresentableBy J U).homEquiv f =
      uliftFreeYonedaSheafSectionsEquiv J U F f :=
  (rfl)

/-- The free abelian sheaf `ℤ_T` on a terminal object `T` is the constant sheaf `ℤ`. -/
def uliftFreeYonedaSheafIsoConstant :
    (uliftFreeYonedaSheafFunctor.{w} J).obj T ≅
      (constantSheaf J AddCommGrpCat.{max w v}).obj (AddCommGrpCat.of (ULift ℤ)) :=
  (uliftFreeYonedaSheafCorepresentableBy J T).uniqueUpToIso (constantSheafCorepresentableBy hT)

/-- Under the identification of `ℤ_T` with the constant sheaf `ℤ`, the section over `T` of a
morphism out of `ℤ_T` is the image of `1`. -/
lemma uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafIsoConstant_inv_comp
    {F : Sheaf J AddCommGrpCat.{max w v}} (f : (uliftFreeYonedaSheafFunctor.{w} J).obj T ⟶ F) :
    AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafAdj J AddCommGrpCat.{max w v} hT).homEquiv _ _
          ((uliftFreeYonedaSheafIsoConstant hT).inv ≫ f)) =
      uliftFreeYonedaSheafSectionsEquiv J T F f := by
  let c := constantSheafCorepresentableBy (J := J) hT
  have hc : (uliftFreeYonedaSheafIsoConstant hT).inv =
      c.homEquiv.symm ((uliftFreeYonedaSheafCorepresentableBy J T).homEquiv (𝟙 _)) := rfl
  -- the left side is the bijection of the corepresentation by the constant sheaf
  change c.homEquiv ((uliftFreeYonedaSheafIsoConstant hT).inv ≫ f) = _
  rw [hc, c.homEquiv_comp, Equiv.apply_symm_apply, uliftFreeYonedaSheafCorepresentableBy_homEquiv]
  exact (uliftFreeYonedaSheafSectionsEquiv_naturality_right J (𝟙 _) f).symm.trans
    (congrArg _ (Category.id_comp f))

variable [HasExt.{w₁} (Sheaf J AddCommGrpCat.{max w v})]

/-- The cohomology `Hⁿ(T, F)` of a terminal object `T` is the cohomology `Hⁿ(F)` of the site. -/
def extUliftFreeYonedaSheafEquivH (F : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    Ext.{w₁} ((uliftFreeYonedaSheafFunctor.{w} J).obj T) F n ≃+ F.H n :=
  TauCeti.extAddEquivOfIso (uliftFreeYonedaSheafIsoConstant hT) (Iso.refl F) n

lemma extUliftFreeYonedaSheafEquivH_apply {F : Sheaf J AddCommGrpCat.{max w v}} {n : ℕ}
    (x : Ext.{w₁} ((uliftFreeYonedaSheafFunctor.{w} J).obj T) F n) :
    extUliftFreeYonedaSheafEquivH hT F n x =
      (Ext.mk₀ (uliftFreeYonedaSheafIsoConstant hT).inv).comp x (zero_add n) := by
  simp [extUliftFreeYonedaSheafEquivH]

/-- The comparison `Hⁿ(T, F) ≃+ Hⁿ(F)` commutes with composition with `Ext` classes of coefficient
sheaves. -/
lemma extUliftFreeYonedaSheafEquivH_comp {F G : Sheaf J AddCommGrpCat.{max w v}} {n p m : ℕ}
    (x : Ext.{w₁} ((uliftFreeYonedaSheafFunctor.{w} J).obj T) F n) (β : Ext.{w₁} F G p)
    (h : n + p = m) :
    extUliftFreeYonedaSheafEquivH hT G m (x.comp β h) =
      Ext.comp (extUliftFreeYonedaSheafEquivH hT F n x) β h := by
  rw [extUliftFreeYonedaSheafEquivH_apply, extUliftFreeYonedaSheafEquivH_apply,
    Ext.comp_assoc _ _ _ (zero_add n) h (by lia)]

/-- In degree zero, the comparison `H⁰(T, F) ≃+ H⁰(F)` is the identity of the sections over `T`. -/
lemma equiv₀_extUliftFreeYonedaSheafEquivH {F : Sheaf J AddCommGrpCat.{max w v}}
    (x : Ext.{w₁} ((uliftFreeYonedaSheafFunctor.{w} J).obj T) F 0) :
    Sheaf.H.equiv₀ F hT (extUliftFreeYonedaSheafEquivH hT F 0 x) =
      extZeroUliftFreeYonedaSheafEquiv F T x := by
  rw [extUliftFreeYonedaSheafEquivH_apply, extZeroUliftFreeYonedaSheafEquiv_apply,
    ← uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafIsoConstant_inv_comp hT]
  exact congrArg (fun a ↦ AddCommGrpCat.uliftZMultiplesAddEquiv _
    ((constantSheafAdj J AddCommGrpCat.{max w v} hT).homEquiv _ _ a))
    (TauCeti.ext_addEquiv₀_mk₀_comp _ _)

end terminal

end

end TauCeti.CategoryTheory
