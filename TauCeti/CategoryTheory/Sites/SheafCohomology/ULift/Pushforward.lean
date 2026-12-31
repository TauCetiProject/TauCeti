/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Over.Extension
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.FreeYoneda
import TauCeti.Algebra.Category.Grp.AB

/-!
# Cohomology with universe-lifted coefficients along a functor of sites

Let `(C, J)` and `(D, K)` be sites whose morphisms live in the universe `v`, and consider abelian
sheaves with values in a universe `max w v` for which sheafification exists. The cohomology of an
object `U` with coefficients in such a sheaf `F` is `Hⁿ(U, F) = Extⁿ(ℤ_U, F)`, where `ℤ_U` is the
free abelian sheaf `TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor`. This file compares these
groups along a functor of sites.

Let `u : C ⥤ D` be continuous and cocontinuous, so that restriction of sheaves
`u_* F = F(u(-))` is exact. There is a canonical morphism `ℤ_V ⟶ u_* ℤ_{u(V)}`, and restricting a
class along `u` and precomposing with it gives a map

`Hⁿ(u(V), F) ⟶ Hⁿ(V, u_* F)`

(`extUliftFreeYonedaSheafPushforward`), natural in `V` and in `F`, which in degree zero is the
identity of `F(u(V))`. It is bijective as soon as `u_*` has an exact left adjoint
(`CategoryTheory.Adjunction.extUliftFreeYonedaSheafPushforward_bijective`), because any left adjoint
of `u_*` sends `ℤ_V` to `ℤ_{u(V)}` (`CategoryTheory.Adjunction.uliftFreeYonedaSheafIso`). Such an
adjoint exists for the forgetful functor of a localized site and for the functor
`Over.map g : Over X ⥤ Over Y` of a morphism `g : X ⟶ Y`, so the cohomology of an object may be
computed on any localized site containing it.

This is the counterpart, for coefficients in a larger universe, of the comparison in
`TauCeti.CategoryTheory.Sites.SheafCohomology.Over`. The comparison of the cohomology of a terminal
object with Mathlib's `CategoryTheory.Sheaf.H` is in
`TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal`.

## Main declarations

* `CategoryTheory.Functor.uliftFreeYonedaSheafToPushforward`: the morphism `ℤ_V ⟶ u_* ℤ_{u(V)}`;
* `CategoryTheory.Functor.extUliftFreeYonedaSheafPushforward`: the map
  `Hⁿ(u(V), F) ⟶ Hⁿ(V, u_* F)`;
* `CategoryTheory.Adjunction.uliftFreeYonedaSheafIso`: a left adjoint `L` of `u_*` sends `ℤ_V` to
  `ℤ_{u(V)}`;
* `CategoryTheory.Adjunction.isIso_uliftFreeYonedaSheafToPushforward`: `ℤ_V ⟶ u_* ℤ_{u(V)}` is an
  isomorphism when `u_*` has a fully faithful left adjoint, with the instance
  `CategoryTheory.Functor.isIso_uliftFreeYonedaSheafToPushforward` when `u_*` is an equivalence, for
  instance when `u` is a dense subsite;
* `CategoryTheory.Adjunction.extUliftFreeYonedaSheafPushforward_bijective`: the map on cohomology is
  bijective when `u_*` has an exact left adjoint;
* `TauCeti.CategoryTheory.extUliftFreeYonedaSheafPushforward_bijective_overForget` and
  `TauCeti.CategoryTheory.extUliftFreeYonedaSheafPushforward_bijective_overMap`: the two cases of
  localized sites, the second through
  `TauCeti.CategoryTheory.extUliftFreeYonedaSheafPushforward_bijective_of_equivalence_over`, for a
  site equivalent to a localized site.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w₁ w₂ w v u₁ u₂

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory

noncomputable section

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
@[simp]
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
@[simp]
lemma extZeroUliftFreeYonedaSheafEquiv_extUliftFreeYonedaSheafPushforward
    {F : Sheaf K AddCommGrpCat.{max w v}} {V : C}
    (x : Ext.{w₂} ((uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj V)) F 0) :
    extZeroUliftFreeYonedaSheafEquiv
        ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).obj F) V
        (extUliftFreeYonedaSheafPushforward.{w₁} u J K F V 0 x) =
      extZeroUliftFreeYonedaSheafEquiv F (u.obj V) x := by
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  rw [Ext.addEquiv₀_symm_apply, extUliftFreeYonedaSheafPushforward_apply, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀, extZeroUliftFreeYonedaSheafEquiv_apply,
    extZeroUliftFreeYonedaSheafEquiv_apply, Ext.addEquiv₀_mk₀, Ext.addEquiv₀_mk₀,
    uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafToPushforward_comp_map]

end

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open TauCeti.CategoryTheory

noncomputable section

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
  {u : C ⥤ D} {J : GrothendieckTopology C} {K : GrothendieckTopology D} [u.IsContinuous J K]
  {L : Sheaf J AddCommGrpCat.{max w v} ⥤ Sheaf K AddCommGrpCat.{max w v}}
  (adj : L ⊣ u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K)

section

variable [HasWeakSheafify J AddCommGrpCat.{max w v}] [HasWeakSheafify K AddCommGrpCat.{max w v}]

/-- The morphism `L ℤ_V ⟶ ℤ_{u(V)}` adjoint to the canonical morphism `ℤ_V ⟶ u_* ℤ_{u(V)}` is an
isomorphism, for every left adjoint `L` of restriction `u_*` along `u`: both sheaves corepresent
the sections over `u(V)`. -/
lemma isIso_homEquiv_symm_uliftFreeYonedaSheafToPushforward (V : C) :
    IsIso ((adj.homEquiv _ _).symm (u.uliftFreeYonedaSheafToPushforward J K V)) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro G
  -- read on sections over `u(V)`, precomposition with the morphism is the identity
  have h : ((adj.homEquiv _ _).trans (uliftFreeYonedaSheafSectionsEquiv J V
      ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).obj G)).toEquiv) ∘
      (fun g ↦ (adj.homEquiv _ _).symm (u.uliftFreeYonedaSheafToPushforward.{w} J K V) ≫ g) =
      uliftFreeYonedaSheafSectionsEquiv K (u.obj V) G := by
    funext g
    refine Eq.trans ?_
      (u.uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafToPushforward_comp_map J K g)
    exact congrArg (uliftFreeYonedaSheafSectionsEquiv J V _)
      ((adj.homEquiv_naturality_right _ g).trans
        (congrArg (· ≫ _) ((adj.homEquiv _ _).apply_symm_apply _)))
  exact (Function.Bijective.of_comp_iff' (Equiv.bijective _) _).1
    (h ▸ (uliftFreeYonedaSheafSectionsEquiv K (u.obj V) G).bijective)

/-- A left adjoint `L` of restriction `u_*` along `u` sends the free abelian sheaf `ℤ_V` to
`ℤ_{u(V)}`. The isomorphism is adjoint to the canonical morphism `ℤ_V ⟶ u_* ℤ_{u(V)}`. -/
def uliftFreeYonedaSheafIso (V : C) :
    L.obj ((uliftFreeYonedaSheafFunctor.{w} J).obj V) ≅
      (uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj V) :=
  have := adj.isIso_homEquiv_symm_uliftFreeYonedaSheafToPushforward V
  asIso ((adj.homEquiv _ _).symm (u.uliftFreeYonedaSheafToPushforward J K V))

lemma uliftFreeYonedaSheafIso_hom (V : C) :
    (adj.uliftFreeYonedaSheafIso V).hom =
      (adj.homEquiv _ _).symm (u.uliftFreeYonedaSheafToPushforward J K V) :=
  (rfl)

/-- The isomorphism `L ℤ_V ≅ ℤ_{u(V)}` is adjoint to the canonical morphism
`ℤ_V ⟶ u_* ℤ_{u(V)}`. -/
@[simp]
lemma homEquiv_uliftFreeYonedaSheafIso_hom (V : C) :
    adj.homEquiv _ _ (adj.uliftFreeYonedaSheafIso V).hom =
      u.uliftFreeYonedaSheafToPushforward J K V := by
  rw [uliftFreeYonedaSheafIso_hom, Equiv.apply_symm_apply]

/-- A morphism `ℤ_{u(V)} ⟶ F` and its composite with `L ℤ_V ≅ ℤ_{u(V)}`, transposed to a morphism
`ℤ_V ⟶ u_* F`, correspond to the same section of `F` over `u(V)`. -/
lemma uliftFreeYonedaSheafSectionsEquiv_homEquiv_uliftFreeYonedaSheafIso_hom_comp {V : C}
    {F : Sheaf K AddCommGrpCat.{max w v}}
    (f : (uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj V) ⟶ F) :
    uliftFreeYonedaSheafSectionsEquiv J V
        ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).obj F)
        (adj.homEquiv _ _ ((adj.uliftFreeYonedaSheafIso V).hom ≫ f)) =
      uliftFreeYonedaSheafSectionsEquiv K (u.obj V) F f := by
  rw [adj.homEquiv_naturality_right, homEquiv_uliftFreeYonedaSheafIso_hom,
    Functor.uliftFreeYonedaSheafSectionsEquiv_uliftFreeYonedaSheafToPushforward_comp_map]

/-- The isomorphism `L ℤ_V ≅ ℤ_{u(V)}` is natural in `V`. -/
@[reassoc]
lemma uliftFreeYonedaSheafIso_hom_naturality {V W : C} (i : V ⟶ W) :
    L.map ((uliftFreeYonedaSheafFunctor.{w} J).map i) ≫ (adj.uliftFreeYonedaSheafIso W).hom =
      (adj.uliftFreeYonedaSheafIso V).hom ≫
        (uliftFreeYonedaSheafFunctor.{w} K).map (u.map i) := by
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
    homEquiv_uliftFreeYonedaSheafIso_hom, homEquiv_uliftFreeYonedaSheafIso_hom,
    Functor.uliftFreeYonedaSheafToPushforward_naturality]

include adj in
/-- If restriction `u_*` along `u` has a fully faithful left adjoint, it sends `ℤ_{u(V)}` to `ℤ_V`:
the canonical morphism `ℤ_V ⟶ u_* ℤ_{u(V)}` is an isomorphism. -/
lemma isIso_uliftFreeYonedaSheafToPushforward [L.Full] [L.Faithful] (V : C) :
    IsIso (u.uliftFreeYonedaSheafToPushforward.{w} J K V) := by
  rw [← adj.homEquiv_uliftFreeYonedaSheafIso_hom, adj.homEquiv_unit]
  infer_instance

end

variable [HasSheafify J AddCommGrpCat.{max w v}] [HasSheafify K AddCommGrpCat.{max w v}]
  [HasExt.{w₁} (Sheaf J AddCommGrpCat.{max w v})] [HasExt.{w₂} (Sheaf K AddCommGrpCat.{max w v})]
  [PreservesFiniteColimits (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K)]

include adj in
/-- **Cohomology along a functor of sites.** If restriction `u_*` of abelian sheaves along `u` is
exact and has an exact left adjoint, the map `Hⁿ(u(V), F) ⟶ Hⁿ(V, u_* F)` is bijective. -/
theorem extUliftFreeYonedaSheafPushforward_bijective [PreservesFiniteLimits L]
    (F : Sheaf K AddCommGrpCat.{max w v}) (V : C) (n : ℕ) :
    Function.Bijective (u.extUliftFreeYonedaSheafPushforward.{w₁, w₂} J K F V n) := by
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  have : L.Additive := adj.left_adjoint_additive
  -- Transposing a class along `adj` and `L ℤ_V ≅ ℤ_{u(V)}` is restricting it along `u`.
  have h (x : Ext.{w₂} ((uliftFreeYonedaSheafFunctor.{w} K).obj (u.obj V)) F n) :
      adj.extEquiv ((Ext.mk₀ (adj.uliftFreeYonedaSheafIso V).hom).comp x (zero_add n)) =
        u.extUliftFreeYonedaSheafPushforward.{w₁, w₂} J K F V n x := by
    rw [Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.mk₀_comp_mk₀_assoc, Functor.extUliftFreeYonedaSheafPushforward_apply,
      ← adj.homEquiv_uliftFreeYonedaSheafIso_hom, adj.homEquiv_unit]
  have h' : ⇑(u.extUliftFreeYonedaSheafPushforward.{w₁, w₂} J K F V n) = adj.extEquiv ∘
      TauCeti.extAddEquivOfIso (adj.uliftFreeYonedaSheafIso V).symm (Iso.refl F) n := by
    funext x
    simp [← h, TauCeti.extAddEquivOfIso_apply]
  rw [h']
  exact adj.extEquiv.bijective.comp (AddEquiv.bijective _)

end

end CategoryTheory.Adjunction

/-! ### Equivalent sites -/

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
  (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).IsEquivalence]

/-- If restriction `u_*` of abelian sheaves along `u` is an equivalence, for instance if `u` is a
dense subsite, it sends the free abelian sheaf `ℤ_{u(V)}` to `ℤ_V`: the canonical morphism
`ℤ_V ⟶ u_* ℤ_{u(V)}` is an isomorphism. -/
instance isIso_uliftFreeYonedaSheafToPushforward
    [HasWeakSheafify J AddCommGrpCat.{max w v}] [HasWeakSheafify K AddCommGrpCat.{max w v}]
    (V : C) :
    IsIso (u.uliftFreeYonedaSheafToPushforward.{w} J K V) :=
  (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).asEquivalence.symm.toAdjunction
    |>.isIso_uliftFreeYonedaSheafToPushforward V

end CategoryTheory.Functor

namespace TauCeti.CategoryTheory

/-! ### Localized sites -/

section over

variable {C : Type u₁} [Category.{v} C] (J : GrothendieckTopology C)

section forget

variable [HasSheafify J AddCommGrpCat.{max w v}] (X : C)
  [HasSheafify (J.over X) AddCommGrpCat.{max w v}]
  [HasExt.{w₁} (Sheaf (J.over X) AddCommGrpCat.{max w v})]
  [HasExt.{w₂} (Sheaf J AddCommGrpCat.{max w v})]

/-- **Cohomology on a localized site.** For `V : Over X`, the map
`Hⁿ(V.left, F) ⟶ Hⁿ(V, F.over X)` to the cohomology of the restricted sheaf on the localized site
is bijective. -/
theorem extUliftFreeYonedaSheafPushforward_bijective_overForget
    (F : Sheaf J AddCommGrpCat.{max w v}) (V : Over X) (n : ℕ) :
    Function.Bijective
      ((Over.forget X).extUliftFreeYonedaSheafPushforward.{w₁, w₂} (J.over X) J F V n) :=
  ((Over.forget X).sheafAdjunctionContinuous _ (J.over X) J)
    |>.extUliftFreeYonedaSheafPushforward_bijective F V n

end forget

section equivalence

variable [HasSheafify J AddCommGrpCat.{max w v}] {X : C} {C' : Type u₂} [Category.{v} C']
  (J' : GrothendieckTopology C') [HasSheafify J' AddCommGrpCat.{max w v}] (e : C' ≌ Over X)
  [e.functor.IsDenseSubsite J' (J.over X)] {u : C' ⥤ C} [u.IsContinuous J' J]
  [PreservesFiniteColimits (u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J' J)]
  [HasExt.{w₁} (Sheaf J' AddCommGrpCat.{max w v})] [HasExt.{w₂} (Sheaf J AddCommGrpCat.{max w v})]

/-- **Cohomology on a site equivalent to a localized site.** Let `e : C' ≌ Over X` identify a site
`(C', J')` with the localized site `J.over X`, and let `u : C' ⥤ C` be isomorphic to `e` followed by
the forgetful functor `Over X ⥤ C`. For `V : C'`, the map `Hⁿ(u(V), F) ⟶ Hⁿ(V, u_* F)` is
bijective. -/
theorem extUliftFreeYonedaSheafPushforward_bijective_of_equivalence_over
    (i : e.functor ⋙ Over.forget X ≅ u) (F : Sheaf J AddCommGrpCat.{max w v}) (V : C') (n : ℕ) :
    Function.Bijective (u.extUliftFreeYonedaSheafPushforward.{w₁, w₂} J' J F V n) := by
  -- Restriction along `u` is restriction to the localized site followed by the equivalence `e`,
  -- so it has as exact left adjoint the inverse of `e` followed by extension from the localized
  -- site. Restating the density of `e.functor` through `e.symm` lets instance search find the
  -- continuity of `e.inverse`.
  have : e.symm.inverse.IsDenseSubsite J' (J.over X) := ‹_›
  let adj := ((e.symm.toAdjunction.sheafPushforwardContinuous (E := AddCommGrpCat.{max w v})
      (J.over X) J').comp
    ((Over.forget X).sheafAdjunctionContinuous AddCommGrpCat.{max w v} (J.over X) J)).ofNatIsoRight
    (Functor.sheafPushforwardContinuousComp' i AddCommGrpCat.{max w v} J' (J.over X) J)
  exact adj.extUliftFreeYonedaSheafPushforward_bijective F V n

end equivalence

variable {X Y : C} (g : X ⟶ Y) [HasSheafify (J.over X) AddCommGrpCat.{max w v}]
  [HasSheafify (J.over Y) AddCommGrpCat.{max w v}]
  [HasExt.{w₁} (Sheaf (J.over X) AddCommGrpCat.{max w v})]
  [HasExt.{w₂} (Sheaf (J.over Y) AddCommGrpCat.{max w v})]

/-- **Independence of the base.** For a morphism `g : X ⟶ Y` and `V : Over X`, the map
`Hⁿ((Over.map g).obj V, F) ⟶ Hⁿ(V, (J.overMapPullback _ g).obj F)` from the cohomology of a sheaf
on the localized site at `Y` to the cohomology of its restriction to the localized site at `X` is
bijective. -/
theorem extUliftFreeYonedaSheafPushforward_bijective_overMap
    (F : Sheaf (J.over Y) AddCommGrpCat.{max w v}) (V : Over X) (n : ℕ) :
    Function.Bijective
      ((Over.map g).extUliftFreeYonedaSheafPushforward.{w₁, w₂} (J.over X) (J.over Y) F V n) := by
  -- `Over.map g` is an equivalence onto the slice of `Over Y` over `g`, followed by the forgetful
  -- functor of that slice (`Over.iteratedSliceBackward_forget`).
  have : (Over.mk g).iteratedSliceEquiv.symm.functor.IsDenseSubsite (J.over X)
      ((J.over Y).over (Over.mk g)) :=
    inferInstanceAs ((Over.mk g).iteratedSliceEquiv.inverse.IsDenseSubsite
      (J.over (Over.mk g).left) _)
  exact extUliftFreeYonedaSheafPushforward_bijective_of_equivalence_over (J.over Y) (J.over X)
    (Over.mk g).iteratedSliceEquiv.symm (u := Over.map g)
    (eqToIso (Over.iteratedSliceBackward_forget (Over.mk g))) F V n

end over

end TauCeti.CategoryTheory
