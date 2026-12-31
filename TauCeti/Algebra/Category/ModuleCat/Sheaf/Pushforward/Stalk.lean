/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Skyscraper
import TauCeti.Topology.Sheaves.ClosedEmbedding

/-!
# Stalk maps of morphisms of ringed spaces and stalks of direct images

A morphism of ringed spaces `(f, φ) : (Y, 𝒪_Y) → (X, 𝒪_X)` is a continuous map `f : Y → X`
with a morphism of sheaves of rings `φ : 𝒪_X → f_* 𝒪_Y`. Following Mathlib's module pullback
`SheafOfModules.pullback φ` and pushforward `SheafOfModules.pushforward φ`, `φ` is a morphism from
`ringCatSheaf 𝒪_X` to the pushforward of `ringCatSheaf 𝒪_Y` along `Opens.map f`. This file
constructs the stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` of `(f, φ)`, a morphism of commutative rings,
and computes it on germs; `TauCeti.SheafOfModules.stalkAlgebra` makes `𝒪_{Y,y}` an algebra over
`𝒪_{X,f(y)}` through it. Stalks of module pushforwards and pullbacks are compared along it.

For a point `y` of `Y` and an `𝒪_{Y,y}`-module `T`, the pushforward along `φ` of the skyscraper at
`y` with value `T` is the skyscraper at `f y` with value `T`, an `𝒪_{X,f(y)}`-module by restriction
of scalars along the stalk map (`TauCeti.SheafOfModules.pushforwardSkyscraperIso`). Together with
the adjunction between pullback and pushforward, this computes linear maps out of the stalks of a
pulled-back module.

For an `𝒪_Y`-module `M` there is a map `(f_* M)_{f(y)} → M_y`, semilinear along the stalk map
(`TauCeti.SheafOfModules.stalkPushforwardₛₗ`). It is bijective if `f` induces the topology of `Y`.
The stalks of `f_* M` at the points outside the closure of the image of `f` are zero.

## Main declarations

* `TauCeti.SheafOfModules.ringStalkMap`: the stalk map `𝒪_{X,f(y)} ⟶ 𝒪_{Y,y}` of `(f, φ)`,
  computed on germs by `TauCeti.SheafOfModules.ringStalkMap_germ`;
* `TauCeti.SheafOfModules.pushforwardSkyscraperIso`: `f_* (y_* T) ≅ (f y)_* T`;
* `TauCeti.SheafOfModules.stalkPushforwardₛₗ`: the map `(f_* M)_{f(y)} → M_y`, bijective by
  `TauCeti.SheafOfModules.stalkPushforwardₛₗ_bijective`;
* `TauCeti.SheafOfModules.subsingleton_stalk_pushforward`: the stalks of `f_* M` vanish outside the
  closure of the image of `f`.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))

/-- The stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` of a morphism of ringed spaces `(f, φ)`: Mathlib's
stalk map `PresheafedSpace.Hom.stalkMap` of the morphism of presheafed spaces given by `f` and the
morphism of presheaves of commutative rings `commRingCatHom φ : 𝒪_X ⟶ f_* 𝒪_Y`. -/
def ringStalkMap (y : Y) :
    TopCat.Presheaf.stalk 𝒪X.obj (f y) ⟶ TopCat.Presheaf.stalk 𝒪Y.obj y :=
  AlgebraicGeometry.PresheafedSpace.Hom.stalkMap
    (X := ⟨Y, 𝒪Y.obj⟩) (Y := ⟨X, 𝒪X.obj⟩) ⟨f, (commRingCatHom φ :)⟩ y

/-- The stalk map of `(f, φ)` sends the germ of `r` at `f y` to the germ of `φ r` at `y`. -/
@[simp]
theorem ringStalkMap_germ (y : Y) (U : Opens X) (hy : f y ∈ U) (r : 𝒪X.obj.obj (op U)) :
    ringStalkMap φ y (TopCat.Presheaf.germ 𝒪X.obj U (f y) hy r) =
      TopCat.Presheaf.germ 𝒪Y.obj ((Opens.map f).obj U) y hy (φ.hom.app (op U) r) :=
  AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply
    (X := ⟨Y, 𝒪Y.obj⟩) (Y := ⟨X, 𝒪X.obj⟩) ⟨f, (commRingCatHom φ :)⟩ U y hy r

/-- The stalk `𝒪_{Y,y}` as an algebra over `𝒪_{X,f(y)}` through the stalk map of `(f, φ)`. It
is not an instance, since `φ` cannot be found by instance search; statements over it introduce
it with `letI`. -/
abbrev stalkAlgebra (y : Y) :
    Algebra ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) :=
  (ringStalkMap φ y).hom.toAlgebra

section Pushforward

variable (y : Y) (T : Type u) [AddCommGroup T] [Module ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) T]
  [Module ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) T]

/-- The pushforward along `(f, φ)` of the skyscraper at `y` with value `T` is the skyscraper at
`f y` with value `T`, for any `𝒪_{X,f(y)}`-module structure on `T` that is restriction of scalars
along the stalk map `ringStalkMap φ y`. On sections over `U` both sides are `T` when `f y ∈ U` and
`0` otherwise. -/
def pushforwardSkyscraperIso (hT : ∀ (a : ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))) (t : T),
      a • t = ringStalkMap φ y a • t) :
    (_root_.SheafOfModules.pushforward φ).obj (skyscraper 𝒪Y y T) ≅ skyscraper 𝒪X (f y) T :=
  (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso
    (_root_.PresheafOfModules.isoMk (fun U ↦ LinearEquiv.toModuleIso
      (R := (ringCatSheaf 𝒪X).obj.obj U)
      (X₁ := ((_root_.SheafOfModules.pushforward φ).obj (skyscraper 𝒪Y y T)).val.obj U)
      (m₁ := ModuleCat.isModule _)
      (X₂ := (skyscraper 𝒪X (f y) T).val.obj U) (m₂ := ModuleCat.isModule _)
      { toFun s p := s ⟨p.down⟩
        invFun s p := s ⟨p.down⟩
        map_add' _ _ := rfl
        map_smul' r s := funext fun p ↦ by
          refine (congrArg (· • s ⟨p.down⟩) (ringStalkMap_germ φ y U.unop p.down r).symm).trans ?_
          exact (hT _ _).symm
        left_inv _ := rfl
        right_inv _ := rfl }) (fun _ _ _ ↦ rfl))

/-- On sections, `pushforwardSkyscraperIso` is the identity of the values at `y`. -/
@[simp]
lemma pushforwardSkyscraperIso_hom_val_app_apply
    (hT : ∀ (a : ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))) (t : T), a • t = ringStalkMap φ y a • t)
    (U : (Opens X)ᵒᵖ)
    (s : (skyscraper 𝒪Y y T).val.obj (op ((Opens.map f).obj U.unop))) (p : PLift (f y ∈ U.unop)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      skyscraper_val]
    ((pushforwardSkyscraperIso φ y T hT).hom.val.app U s p = s ⟨p.down⟩) :=
  (rfl)

/-- On sections, the inverse of `pushforwardSkyscraperIso` is the identity of the values at `y`. -/
@[simp]
lemma pushforwardSkyscraperIso_inv_val_app_apply
    (hT : ∀ (a : ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))) (t : T), a • t = ringStalkMap φ y a • t)
    (U : (Opens X)ᵒᵖ) (s : (skyscraper 𝒪X (f y) T).val.obj U)
    (p : PLift (y ∈ (Opens.map f).obj U.unop)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      skyscraper_val]
    ((pushforwardSkyscraperIso φ y T hT).inv.val.app U s p = s ⟨p.down⟩) :=
  (rfl)

end Pushforward

/-! ### Stalks of direct images -/

section DirectImage

open TopCat.Presheaf
open _root_.SheafOfModules (pushforward toSheaf)

variable (M : SheafOfModules.{u} (ringCatSheaf 𝒪Y)) (y : Y)

private theorem stalkPushforward_germ_apply (V : Opens X) (hy : f y ∈ V)
    (s : M.val.obj (op ((Opens.map f).obj V))) :
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f M.val.presheaf y
        (germ ((pushforward φ).obj M).val.presheaf V (f y) hy s) =
      germ M.val.presheaf ((Opens.map f).obj V) y hy s :=
  -- the presheaf of groups underlying `f_* M` is by definition the direct image of that of `M`
  ConcreteCategory.congr_hom (stalkPushforward_germ _ f M.val.presheaf V y hy) s

/-- The stalk of the direct image `f_* M` at `f y` maps to the stalk `M_y`, semilinearly along the
map `𝒪_{X,f(y)} → 𝒪_{Y,y}`. On abelian groups this is Mathlib's `TopCat.Presheaf.stalkPushforward`,
which sends the germ at `f y` of a section over `V` to its germ at `y` as a section over `f⁻¹ V`. -/
def stalkPushforwardₛₗ :
    ↑(stalk ((pushforward φ).obj M).val.presheaf (f y))
      →ₛₗ[(ringStalkMap φ y).hom] ↑(stalk M.val.presheaf y) where
  toFun := TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f M.val.presheaf y
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨V, hyV, s, rfl⟩ := exists_germ_eq _ m
    obtain ⟨W, hW, hyW, a, rfl⟩ := exists_le_germ_eq 𝒪X.obj r hyV
    let N := (pushforward φ).obj M
    let t : N.val.obj (op W) := N.val.map (homOfLE hW).op s
    have ht : germ N.val.presheaf V (f y) hyV s = germ N.val.presheaf W (f y) hyW t :=
      (germ_res_apply N.val.presheaf (homOfLE hW) (f y) hyW s).symm
    rw [ht, ringStalkMap_germ]
    refine (congrArg _ (N.val.germ_smul (R := 𝒪X.obj) (f y) W hyW a t).symm).trans ?_
    -- `a` acts on the sections of `f_* M` over `W` as `φ a` acts on those of `M` over `f⁻¹ W`
    refine (stalkPushforward_germ_apply φ M y W hyW _).trans ?_
    refine (M.val.germ_smul (R := 𝒪Y.obj) y ((Opens.map f).obj W) hyW _ _).trans ?_
    exact congrArg _ (stalkPushforward_germ_apply φ M y W hyW t).symm

/-- The function underlying `stalkPushforwardₛₗ` is Mathlib's map on stalks of abelian groups. -/
theorem coe_stalkPushforwardₛₗ : ⇑(stalkPushforwardₛₗ φ M y) =
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f M.val.presheaf y :=
  (rfl)

/-- The map `stalkPushforwardₛₗ` sends the germ at `f y` of a section of `f_* M` over `V` to the
germ at `y` of the same section of `M` over `f⁻¹ V`. -/
theorem stalkPushforwardₛₗ_germ (V : Opens X) (hy : f y ∈ V)
    (s : M.val.obj (op ((Opens.map f).obj V))) :
    stalkPushforwardₛₗ φ M y (germ ((pushforward φ).obj M).val.presheaf V (f y) hy s) =
      germ M.val.presheaf ((Opens.map f).obj V) y hy s :=
  stalkPushforward_germ_apply φ M y V hy s

/-- If `f` induces the topology of `Y`, the map `(f_* M)_{f(y)} → M_y` is bijective: the preimages
of the neighbourhoods of `f y` are cofinal among those of `y`. -/
theorem stalkPushforwardₛₗ_bijective (hf : Topology.IsInducing f) :
    Function.Bijective (stalkPushforwardₛₗ φ M y) := by
  have := stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u} hf
    M.val.presheaf y
  exact ConcreteCategory.bijective_of_isIso
    (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f M.val.presheaf y)

omit y in
/-- The stalk of a direct image `f_* M` is zero at a point outside the closure of the image of
`f`. -/
theorem subsingleton_stalk_pushforward {x : X} (hx : x ∉ closure (Set.range f)) :
    Subsingleton ↑(stalk ((pushforward φ).obj M).val.presheaf x) :=
  -- the sheaf of groups underlying `f_* M` is by definition the direct image of that of `M`
  AddCommGrpCat.subsingleton_of_isZero <|
    TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range f ((toSheaf _).obj M) hx

end DirectImage

end SheafOfModules

end

end TauCeti
