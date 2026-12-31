/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Stalk

/-!
# Stalks of the pullback of a sheaf of modules

Let `(f, φ) : (Y, 𝒪_Y) → (X, 𝒪_X)` be a morphism of ringed spaces, `G` an `𝒪_X`-module and
`y ∈ Y`. The stalk of the pullback `f^* G = (SheafOfModules.pullback φ).obj G` at `y` is the
extension of scalars of the stalk of `G` at `f y` along the stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}`:
`𝒪_{Y,y} ⊗_{𝒪_{X,f(y)}} G_{f(y)} ≅ (f^* G)_y`, `a ⊗ m_{f(y)} ↦ a · (η m)_y`, where `η` is the unit
of the adjunction between pullback and pushforward (Stacks Project, Tag 0098). No hypothesis is
made on `G`.

The adjunction defining `f^*` is available on the small sites of opens. We use its universal
property to compute the stalk. For an `𝒪_{Y,y}`-module `T`, linear maps
`(f^* G)_y → T` are morphisms `f^* G ⟶ y_* T` into the skyscraper, hence morphisms
`G ⟶ f_* y_* T = (f y)_* T`, hence `𝒪_{X,f(y)}`-linear maps `G_{f(y)} → T`
(`TauCeti.SheafOfModules.pullbackStalkHomEquiv`). Both sides of the comparison therefore have the
same linear maps into every `T`, and the comparison is the map inducing this bijection.

## Main declarations

* `TauCeti.SheafOfModules.pullbackUnitApp`: the unit `G ⟶ f_* f^* G` on sections, which is
  semilinear (`TauCeti.SheafOfModules.pullbackUnitApp_smul`), commutes with restriction
  (`TauCeti.SheafOfModules.map_pullbackUnitApp`) and is natural in `G`
  (`TauCeti.SheafOfModules.pullback_map_val_app_pullbackUnitApp`);
* `TauCeti.SheafOfModules.pullbackStalkHomEquiv`: linear maps out of `(f^* G)_y` are the
  `𝒪_{X,f(y)}`-linear maps out of `G_{f(y)}`, for `T` with `𝒪_{X,f(y)}` acting through the stalk
  map, through the germs of the unit;
* `TauCeti.SheafOfModules.pullbackStalkEquiv`: the linear equivalence
  `𝒪_{Y,y} ⊗_{𝒪_{X,f(y)}} G_{f(y)} ≃ (f^* G)_y`, computed on pure tensors by
  `TauCeti.SheafOfModules.pullbackStalkEquiv_tmul_germ`;
* `TauCeti.SheafOfModules.pullbackStalk_isBaseChange`: equivalently, the map
  `TauCeti.SheafOfModules.toPullbackStalk`, `G_{f(y)} → (f^* G)_y`, `m_{f(y)} ↦ (η m)_y`, exhibits
  `(f^* G)_y` as a scalar extension of `G_{f(y)}`. This map is the stalk map of the unit followed
  by `(f_* f^* G)_{f(y)} → (f^* G)_y`
  (`TauCeti.SheafOfModules.stalkPushforward_stalkFunctor_map_unit`), its composite with the stalk
  map of the counit is `(f_* M)_{f(y)} → M_y`
  (`TauCeti.SheafOfModules.stalkMapCommRing_counit_app_toPullbackStalk`), and it is natural in `G`
  (`TauCeti.SheafOfModules.toPullbackStalk_naturality_apply`);
* `TauCeti.SheafOfModules.pullbackStalkEquiv_naturality`: its naturality in `G`, so that the stalk
  map of `f^* g` at `y` is injective, or bijective, exactly when the base change of the stalk map
  of `g` at `f y` is (`TauCeti.SheafOfModules.injective_stalkMapCommRing_pullback_map_iff`,
  `TauCeti.SheafOfModules.bijective_stalkMapCommRing_pullback_map_iff`).

## References

* The Stacks Project, *Sheaves on Spaces*, Tag 0098.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules (pullback pushforward pullbackPushforwardAdjunction)
open PresheafOfModules (presheaf_obj_coe)
open scoped TensorProduct

universe u

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))
  (G : SheafOfModules.{u} (ringCatSheaf 𝒪X)) (y : Y)

/-- The unit `G ⟶ f_* f^* G` of the adjunction between pullback and pushforward along `φ`, on
sections over `U`, with values in the sections of `f^* G` over `f⁻¹ U`. -/
abbrev pullbackUnitApp (U : Opens X) (m : G.val.obj (op U)) :
    ((pullback φ).obj G).val.obj (op ((Opens.map f).obj U)) :=
  ((pullbackPushforwardAdjunction φ).unit.app G).val.app (op U) m

/-- The unit `G ⟶ f_* f^* G` is semilinear on sections over `U`, along the map
`𝒪_X(U) → 𝒪_Y(f⁻¹ U)` given by `φ`. -/
-- The target of `φ` over `U` is by definition `𝒪_Y(f⁻¹ U)`, as `show ... from` records.
theorem pullbackUnitApp_smul (U : Opens X)
    (r : (ringCatSheaf 𝒪X).obj.obj (op U)) (m : G.val.obj (op U)) :
    pullbackUnitApp φ G U (r • m) =
      (show (ringCatSheaf 𝒪Y).obj.obj (op ((Opens.map f).obj U)) from φ.hom.app (op U) r) •
        pullbackUnitApp φ G U m :=
  -- `𝒪_X(U)` acts on the sections of `f_* f^* G` over `U` through `φ`, by definition
  (((pullbackPushforwardAdjunction φ).unit.app G).val.app (op U)).hom.map_smul r m

/-- The unit `G ⟶ f_* f^* G` commutes with restriction from `V` to a smaller open `U`. -/
theorem map_pullbackUnitApp {U V : Opens X} (i : U ⟶ V)
    (m : G.val.obj (op V)) :
    ((pullback φ).obj G).val.map ((Opens.map f).map i).op (pullbackUnitApp φ G V m) =
      pullbackUnitApp φ G U (G.val.map i.op m) :=
  -- the restriction maps of `f_* f^* G` are those of `f^* G`, by definition
  (PresheafOfModules.naturality_apply
    ((pullbackPushforwardAdjunction φ).unit.app G).val i.op m).symm

/-- The unit `G ⟶ f_* f^* G` is natural in the `𝒪_X`-module `G`, on sections over `U`. -/
theorem pullback_map_val_app_pullbackUnitApp {G G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)}
    (g : G ⟶ G') (U : Opens X) (m : G.val.obj (op U)) :
    ((pullback φ).map g).val.app (op ((Opens.map f).obj U)) (pullbackUnitApp φ G U m) =
      pullbackUnitApp φ G' U (g.val.app (op U) m) :=
  -- the component of `f_* f^* g` over `U` is that of `f^* g` over `f⁻¹ U`, by definition
  congr(($((pullbackPushforwardAdjunction φ).unit.naturality g)).val.app (op U) m).symm

section HomEquiv

variable (T : Type u) [AddCommGroup T] [Module ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) T]
  [Module ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) T]
  (hT : ∀ (a : ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))) (t : T),
    a • t = ringStalkMap φ y a • t)

/-- For an `𝒪_{Y,y}`-module `T` on which `𝒪_{X,f(y)}` acts through the stalk map of `(f, φ)`,
`𝒪_{Y,y}`-linear maps `(f^* G)_y → T` correspond to `𝒪_{X,f(y)}`-linear maps `G_{f(y)} → T`.
The bijection is the composite of the adjunction between stalk and skyscraper on `Y`, of the
adjunction between pullback and pushforward, of `f_* y_* T ≅ (f y)_* T`, and of the adjunction
between stalk and skyscraper on `X`. -/
def pullbackStalkHomEquiv :
    (↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y)
        →ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)] T) ≃
      (↑(TopCat.Presheaf.stalk G.val.presheaf (f y))
        →ₗ[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))] T) :=
  (skyscraperHomEquiv y T _).trans <|
    ((pullbackPushforwardAdjunction φ).homEquiv G
      (skyscraper 𝒪Y y T)).trans <|
      ((Iso.refl G).homCongr (pushforwardSkyscraperIso φ y T hT)).trans
        (skyscraperHomEquiv (f y) T G).symm

/-- The `𝒪_{X,f(y)}`-linear map attached to `g` sends the germ of `m` at `f y` to `g` of the
germ at `y` of the image of `m` under the unit. -/
@[simp]
theorem pullbackStalkHomEquiv_apply_germ
    (g : ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y)
      →ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)] T)
    (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    dsimp% only [sheafCompose_obj_obj, presheaf_obj_coe,
      Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (pullbackStalkHomEquiv φ G y T hT g (TopCat.Presheaf.germ G.val.presheaf U (f y) hy m) =
      g (TopCat.Presheaf.germ ((pullback φ).obj G).val.presheaf
        ((Opens.map f).obj U) y hy (pullbackUnitApp φ G U m))) := by
  simp only [pullbackStalkHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
    Category.id_comp, Adjunction.homEquiv_unit]
  rw [skyscraperHomEquiv_symm_apply_germ]
  exact (pushforwardSkyscraperIso_hom_val_app_apply φ y T hT (op U) _ ⟨hy⟩).trans
    (skyscraperHomEquiv_apply_val_app_apply y T _ g _ _ ⟨hy⟩)

end HomEquiv

/-- `𝒪_{X,f(y)}` acts on the stalk `(f^* G)_y` through the stalk map of `(f, φ)`. -/
abbrev pullbackStalkModule :
    Module ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))
      ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  Module.compHom _ (ringStalkMap φ y).hom

/-- The actions of `𝒪_{X,f(y)}` and `𝒪_{Y,y}` on `(f^* G)_y` form a scalar tower. -/
theorem pullbackStalk_isScalarTower :
    letI := stalkAlgebra φ y
    letI := pullbackStalkModule φ G y
    IsScalarTower ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) ↑(TopCat.Presheaf.stalk 𝒪Y.obj y)
      ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  letI := stalkAlgebra φ y
  letI := pullbackStalkModule φ G y
  -- Both actions of `𝒪_{X,f(y)}` are the action of `𝒪_{Y,y}` through the stalk map.
  .of_algebraMap_smul fun _ _ ↦ rfl

/-- The `𝒪_{X,f(y)}`-linear map `G_{f(y)} → (f^* G)_y`, `m_{f(y)} ↦ (η m)_y`. -/
def toPullbackStalk :
    letI := pullbackStalkModule φ G y
    ↑(TopCat.Presheaf.stalk G.val.presheaf (f y)) →ₗ[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
      ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  letI := pullbackStalkModule φ G y
  pullbackStalkHomEquiv φ G y _ (fun _ _ ↦ rfl) LinearMap.id

/-- The map `G_{f(y)} → (f^* G)_y` sends the germ of `m` to the germ of its image under the
unit. -/
theorem toPullbackStalk_germ (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    toPullbackStalk φ G y (TopCat.Presheaf.germ G.val.presheaf U (f y) hy m) =
      TopCat.Presheaf.germ ((pullback φ).obj G).val.presheaf
        ((Opens.map f).obj U) y hy (pullbackUnitApp φ G U m) :=
  letI := pullbackStalkModule φ G y
  pullbackStalkHomEquiv_apply_germ φ G y _ (fun _ _ ↦ rfl) LinearMap.id U hy m

/-- The map `G_{f(y)} → (f^* G)_y` is the stalk map of the unit `G ⟶ f_* f^* G` at `f y`, followed
by the canonical map `(f_* f^* G)_{f(y)} → (f^* G)_y`. -/
theorem stalkPushforward_stalkFunctor_map_unit
    (t : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f ((pullback φ).obj G).val.presheaf y
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (f y)).map
          ((PresheafOfModules.toPresheaf _).map
            ((pullbackPushforwardAdjunction φ).unit.app G).val) t) =
      toPullbackStalk φ G y t := by
  obtain ⟨U, hy, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf t
  refine Eq.trans ?_ (toPullbackStalk_germ φ G y U hy m).symm
  refine (congrArg _ (TopCat.Presheaf.stalkFunctor_map_germ_apply U _ hy _ m)).trans ?_
  -- the presheaf of groups underlying `f_* f^* G` is by definition the direct image of that
  -- underlying `f^* G`
  exact ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ _ f ((pullback φ).obj G).val.presheaf U y hy) _

/-- The stalk at `y` of the counit `f^* f_* M ⟶ M`, composed with `(f_* M)_{f(y)} → (f^* f_* M)_y`,
is the map `(f_* M)_{f(y)} → M_y`. -/
theorem stalkMapCommRing_counit_app_toPullbackStalk (M : SheafOfModules.{u} (ringCatSheaf 𝒪Y))
    (m : ↑(TopCat.Presheaf.stalk ((pushforward φ).obj M).val.presheaf (f y))) :
    PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
        ((pullbackPushforwardAdjunction φ).counit.app M).val (toPullbackStalk φ _ y m) =
      stalkPushforwardₛₗ φ M y m := by
  obtain ⟨U, hy, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ m
  refine (congrArg _ (toPullbackStalk_germ φ _ y U hy s)).trans ?_
  refine (PresheafOfModules.stalkMapCommRing_germ (S := 𝒪Y.obj) y _ _ hy _).trans ?_
  refine Eq.trans (congrArg _ ?_) (stalkPushforwardₛₗ_germ φ M y U hy s).symm
  have h := congr(($((pullbackPushforwardAdjunction φ).right_triangle_components M)).val.app
    (op U) s)
  rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, SheafOfModules.pushforward_map_val,
    SheafOfModules.id_val] at h
  -- `h` evaluates the triangle identity on `s`. The component over `U` of the direct image of the
  -- counit is by definition the component of the counit over `f⁻¹ U`, as in
  -- `PresheafOfModules.pushforward_map_app_apply`.
  exact h

/-- The stalk at `f y` of the unit `G ⟶ f_* f^* G`, followed by `(f_* f^* G)_{f(y)} → (f^* G)_y`, is
the map `G_{f(y)} → (f^* G)_y`. This is `stalkPushforward_stalkFunctor_map_unit` for the linear and
semilinear forms of the two maps. -/
theorem stalkPushforwardₛₗ_stalkMapCommRing_unit_app
    (m : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
    stalkPushforwardₛₗ φ _ y (PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y)
        ((pullbackPushforwardAdjunction φ).unit.app G).val m) = toPullbackStalk φ G y m := by
  rw [PresheafOfModules.coe_stalkMapCommRing, coe_stalkPushforwardₛₗ]
  exact stalkPushforward_stalkFunctor_map_unit φ G y m

/-- The comparison `𝒪_{Y,y} ⊗_{𝒪_{X,f(y)}} G_{f(y)} → (f^* G)_y`, `a ⊗ m_{f(y)} ↦ a · (η m)_y`,
where `η : G ⟶ f_* f^* G` is the unit of the adjunction between pullback and pushforward. -/
private def pullbackStalkComparison :
    letI := stalkAlgebra φ y
    ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) ⊗[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
        ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))
      →ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)]
        ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  letI := stalkAlgebra φ y
  letI := pullbackStalkModule φ G y
  haveI := pullbackStalk_isScalarTower φ G y
  (toPullbackStalk φ G y).liftBaseChange _

private lemma pullbackStalkComparison_tmul_germ (a : ↑(TopCat.Presheaf.stalk 𝒪Y.obj y))
    (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    letI := stalkAlgebra φ y
    pullbackStalkComparison φ G y (a ⊗ₜ TopCat.Presheaf.germ G.val.presheaf U (f y) hy m) =
      a • TopCat.Presheaf.germ ((pullback φ).obj G).val.presheaf
        ((Opens.map f).obj U) y hy (pullbackUnitApp φ G U m) :=
  congrArg (a • ·) (toPullbackStalk_germ φ G y U hy m)

/-- The inverse of the comparison: the `𝒪_{Y,y}`-linear map `(f^* G)_y → 𝒪_{Y,y} ⊗ G_{f(y)}`
corresponding to `m_{f(y)} ↦ 1 ⊗ m_{f(y)}` under `pullbackStalkHomEquiv`. -/
private def ofPullbackStalk :
    letI := stalkAlgebra φ y
    ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y)
      →ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)]
        ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) ⊗[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
          ↑(TopCat.Presheaf.stalk G.val.presheaf (f y)) :=
  letI := stalkAlgebra φ y
  (pullbackStalkHomEquiv φ G y _ fun a t ↦ (algebraMap_smul _ a t).symm).symm
    (TensorProduct.mk _ _ _ 1)

private lemma ofPullbackStalk_germ (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    letI := stalkAlgebra φ y
    ofPullbackStalk φ G y (TopCat.Presheaf.germ
        ((pullback φ).obj G).val.presheaf ((Opens.map f).obj U) y hy
          (pullbackUnitApp φ G U m)) =
      1 ⊗ₜ TopCat.Presheaf.germ G.val.presheaf U (f y) hy m := by
  let := stalkAlgebra φ y
  have hT : ∀ (a : ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)))
      (t : ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) ⊗[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
        ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))), a • t = ringStalkMap φ y a • t :=
    fun a t ↦ (algebraMap_smul _ a t).symm
  refine (pullbackStalkHomEquiv_apply_germ φ G y _ hT _ U hy m).symm.trans ?_
  rw [ofPullbackStalk, Equiv.apply_symm_apply]
  exact TensorProduct.mk_apply _ _

/-- The stalk of the pullback of a sheaf of modules along a morphism of ringed spaces `(f, φ)` is
the extension of scalars of the stalk at `f y` along the stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}`:
`𝒪_{Y,y} ⊗_{𝒪_{X,f(y)}} G_{f(y)} ≃ (f^* G)_y`, `a ⊗ m_{f(y)} ↦ a · (η m)_y`, for every
`𝒪_X`-module `G` (Stacks Project, Tag 0098). -/
def pullbackStalkEquiv :
    letI := stalkAlgebra φ y
    ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) ⊗[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
        ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))
      ≃ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)]
        ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  letI := stalkAlgebra φ y
  letI := pullbackStalkModule φ G y
  LinearEquiv.ofLinearMap (pullbackStalkComparison φ G y) (ofPullbackStalk φ G y)
    ((pullbackStalkHomEquiv φ G y _ fun _ _ ↦ rfl).injective <| LinearMap.ext fun s ↦ by
      obtain ⟨U, hy, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf s
      -- Both sides send `m_{f(y)}` to `(η m)_y`.
      refine (pullbackStalkHomEquiv_apply_germ φ G y _ _ _ U hy m).trans ?_
      refine (congrArg (pullbackStalkComparison φ G y) (ofPullbackStalk_germ φ G y U hy m)).trans ?_
      refine (pullbackStalkComparison_tmul_germ φ G y 1 U hy m).trans ?_
      rw [one_smul]
      exact (toPullbackStalk_germ φ G y U hy m).symm)
    (TensorProduct.AlgebraTensorModule.ext fun a s ↦ by
      obtain ⟨U, hy, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf s
      -- Both sides send `a ⊗ m_{f(y)}` to `a ⊗ m_{f(y)}`.
      refine (congrArg (ofPullbackStalk φ G y)
        (pullbackStalkComparison_tmul_germ φ G y a U hy m)).trans ?_
      refine ((ofPullbackStalk φ G y).map_smul a _).trans ?_
      refine (congrArg (a • ·) (ofPullbackStalk_germ φ G y U hy m)).trans ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.id_apply])

/-- The equivalence sends `a ⊗ m_{f(y)}` to `a · (η m)_y`. -/
@[simp]
theorem pullbackStalkEquiv_tmul_germ (a : ↑(TopCat.Presheaf.stalk 𝒪Y.obj y))
    (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    dsimp% only [sheafCompose_obj_obj, presheaf_obj_coe,
      Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (letI := stalkAlgebra φ y
    pullbackStalkEquiv φ G y (a ⊗ₜ TopCat.Presheaf.germ G.val.presheaf U (f y) hy m) =
      a • TopCat.Presheaf.germ ((pullback φ).obj G).val.presheaf
        ((Opens.map f).obj U) y hy (pullbackUnitApp φ G U m)) :=
  pullbackStalkComparison_tmul_germ φ G y a U hy m

/-- The inverse equivalence sends `(η m)_y` to `1 ⊗ m_{f(y)}`. -/
@[simp]
theorem pullbackStalkEquiv_symm_germ (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    dsimp% only [sheafCompose_obj_obj, presheaf_obj_coe,
      Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (letI := stalkAlgebra φ y
    (pullbackStalkEquiv φ G y).symm (TopCat.Presheaf.germ
        ((pullback φ).obj G).val.presheaf ((Opens.map f).obj U) y hy
          (pullbackUnitApp φ G U m)) =
      1 ⊗ₜ TopCat.Presheaf.germ G.val.presheaf U (f y) hy m) :=
  ofPullbackStalk_germ φ G y U hy m

/-- The map `G_{f(y)} → (f^* G)_y` is `m ↦ 1 ⊗ m` followed by the stalk equivalence. -/
theorem toPullbackStalk_apply (m : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
    letI := stalkAlgebra φ y
    toPullbackStalk φ G y m = pullbackStalkEquiv φ G y (1 ⊗ₜ m) := by
  let := stalkAlgebra φ y
  obtain ⟨U, hy, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf m
  -- Both sides are the germ of the image of `m` under the unit.
  exact (toPullbackStalk_germ φ G y U hy m).trans
    ((pullbackStalkComparison_tmul_germ φ G y 1 U hy m).trans (one_smul _ _)).symm

/-- The stalk `(f^* G)_y` is the extension of scalars of `G_{f(y)}` along the stalk map
`𝒪_{X,f(y)} → 𝒪_{Y,y}`, through `m ↦ (η m)_y` (Stacks Project, Tag 0098). -/
theorem pullbackStalk_isBaseChange :
    letI := stalkAlgebra φ y
    letI := pullbackStalkModule φ G y
    haveI := pullbackStalk_isScalarTower φ G y
    IsBaseChange ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) (toPullbackStalk φ G y) :=
  letI := stalkAlgebra φ y
  letI := pullbackStalkModule φ G y
  haveI := pullbackStalk_isScalarTower φ G y
  IsBaseChange.of_equiv (pullbackStalkEquiv φ G y) fun m ↦ (toPullbackStalk_apply φ G y m).symm

/-- The map `G_{f(y)} → (f^* G)_y`, `m_{f(y)} ↦ (η m)_y`, as a semilinear map along the stalk
map `𝒪_{X,f(y)} → 𝒪_{Y,y}`. -/
def toPullbackStalkSemilinear :
    ↑(TopCat.Presheaf.stalk G.val.presheaf (f y)) →ₛₗ[(ringStalkMap φ y).hom]
      ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  letI := pullbackStalkModule φ G y
  { toFun := toPullbackStalk φ G y
    map_add' := map_add _
    -- `𝒪_{X,f(y)}` acts on `(f^* G)_y` through the stalk map, by `pullbackStalkModule`.
    map_smul' := (toPullbackStalk φ G y).map_smul }

/-- The semilinear form of `toPullbackStalk` has the same underlying function. -/
@[simp]
theorem toPullbackStalkSemilinear_apply (m : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
    toPullbackStalkSemilinear φ G y m = toPullbackStalk φ G y m :=
  (rfl)

/-- The stalk equivalence is natural in the `𝒪_X`-module, on pure tensors: for `g : G ⟶ G'`, it
sends `a ⊗ g_{f(y)}(s)` to the image under the stalk map of `f^* g` of the image of `a ⊗ s`. -/
theorem pullbackStalkEquiv_naturality_apply {G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)}
    (g : G ⟶ G') (a : ↑(TopCat.Presheaf.stalk 𝒪Y.obj y))
    (s : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
    letI := stalkAlgebra φ y
    pullbackStalkEquiv φ G' y
        (a ⊗ₜ PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y) g.val s) =
      PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
        ((pullback φ).map g).val (pullbackStalkEquiv φ G y (a ⊗ₜ s)) := by
  let := stalkAlgebra φ y
  obtain ⟨U, hy, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf s
  have hη := (pullback_map_val_app_pullbackUnitApp φ g U m).symm
  dsimp only [presheaf_obj_coe] at m hη ⊢
  rw [PresheafOfModules.stalkMapCommRing_germ, pullbackStalkEquiv_tmul_germ,
    pullbackStalkEquiv_tmul_germ, map_smul, hη]
  exact congrArg (a • ·) (PresheafOfModules.stalkMapCommRing_germ (S := 𝒪Y.obj) y _ _ hy _).symm

/-- The stalk equivalence is natural in the `𝒪_X`-module: for `g : G ⟶ G'`, it intertwines the
base change of the stalk map of `g` at `f y` with the stalk map of `f^* g` at `y`. -/
theorem pullbackStalkEquiv_naturality {G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)}
    (g : G ⟶ G') :
    letI := stalkAlgebra φ y
    (pullbackStalkEquiv φ G' y).toLinearMap ∘ₗ
        LinearMap.baseChange _ (PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y) g.val) =
      PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
          ((pullback φ).map g).val ∘ₗ
        (pullbackStalkEquiv φ G y).toLinearMap := by
  let := stalkAlgebra φ y
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul a s => exact pullbackStalkEquiv_naturality_apply φ G y g a s
  | add t t' ht ht' =>
    exact (map_add _ t t').trans ((congrArg₂ (· + ·) ht ht').trans (map_add _ t t').symm)

/-- `pullbackStalkEquiv_naturality` as an equality of functions. -/
private theorem coe_pullbackStalkEquiv_naturality {G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)}
    (g : G ⟶ G') :
    letI := stalkAlgebra φ y
    pullbackStalkEquiv φ G' y ∘
        LinearMap.baseChange _ (PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y) g.val) =
      PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
          ((pullback φ).map g).val ∘ pullbackStalkEquiv φ G y := by
  let := stalkAlgebra φ y
  exact congr(⇑$(pullbackStalkEquiv_naturality φ G y g))

/-- The stalk map of `f^* g` at `y` is injective exactly when the base change to `𝒪_{Y,y}` of the
stalk map of `g` at `f y` is, since `pullbackStalkEquiv` identifies the two maps
(`TauCeti.SheafOfModules.pullbackStalkEquiv_naturality`). -/
theorem injective_stalkMapCommRing_pullback_map_iff
    {G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)} (g : G ⟶ G') :
    letI := stalkAlgebra φ y
    Function.Injective (PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
        ((pullback φ).map g).val) ↔
      Function.Injective (LinearMap.baseChange ↑(TopCat.Presheaf.stalk 𝒪Y.obj y)
        (PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y) g.val)) := by
  let := stalkAlgebra φ y
  rw [← EquivLike.injective_comp (pullbackStalkEquiv φ G y),
    ← coe_pullbackStalkEquiv_naturality]
  exact EquivLike.comp_injective _ (pullbackStalkEquiv φ G' y)

/-- The stalk map of `f^* g` at `y` is bijective exactly when the base change to `𝒪_{Y,y}` of the
stalk map of `g` at `f y` is, since `pullbackStalkEquiv` identifies the two maps
(`TauCeti.SheafOfModules.pullbackStalkEquiv_naturality`). -/
theorem bijective_stalkMapCommRing_pullback_map_iff
    {G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)} (g : G ⟶ G') :
    letI := stalkAlgebra φ y
    Function.Bijective (PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
        ((pullback φ).map g).val) ↔
      Function.Bijective (LinearMap.baseChange ↑(TopCat.Presheaf.stalk 𝒪Y.obj y)
        (PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y) g.val)) := by
  let := stalkAlgebra φ y
  rw [← EquivLike.bijective_comp (pullbackStalkEquiv φ G y),
    ← coe_pullbackStalkEquiv_naturality]
  exact EquivLike.comp_bijective _ (pullbackStalkEquiv φ G' y)

/-- The canonical map `G_{f(y)} → (f^* G)_y` is natural in the `𝒪_X`-module `G`. -/
theorem toPullbackStalk_naturality_apply {G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)} (g : G ⟶ G')
    (m : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
    toPullbackStalk φ G' y (PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y) g.val m) =
      PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y ((pullback φ).map g).val
        (toPullbackStalk φ G y m) := by
  rw [toPullbackStalk_apply, toPullbackStalk_apply]
  exact pullbackStalkEquiv_naturality_apply φ G y g 1 m

end SheafOfModules

end

end TauCeti
