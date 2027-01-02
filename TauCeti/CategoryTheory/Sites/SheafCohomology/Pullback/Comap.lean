/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Forget
public import TauCeti.CategoryTheory.Limits.Final
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ScalarAction

/-!
# The map on sheaf cohomology over an object induced by a map of coefficients along a functor

Let `u : C ⥤ D` be a continuous functor of sites, for instance the inverse image functor on open
subsets given by a continuous map, and write `u_*` for the restriction of sheaves along `u` and
`u^*` for its left adjoint. For sheaves `G` on `C` and `F` on `D`, a morphism `φ : G ⟶ u_* F`
corresponds to a morphism `φ♭ : u^* G ⟶ F`. If `u^*` is exact, then it induces a map
`Hⁿ(U, G) ⟶ Hⁿ(u(U), F)` for every object `U` of `C`: a class is pulled back along `u^*` by
`CategoryTheory.Sheaf.H'.pullback`, and `φ♭` is applied to the result.

If `G` and `F` underlie sheaves of `R`-modules and `φ` is `R`-linear, then so is the induced map.
Its value on classes of closed sections of a resolution is computed in
`TauCeti/CategoryTheory/Sites/SheafCohomology/AcyclicResolution/Pullback/Comap.lean`.

## Main declarations

* `CategoryTheory.Sheaf.H'.comap`: the map `Hⁿ(U, G) ⟶ Hⁿ(u(U), F)` induced by `φ : G ⟶ u_* F`.
  It is natural in `G` (`cohomologyPresheafFunctor_map_comp_comap`), in `F`
  (`comap_comp_cohomologyPresheafFunctor_map`) and in `U` (`cohomologyPresheaf_map_comp_comap`), and
  in degree zero it is the map `φ` on sections (`cohomologyZeroSectionsEquiv_comap`).
* `CategoryTheory.Sheaf.H'.comapLinear`: the same map for sheaves of `R`-modules, as an `R`-linear
  map. In degree zero it is the map `φ` on sections
  (`cohomologyZeroSectionsLinearEquiv_comapLinear`).
* `CategoryTheory.Sheaf.cohomologyPresheafObjIsoH_hom_comap`: over a terminal object, the comparison
  with `CategoryTheory.Sheaf.H.pullback`.

## References

* The Stacks project, [Tag 01F7](https://stacks.math.columbia.edu/tag/01F7), for the map on
  cohomology induced by a morphism `G ⟶ f_* F` of sheaves on ringed spaces.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

universe t w v u₁ u₂

namespace CategoryTheory.Sheaf.H'

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]

section Additive

variable [HasExt.{t} (Sheaf J AddCommGrpCat.{v})] [HasExt.{t} (Sheaf K AddCommGrpCat.{v})]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]
  {G G' : Sheaf J AddCommGrpCat.{v}} {F F' : Sheaf K AddCommGrpCat.{v}}

/-- The map `Hⁿ(U, G) ⟶ Hⁿ(u(U), F)` induced by a morphism `φ : G ⟶ u_* F` of abelian sheaves, where
`u` is a continuous functor whose sheaf pullback `u^*` is exact: a class is pulled back along `u^*`,
and the morphism `u^* G ⟶ F` corresponding to `φ` is applied to the result. -/
def comap (φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) (n : ℕ) (U : C) :
    G.H'.{t} n U ⟶ F.H'.{t} n (u.obj U) :=
  pullback (u.sheafPullback AddCommGrpCat.{v} J K) (u.freeYonedaSheafToSheafPullback J K) G n
      (𝟙 _) ≫
    ((cohomologyPresheafFunctor K n).map
      (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).homEquiv G F).symm φ)).app
        (op (u.obj U))

/-- The defining formula of `CategoryTheory.Sheaf.H'.comap`. -/
lemma comap_def (φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) (n : ℕ)
    (U : C) :
    comap.{t} u φ n U =
      pullback (u.sheafPullback AddCommGrpCat.{v} J K) (u.freeYonedaSheafToSheafPullback J K) G n
          (𝟙 _) ≫
        ((cohomologyPresheafFunctor K n).map
          (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).homEquiv G F).symm φ)).app
            (op (u.obj U)) :=
  (rfl)

/-- The induced map is natural in the sheaf on the source site. -/
@[reassoc]
lemma cohomologyPresheafFunctor_map_comp_comap (α : G' ⟶ G)
    (φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) (n : ℕ) (U : C) :
    ((cohomologyPresheafFunctor J n).map α).app (op U) ≫ comap.{t} u φ n U =
      comap u (α ≫ φ) n U := by
  rw [comap_def, comap_def, pullback_naturality_assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    Adjunction.homEquiv_naturality_left_symm]

/-- The induced map is natural in the sheaf on the target site. -/
@[reassoc]
lemma comap_comp_cohomologyPresheafFunctor_map
    (φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F)
    (β : F ⟶ F') (n : ℕ) (U : C) :
    comap.{t} u φ n U ≫ ((cohomologyPresheafFunctor K n).map β).app (op (u.obj U)) =
      comap u (φ ≫ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).map β) n U := by
  rw [comap_def, comap_def, Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    Adjunction.homEquiv_naturality_right_symm]

/-- The induced maps are compatible with restriction along `i : V ⟶ U`. -/
@[reassoc]
lemma cohomologyPresheaf_map_comp_comap
    (φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) (n : ℕ) {U V : C}
    (i : V ⟶ U) :
    (G.cohomologyPresheaf n).map i.op ≫ comap.{t} u φ n V =
      comap u φ n U ≫ (F.cohomologyPresheaf n).map (u.map i).op := by
  rw [comap_def, comap_def, Category.assoc, map_comp_pullback_assoc, Category.id_comp]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (NatTrans.naturality _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ((pullback_comp_map _ _ G n _ _).trans ?_).symm
  rw [Category.comp_id]

omit [HasExt.{t} (Sheaf J AddCommGrpCat.{v})] [HasExt.{t} (Sheaf K AddCommGrpCat.{v})] in
/-- In degree zero, the induced map is the map `φ` on sections. -/
@[simp]
lemma cohomologyZeroSectionsEquiv_comap [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
    (φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) (U : C)
    (x : G.H'.{v} 0 U) :
    cohomologyZeroSectionsEquiv F (u.obj U) (comap u φ 0 U x) =
      φ.hom.app (op U) (cohomologyZeroSectionsEquiv G U x) := by
  have h := u.adjointPresheafMap_app AddCommGrpCat.{v}
    (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).homEquiv G F).symm φ) (op U)
  rw [Functor.adjointPresheafMap_homEquiv_symm] at h
  rw [comap_def, ConcreteCategory.comp_apply, cohomologyZeroSectionsEquiv_naturality_right,
    cohomologyZeroSectionsEquiv_pullback_sheafPullback, op_id, Functor.map_id]
  exact (ConcreteCategory.congr_hom h (cohomologyZeroSectionsEquiv G U x)).symm

end Additive

/-! ### Sheaves of modules -/

section Linear

variable [HasExt.{t} (Sheaf J AddCommGrpCat.{v})] [HasExt.{t} (Sheaf K AddCommGrpCat.{v})]
  {R : Type w} [CommRing R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [K.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]
  {G G' : Sheaf J (ModuleCat.{v} R)} {F F' : Sheaf K (ModuleCat.{v} R)}

/-- The map `Hⁿ(U, G) → Hⁿ(u(U), F)` induced by a morphism `φ : G ⟶ u_* F` of sheaves of
`R`-modules, as an `R`-linear map. It is `CategoryTheory.Sheaf.H'.comap` for the underlying abelian
sheaves. -/
def comapLinear (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F) (n : ℕ)
    (U : C) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj G).H'.{t} n U →ₗ[R]
      ((sheafCompose K (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{t} n
        (u.obj U) where
  toFun x := comap u (u.forgetPushforwardMap φ) n U x
  map_add' x y := map_add _ x y
  map_smul' r x := by
    have h : φ ≫ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).map (r • 𝟙 F) =
        (r • 𝟙 G) ≫ φ := by
      rw [Functor.map_smul, Functor.map_id, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
        Category.id_comp]
    rw [cohomology_smul, cohomology_smul, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, cohomologyPresheafFunctor_map_comp_comap, RingHom.id_apply,
      comap_comp_cohomologyPresheafFunctor_map,
      ← u.forgetPushforwardMap_comp_map, h]
    exact congrArg (fun χ ↦ comap u χ n U x) (Functor.map_comp _ _ _).symm

/-- The linear induced map is `CategoryTheory.Sheaf.H'.comap` for the underlying abelian sheaves. -/
@[simp]
lemma comapLinear_apply (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F)
    (n : ℕ) (U : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj G).H'.{t} n U) :
    comapLinear u φ n U x = comap u (u.forgetPushforwardMap φ) n U x :=
  (rfl)

/-- The linear induced map is natural in the sheaf on the source site. -/
lemma comapLinear_comp_cohomologyMapLinear (α : G' ⟶ G)
    (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F) (n : ℕ) (U : C) :
    comapLinear.{t} u φ n U ∘ₗ cohomologyMapLinear α n U = comapLinear u (α ≫ φ) n U :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, cohomologyMapLinear_apply, comapLinear_apply, comapLinear_apply,
      ← ConcreteCategory.comp_apply, cohomologyPresheafFunctor_map_comp_comap]
    exact congrArg (fun χ ↦ comap u χ n U x) (Functor.map_comp _ _ _).symm

/-- The linear induced map is natural in the sheaf on the target site. -/
lemma cohomologyMapLinear_comp_comapLinear
    (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F) (β : F ⟶ F') (n : ℕ)
    (U : C) :
    cohomologyMapLinear β n (u.obj U) ∘ₗ comapLinear.{t} u φ n U =
      comapLinear u (φ ≫ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).map β) n U :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, cohomologyMapLinear_apply, comapLinear_apply, comapLinear_apply,
      ← ConcreteCategory.comp_apply, comap_comp_cohomologyPresheafFunctor_map,
      u.forgetPushforwardMap_comp_map]

omit [HasExt.{t} (Sheaf J AddCommGrpCat.{v})] [HasExt.{t} (Sheaf K AddCommGrpCat.{v})] in
/-- In degree zero, the linear induced map is the map `φ` on sections. Not a `simp` lemma: `simp`
rewrites its left-hand side to the additive maps, where `cohomologyZeroSectionsEquiv_comap`
applies. -/
lemma cohomologyZeroSectionsLinearEquiv_comapLinear [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
    (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F) (U : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj G).H'.{v} 0 U) :
    cohomologyZeroSectionsLinearEquiv F (u.obj U) (comapLinear u φ 0 U x) =
      φ.hom.app (op U) (cohomologyZeroSectionsLinearEquiv G U x) := by
  rw [cohomologyZeroSectionsLinearEquiv_apply, cohomologyZeroSectionsLinearEquiv_apply,
    comapLinear_apply]
  -- forgetting the module structures keeps the map on sections, by definition
  exact cohomologyZeroSectionsEquiv_comap u (u.forgetPushforwardMap φ) U x

end Linear

end CategoryTheory.Sheaf.H'

/-! ### Comparison with the cohomology of the site -/

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{t} (Sheaf J AddCommGrpCat.{v})] [HasExt.{t} (Sheaf K AddCommGrpCat.{v})]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]
  {G : Sheaf J AddCommGrpCat.{v}} {F : Sheaf K AddCommGrpCat.{v}}

/-- Over a terminal object `T` with `u(T)` terminal, `CategoryTheory.Sheaf.H'.comap` is the pullback
`CategoryTheory.Sheaf.H.pullback` on the cohomology of the sites, followed by the map induced by the
morphism `u^* G ⟶ F` corresponding to `φ`. -/
lemma cohomologyPresheafObjIsoH_hom_comap {T : C} (hT : IsTerminal T)
    (huT : IsTerminal (u.obj T))
    (φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) (n : ℕ)
    (x : G.H'.{t} n T) :
    letI : u.Final := u.final_of_isTerminal_obj hT huT
    (F.cohomologyPresheafObjIsoH n huT).hom (H'.comap u φ n T x) =
      H.map (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).homEquiv G F).symm φ) n
        (H.pullback (u.sheafPullback AddCommGrpCat.{v} J K)
          (u.sheafPullbackConstantSheafIso AddCommGrpCat.{v} J K _).inv G n
            ((G.cohomologyPresheafObjIsoH n hT).hom x)) := by
  have : u.Final := u.final_of_isTerminal_obj hT huT
  rw [← cohomologyPresheafObjIsoH_hom_pullback_sheafPullback u hT huT G n x, H'.comap_def,
    ConcreteCategory.comp_apply]
  exact congr($((cohomologyPresheafEvaluationIsoFunctorH K n huT).hom.naturality
    (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).homEquiv G F).symm φ)) _)

end CategoryTheory.Sheaf
