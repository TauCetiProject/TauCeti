/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.Pullback.Map
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.ScalarAction
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback.Comp
import TauCeti.Algebra.Homology.Adjunction

/-!
# The map on sheaf cohomology over an object induced by a map of coefficients along a functor

Let `u : C ⥤ D` be a continuous functor of sites, for instance the inverse image functor on open
subsets given by a continuous map, and write `u_*` for the restriction of sheaves along `u` and
`u^*` for its left adjoint. For sheaves `G` on `C` and `F` on `D`, a morphism `φ : G ⟶ u_* F`
corresponds to a morphism `φ♭ : u^* G ⟶ F`. If `u^*` is exact, then it induces a map
`Hⁿ(U, G) ⟶ Hⁿ(u(U), F)` for every object `U` of `C`: a class is pulled back along `u^*` by
`CategoryTheory.Sheaf.H'.pullback`, and `φ♭` is applied to the result.

If `G` and `F` underlie sheaves of `R`-modules and `φ` is `R`-linear, then so is the induced map.
If `G` and `F` have resolutions `A` and `B`, and `φ` extends to a map of complexes `A ⟶ u_* B`, then
the class of a section `s` of `Aⁿ` is sent to the class of its image in `Bⁿ`. So the map can be
computed on the sections of any two such resolutions, as one does for differential forms.

## Main declarations

* `CategoryTheory.Sheaf.H'.comap`: the map `Hⁿ(U, G) ⟶ Hⁿ(u(U), F)` induced by `φ : G ⟶ u_* F`.
  It is natural in `G` (`map_comp_comap`), in `F` (`comap_comp_map`) and in `U`
  (`cohomologyPresheaf_map_comp_comap`), and in degree zero it is the map `φ` on sections
  (`cohomologyZeroSectionsEquiv_comap`).
* `CategoryTheory.Sheaf.H'.comap_resolutionClass`: its value on the class of a section of a
  resolution.
* `CategoryTheory.Sheaf.H'.comapLinear`: the same map for sheaves of `R`-modules, as an `R`-linear
  map, and `CategoryTheory.Sheaf.H'.comapLinear_resolutionClassLinear`, its value on classes of
  sections.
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
lemma map_comp_comap (α : G' ⟶ G)
    (φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) (n : ℕ) (U : C) :
    ((cohomologyPresheafFunctor J n).map α).app (op U) ≫ comap.{t} u φ n U =
      comap u (α ≫ φ) n U := by
  rw [comap_def, comap_def, pullback_naturality_assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    Adjunction.homEquiv_naturality_left_symm]

/-- The induced map is natural in the sheaf on the target site. -/
@[reassoc]
lemma comap_comp_map (φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F)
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
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K
  rw [comap_def, ConcreteCategory.comp_apply, cohomologyZeroSectionsEquiv_naturality_right,
    cohomologyZeroSectionsEquiv_pullback_sheafPullback, op_id, Functor.map_id]
  have h := adj.homEquiv_unit (X := G) (Y := F) (f := (adj.homEquiv G F).symm φ)
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg (fun g ↦ g.hom.app (op U) (cohomologyZeroSectionsEquiv G U x)) h).symm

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

/-- The morphism of underlying abelian sheaves of a morphism `φ : G ⟶ u_* F` of sheaves of
`R`-modules. Restriction along `u` commutes with forgetting the module structures by definition. -/
abbrev forgetPushforwardMap
    (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F) :
    (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj G ⟶
      (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj
        ((sheafCompose K (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F) :=
  (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map φ

omit [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{t} (Sheaf J AddCommGrpCat.{v})] [HasExt.{t} (Sheaf K AddCommGrpCat.{v})]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)] in
/-- Forgetting the module structures is compatible with composition on the right. -/
lemma forgetPushforwardMap_comp_map
    (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F) (β : F ⟶ F') :
    forgetPushforwardMap u (φ ≫ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).map β) =
      forgetPushforwardMap u φ ≫ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).map
        ((sheafCompose K (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map β) :=
  Functor.map_comp _ _ _

/-- The map `Hⁿ(U, G) → Hⁿ(u(U), F)` induced by a morphism `φ : G ⟶ u_* F` of sheaves of
`R`-modules, as an `R`-linear map. It is `CategoryTheory.Sheaf.H'.comap` for the underlying abelian
sheaves. -/
def comapLinear (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F) (n : ℕ)
    (U : C) :
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj G).H'.{t} n U →ₗ[R]
      ((sheafCompose K (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{t} n
        (u.obj U) where
  toFun x := comap u (forgetPushforwardMap u φ) n U x
  map_add' x y := map_add _ x y
  map_smul' r x := by
    have h : φ ≫ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).map (r • 𝟙 F) =
        (r • 𝟙 G) ≫ φ := by
      rw [Functor.map_smul, Functor.map_id, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
        Category.id_comp]
    rw [cohomology_smul, cohomology_smul, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, map_comp_comap, RingHom.id_apply, comap_comp_map,
      ← forgetPushforwardMap_comp_map, h]
    exact congrArg (fun χ ↦ comap u χ n U x) (Functor.map_comp _ _ _).symm

/-- The linear induced map is `CategoryTheory.Sheaf.H'.comap` for the underlying abelian sheaves. -/
lemma comapLinear_apply (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F)
    (n : ℕ) (U : C)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj G).H'.{t} n U) :
    comapLinear u φ n U x = comap u (forgetPushforwardMap u φ) n U x :=
  (rfl)

/-- The linear induced map is natural in the sheaf on the source site. -/
lemma comapLinear_comp_cohomologyMapLinear (α : G' ⟶ G)
    (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F) (n : ℕ) (U : C) :
    comapLinear.{t} u φ n U ∘ₗ cohomologyMapLinear α n U = comapLinear u (α ≫ φ) n U :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, cohomologyMapLinear_apply, comapLinear_apply, comapLinear_apply,
      ← ConcreteCategory.comp_apply, map_comp_comap]
    exact congrArg (fun χ ↦ comap u χ n U x) (Functor.map_comp _ _ _).symm

/-- The linear induced map is natural in the sheaf on the target site. -/
lemma cohomologyMapLinear_comp_comapLinear
    (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F) (β : F ⟶ F') (n : ℕ)
    (U : C) :
    cohomologyMapLinear β n (u.obj U) ∘ₗ comapLinear.{t} u φ n U =
      comapLinear u (φ ≫ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).map β) n U :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, cohomologyMapLinear_apply, comapLinear_apply, comapLinear_apply,
      ← ConcreteCategory.comp_apply, comap_comp_map, forgetPushforwardMap_comp_map]

end Linear

/-! ### Classes of sections of a resolution -/

section Resolution

variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]
  {G : Sheaf J AddCommGrpCat.{v}} {F : Sheaf K AddCommGrpCat.{v}}
  {A : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℕ}
  {B : CochainComplex (Sheaf K AddCommGrpCat.{v}) ℕ}
  (ι : G ⟶ A.X 0) [Mono ι] (hι : ι ≫ A.d 0 1 = 0)
  (hι' : (ShortComplex.mk ι (A.d 0 1) hι).Exact) (hA : ∀ j, A.ExactAt (j + 1))
  (κ : F ⟶ B.X 0) [Mono κ] (hκ : κ ≫ B.d 0 1 = 0)
  (hκ' : (ShortComplex.mk κ (B.d 0 1) hκ).Exact) (hB : ∀ j, B.ExactAt (j + 1))
  {φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F}
  (Ψ : A ⟶ ((u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).mapHomologicalComplex _).obj B)
  (hΨ : ι ≫ Ψ.f 0 = φ ≫ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).map κ)

include hΨ in
/-- **The induced map on classes of sections.** Let `A` and `B` be resolutions of `G` and `F`, and
let `Ψ : A ⟶ u_* B` be a morphism of complexes extending `φ : G ⟶ u_* F`. Then the map induced by
`φ` sends the class of a section `s` of `Aⁿ` over `U` to the class of the section `Ψ s` of `Bⁿ` over
`u(U)`. -/
theorem comap_resolutionClass {n : ℕ} {U : C} (s : (A.X n).obj.obj (op U))
    (hs : (A.d n (n + 1)).hom.app (op U) s = 0)
    (ht : (B.d n (n + 1)).hom.app (op (u.obj U)) ((Ψ.f n).hom.app (op U) s) = 0) :
    comap u φ n U (resolutionClass ι hι hι' hA U s hs) =
      resolutionClass κ hκ hκ' hB (u.obj U) ((Ψ.f n).hom.app (op U) s) ht := by
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K
  let ψ := ((adj.mapHomologicalComplex (.up ℕ)).homEquiv A B).symm Ψ
  have hf (i : ℕ) : ψ.f i = (adj.homEquiv _ _).symm (Ψ.f i) :=
    adj.mapHomologicalComplex_homEquiv_symm_f _ A B Ψ i
  have hψ : (u.sheafPullback AddCommGrpCat.{v} J K).map ι ≫ ψ.f 0 =
      (adj.homEquiv G F).symm φ ≫ κ := by
    rw [hf]
    exact adj.homEquiv_naturality_right_square _ _ _ _ hΨ
  rw [comap_def, ConcreteCategory.comp_apply]
  refine u.cohomologyPresheafFunctor_map_app_pullback_resolutionClass ψ (𝟙 _) s hs ?_
    ι hι hι' hA κ hκ hκ' hB hψ
  have h := adj.homEquiv_unit (X := A.X n) (Y := B.X n) (f := ψ.f n)
  rw [hf, Equiv.apply_symm_apply] at h
  rw [op_id, Functor.map_id, hf]
  exact (congrArg (fun g ↦ g.hom.app (op U) s) h).symm

end Resolution

section ResolutionLinear

variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  {R : Type w} [CommRing R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [K.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [(sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesHomology]
  [(sheafCompose K (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesHomology]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]
  {G : Sheaf J (ModuleCat.{v} R)} {F : Sheaf K (ModuleCat.{v} R)}
  {A : CochainComplex (Sheaf J (ModuleCat.{v} R)) ℕ}
  {B : CochainComplex (Sheaf K (ModuleCat.{v} R)) ℕ}
  (ι : G ⟶ A.X 0) [Mono ι] (hι : ι ≫ A.d 0 1 = 0)
  (hι' : (ShortComplex.mk ι (A.d 0 1) hι).Exact) (hA : ∀ j, A.ExactAt (j + 1))
  (κ : F ⟶ B.X 0) [Mono κ] (hκ : κ ≫ B.d 0 1 = 0)
  (hκ' : (ShortComplex.mk κ (B.d 0 1) hκ).Exact) (hB : ∀ j, B.ExactAt (j + 1))
  {φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).obj F}
  (Ψ : A ⟶ ((u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).mapHomologicalComplex _).obj B)
  (hΨ : ι ≫ Ψ.f 0 = φ ≫ (u.sheafPushforwardContinuous (ModuleCat.{v} R) J K).map κ)

include hΨ in
/-- The value of the linear induced map on classes of sections, for resolutions by sheaves of
`R`-modules: for a morphism of complexes `Ψ : A ⟶ u_* B` extending `φ`, the class of a section `s`
is sent to the class of `Ψ s`. -/
theorem comapLinear_resolutionClassLinear {n : ℕ} {U : C}
    (s : LinearMap.ker ((A.d n (n + 1)).hom.app (op U)).hom)
    (t : LinearMap.ker ((B.d n (n + 1)).hom.app (op (u.obj U))).hom)
    (hst : t.val = (Ψ.f n).hom.app (op U) s.val) :
    comapLinear u φ n U (resolutionClassLinear ι hι hι' hA U n s) =
      resolutionClassLinear κ hκ hκ' hB (u.obj U) n t := by
  -- the morphism of complexes of abelian sheaves underlying `Ψ`
  let Ψ' : ((sheafCompose J
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex (.up ℕ)).obj A ⟶
      ((u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).mapHomologicalComplex _).obj
        (((sheafCompose K
          (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex (.up ℕ)).obj B) :=
    { f i := forgetPushforwardMap u (Ψ.f i)
      comm' i j _ := (forgetPushforwardMap_comp_map u (Ψ.f i) (B.d i j)).symm.trans <|
        (congrArg (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map
          (Ψ.comm i j)).trans (Functor.map_comp _ _ _) }
  have hΨ' : (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map ι ≫ Ψ'.f 0 =
      forgetPushforwardMap u φ ≫ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).map
        ((sheafCompose K (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map κ) :=
    (Functor.map_comp _ _ _).symm.trans <|
      (congrArg (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map hΨ).trans
        (forgetPushforwardMap_comp_map u φ κ)
  obtain ⟨t, ht⟩ := t
  subst hst
  rw [comapLinear_apply, resolutionClassLinear_apply, resolutionClassLinear_apply]
  exact comap_resolutionClass u _ _ _ _ _ _ _ _ Ψ' hΨ' s.val _ _

end ResolutionLinear

end CategoryTheory.Sheaf.H'

/-! ### Comparison with the cohomology of the site -/

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  (u : C ⥤ D) [u.IsContinuous J K] [u.Final]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]
  {G : Sheaf J AddCommGrpCat.{v}} {F : Sheaf K AddCommGrpCat.{v}}

/-- Over a terminal object `T` with `u(T)` terminal, `CategoryTheory.Sheaf.H'.comap` is the pullback
`CategoryTheory.Sheaf.H.pullback` on the cohomology of the sites, followed by the map induced by the
morphism `u^* G ⟶ F` corresponding to `φ`. -/
lemma cohomologyPresheafObjIsoH_hom_comap {T : C} (hT : IsTerminal T)
    (huT : IsTerminal (u.obj T))
    (φ : G ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) (n : ℕ) (x : G.H' n T) :
    (F.cohomologyPresheafObjIsoH n huT).hom (H'.comap u φ n T x) =
      H.map (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).homEquiv G F).symm φ) n
        (H.pullback (u.sheafPullback AddCommGrpCat.{v} J K)
          (u.sheafPullbackConstantSheafIso AddCommGrpCat.{v} J K _).inv G n
            ((G.cohomologyPresheafObjIsoH n hT).hom x)) := by
  rw [← cohomologyPresheafObjIsoH_hom_pullback_sheafPullback u hT huT G n x, H'.comap_def,
    ConcreteCategory.comp_apply]
  exact congr($((cohomologyPresheafEvaluationIsoFunctorH K n huT).hom.naturality
    (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).homEquiv G F).symm φ)) _)

end CategoryTheory.Sheaf
