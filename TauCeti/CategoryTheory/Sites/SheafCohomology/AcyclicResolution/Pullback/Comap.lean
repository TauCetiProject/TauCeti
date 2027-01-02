/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.Pullback.Map
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.ScalarAction
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback.Comap
import TauCeti.Algebra.Homology.Adjunction
import TauCeti.CategoryTheory.Sites.Limits

/-!
# The map induced by a map of coefficients along a functor, on classes of closed sections

Let `u` be a continuous functor of sites with exact inverse image, and let `φ : G ⟶ u_* F` be a
morphism of sheaves. Let `A` and `B` be resolutions of `G` and `F`, and let `Ψ : A ⟶ u_* B` be a
morphism of complexes which extends `φ`. This file shows that the map `Hⁿ(U, G) ⟶ Hⁿ(u(U), F)`
induced by `φ` sends the class of a closed section `s` of `Aⁿ` over `U`, that is, of a section which
is killed by the differential, to the class of the closed section `Ψ s` of `Bⁿ` over `u(U)`.

For arbitrary resolutions, not every cohomology class is the class of a closed section. If `A` is
acyclic over `U`, then every class in `Hⁿ(U, G)` is, and the formula determines the induced map.
This is how the map is computed on differential forms.

## Main declarations

* `CategoryTheory.Sheaf.H'.comap_resolutionClass`: the value of `CategoryTheory.Sheaf.H'.comap` on
  the class of a closed section.
* `CategoryTheory.Sheaf.H'.comapLinear_resolutionClassLinear`: the same for sheaves of `R`-modules.

## References

* The Stacks project, [Tag 01F7](https://stacks.math.columbia.edu/tag/01F7), for the map on
  cohomology induced by a morphism `G ⟶ f_* F` of sheaves on ringed spaces.
-/

public section

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

universe w v u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}

/-- A morphism of complexes `Ψ : A ⟶ u_* B` sends a section of `Aⁿ` over `U` which is killed by the
differential to a section of `Bⁿ` over `u(U)` which is killed by the differential. -/
lemma Functor.d_hom_app_hom_app_eq_zero {V : Type*} [Category* V] [Preadditive V]
    {FV : V → V → Type*} {CV : V → Type*} [∀ X Y, FunLike (FV X Y) (CV X) (CV Y)]
    [ConcreteCategory V FV] [∀ X, Zero (CV X)] [∀ X Y, ZeroHomClass (FV X Y) (CV X) (CV Y)]
    (u : C ⥤ D) [u.IsContinuous J K] {A : CochainComplex (Sheaf J V) ℕ}
    {B : CochainComplex (Sheaf K V) ℕ}
    (Ψ : A ⟶ ((u.sheafPushforwardContinuous V J K).mapHomologicalComplex _).obj B) {n : ℕ} {U : C}
    {s : ToType ((A.X n).obj.obj (op U))} (hs : (A.d n (n + 1)).hom.app (op U) s = 0) :
    (B.d n (n + 1)).hom.app (op (u.obj U)) ((Ψ.f n).hom.app (op U) s) = 0 := by
  have h := ConcreteCategory.congr_hom congr(($(Ψ.comm n (n + 1))).hom.app (op U)) s
  rw [Sheaf.comp_hom_app_apply, Sheaf.comp_hom_app_apply, hs, map_zero,
    Functor.mapHomologicalComplex_obj_d, Functor.sheafPushforwardContinuous_map_hom_app] at h
  exact h

namespace Sheaf.H'

variable [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]

section Additive

variable {G : Sheaf J AddCommGrpCat.{v}} {F : Sheaf K AddCommGrpCat.{v}}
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
/-- **The induced map on classes of closed sections.** Let `A` and `B` be resolutions of `G` and
`F`, and let `Ψ : A ⟶ u_* B` be a morphism of complexes extending `φ : G ⟶ u_* F`. Then the map
induced by `φ` sends the class of a section `s` of `Aⁿ` over `U` killed by the differential to the
class of the section `Ψ s` of `Bⁿ` over `u(U)`. -/
theorem comap_resolutionClass {n : ℕ} {U : C} (s : (A.X n).obj.obj (op U))
    (hs : (A.d n (n + 1)).hom.app (op U) s = 0) :
    comap u φ n U (resolutionClass ι hι hι' hA U s hs) =
      resolutionClass κ hκ hκ' hB (u.obj U) ((Ψ.f n).hom.app (op U) s)
        (u.d_hom_app_hom_app_eq_zero Ψ hs) := by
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
  have h := u.adjointPresheafMap_app AddCommGrpCat.{v} (ψ.f n) (op U)
  rw [hf, Functor.adjointPresheafMap_homEquiv_symm] at h
  rw [op_id, Functor.map_id, hf]
  exact (ConcreteCategory.congr_hom h s).symm

end Additive

section Linear

variable {R : Type w} [CommRing R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [K.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [(sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesHomology]
  [(sheafCompose K (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesHomology]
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
/-- The value of the linear induced map on classes of closed sections, for resolutions by sheaves of
`R`-modules: for a morphism of complexes `Ψ : A ⟶ u_* B` extending `φ`, the class of a section `s`
killed by the differential is sent to the class of `Ψ s`. -/
theorem comapLinear_resolutionClassLinear {n : ℕ} {U : C}
    (s : LinearMap.ker ((A.d n (n + 1)).hom.app (op U)).hom) :
    comapLinear u φ n U (resolutionClassLinear ι hι hι' hA U n s) =
      resolutionClassLinear κ hκ hκ' hB (u.obj U) n
        ⟨(Ψ.f n).hom.app (op U) s.val, u.d_hom_app_hom_app_eq_zero Ψ s.property⟩ := by
  -- Forgetting the module structures commutes with restriction along `u` by definition, so the
  -- image of `Ψ` is a morphism to the restriction of the complex of underlying abelian sheaves.
  let Ψ' : ((sheafCompose J
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex (.up ℕ)).obj A ⟶
      ((u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).mapHomologicalComplex _).obj
        (((sheafCompose K
          (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex (.up ℕ)).obj B) :=
    ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex
      (.up ℕ)).map Ψ
  have hΨ' : (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map ι ≫ Ψ'.f 0 =
      u.forgetPushforwardMap φ ≫ (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).map
        ((sheafCompose K (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map κ) :=
    (Functor.map_comp _ _ _).symm.trans <|
      (congrArg (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map hΨ).trans
        (u.forgetPushforwardMap_comp_map φ κ)
  rw [comapLinear_apply, resolutionClassLinear_apply, resolutionClassLinear_apply]
  exact comap_resolutionClass u _ _ _ _ _ _ _ _ Ψ' hΨ' s.val _

end Linear

end Sheaf.H'

end CategoryTheory
