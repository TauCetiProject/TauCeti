/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Linear
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import TauCeti.Algebra.Category.ModuleCat.Basic
import TauCeti.Algebra.Homology.Linear
import TauCeti.CategoryTheory.Abelian.LeftDerived

/-!
# Scalar-linear Tor over a linear category

The abelian group `Torₙ(G, F)` over an `R`-linear category inherits an `R`-action
from the scalar endomorphisms of either module. On a projective resolution of `F`,
the scalar chain map lifts the scalar endomorphism of `F`. Tensor balancing
identifies its induced map with the one from the scalar endomorphism of `G`. This gives a
bifunctor to `ModuleCat R` which is linear in each variable for commutative `R`.
Over a commutative ring, `linearTorIsoHomology` computes its values as the
homology of the scalar-linear tensor with a projective resolution. This comparison
is compatible with `ProjectiveResolution.isoLeftDerivedObj` after forgetting scalars
and is natural in right-module maps and in maps of projective resolutions.

## References

* J. L. Fisher, *The tensor product of functors, satellites, and derived functors*,
  J. Algebra 8 (1968), §2, (2.5.1), for the partial left derived tensor functor.
* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §11, pp. 50–51,
  for the action of central scalars on additive functors.
-/

public section

noncomputable section

open CategoryTheory
open CategoryTheory.AdditiveFunctor (smulEnd)

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]
variable (R : Type*) [Ring R] [Linear R C]

attribute [local instance] AdditiveFunctor.sourceLinear

/-- The scalar endomorphisms of the right and left modules induce the same endomorphism of Tor. -/
theorem tor_map_app_smulEnd (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R) :
    ((tor n).map (smulEnd R r G)).app F = ((tor n).obj G).map (smulEnd R r F) := by
  let P := projectiveResolution F
  let T := tensor.obj G
  let φ : P.complex ⟶ P.complex := r • 𝟙 _
  have hφ : φ.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ smulEnd R r F := by
    rw [← AdditiveFunctor.sourceLinear_smul_id R F r]
    simp [φ, -AdditiveFunctor.sourceLinear_smul_id]
  have hTensor :
      (NatTrans.mapHomologicalComplex (tensor.map (smulEnd R r G)) _).app P.complex =
        (T.mapHomologicalComplex _).map φ := by
    apply HomologicalComplex.Hom.ext
    funext i
    simpa only [φ, T, NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
      AdditiveFunctor.sourceLinear_smul_id] using
      tensor_map_app_smulEnd R G (P.complex.X i) r
  apply (cancel_mono (P.isoLeftDerivedObj T n).hom).1
  calc
    _ = _ := P.leftDerived_app_comp_isoLeftDerivedObj_hom (tensor.map (smulEnd R r G)) n
    _ = (P.isoLeftDerivedObj T n).hom ≫
        HomologicalComplex.homologyMap ((T.mapHomologicalComplex _).map φ) n := by rw [hTensor]
    _ = _ := (ProjectiveResolution.isoLeftDerivedObj_hom_naturality _ P P φ hφ T n).symm

/-- Tor with the scalar action induced by the left module, retaining the underlying abelian
groups and maps of `tor`. -/
abbrev linearTor (n : ℕ) : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R :=
  (tor n).liftToModuleCatBifunctor R

/-- Scalars on Tor act through the scalar endomorphism of the left module. -/
theorem linearTor_smul (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R)
    (z : ((linearTor R n).obj G).obj F) :
    r • z = ((tor n).obj G).map (smulEnd R r F) z := by
  simpa only [AdditiveFunctor.sourceLinear_smul_id] using
    (tor n).liftToModuleCatBifunctor_smul R G F r z

/-- The right-module scalar endomorphism induces the same scalar action on Tor. -/
theorem linearTor_smul_left (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R)
    (z : ((linearTor R n).obj G).obj F) :
    r • z = ((tor n).map (smulEnd R r G)).app F z := by
  rw [tor_map_app_smulEnd]
  exact linearTor_smul R n G F r z

/-- Forgetting the scalar action on Tor recovers the abelian-group-valued Tor bifunctor. -/
abbrev linearTorForgetIso (n : ℕ) :
    linearTor R n (C := C) ⋙
      (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) ≅
        tor n :=
  (tor n).liftToModuleCatBifunctorForgetIso R

/-- Compare the homology functors on a complex of left modules before and after forgetting
the scalars of the tensor product. -/
def linearTensorHomologyForgetIso (n : ℕ) (G : ModCat.{w} Cᵒᵖ) :
    (((linearTensor R).obj G).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} R) _ n) ⋙
      forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} ≅
    (tensor.obj G).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
      HomologicalComplex.homologyFunctor AddCommGrpCat.{w} _ n :=
  let U := forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}
  have : Limits.PreservesFiniteColimits U := ⟨fun _ _ _ ↦ inferInstance⟩
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (U.mapHomologicalComplexCompHomologyFunctorIso _ n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso ((linearTensorForgetIso R).app G) _) _

/-- The tensor homology comparison identifies the underlying group of scalar-linear homology
with the homology of the underlying complex, then applies the homology map of the tensor
comparison. -/
@[reassoc]
theorem linearTensorHomologyForgetIso_hom_app (n : ℕ) (G : ModCat.{w} Cᵒᵖ)
    (K : ChainComplex (ModCat.{w} C) ℕ) :
    (linearTensorHomologyForgetIso R n G).hom.app K =
      let U := forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}
      have : Limits.PreservesFiniteColimits U := ⟨fun _ _ _ ↦ inferInstance⟩
      let c := ComplexShape.down ℕ
      (U.mapHomologicalComplexCompHomologyFunctorIso c n).inv.app
          ((((linearTensor R).obj G).mapHomologicalComplex c).obj K) ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso ((linearTensorForgetIso R).app G) c).hom.app K)
          n := by
  simp only [linearTensorHomologyForgetIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp]
  -- The homology functor acts on morphisms by `HomologicalComplex.homologyMap`.
  rfl

/-- The comparison between scalar-linear and additive tensor homology commutes with the
homology maps induced by a right-module morphism. -/
@[reassoc]
theorem linearTensorHomologyForgetIso_hom_naturality (n : ℕ)
    {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G') (K : ChainComplex (ModCat.{w} C) ℕ) :
    (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).map
        (HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((linearTensor R).map g) _).app K) n) ≫
      (linearTensorHomologyForgetIso R n G').hom.app K =
    (linearTensorHomologyForgetIso R n G).hom.app K ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (tensor.map g) _).app K) n := by
  let U := forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}
  have : Limits.PreservesFiniteColimits U := ⟨fun _ _ _ ↦ inferInstance⟩
  let c := ComplexShape.down ℕ
  let α := (NatTrans.mapHomologicalComplex ((linearTensor R).map g) c).app K
  let β := (NatTrans.mapHomologicalComplex (tensor.map g) c).app K
  let e := U.mapHomologicalComplexCompHomologyFunctorIso c n
  let i := (Functor.mapHomologicalComplexCompIso ((linearTensorForgetIso R).app G) c).hom.app K
  let i' := (Functor.mapHomologicalComplexCompIso ((linearTensorForgetIso R).app G') c).hom.app K
  have h : (U.mapHomologicalComplex c).map α ≫ i' = i ≫ β := by
    apply HomologicalComplex.Hom.ext
    funext j
    exact NatTrans.congr_app ((linearTensorForgetIso R).hom.naturality g) (K.X j)
  have hH := congrArg (fun k ↦ HomologicalComplex.homologyMap k n) h
  simp only [HomologicalComplex.homologyMap_comp] at hH
  have he : U.map (HomologicalComplex.homologyMap α n) ≫ e.inv.app _ =
      e.inv.app _ ≫ HomologicalComplex.homologyMap ((U.mapHomologicalComplex c).map α) n :=
    e.inv.naturality α
  rw [linearTensorHomologyForgetIso_hom_app, linearTensorHomologyForgetIso_hom_app]
  -- Name the comparison maps as in the two naturality identities.
  change U.map (HomologicalComplex.homologyMap α n) ≫
      (e.inv.app _ ≫ HomologicalComplex.homologyMap i' n) =
    (e.inv.app _ ≫ HomologicalComplex.homologyMap i n) ≫ HomologicalComplex.homologyMap β n
  simp only [Category.assoc, reassoc_of% he, hH]

section CommRing

variable (S : Type*) [CommRing S] [Linear S C]

/-- The curried scalar-linear Tor bifunctor is linear in the right module. -/
instance (n : ℕ) : (linearTor S n (C := C)).Linear S :=
  (tor n).liftToModuleCatBifunctor_linear_of_map_smul_id fun G F r ↦ by
    simpa only [AdditiveFunctor.sourceLinear_smul_id] using tor_map_app_smulEnd S n G F r

/-- A projective resolution of the left module computes scalar-linear Tor by the homology
of its scalar-linear tensor complex. -/
def linearTorIsoHomology (n : ℕ) (G : ModCat.{w} Cᵒᵖ) {F : ModCat.{w} C}
    (P : ProjectiveResolution F) :
    ((linearTor S n).obj G).obj F ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} S) (ComplexShape.down ℕ) n).obj
        ((((linearTensor S).obj G).mapHomologicalComplex _).obj P.complex) := by
  let U := forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}
  let T := tensor.obj G
  let H := ((linearTensor S).obj G).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{w} S) _ n
  let V := T.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat.{w} _ n
  let e : (linearTor S n).obj G ⋙ U ≅ T.leftDerived n := (linearTorForgetIso S n).app G
  let d : H ⋙ U ≅ V := linearTensorHomologyForgetIso S n G
  refine ModuleCat.isoMk (e.app F ≪≫ P.isoLeftDerivedObj T n ≪≫ d.symm.app P.complex) ?_
  intro r
  let f : F ⟶ F := r • 𝟙 F
  let φ : P.complex ⟶ P.complex := r • 𝟙 _
  have hφ : φ.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ f := by
    simp [φ, f, -AdditiveFunctor.sourceLinear_smul_id]
  have hF : U.map (((linearTor S n).obj G).map f) =
      ((((linearTor S n).obj G).obj F).smul r).asHom := by
    rw [(Functor.linear_iff S _).1 inferInstance F r]
    exact ModuleCat.forget₂_map_smul_id _ r
  have hP : U.map (H.map φ) = ((H.obj P.complex).smul r).asHom := by
    have hH : H.Linear S := (inferInstance :
      (((linearTensor S).obj G).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} S) _ n).Linear S)
    rw [(Functor.linear_iff S H).1 hH P.complex r]
    exact ModuleCat.forget₂_map_smul_id _ r
  have hd : d.inv.app P.complex ≫ U.map (H.map φ) = V.map φ ≫ d.inv.app P.complex :=
    (d.inv.naturality φ).symm
  have he : e.hom.app F ≫ (T.leftDerived n).map f =
      U.map (((linearTor S n).obj G).map f) ≫ e.hom.app F := (e.hom.naturality f).symm
  have hres : (P.isoLeftDerivedObj T n).hom ≫ V.map φ =
      (T.leftDerived n).map f ≫ (P.isoLeftDerivedObj T n).hom :=
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P P φ hφ T n).symm
  -- Name the target as `H.obj P.complex` so rewriting sees the scalar action in `hP`.
  change _ ≫ ((H.obj P.complex).smul r).asHom = _
  rw [← hF, ← hP]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
  rw [hd, reassoc_of% hres, reassoc_of% he]

/-- After forgetting scalars, the linear Tor comparison agrees with the additive
projective-resolution comparison. -/
@[reassoc]
theorem forget₂_map_linearTorIsoHomology_hom_comp (n : ℕ) (G : ModCat.{w} Cᵒᵖ)
    {F : ModCat.{w} C} (P : ProjectiveResolution F) :
    (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}).map (linearTorIsoHomology S n G P).hom ≫
        (linearTensorHomologyForgetIso S n G).hom.app P.complex =
      ((linearTorForgetIso S n).hom.app G).app F ≫ (P.isoLeftDerivedObj (tensor.obj G) n).hom := by
  simp only [linearTorIsoHomology, ModuleCat.isoMk_hom, ModuleCat.forget₂_map_homMk,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc, Iso.inv_hom_id_app]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- The linear Tor comparison intertwines a left-module map with the homology map
of any chain map lifting it between the chosen projective resolutions. -/
@[reassoc]
theorem linearTorIsoHomology_hom_naturality (n : ℕ) (G : ModCat.{w} Cᵒᵖ)
    {F F' : ModCat.{w} C} (f : F ⟶ F') (P : ProjectiveResolution F)
    (Q : ProjectiveResolution F') (φ : P.complex ⟶ Q.complex)
    (hφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) :
    ((linearTor S n).obj G).map f ≫ (linearTorIsoHomology S n G Q).hom =
      (linearTorIsoHomology S n G P).hom ≫ HomologicalComplex.homologyMap
        ((((linearTensor S).obj G).mapHomologicalComplex _).map φ) n := by
  let U := forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}
  let T := tensor.obj G
  let e : (linearTor S n).obj G ⋙ U ≅ T.leftDerived n := (linearTorForgetIso S n).app G
  let d := linearTensorHomologyForgetIso S n G
  let m' := HomologicalComplex.homologyMap ((T.mapHomologicalComplex _).map φ) n
  apply U.map_injective
  simp only [Functor.map_comp]
  apply (cancel_mono (d.hom.app Q.complex)).1
  calc
    _ = U.map (((linearTor S n).obj G).map f) ≫ e.hom.app F' ≫ (Q.isoLeftDerivedObj T n).hom :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (forget₂_map_linearTorIsoHomology_hom_comp S n G Q))
    _ = e.hom.app F ≫ (P.isoLeftDerivedObj T n).hom ≫ m' :=
      (e.hom.naturality_assoc f _).trans (congrArg (_ ≫ ·)
        (ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ hφ T n))
    _ = U.map (linearTorIsoHomology S n G P).hom ≫ d.hom.app P.complex ≫ m' :=
      (forget₂_map_linearTorIsoHomology_hom_comp_assoc S n G P m').symm
    _ = _ := (congrArg (_ ≫ ·) (d.hom.naturality φ).symm).trans (Category.assoc _ _ _).symm

/-- The linear Tor comparison intertwines a right-module map with the homology map
of the induced map of tensor complexes for a fixed projective resolution. -/
@[reassoc]
theorem linearTor_map_app_comp_linearTorIsoHomology_hom (n : ℕ)
    {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G') {F : ModCat.{w} C} (P : ProjectiveResolution F) :
    ((linearTor S n).map g).app F ≫ (linearTorIsoHomology S n G' P).hom =
      (linearTorIsoHomology S n G P).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((linearTensor S).map g) _).app P.complex) n := by
  let U := forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}
  let e := (linearTorForgetIso S n (C := C)).hom
  let d := linearTensorHomologyForgetIso S n G
  let d' := linearTensorHomologyForgetIso S n G'
  let m := HomologicalComplex.homologyMap
    ((NatTrans.mapHomologicalComplex (tensor.map g) _).app P.complex) n
  apply U.map_injective
  simp only [Functor.map_comp]
  apply (cancel_mono (d'.hom.app P.complex)).1
  have he : U.map (((linearTor S n).map g).app F) ≫ (e.app G').app F =
      (e.app G).app F ≫ ((tor n).map g).app F := NatTrans.congr_app (e.naturality g) F
  calc
    _ = U.map (((linearTor S n).map g).app F) ≫
        (e.app G').app F ≫ (P.isoLeftDerivedObj (tensor.obj G') n).hom :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (forget₂_map_linearTorIsoHomology_hom_comp S n G' P))
    _ = (e.app G).app F ≫ (P.isoLeftDerivedObj (tensor.obj G) n).hom ≫ m :=
      ((reassoc_of% he) _).trans (congrArg (_ ≫ ·) (tor_map_app_comp_isoLeftDerivedObj_hom g P n))
    _ = U.map (linearTorIsoHomology S n G P).hom ≫ d.hom.app P.complex ≫ m :=
      (forget₂_map_linearTorIsoHomology_hom_comp_assoc S n G P m).symm
    _ = _ := (congrArg (_ ≫ ·)
      (linearTensorHomologyForgetIso_hom_naturality S n g P.complex).symm).trans
        (Category.assoc _ _ _).symm

end CommRing

end TauCeti.ModCat
