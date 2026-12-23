/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.ScalarExtensionUnit
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The scalar extension map on Čech complexes and cohomology

For quasi-coherent coefficients on a finite cover with affine intersections, pullback of
sections induces the canonical cohomology base change map along any map of base rings.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.CategoryTheory

namespace TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
  {ι : Type u} (U : ι → X.Opens) (M : X.Modules)

local notation "P" => Functor.obj (sectionsBasePresheafFunctor R) M
local notation "N" => Functor.obj (Scheme.Modules.pullback g) M
local notation "Q" => Functor.obj (sectionsBasePresheafFunctor R') N
local notation "F" => ModuleCat.extendScalars (algebraMap R R')
local notation "ab" S => forget₂ (ModuleCat S) AddCommGrpCat
local notation "K" => Functor.obj (cechComplexFunctor U) P
local notation "L" => Functor.obj (Functor.mapHomologicalComplex F (ComplexShape.up ℕ)) K

variable [Finite ι] [M.IsQuasicoherent]
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))

/-- The scalar extension unit followed by base change on the Čech complex is the Čech pullback
on underlying abelian groups. -/
@[reassoc]
theorem cechForgetIso_hom_comp_cechPullbackMap :
    (cechForgetIso U M).hom ≫ cechPullbackMap U (Opens.map g.base) (fun _ _ ↦ inferInstance)
        (g.toSheafPullbackComparison.app M) =
      HomologicalComplex.extendScalarsUnitAb K (algebraMap R R') ≫
        ((ab R').mapHomologicalComplex (.up ℕ)).map (cechComplexBaseChangeIso H U M hU).hom ≫
        (cechForgetIso (fun i ↦ g ⁻¹ᵁ U i) N).hom := by
  let ηAb := HomologicalComplex.extendScalarsUnitAb K (algebraMap R R')
  let V := fun i ↦ g ⁻¹ᵁ U i
  let EAb := ((ab R').mapHomologicalComplex (.up ℕ)).map (cechComplexBaseChangeIso H U M hU).hom
  let φ : (cechComplexFunctor U).obj M.presheaf ⟶ (cechComplexFunctor V).obj (N).presheaf :=
    cechPullbackMap U (Opens.map g.base) (fun _ _ ↦ inferInstance)
      (g.toSheafPullbackComparison.app M)
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [HomologicalComplex.comp_f]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  refine AddCommGrpCat.ext fun x ↦ ?_
  let b : Fin (n + 1) → ι := a
  let r := (homOfLE (g.preimage_finite_product fun j ↦ U (b j)).ge).op
  let π' : ((cechComplexFunctor V).obj (N).presheaf).X n ⟶
      (N).presheaf.obj (op (∏ᶜ fun j ↦ V (b j))) :=
    Pi.π (fun a : Fin (n + 1) → ι ↦ (N).presheaf.obj (op (∏ᶜ fun j ↦ V (a j)))) b
  let ξ := (cechComplexBaseChangeIso H U M hU).hom.f n
    (ModuleCat.ExtendScalars.oneTmul (algebraMap R R') ((K).X n) x)
  -- The underlying presheaf of `(toSheaf X).obj M` is `M.presheaf` definitionally;
  -- name the component maps at this carrier before rewriting their applications.
  change (((cechForgetIso U M).hom.f n ≫ φ.f n) ≫ π') x =
    ((ηAb.f n ≫ EAb.f n ≫ (cechForgetIso V N).hom.f n) ≫ π') x
  simp only [ConcreteCategory.comp_apply]
  have hξ : EAb.f n (ηAb.f n x) = ξ := by
    dsimp only [EAb, ξ]
    rw [Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.extendScalarsUnitAb_f_apply K (algebraMap R R') n x]
    rw [ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply]
    exact congrFun
      (LinearMap.toAddMonoidHom_coe ((cechComplexBaseChangeIso H U M hU).hom.f n).hom) _
  rw [hξ]
  calc
    _ = (N).presheaf.map r (g.pullbackSections M _
        (Pi.π (fun a : Fin (n + 1) → ι ↦ M.presheaf.obj (op (∏ᶜ fun j ↦ U (a j)))) b
          ((cechForgetIso U M).hom.f n x))) :=
      g.cechPullbackMap_f_π_apply U M n b _
    _ = _ := by
      have hx := cechForgetIso_hom_f_π_apply U M n b x
      have hy := cechForgetIso_hom_f_π_apply V N n b ξ
      have hbase := cechComplexBaseChangeIso_hom_f_π_oneTmul H U M hU n b x
      rw [hx]
      -- Normalize the three component laws on the same abelian-group carrier.
      have hr := sectionsBasePresheafFunctor_obj_map_hom_apply R' N r
        (g.pullbackSections M _
          (Pi.π (fun a : Fin (n + 1) → ι ↦ (P).obj (op (∏ᶜ fun j ↦ U (a j)))) b x))
      refine Eq.trans hr.symm ?_
      refine Eq.trans hbase.symm ?_
      exact hy.symm

private lemma homologyMap_cechForgetIso_hom_comp_cechPullbackMap (n : ℕ)
    (x : (((ab R).mapHomologicalComplex (.up ℕ)).obj K).homology n) :
    HomologicalComplex.homologyMap
      (cechPullbackMap U (Opens.map g.base) (fun _ _ ↦ inferInstance)
        (g.toSheafPullbackComparison.app M)) n
      (HomologicalComplex.homologyMap (cechForgetIso U M).hom n x) =
        HomologicalComplex.homologyMap (cechForgetIso (fun i ↦ g ⁻¹ᵁ U i) N).hom n
          (HomologicalComplex.homologyMap
            (((ab R').mapHomologicalComplex (.up ℕ)).map (cechComplexBaseChangeIso H U M hU).hom) n
            (HomologicalComplex.homologyMap
              (HomologicalComplex.extendScalarsUnitAb K (algebraMap R R')) n x)) := by
  let θ := cechPullbackMap U (Opens.map g.base) (fun _ _ ↦ inferInstance)
    (g.toSheafPullbackComparison.app M)
  let V := fun i ↦ g ⁻¹ᵁ U i
  let ηAb := HomologicalComplex.extendScalarsUnitAb K (algebraMap R R')
  let EAb := ((ab R').mapHomologicalComplex (.up ℕ)).map (cechComplexBaseChangeIso H U M hU).hom
  have chain : (cechForgetIso U M).hom ≫ θ = ηAb ≫ EAb ≫ (cechForgetIso V N).hom :=
    cechForgetIso_hom_comp_cechPullbackMap H U M hU
  have h : HomologicalComplex.homologyMap (cechForgetIso U M).hom n ≫
      HomologicalComplex.homologyMap θ n = HomologicalComplex.homologyMap ηAb n ≫
        HomologicalComplex.homologyMap EAb n ≫
          HomologicalComplex.homologyMap (cechForgetIso V N).hom n :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans <|
      (congrArg (fun f ↦ HomologicalComplex.homologyMap f n) chain).trans <|
        (HomologicalComplex.homologyMap_comp _ _ _).trans <|
          congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ _)
  exact ConcreteCategory.congr_hom h x

variable (hcover : ⨆ i, U i = ⊤)

/-- On tensors with scalar `1`, the comparison through Čech homology is geometric pullback. -/
theorem homologyCechComplexLinearEquiv_homologyBaseChange_one_tmul (n : ℕ)
    (x : (K).homology n) :
    homologyCechComplexLinearEquiv (S := R') (fun i ↦ g ⁻¹ᵁ U i)
        (letI : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
         g.isAffineOpen_finset_inf_preimage hU)
        (g.iSup_preimage_eq_top hcover) N n
        (HomologicalComplex.homologyMap (cechComplexBaseChangeIso H U M hU).hom n
          ((K).homologyBaseChange (rfl : (ComplexShape.up ℕ).prev n = _)
            (CochainComplex.next ℕ n) R' (1 ⊗ₜ[R] x))) =
      g.cohomologyPullback M n (homologyCechComplexLinearEquiv (S := R) U hU hcover M n x) := by
  -- Base change supplies the affine morphism instance.
  let : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  let V := fun i ↦ g ⁻¹ᵁ U i
  let D := (cechComplexFunctor V).obj Q
  let E := cechComplexBaseChangeIso H U M hU
  let ηAb := HomologicalComplex.extendScalarsUnitAb K (algebraMap R R')
  let y := (((K).sc n).mapHomologyIso (ab R)).inv x
  have hη := (K).homologyMap_extendScalarsUnitAb
    (rfl : (ComplexShape.up ℕ).prev n = _) (CochainComplex.next ℕ n) R' x
  let z := HomologicalComplex.homologyMap ηAb n y
  have hEth : ((D.sc n).mapHomologyIso (ab R')).inv
      (HomologicalComplex.homologyMap E.hom n ((((L).sc n).mapHomologyIso (ab R')).hom z)) =
      HomologicalComplex.homologyMap (((ab R').mapHomologicalComplex (.up ℕ)).map E.hom) n z := by
    have h := ShortComplex.mapHomologyIso_inv_naturality
      (φ := (HomologicalComplex.shortComplexFunctor _ _ n).map E.hom) (ab R')
    have hz := ConcreteCategory.congr_hom h ((((L).sc n).mapHomologyIso (ab R')).hom z)
    simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply] at hz
    exact hz
  have hx := homologyMap_cechForgetIso_hom_comp_cechPullbackMap H U M hU n y
  rw [homologyCechComplexLinearEquiv_apply, homologyCechComplexLinearEquiv_apply, ← hη]
  let e := homologyCechComplexIsoCohomology V (g.isAffineOpen_finset_inf_preimage hU)
    (g.iSup_preimage_eq_top hcover) N n
  exact (congrArg (fun v ↦ e.hom (HomologicalComplex.homologyMap (cechForgetIso V N).hom n v))
    hEth).trans <| (congrArg (fun v ↦ e.hom v) hx.symm).trans <|
      g.homologyCechComplexIsoCohomology_hom_cechPullbackMap U hU hcover
        (g.isAffineOpen_finset_inf_preimage hU) M n _

/-- The Čech homology comparisons identify the canonical homological and geometric base change. -/
theorem cohomologyBaseChange_comp_homologyCechComplexLinearEquiv
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) (n : ℕ) :
    (cohomologyBaseChange H.toCommSq M n).comp
        (LinearEquiv.baseChange R R' _ _
          (homologyCechComplexLinearEquiv (S := R) U hU hcover M n)).toLinearMap =
      (LinearEquiv.trans
        (HomologicalComplex.homologyMapIso (cechComplexBaseChangeIso H U M hU) n).toLinearEquiv
        (homologyCechComplexLinearEquiv (S := R') (fun i ↦ g ⁻¹ᵁ U i)
          (letI : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
           g.isAffineOpen_finset_inf_preimage hU)
          (g.iSup_preimage_eq_top hcover) N n)).toLinearMap.comp
          ((K).homologyBaseChange (rfl : (ComplexShape.up ℕ).prev n = _)
            (CochainComplex.next ℕ n) R') := by
  refine LinearMap.ext_one_tmul fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.baseChange_tmul, cohomologyBaseChange_tmul, one_smul]
  exact (homologyCechComplexLinearEquiv_homologyBaseChange_one_tmul H U M hU hcover n x).symm

/-- For quasi-coherent coefficients, canonical cohomology base change is bijective exactly
when Čech homology base change is, given a finite cover with affine finite intersections. -/
theorem bijective_cohomologyBaseChange_iff_bijective_homologyBaseChange
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) (n : ℕ) :
    Function.Bijective (cohomologyBaseChange H.toCommSq M n) ↔ Function.Bijective
      ((K).homologyBaseChange (rfl : (ComplexShape.up ℕ).prev n = _)
        (CochainComplex.next ℕ n) R') := by
  let : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  let eX := homologyCechComplexLinearEquiv (S := R) U hU hcover M n
  let eY := homologyCechComplexLinearEquiv (S := R') (fun i ↦ g ⁻¹ᵁ U i)
    (g.isAffineOpen_finset_inf_preimage hU) (g.iSup_preimage_eq_top hcover) N n
  let e := (HomologicalComplex.homologyMapIso (cechComplexBaseChangeIso H U M hU) n).toLinearEquiv
  let u := eX.baseChange R R' _ _
  let v := e.trans eY
  exact LinearEquiv.bijective_iff_of_comp_eq u v
    (cohomologyBaseChange_comp_homologyCechComplexLinearEquiv H U M hU hcover n).symm

end TauCeti.AlgebraicGeometry
