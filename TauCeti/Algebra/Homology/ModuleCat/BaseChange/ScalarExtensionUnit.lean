/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The scalar extension unit on homology

The adjunction unit for extending scalars induces the canonical homology base change map on
classes of the form `1 ⊗ₜ x`, also after forgetting the scalar action. The additive description
allows comparison with pullback on the underlying abelian Čech complexes.
-/

public section

open CategoryTheory Limits TensorProduct

namespace HomologicalComplex

universe u

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

private lemma extendRestrictScalars_unit_f_apply_cycle
    (K : HomologicalComplex (ModuleCat.{u} R) c) {i j : ι}
    (S : Type u) [CommRing S] [Algebra R S] (z : LinearMap.ker (K.d i j).hom) :
    (((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.mapHomologicalComplex c).app K).f
        i z.val = (K.extendScalarsTmulCycle S 1 z).val := by
  rw [NatTrans.mapHomologicalComplex_app_f, K.extendScalarsTmulCycle_val]
  exact (ModuleCat.extendRestrictScalarsAdj_unit_app_apply (algebraMap R S) (K.X i) z.val).trans
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (S := S) (K.X i) 1 z.val).symm

/-- The scalar extension unit induces canonical homology base change on tensors with `1`. -/
theorem homologyMap_extendRestrictScalars_unit (K : HomologicalComplex (ModuleCat.{u} R) c)
    {i' i j : ι} (hi' : c.prev i = i') (hij : c.next i = j)
    (S : Type u) [CommRing S] [Algebra R S] (x : K.homology i) :
    (ShortComplex.mapHomologyIso
      ((((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K).sc i)
      (ModuleCat.restrictScalars (algebraMap R S))).hom
      (homologyMap
        (((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.mapHomologicalComplex c).app K)
        i x) =
      K.homologyBaseChange hi' hij S (1 ⊗ₜ[R] x) := by
  let E := ModuleCat.extendScalars (algebraMap R S)
  let U := ModuleCat.restrictScalars (algebraMap R S)
  let L := (E.mapHomologicalComplex c).obj K
  let η : K ⟶ (U.mapHomologicalComplex c).obj L :=
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.mapHomologicalComplex c).app K
  obtain ⟨z, rfl⟩ := K.moduleCatKerHomologyClass_surjective hij x
  rw [homologyBaseChange_tmul_moduleCatKerHomologyClass, moduleCatKerHomologyClass_apply,
    moduleCatKerHomologyClass_apply]
  let w := K.moduleCatCyclesMk z.val j hij (LinearMap.mem_ker.mp z.property)
  let v := L.moduleCatCyclesMk (K.extendScalarsTmulCycle S 1 z).val j hij
    (LinearMap.mem_ker.mp (K.extendScalarsTmulCycle S 1 z).property)
  -- Evaluate on the chosen cycle to use naturality of the projection to homology.
  change (K.homologyπ i ≫ homologyMap η i ≫ ((L.sc i).mapHomologyIso U).hom) w =
    (U.map (L.homologyπ i)) v
  have hπ : ((L.sc i).map U).homologyπ ≫ ((L.sc i).mapHomologyIso U).hom =
      ((L.sc i).mapCyclesIso U).hom ≫ U.map (L.homologyπ i) :=
    (L.sc i).homologyπ_comp_mapHomologyIso_hom U
  have h : K.homologyπ i ≫ homologyMap η i ≫ ((L.sc i).mapHomologyIso U).hom =
      cyclesMap η i ≫ ((L.sc i).mapCyclesIso U).hom ≫ U.map (L.homologyπ i) :=
    (homologyπ_naturality_assoc η i _).trans (congrArg (cyclesMap η i ≫ ·) hπ)
  have hp := ConcreteCategory.congr_hom h w
  simp only [ModuleCat.comp_apply] at hp
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hp]
  congr 1
  have hmono : Function.Injective (U.map (L.iCycles i)) := fun a b hab ↦
    L.moduleCat_iCycles_injective i
      ((ModuleCat.restrictScalars.map_apply (algebraMap R S) (L.iCycles i) a).symm.trans
        (hab.trans (ModuleCat.restrictScalars.map_apply (algebraMap R S) (L.iCycles i) b)))
  apply hmono
  have hc : cyclesMap η i ≫ ((L.sc i).mapCyclesIso U).hom ≫ U.map (L.iCycles i) =
      K.iCycles i ≫ η.f i :=
    (congrArg (cyclesMap η i ≫ ·) (ShortComplex.mapCyclesIso_hom_iCycles (L.sc i) U)).trans
      (cyclesMap_i η i)
  have hincl := ConcreteCategory.congr_hom hc w
  simp only [ModuleCat.comp_apply] at hincl
  have hw : K.iCycles i w = z.val := K.iCycles_moduleCatCyclesMk _ _ _ _ _
  have hv : L.iCycles i v = (K.extendScalarsTmulCycle S 1 z).val :=
    L.iCycles_moduleCatCyclesMk _ _ _ _ _
  have hη : η.f i z.val = (K.extendScalarsTmulCycle S 1 z).val :=
    extendRestrictScalars_unit_f_apply_cycle K S z
  have hηw : η.f i (K.iCycles i w) = (K.extendScalarsTmulCycle S 1 z).val := by
    rw [hw, hη]
  have huv : U.map (L.iCycles i) v = (K.extendScalarsTmulCycle S 1 z).val :=
    (ModuleCat.restrictScalars.map_apply (algebraMap R S) (L.iCycles i) v).trans hv
  exact hincl.trans (hηw.trans huv.symm)

end HomologicalComplex

namespace HomologicalComplex

universe u v w

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- The scalar extension unit as a map between the underlying additive complexes. -/
noncomputable def extendScalarsUnitAb (K : HomologicalComplex (ModuleCat.{max w v} R) c)
    {S : Type v} [CommRing S] (f : R →+* S) :
    ((forget₂ (ModuleCat.{max w v} R) Ab).mapHomologicalComplex c).obj K ⟶
      ((forget₂ (ModuleCat.{max w v} S) Ab).mapHomologicalComplex c).obj
        (((ModuleCat.extendScalars f).mapHomologicalComplex c).obj K) :=
  ((forget₂ (ModuleCat.{max w v} R) Ab).mapHomologicalComplex c).map
    (((ModuleCat.extendRestrictScalarsAdj f).unit.mapHomologicalComplex c).app K)

/-- In each degree the additive scalar extension unit sends `x` to `1 ⊗ₜ x`. -/
@[simp↓]
lemma extendScalarsUnitAb_f_apply (K : HomologicalComplex (ModuleCat.{max w v} R) c)
    {S : Type v} [CommRing S] (f : R →+* S) (i : ι) (x : K.X i) :
    (K.extendScalarsUnitAb f).f i x = ModuleCat.ExtendScalars.oneTmul f (K.X i) x := by
  simp only [extendScalarsUnitAb, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f, ModuleCat.forget₂_map]
  exact (AddCommGrpCat.ofHom_apply _ x).trans
    ((congrFun (LinearMap.toAddMonoidHom_coe _) x).trans
      ((ModuleCat.extendRestrictScalarsAdj_unit_app_apply f (K.X i) x).trans
        (ModuleCat.ExtendScalars.oneTmul_apply f (K.X i) x).symm))

/-- The underlying additive chain map for scalar extension induces the canonical unit tensor
map in homology. -/
theorem homologyMap_forget₂_extendRestrictScalars_unit
    (K : HomologicalComplex (ModuleCat.{u} R) c) {i' i j : ι}
    (hi' : c.prev i = i') (hij : c.next i = j)
    (S : Type u) [CommRing S] [Algebra R S] (x : K.homology i) :
    (ShortComplex.mapHomologyIso
      ((((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K).sc i)
      (forget₂ (ModuleCat.{u} S) Ab)).hom
      (homologyMap (K.extendScalarsUnitAb (algebraMap R S)) i
        (((K.sc i).mapHomologyIso (forget₂ (ModuleCat.{u} R) Ab)).inv x)) =
      K.homologyBaseChange hi' hij S (1 ⊗ₜ[R] x) := by
  let E := ModuleCat.extendScalars (algebraMap R S)
  let U := ModuleCat.restrictScalars (algebraMap R S)
  let L := (E.mapHomologicalComplex c).obj K
  let FR := forget₂ (ModuleCat.{u} R) Ab
  let FS := forget₂ (ModuleCat.{u} S) Ab
  let η : K ⟶ (U.mapHomologicalComplex c).obj L :=
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.mapHomologicalComplex c).app K
  let ηAb := K.extendScalarsUnitAb (algebraMap R S)
  have hc : ((L.sc i).mapHomologyIso FS).hom =
      (((L.sc i).map U).mapHomologyIso FR).hom ≫ FR.map ((L.sc i).mapHomologyIso U).hom :=
    by
      simpa only [U, FR, FS, ModuleCat.restrictScalars_comp_forget₂] using
        (L.sc i).mapHomologyIso_comp_hom U FR
  have hn : ((K.sc i).mapHomologyIso FR).inv ≫ homologyMap ηAb i ≫
      (((L.sc i).map U).mapHomologyIso FR).hom = FR.map (homologyMap η i) := by
    rw [Iso.inv_comp_eq]
    exact ShortComplex.mapHomologyIso_hom_naturality
      (φ := (HomologicalComplex.shortComplexFunctor _ _ i).map η) FR
  have h : ((K.sc i).mapHomologyIso FR).inv ≫ homologyMap ηAb i ≫
      ((L.sc i).mapHomologyIso FS).hom =
      FR.map (homologyMap η i ≫ ((L.sc i).mapHomologyIso U).hom) := by
    calc
      _ = ((K.sc i).mapHomologyIso FR).inv ≫ homologyMap ηAb i ≫
            (((L.sc i).map U).mapHomologyIso FR).hom ≫
              FR.map ((L.sc i).mapHomologyIso U).hom :=
        congrArg (fun f ↦ ((K.sc i).mapHomologyIso FR).inv ≫ homologyMap ηAb i ≫ f) hc
      _ = _ := by
        rw [FR.map_comp]
        have e := congrArg (· ≫ FR.map ((L.sc i).mapHomologyIso U).hom) hn
        simp only [Category.assoc] at e
        exact e
  have hx := ConcreteCategory.congr_hom h x
  simp only [ConcreteCategory.comp_apply] at hx
  exact hx.trans (K.homologyMap_extendRestrictScalars_unit hi' hij S x)

end HomologicalComplex
