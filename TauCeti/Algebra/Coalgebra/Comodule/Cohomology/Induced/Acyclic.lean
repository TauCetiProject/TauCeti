/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Derived
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Injective
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.TensorIdentity.Derived

/-!
# Rational cohomology of induction-acyclic comodules

For a flat affine group and a flat subgroup, the rational cohomology of an induced
representation agrees with the cohomology of its inducing representation if that
representation is acyclic for induction. This is the form of Shapiro's lemma used with
vanishing of higher induction for dominant characters of a Borel subgroup.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.6 and II.4.5.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.Comodule.Cohomology

namespace BialgHom

universe u v w y

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
  {D : Type w} [Semiring D] [Bialgebra R D] [Module.Flat R D] (f : C →ₐc[R] D)

attribute [local instance] Comodule.cofree

/-- **Shapiro's lemma for an induction-acyclic coefficient.** If the higher right derived
functors of induction vanish on `V`, then its rational cohomology is the rational cohomology
of its induced comodule. -/
noncomputable def cohomologyInducedIsoOfRightAcyclic (V : ComoduleCat.{u, w, max u v w y} R D)
    (hV : let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
      (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).rightAcyclic V) (n : ℕ) :
    cohomology.{u, v, max u v w y} R C ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V) n ≅
      cohomology.{u, w, max u v w y} R D V n := by
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, v, max w y} R C
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
  let := CoalgHom.preservesInjectiveObjects_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
  let ind := ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom
  let fixC := ComoduleCat.fixedFunctor.{u, v, max u v w y} R C
  letI : PreservesLimitsOfSize.{0, 0} ind :=
    (ComoduleCat.inducedAdjunction.{u, v, w, max u w y} f.toCoalgHom).rightAdjoint_preservesLimits
  letI : PreservesFiniteLimits ind := PreservesLimitsOfSize.preservesFiniteLimits ind
  exact (rightDerivedFixedFunctorIso.{u, v, max w y} R C (ind.obj V) n).symm ≪≫
    (ind.rightDerivedCompObjIsoOfRightAcyclic fixC
      (fun I hI ↦ fixC.rightAcyclic_of_injective (ind.obj I)) hV n).symm ≪≫
    (NatIso.rightDerived (f.inducedCompFixedFunctorIso.{u, v, w, max u w y}) n).app V ≪≫
    rightDerivedFixedFunctorIso.{u, w, max v y} R D V n

/-- The Shapiro map for an induction-acyclic comodule is the derived composition comparison
transported to cohomology. -/
theorem cohomologyInducedIsoOfRightAcyclic_hom
    (V : ComoduleCat.{u, w, max u v w y} R D)
    (hV : let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
      (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).rightAcyclic V) (n : ℕ) :
    let := ComoduleCat.instEnoughInjectivesOfFlat.{u, v, max w y} R C
    let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
    let := CoalgHom.preservesInjectiveObjects_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
    let ind := ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom
    let fixC := ComoduleCat.fixedFunctor.{u, v, max u v w y} R C
    letI : PreservesLimitsOfSize.{0, 0} ind :=
      (ComoduleCat.inducedAdjunction.{u, v, w, max u w y} f.toCoalgHom).rightAdjoint_preservesLimits
    letI : PreservesFiniteLimits ind := PreservesLimitsOfSize.preservesFiniteLimits ind
    (f.cohomologyInducedIsoOfRightAcyclic V hV n).hom =
      (rightDerivedFixedFunctorIso.{u, v, max w y} R C (ind.obj V) n).inv ≫
      (ind.rightDerivedCompObjIsoOfRightAcyclic fixC
        (fun I _ ↦ fixC.rightAcyclic_of_injective (ind.obj I)) hV n).inv ≫
      (NatIso.rightDerived (f.inducedCompFixedFunctorIso.{u, v, w, max u w y}) n).hom.app V ≫
      (rightDerivedFixedFunctorIso.{u, w, max v y} R D V n).hom := (rfl)

/-- The inverse of the acyclic composition comparison, followed by the derived functor
isomorphism, commutes with the maps from degree-zero augmentations. -/
private theorem acyclicCompIso_zero
    {A₁ A₂ A₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃]
    [Abelian A₁] [Abelian A₂] [Abelian A₃] [EnoughInjectives A₁] [EnoughInjectives A₂]
    (F : A₁ ⥤ A₂) (G : A₂ ⥤ A₃) (H : A₁ ⥤ A₃)
    [F.Additive] [G.Additive] [H.Additive] [F.PreservesInjectiveObjects]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (e : F ⋙ G ≅ H) {V : A₁} (hV : F.rightAcyclic V) :
    G.toRightDerivedZero.app (F.obj V) ≫
        (F.rightDerivedCompObjIsoOfRightAcyclic G
          (fun K _ ↦ G.rightAcyclic_of_injective (F.obj K)) hV 0).inv ≫
        (NatIso.rightDerived e 0).hom.app V = e.hom.app V ≫ H.toRightDerivedZero.app V := by
  let c := F.rightDerivedCompObjIsoOfRightAcyclic G
    (fun K _ ↦ G.rightAcyclic_of_injective (F.obj K)) hV 0
  let I := injectiveResolution V
  -- Give the image resolution its mapped complex definitionally so the comparison uses identity.
  let J : InjectiveResolution (F.obj V) :=
    { cocomplex := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
      injective m := F.injective_obj_of_injective (I.injective m)
      ι := F.mapResolutionι I
      quasiIso := F.quasiIso_mapResolutionι_of_rightAcyclic I hV }
  let compIso := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℕ)
  let E : (G.mapHomologicalComplex (.up ℕ)).obj J.cocomplex ⟶
      (H.mapHomologicalComplex (.up ℕ)).obj I.cocomplex :=
    compIso.hom.app I.cocomplex ≫ (NatTrans.mapHomologicalComplex e.hom (.up ℕ)).app I.cocomplex
  have hcomp : c.inv ≫ (NatIso.rightDerived e 0).hom.app V ≫
      (I.isoRightDerivedObj H 0).hom =
      (J.isoRightDerivedObj G 0).hom ≫ HomologicalComplex.homologyMap E 0 := by
    have h := F.rightDerivedCompObjIsoOfRightAcyclic_hom_comp_isoRightDerivedObj_hom G
      (fun K _ ↦ G.rightAcyclic_of_injective (F.obj K)) hV 0 I J (𝟙 _) (Category.comp_id _)
    have h' : c.hom ≫ (J.isoRightDerivedObj G 0).hom =
        (I.isoRightDerivedObj (F ⋙ G) 0).hom ≫ HomologicalComplex.homologyMap
          (compIso.inv.app I.cocomplex) 0 := by
      rw [Functor.comp_map, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
      exact h.trans (congrArg (_ ≫ ·) (Category.comp_id _))
    rw [Iso.inv_comp_eq, reassoc_of% h']
    simp only [E, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id_app_assoc]
    rw [NatIso.rightDerived_hom, ← HomologicalComplex.homologyFunctor_map]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (fun g ↦ g ≫ (I.isoRightDerivedObj H 0).hom) (I.rightDerived_app_eq e.hom 0)
  have hcycles : J.toRightDerivedZero' G ≫ HomologicalComplex.cyclesMap E 0 =
      e.hom.app V ≫ I.toRightDerivedZero' H := by
    apply (cancel_mono (((H.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).iCycles 0)).1
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc,
      InjectiveResolution.toRightDerivedZero'_comp_iCycles, E, compIso, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplexCompIso_hom_app_f, Iso.refl_hom, NatTrans.id_app,
      NatTrans.mapHomologicalComplex_app_f]
    exact (congrArg (G.map (J.ι.f 0) ≫ ·)
      (Category.id_comp (e.hom.app (I.cocomplex.X 0)))).trans
      ((congrArg (fun g ↦ G.map g ≫ e.hom.app (I.cocomplex.X 0))
        (F.mapResolutionι_f_zero I)).trans (e.hom.naturality (I.ι.f 0)))
  apply (cancel_mono (I.isoRightDerivedObj H 0).hom).1
  simp only [Category.assoc]
  rw [hcomp, J.toRightDerivedZero_eq G, I.toRightDerivedZero_eq H]
  simp only [HomologicalComplex.isoHomologyπ_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [HomologicalComplex.homologyπ_naturality, reassoc_of% hcycles]

/-- In degree zero, the Shapiro map for induction-acyclic coefficients is evaluation at the
identity under the identifications with invariants. -/
@[reassoc]
theorem cohomologyInducedIsoOfRightAcyclic_zero_hom_comp_cohomologyZeroIso_hom
    (V : ComoduleCat.{u, w, max u v w y} R D)
    (hV : let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
      (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).rightAcyclic V) :
    (f.cohomologyInducedIsoOfRightAcyclic V hV 0).hom ≫
        (cohomologyZeroIso.{u, w, max u v w y} R D V).hom =
      (cohomologyZeroIso.{u, v, max u v w y} R C
          ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V)).hom ≫
        (f.inducedCompFixedFunctorIso.{u, v, w, max u w y}).hom.app V := by
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, v, max w y} R C
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
  let := CoalgHom.preservesInjectiveObjects_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
  let ind := ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom
  let fixC := ComoduleCat.fixedFunctor.{u, v, max u v w y} R C
  let fixD := ComoduleCat.fixedFunctor.{u, w, max u v w y} R D
  let : PreservesLimitsOfSize.{0, 0} ind :=
    (ComoduleCat.inducedAdjunction.{u, v, w, max u w y} f.toCoalgHom).rightAdjoint_preservesLimits
  let : PreservesFiniteLimits ind := PreservesLimitsOfSize.preservesFiniteLimits ind
  let e : ind ⋙ fixC ≅ fixD := f.inducedCompFixedFunctorIso.{u, v, w, max u w y}
  let c := ind.rightDerivedCompObjIsoOfRightAcyclic fixC
    (fun I _ ↦ fixC.rightAcyclic_of_injective (ind.obj I)) hV 0
  have hzero : fixC.toRightDerivedZero.app (ind.obj V) ≫ c.inv ≫
      (NatIso.rightDerived e 0).hom.app V = e.hom.app V ≫ fixD.toRightDerivedZero.app V :=
    acyclicCompIso_zero ind fixC fixD e hV
  let a := rightDerivedFixedFunctorIso.{u, v, max w y} R C (ind.obj V) 0
  let b := rightDerivedFixedFunctorIso.{u, w, max v y} R D V 0
  apply (cancel_epi (fixC.toRightDerivedZero.app (ind.obj V) ≫ a.hom)).1
  rw [cohomologyInducedIsoOfRightAcyclic_hom]
  -- Transport the degree-zero square from derived invariants to cohomology.
  change (fixC.toRightDerivedZero.app (ind.obj V) ≫ a.hom) ≫
      (a.inv ≫ c.inv ≫ (NatIso.rightDerived e 0).hom.app V ≫ b.hom) ≫
        (cohomologyZeroIso.{u, w, max u v w y} R D V).hom =
      (fixC.toRightDerivedZero.app (ind.obj V) ≫ a.hom) ≫
        (cohomologyZeroIso.{u, v, max u v w y} R C (ind.obj V)).hom ≫ e.hom.app V
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hzero]
  rw [show fixC.toRightDerivedZero.app (ind.obj V) ≫ a.hom ≫
      (cohomologyZeroIso.{u, v, max u v w y} R C (ind.obj V)).hom ≫ e.hom.app V =
      e.hom.app V from
    (toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom_assoc.{
      u, v, max w y} R C (ind.obj V) _).trans (Category.id_comp _)]
  exact congrArg (e.hom.app V ≫ ·)
    (toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom.{
      u, w, max v y} R D V) |>.trans (Category.comp_id _)

section Field

variable {k : Type u} [Field k] {G : Type v} [Ring G] [HopfAlgebra k G]
  {B : Type w} [CommRing B] [HopfAlgebra k B]
  (p : G →ₐc[k] B) (X : ComoduleCat.{u, v, max u v w y} k G)
  (V : ComoduleCat.{u, w, max u v w y} k B)

/-- For an induction-acyclic `V`, the cohomology of `X ⊗ Ind V` on the ambient group is the
cohomology of `Res X ⊗ V` on the subgroup. The acyclicity condition is on `V` alone. -/
noncomputable def cohomologyTensorInducedIsoOfRightAcyclic
    (hV : let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} k B
      (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} p.toCoalgHom).rightAcyclic V)
    (n : ℕ) :
    (cohomologyFunctor.{u, v, max u v w y} k G n).obj
        ((ComoduleCat.tensorLeftFunctor X).obj
          ((ComoduleCat.inducedFunctor p.toCoalgHom).obj V)) ≅
      cohomology.{u, w, max u v w y} k B
        ((ComoduleCat.tensorLeftFunctor ((ComoduleCat.corestrict p.toCoalgHom).obj X)).obj V) n :=
  let W := (ComoduleCat.tensorLeftFunctor ((ComoduleCat.corestrict p.toCoalgHom).obj X)).obj V
  let e := (p.inducedTensorLeftIso.{u, v, w, y} X).app V
  (cohomologyFunctor.{u, v, max u v w y} k G n).mapIso e ≪≫
    p.cohomologyInducedIsoOfRightAcyclic.{u, v, w, y} W
      (p.rightAcyclic_inducedFunctor_tensorLeft.{u, v, w, y} X V hV) n

/-- The tensor form of the Shapiro map first applies the tensor identity in cohomology. -/
theorem cohomologyTensorInducedIsoOfRightAcyclic_hom
    (hV : let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} k B
      (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} p.toCoalgHom).rightAcyclic V)
    (n : ℕ) :
    let W := (ComoduleCat.tensorLeftFunctor ((ComoduleCat.corestrict p.toCoalgHom).obj X)).obj V
    (p.cohomologyTensorInducedIsoOfRightAcyclic.{u, v, w, y} X V hV n).hom =
      (cohomologyFunctor.{u, v, max u v w y} k G n).map
        ((p.inducedTensorLeftIso.{u, v, w, y} X).hom.app V) ≫
      (p.cohomologyInducedIsoOfRightAcyclic.{u, v, w, y} W
        (p.rightAcyclic_inducedFunctor_tensorLeft.{u, v, w, y} X V hV) n).hom := (rfl)

end Field

end BialgHom
