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
  let a := rightDerivedFixedFunctorIso.{u, v, max w y} R C (ind.obj V) 0
  let b := rightDerivedFixedFunctorIso.{u, w, max v y} R D V 0
  -- Give the components of `e` and the degree-zero comparisons the values of the fixed functors
  -- as endpoints, so that the composites below match syntactically.
  let eV : fixC.obj (ind.obj V) ⟶ fixD.obj V := e.hom.app V
  let zC : cohomology.{u, v, max u v w y} R C (ind.obj V) 0 ≅ fixC.obj (ind.obj V) :=
    cohomologyZeroIso.{u, v, max u v w y} R C (ind.obj V)
  let zD : cohomology.{u, w, max u v w y} R D V 0 ≅ fixD.obj V :=
    cohomologyZeroIso.{u, w, max u v w y} R D V
  have hzero : fixC.toRightDerivedZero.app (ind.obj V) ≫ c.inv ≫
      (NatIso.rightDerived e 0).hom.app V = eV ≫ fixD.toRightDerivedZero.app V :=
    ind.toRightDerivedZero_app_comp_rightDerivedCompObjIsoOfRightAcyclic_inv fixC
      (fun I _ ↦ fixC.rightAcyclic_of_injective (ind.obj I)) e hV
  have hC : fixC.toRightDerivedZero.app (ind.obj V) ≫ a.hom ≫ zC.hom = 𝟙 _ :=
    toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom.{
      u, v, max w y} R C (ind.obj V)
  have hD : fixD.toRightDerivedZero.app V ≫ b.hom ≫ zD.hom = 𝟙 _ :=
    toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom.{
      u, w, max v y} R D V
  apply (cancel_epi (fixC.toRightDerivedZero.app (ind.obj V) ≫ a.hom)).1
  rw [cohomologyInducedIsoOfRightAcyclic_hom]
  -- Transport the degree-zero square from derived invariants to cohomology.
  change (fixC.toRightDerivedZero.app (ind.obj V) ≫ a.hom) ≫
      (a.inv ≫ c.inv ≫ (NatIso.rightDerived e 0).hom.app V ≫ b.hom) ≫ zD.hom =
      (fixC.toRightDerivedZero.app (ind.obj V) ≫ a.hom) ≫ zC.hom ≫ eV
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hzero, reassoc_of% hC, hD, Category.comp_id]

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
