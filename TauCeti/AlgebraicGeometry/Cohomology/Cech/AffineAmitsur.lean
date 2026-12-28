/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.AffineTensor
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.SmallEtale
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.RingTheory.Flat.Amitsur.Indexed

import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical

/-!
# The affine singleton Čech complex and the Amitsur complex

The tensor coordinates on the affine singleton Čech complex identify its differential with
the algebraic Amitsur differential. Faithfully flat exactness then gives exactness on the
small étale site for surjective affine étale covers.

The comparison with the Amitsur complex is the instance of
`TauCeti.Amitsur.complexIsoOfIndexedTensorIso` for these tensor coordinates, and the passage to
the small étale site is `AlgebraicGeometry.singletonSmallEtaleCech_exactAt_of_algSpec`.

## References

* The Stacks Project, [Section 59.16: Faithfully flat descent](https://stacks.math.columbia.edu/tag/03O6),
  especially Lemma 59.16.3 for positive-degree Amitsur exactness.
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

variable (R : CommRingCat.{u}) (B : CommAlgCat.{u} R)

local notation "U" => Functor.obj (algSpec R) (op B)
local notation "P" => ObjectProperty.FullSubcategory.obj (Scheme.Ga (Spec R))

section AmitsurComparison

open TauCeti.Amitsur

/-- The tensor coordinates of `singletonGaCechTensorIso`, with the base ring as a trivial
tensor factor of coefficients, as for the Amitsur complex with coefficients in `R`. -/
private def singletonGaCechRidTensorIso (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)).X n ≅
      AddCommGrpCat.of ((⨂[R] _ : Fin (n + 1), B) ⊗[R] R) :=
  singletonGaCechTensorIso R B n ≪≫
    (TensorProduct.rid R (⨂[R] _ : Fin (n + 1), B)).symm.toAddEquiv.toAddCommGrpIso

/-- In these coordinates the Čech differential is `TauCeti.Amitsur.indexedDifferential` with
coefficients in `R`, by `singletonGaCech_d_comp_tensorIso_hom` and the right unitor. -/
private theorem singletonGaCech_d_comp_ridTensorIso_hom (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)).d n (n + 1) ≫
        (singletonGaCechRidTensorIso R B (n + 1)).hom =
      (singletonGaCechRidTensorIso R B n).hom ≫
        AddCommGrpCat.ofHom (indexedDifferential (R := R) B R n).toAddMonoidHom := by
  simp only [singletonGaCechRidTensorIso, Iso.trans_hom]
  rw [singletonGaCech_d_comp_tensorIso_hom_assoc, Category.assoc]
  congr 1
  ext x
  exact (TensorProduct.rid R _).injective <| by
    simpa using (rid_indexedDifferential (R := R) B n ((TensorProduct.rid R _).symm x)).symm

/-- The actual singleton Čech complex of the additive structure sheaf over an affine base is
the underlying additive-group complex of the Amitsur complex. -/
def singletonGaCechAmitsurIso :
    ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (TauCeti.Amitsur.complex (R := R) B R) ≅
      ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)) :=
  complexIsoOfIndexedTensorIso B R _ (singletonGaCechRidTensorIso R B)
    (singletonGaCech_d_comp_ridTensorIso_hom R B)

/-- In degree `n`, the forward comparison transports an Amitsur cochain to tensor coordinates
and then reads those coordinates as a Čech cochain. -/
@[simp]
theorem singletonGaCechAmitsurIso_hom_f (n : ℕ) :
    (singletonGaCechAmitsurIso R B).hom.f n =
      (tensorPowerEquiv (R := R) B n).toAddEquiv.toAddCommGrpIso.hom ≫
        (singletonGaCechTensorIso R B n).inv := by
  rw [singletonGaCechAmitsurIso, complexIsoOfIndexedTensorIso_hom_f, singletonGaCechRidTensorIso,
    Iso.trans_inv, ← Category.assoc]
  congr 1
  ext x
  simp [tensorPowerEquiv_def]

/-- In degree `n`, the inverse comparison reads the tensor coordinates of a Čech cochain
and then interprets them as an Amitsur cochain. -/
@[simp]
theorem singletonGaCechAmitsurIso_inv_f (n : ℕ) :
    (singletonGaCechAmitsurIso R B).inv.f n =
      (singletonGaCechTensorIso R B n).hom ≫
        (tensorPowerEquiv (R := R) B n).toAddEquiv.toAddCommGrpIso.inv := by
  rw [singletonGaCechAmitsurIso, complexIsoOfIndexedTensorIso_inv_f, singletonGaCechRidTensorIso,
    Iso.trans_hom, Category.assoc]
  congr 1
  ext x
  simp [tensorPowerEquiv_def]

/-- For a faithfully flat affine cover, the singleton Čech complex of the additive
structure sheaf is exact in every positive degree. -/
theorem singletonGaCech_exactAt_succ [Module.FaithfullyFlat R B] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)).ExactAt (n + 1) :=
  exactAt_succ_of_indexedTensorIso B R _ (singletonGaCechRidTensorIso R B)
    (singletonGaCech_d_comp_ridTensorIso_hom R B) n

/-- For a surjective étale map of affine schemes, the singleton Čech complex of
the small étale additive structure sheaf is exact in every positive degree. -/
theorem singletonSmallEtaleGaCech_exactAt_succ
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap R B)))]
    [Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B)))] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦
      Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj
      ((Scheme.restrictSmallEtale (Spec R)).obj (Scheme.Ga (Spec R))).obj).ExactAt (n + 1) :=
  singletonSmallEtaleCech_exactAt_of_algSpec R B (P) (n + 1) (singletonGaCech_exactAt_succ R B n)

/-- Positive-degree singleton Čech exactness also holds when the affine covering
object is given intrinsically in the small étale site. -/
theorem singletonSmallEtaleGaCech_exactAt_succ_of_isAffine
    (V : (Spec R).Etale) [IsAffine V.left] [Surjective V.hom] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ V)).obj
      ((Scheme.restrictSmallEtale (Spec R)).obj (Scheme.Ga (Spec R))).obj).ExactAt (n + 1) :=
  singletonSmallEtaleCech_exactAt_of_isAffine _ V (n + 1) fun D ↦
    singletonSmallEtaleGaCech_exactAt_succ R D n

end AmitsurComparison

end AlgebraicGeometry
