/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.SmallEtale
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Affine
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Singleton
public import TauCeti.RingTheory.Flat.Amitsur.Indexed

/-!
# Singleton Čech complexes of the big sheaf of a quasi-coherent module

Let `F` be a quasi-coherent module on `Spec R` and `B` an `R`-algebra, and consider the
singleton family consisting of the affine scheme `Spec B → Spec R` over the affine base `Spec R`.
The Čech cochains of the big sheaf `F^a : (T, h) ↦ Γ(T, h^* F)` for this family are the
indexed tensor powers of `B` tensored with the module `M` of sections of `F^a` over the terminal
`Spec R`-scheme (`AlgebraicGeometry.singletonBigPresheafCechTensorIso`), and the Čech
differential is the Amitsur differential with coefficients in `M`, the alternating sum of the maps
inserting a unit in one slot (`AlgebraicGeometry.singletonBigPresheafCech_d_comp_tensorIso_hom`).
So the Čech complex is the Amitsur complex of `M`
(`AlgebraicGeometry.singletonBigPresheafCechAmitsurIso`).

When `B` is faithfully flat over `R`, the Amitsur complex is exact in positive degrees (Stacks,
Lemma 35.3.6), hence so is the Čech complex of `F^a`
(`AlgebraicGeometry.singletonBigPresheafCech_exactAt_succ`); its degree-zero cohomology is the sheaf
condition of `F^a`, which is faithfully flat descent. Since the small étale site of `Spec R` has
the same finite products, the same holds for the restriction of `F^a` to the small étale site and a
surjective étale `Spec B → Spec R`
(`AlgebraicGeometry.singletonSmallEtaleBigPresheafCech_exactAt_succ`). This is the vanishing of the
higher Čech cohomology of `F^a` for a standard fpqc covering of an affine scheme by one affine
scheme, the input of the comparison of the cohomology of quasi-coherent modules for the Zariski,
étale and fppf topologies (Stacks, Proposition 35.9.3, tag 03DW). The analogous statements for
the additive group `𝔾_a` are `AlgebraicGeometry.singletonGaCech_exactAt_succ` and
`AlgebraicGeometry.singletonSmallEtaleGaCech_exactAt_succ`.

## Main declarations

* `AlgebraicGeometry.singletonBigPresheafCechTensorIso`: the degree-`n` Čech term is
  `(⨂[R] _ : Fin (n + 1), B) ⊗[R] M`.
* `AlgebraicGeometry.singletonBigPresheafCech_d_comp_tensorIso_hom`: under this identification the
  Čech differential is the Amitsur differential `TauCeti.Amitsur.indexedDifferential`.
* `AlgebraicGeometry.singletonBigPresheafCechAmitsurIso`: the Čech complex is the Amitsur complex.
* `AlgebraicGeometry.singletonBigPresheafCech_exactAt_succ`,
  `AlgebraicGeometry.singletonSmallEtaleBigPresheafCech_exactAt_succ`: exactness in positive degrees
  for a faithfully flat, respectively surjective étale, affine cover.

## References

* The Stacks Project, Lemma 35.3.6 (tag 023M) for the exactness of the Amitsur complex, and
  Proposition 35.9.3 (tag 03DW), whose proof reduces to the Čech exactness proved here.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

variable (R : CommRingCat.{u}) (F : (Spec R).Modules) [F.IsQuasicoherent] (B : CommAlgCat.{u} R)

local notation "U" => Functor.obj (algSpec R) (op B)
local notation "M" => Scheme.Modules.bigTopModule F

/-- The degree-`n` singleton Čech term of the big sheaf `F^a` for `Spec B → Spec R` is the tensor
power of `B` indexed by `Fin (n + 1)`, tensored with the sections `M` of `F^a` over the terminal
`Spec R`-scheme. -/
def singletonBigPresheafCechTensorIso (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj F.bigPresheaf.presheaf).X n ≅
      AddCommGrpCat.of ((⨂[R] _ : Fin (n + 1), B) ⊗[R] M) :=
  TauCeti.CategoryTheory.singletonCechTermIso (U) F.bigPresheaf.presheaf n ≪≫
    Scheme.Modules.bigTensorSectionIso F (fun _ : Fin (n + 1) ↦ B)

/-- The comparison reads a Čech cochain as a section on the finite power of `Spec B` and then
as an element of the tensor power tensored with `M`. -/
theorem singletonBigPresheafCechTensorIso_hom (n : ℕ) :
    (singletonBigPresheafCechTensorIso R F B n).hom =
      (TauCeti.CategoryTheory.singletonCechTermIso (U) F.bigPresheaf.presheaf n).hom ≫
        (Scheme.Modules.bigTensorSectionIso F (fun _ : Fin (n + 1) ↦ B)).hom :=
  Iso.trans_hom _ _

/-- In tensor coordinates, the singleton Čech differential of `F^a` is the Amitsur differential
with coefficients in `M`, the alternating sum of unit insertions. -/
@[reassoc]
theorem singletonBigPresheafCech_d_comp_tensorIso_hom (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj F.bigPresheaf.presheaf).d n (n + 1) ≫
        (singletonBigPresheafCechTensorIso R F B (n + 1)).hom =
      (singletonBigPresheafCechTensorIso R F B n).hom ≫
        AddCommGrpCat.ofHom
          (TauCeti.Amitsur.indexedDifferential (R := R) B M n).toAddMonoidHom := by
  rw [singletonBigPresheafCechTensorIso, singletonBigPresheafCechTensorIso,
    TauCeti.CategoryTheory.singletonCech_d_comp_termIso_trans_hom (U) F.bigPresheaf.presheaf n
      (Scheme.Modules.bigTensorSectionIso F (fun _ : Fin (n + 1) ↦ B))
      (Scheme.Modules.bigTensorSectionIso F (fun _ ↦ B))
      (fun m ↦ AddCommGrpCat.ofHom ((PiTensorProduct.fiberwiseMul (R := R)
        (A := fun _ : Fin (n + 2) ↦ B) m.succAbove).toLinearMap.rTensor M).toAddMonoidHom)
      fun m ↦ by
        rw [TauCeti.CategoryTheory.singletonCechFace_eq_lift]
        -- The family `(fun _ ↦ B) ∘ m.succAbove` of the general statement is the constant family.
        exact Scheme.Modules.map_lift_op_comp_bigTensorSectionIso_hom F (fun _ : Fin (n + 2) ↦ B)
          m.succAbove]
  congr 1
  -- `homAddEquiv` turns the sum of morphisms into a sum of additive maps; its simps lemma does
  -- not fire on these `AddCommGrpCat.of` objects, so unfold it to evaluate each map at `x`.
  apply AddCommGrpCat.homAddEquiv.injective
  ext x
  simp [AddCommGrpCat.homAddEquiv, ConcreteCategory.homEquiv,
    TauCeti.Amitsur.indexedDifferential_apply]

section AmitsurComparison

open TauCeti.Amitsur

/-- The singleton Čech complex of the big sheaf `F^a` for `Spec B → Spec R` is the underlying
complex of abelian groups of the Amitsur complex of `B` with coefficients in the sections `M` of
`F^a` over the terminal `Spec R`-scheme. -/
def singletonBigPresheafCechAmitsurIso :
    ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (TauCeti.Amitsur.complex (R := R) B M) ≅
      (cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj F.bigPresheaf.presheaf :=
  complexIsoOfIndexedTensorIso B M _ (singletonBigPresheafCechTensorIso R F B)
    (singletonBigPresheafCech_d_comp_tensorIso_hom R F B)

/-- In degree `n`, the comparison transports an Amitsur cochain to indexed tensor coordinates
and then reads those coordinates as a Čech cochain. -/
@[simp]
theorem singletonBigPresheafCechAmitsurIso_hom_f (n : ℕ) :
    (singletonBigPresheafCechAmitsurIso R F B).hom.f n =
      (indexedTensorEquiv (R := R) B M n).toAddEquiv.toAddCommGrpIso.hom ≫
        (singletonBigPresheafCechTensorIso R F B n).inv :=
  complexIsoOfIndexedTensorIso_hom_f _ _ _ _ _ n

/-- In degree `n`, the inverse comparison reads a Čech cochain in indexed tensor coordinates and
then as an Amitsur cochain. -/
@[simp]
theorem singletonBigPresheafCechAmitsurIso_inv_f (n : ℕ) :
    (singletonBigPresheafCechAmitsurIso R F B).inv.f n =
      (singletonBigPresheafCechTensorIso R F B n).hom ≫
        (indexedTensorEquiv (R := R) B M n).toAddEquiv.toAddCommGrpIso.inv :=
  complexIsoOfIndexedTensorIso_inv_f _ _ _ _ _ n

/-- **Faithfully flat descent for the Čech complex of `F^a`.** For a faithfully flat
`R`-algebra `B`, the singleton Čech complex of the big sheaf `F^a` of a quasi-coherent module `F`
on `Spec R` for `Spec B → Spec R` is exact in every positive degree. -/
theorem singletonBigPresheafCech_exactAt_succ [Module.FaithfullyFlat R B] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj F.bigPresheaf.presheaf).ExactAt
      (n + 1) :=
  exactAt_succ_of_indexedTensorIso B M _ (singletonBigPresheafCechTensorIso R F B)
    (singletonBigPresheafCech_d_comp_tensorIso_hom R F B) n

/-- For a surjective étale map `Spec B → Spec R`, the singleton Čech complex of the restriction
of the big sheaf `F^a` to the small étale site of `Spec R` is exact in every positive degree. -/
theorem singletonSmallEtaleBigPresheafCech_exactAt_succ
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap R B)))]
    [Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B)))] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦
      Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj
      ((Scheme.Etale.forget (Spec R)).op ⋙ F.bigPresheaf.presheaf)).ExactAt (n + 1) :=
  singletonSmallEtaleCech_exactAt_of_algSpec R B F.bigPresheaf.presheaf (n + 1)
    (singletonBigPresheafCech_exactAt_succ R F B n)

/-- Positive-degree singleton Čech exactness of the restriction of `F^a` to the small étale site
also holds when the affine covering object is given intrinsically in the small étale site. -/
theorem singletonSmallEtaleBigPresheafCech_exactAt_succ_of_isAffine
    (V : (Spec R).Etale) [IsAffine V.left] [Surjective V.hom] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ V)).obj
      ((Scheme.Etale.forget (Spec R)).op ⋙ F.bigPresheaf.presheaf)).ExactAt (n + 1) :=
  singletonSmallEtaleCech_exactAt_of_isAffine _ V (n + 1) fun D ↦
    singletonSmallEtaleBigPresheafCech_exactAt_succ R F D n

end AmitsurComparison

end AlgebraicGeometry
