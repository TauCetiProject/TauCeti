/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Affine
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Singleton
public import TauCeti.RingTheory.Flat.Amitsur.Indexed

import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor

/-!
# Singleton Čech complexes of the big sheaf of a quasi-coherent module

Let `F` be a quasi-coherent module on `Spec R` and `B` an `R`-algebra, and consider the
singleton family consisting of the affine scheme `Spec B → Spec R` over the affine base `Spec R`.
The Čech cochains of the big sheaf `F^a : (T, h) ↦ Γ(T, h^* F)` for this family are the
indexed tensor powers of `B` tensored with the module `M` of sections of `F^a` over the terminal
`Spec R`-scheme (`AlgebraicGeometry.singletonBigSheafCechTensorIso`), and the Čech differential is
the Amitsur differential with coefficients in `M`, the alternating sum of the maps inserting a unit
in one slot (`AlgebraicGeometry.singletonBigSheafCech_d_comp_tensorIso_hom`). So the Čech complex
is the Amitsur complex of `M` (`AlgebraicGeometry.singletonBigSheafCechAmitsurIso`).

When `B` is faithfully flat over `R`, the Amitsur complex is exact in positive degrees (Stacks,
Lemma 35.3.6), hence so is the Čech complex of `F^a`
(`AlgebraicGeometry.singletonBigSheafCech_exactAt_succ`); its degree-zero cohomology is the sheaf
condition of `F^a`, which is faithfully flat descent. Since the small étale site of `Spec R` has
the same finite products, the same holds for the restriction of `F^a` to the small étale site and a
surjective étale `Spec B → Spec R`
(`AlgebraicGeometry.singletonSmallEtaleBigSheafCech_exactAt_succ`). This is the vanishing of the
higher Čech cohomology of `F^a` for a standard fpqc covering of an affine scheme by one affine
scheme, the input of the comparison of the cohomology of quasi-coherent modules for the Zariski,
étale and fppf topologies (Stacks, Proposition 35.9.3, tag 03DW). The analogous statements for
the additive group `𝔾_a` are `AlgebraicGeometry.singletonGaCech_exactAt_succ` and
`AlgebraicGeometry.singletonSmallEtaleGaCech_exactAt_succ`.

## Main declarations

* `AlgebraicGeometry.singletonBigSheafCechTensorIso`: the degree-`n` Čech term is
  `(⨂[R] _ : Fin (n + 1), B) ⊗[R] M`.
* `AlgebraicGeometry.singletonBigSheafCech_d_comp_tensorIso_hom`: under this identification the
  Čech differential is the Amitsur differential `TauCeti.Amitsur.indexedDifferential`.
* `AlgebraicGeometry.singletonBigSheafCechAmitsurIso`: the Čech complex is the Amitsur complex.
* `AlgebraicGeometry.singletonBigSheafCech_exactAt_succ`,
  `AlgebraicGeometry.singletonSmallEtaleBigSheafCech_exactAt_succ`: exactness in positive degrees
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
def singletonBigSheafCechTensorIso (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj F.bigPresheaf.presheaf).X n ≅
      AddCommGrpCat.of ((⨂[R] _ : Fin (n + 1), B) ⊗[R] M) :=
  TauCeti.CategoryTheory.singletonCechTermIso (U) F.bigPresheaf.presheaf n ≪≫
    Scheme.Modules.bigTensorSectionIso F (fun _ : Fin (n + 1) ↦ B)

/-- The comparison reads a Čech cochain as a section on the finite power of `Spec B` and then
as an element of the tensor power tensored with `M`. -/
theorem singletonBigSheafCechTensorIso_hom (n : ℕ) :
    (singletonBigSheafCechTensorIso R F B n).hom =
      (TauCeti.CategoryTheory.singletonCechTermIso (U) F.bigPresheaf.presheaf n).hom ≫
        (Scheme.Modules.bigTensorSectionIso F (fun _ : Fin (n + 1) ↦ B)).hom :=
  Iso.trans_hom _ _

/-- In tensor coordinates, the singleton Čech differential of `F^a` is the Amitsur differential
with coefficients in `M`, the alternating sum of unit insertions. -/
@[reassoc]
theorem singletonBigSheafCech_d_comp_tensorIso_hom (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj F.bigPresheaf.presheaf).d n (n + 1) ≫
        (singletonBigSheafCechTensorIso R F B (n + 1)).hom =
      (singletonBigSheafCechTensorIso R F B n).hom ≫
        AddCommGrpCat.ofHom
          (TauCeti.Amitsur.indexedDifferential (R := R) B M n).toAddMonoidHom := by
  rw [singletonBigSheafCechTensorIso_hom, singletonBigSheafCechTensorIso_hom, Category.assoc,
    TauCeti.CategoryTheory.singletonCech_d_comp_termIso_hom_assoc]
  congr 1
  rw [Preadditive.sum_comp]
  have hface (m : Fin (n + 2)) :
      F.bigPresheaf.presheaf.map (TauCeti.CategoryTheory.singletonCechFace (U) m).op ≫
          (Scheme.Modules.bigTensorSectionIso F (fun _ : Fin (n + 2) ↦ B)).hom =
        (Scheme.Modules.bigTensorSectionIso F (fun _ : Fin (n + 1) ↦ B)).hom ≫ AddCommGrpCat.ofHom
          ((PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ B)
            m.succAbove).toLinearMap.rTensor M).toAddMonoidHom := by
    rw [TauCeti.CategoryTheory.singletonCechFace_eq_lift]
    -- The family `(fun _ ↦ B) ∘ m.succAbove` of the general statement is the constant family.
    exact Scheme.Modules.map_lift_op_comp_bigTensorSectionIso_hom F (fun _ : Fin (n + 2) ↦ B)
      m.succAbove
  simp only [Preadditive.zsmul_comp, hface, ← Preadditive.comp_zsmul, ← Preadditive.comp_sum]
  congr 1
  -- `homAddEquiv` turns the sum of morphisms into a sum of additive maps; its simps lemma does
  -- not fire on these `AddCommGrpCat.of` objects, so unfold it to evaluate each map at `x`.
  apply AddCommGrpCat.homAddEquiv.injective
  ext x
  simp [AddCommGrpCat.homAddEquiv, ConcreteCategory.homEquiv,
    TauCeti.Amitsur.indexedDifferential_apply]

section AmitsurComparison

open TauCeti.Amitsur

private abbrev moduleToAdd : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} := forget₂ _ _

local notation "L" => Functor.obj (Functor.mapHomologicalComplex (moduleToAdd R)
  (ComplexShape.up ℕ)) (TauCeti.Amitsur.complex (R := R) B M)

private def cechAmitsurComponent (n : ℕ) :
    (L).X n ≅ ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj F.bigPresheaf.presheaf).X n :=
  (indexedTensorEquiv (R := R) B M n).toAddEquiv.toAddCommGrpIso ≪≫
    (singletonBigSheafCechTensorIso R F B n).symm

private theorem cechAmitsurComponent_comm (n : ℕ) :
    (cechAmitsurComponent R F B n).hom ≫
        ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj F.bigPresheaf.presheaf).d n
          (n + 1) =
      (L).d n (n + 1) ≫ (cechAmitsurComponent R F B (n + 1)).hom := by
  apply (cancel_mono (singletonBigSheafCechTensorIso R F B (n + 1)).hom).1
  simp only [Category.assoc, cechAmitsurComponent, Iso.trans_hom, Iso.symm_hom,
    singletonBigSheafCech_d_comp_tensorIso_hom, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [Functor.mapHomologicalComplex_obj_d, TauCeti.Amitsur.complex_d, ModuleCat.forget₂_map]
  ext x
  simpa using (indexedTensorEquiv_differential (R := R) B M n x).symm

/-- The singleton Čech complex of the big sheaf `F^a` for `Spec B → Spec R` is the underlying
complex of abelian groups of the Amitsur complex of `B` with coefficients in the sections `M` of
`F^a` over the terminal `Spec R`-scheme. -/
def singletonBigSheafCechAmitsurIso :
    ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (TauCeti.Amitsur.complex (R := R) B M) ≅
      (cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj F.bigPresheaf.presheaf :=
  HomologicalComplex.Hom.isoOfComponents (cechAmitsurComponent R F B) fun n k h ↦ by
    obtain rfl : n + 1 = k := h
    exact cechAmitsurComponent_comm R F B n

/-- In degree `n`, the comparison transports an Amitsur cochain to indexed tensor coordinates
and then reads those coordinates as a Čech cochain. -/
theorem singletonBigSheafCechAmitsurIso_hom_f (n : ℕ) :
    (singletonBigSheafCechAmitsurIso R F B).hom.f n =
      (indexedTensorEquiv (R := R) B M n).toAddEquiv.toAddCommGrpIso.hom ≫
        (singletonBigSheafCechTensorIso R F B n).inv := by
  simp only [singletonBigSheafCechAmitsurIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    cechAmitsurComponent, Iso.trans_hom, Iso.symm_hom]

/-- **Faithfully flat descent for the Čech complex of `F^a`.** For a faithfully flat
`R`-algebra `B`, the singleton Čech complex of the big sheaf `F^a` of a quasi-coherent module `F`
on `Spec R` for `Spec B → Spec R` is exact in every positive degree. -/
theorem singletonBigSheafCech_exactAt_succ [Module.FaithfullyFlat R B] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj F.bigPresheaf.presheaf).ExactAt
      (n + 1) := by
  refine HomologicalComplex.ExactAt.of_iso ?_ (singletonBigSheafCechAmitsurIso R F B)
  exact (TauCeti.Amitsur.exactAt_complex_succ B M n).map (moduleToAdd R)

/-- For a surjective étale map `Spec B → Spec R`, the singleton Čech complex of the restriction
of the big sheaf `F^a` to the small étale site of `Spec R` is exact in every positive degree. -/
theorem singletonSmallEtaleBigSheafCech_exactAt_succ
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap R B)))]
    [Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B)))] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦
      Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj
      ((Scheme.Etale.forget (Spec R)).op ⋙ F.bigPresheaf.presheaf)).ExactAt (n + 1) := by
  let U' : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦
    Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  have : Module.FaithfullyFlat R B :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mp
        ⟨inferInstance, inferInstance⟩)
  exact ((Scheme.Etale.forget (Spec R)).exactAt_cechComplexFunctor_obj_comp_iff U'
    F.bigPresheaf.presheaf (fun _ _ ↦ inferInstance) (n + 1)).mpr
    (singletonBigSheafCech_exactAt_succ R F B n)

/-- Positive-degree singleton Čech exactness of the restriction of `F^a` to the small étale site
also holds when the affine covering object is given intrinsically in the small étale site. -/
theorem singletonSmallEtaleBigSheafCech_exactAt_succ_of_isAffine
    (V : (Spec R).Etale) [IsAffine V.left] [Surjective V.hom] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ V)).obj
      ((Scheme.Etale.forget (Spec R)).op ⋙ F.bigPresheaf.presheaf)).ExactAt (n + 1) := by
  obtain ⟨⟨D⟩, ⟨e⟩⟩ := (essImage_algSpec (G := Over.mk V.hom)).2 ‹_›
  let e₀ : Spec (.of D) ≅ V.left := (Over.forget _).mapIso e
  have hW : Spec.map (CommRingCat.ofHom (algebraMap R D)) = e₀.hom ≫ V.hom :=
    (Over.w e.hom).symm
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap R D))) := hW ▸ inferInstance
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R D))) := hW ▸ inferInstance
  let W := Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R D)))
  let e' : W ≅ V := MorphismProperty.Over.isoMk e₀ hW.symm
  let U₁ : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦ V
  let U₂ : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦ W
  let Q := (Scheme.Etale.forget (Spec R)).op ⋙ F.bigPresheaf.presheaf
  let α : FormalCoproduct.mk _ U₁ ⟶ FormalCoproduct.mk _ U₂ := ⟨id, fun _ ↦ e'.inv⟩
  have hα : IsIso (TauCeti.CategoryTheory.cechComplexMap Q α) :=
    TauCeti.CategoryTheory.isIso_cechComplexMap Q (fun _ : PUnit.{u + 1} ↦ e'.inv)
      fun _ _ ↦ inferInstance
  exact (singletonSmallEtaleBigSheafCech_exactAt_succ R F D n).of_iso
    (asIso (TauCeti.CategoryTheory.cechComplexMap Q α))

end AmitsurComparison

end AlgebraicGeometry
