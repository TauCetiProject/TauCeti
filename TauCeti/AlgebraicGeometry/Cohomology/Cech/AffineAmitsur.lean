/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.AffineTensor
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.RingTheory.Flat.Amitsur.Indexed

import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor

/-!
# The affine singleton Čech complex and the Amitsur complex

The tensor coordinates on the affine singleton Čech complex identify its differential with
the algebraic Amitsur differential. Faithfully flat exactness then gives exactness on the
small étale site for surjective affine étale covers.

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

private abbrev moduleToAdd : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} := forget₂ _ _
local notation "F" => moduleToAdd R
local notation "L" => Functor.obj (Functor.mapHomologicalComplex (F) (ComplexShape.up ℕ))
  (TauCeti.Amitsur.complex (R := R) B R)

private def cechAmitsurComponent (n : ℕ) :
    (L).X n ≅ ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)).X n :=
  (tensorPowerEquiv (R := R) B n).toAddEquiv.toAddCommGrpIso ≪≫
    (singletonGaCechTensorIso R B n).symm

private theorem cechAmitsurComponent_comm (n : ℕ) :
    (cechAmitsurComponent R B n).hom ≫
        ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)).d n (n + 1) =
      (L).d n (n + 1) ≫ (cechAmitsurComponent R B (n + 1)).hom := by
  apply (cancel_mono (singletonGaCechTensorIso R B (n + 1)).hom).1
  simp only [Category.assoc, cechAmitsurComponent, Iso.trans_hom, Iso.symm_hom,
    singletonGaCech_d_comp_tensorIso_hom, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Functor.mapHomologicalComplex_obj_d, TauCeti.Amitsur.complex_d, ModuleCat.forget₂_map]
  ext x
  simpa using (tensorPowerEquiv_differential (R := R) B n x).symm

/-- The actual singleton Čech complex of the additive structure sheaf over an affine base is
the underlying additive-group complex of the Amitsur complex. -/
def singletonGaCechAmitsurIso :
    ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (TauCeti.Amitsur.complex (R := R) B R) ≅
      ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)) :=
  HomologicalComplex.Hom.isoOfComponents (cechAmitsurComponent R B) fun n k h ↦ by
    obtain rfl : n + 1 = k := h
    exact cechAmitsurComponent_comm R B n

/-- In degree `n`, the forward comparison transports an Amitsur cochain to tensor coordinates
and then reads those coordinates as a Čech cochain. -/
@[simp]
theorem singletonGaCechAmitsurIso_hom_f (n : ℕ) :
    (singletonGaCechAmitsurIso R B).hom.f n =
      (tensorPowerEquiv (R := R) B n).toAddEquiv.toAddCommGrpIso.hom ≫
        (singletonGaCechTensorIso R B n).inv := by
  simp only [singletonGaCechAmitsurIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    cechAmitsurComponent, Iso.trans_hom, Iso.symm_hom]

/-- In degree `n`, the inverse comparison reads the tensor coordinates of a Čech cochain
and then interprets them as an Amitsur cochain. -/
@[simp]
theorem singletonGaCechAmitsurIso_inv_f (n : ℕ) :
    (singletonGaCechAmitsurIso R B).inv.f n =
      (singletonGaCechTensorIso R B n).hom ≫
        (tensorPowerEquiv (R := R) B n).toAddEquiv.toAddCommGrpIso.inv := by
  simp only [singletonGaCechAmitsurIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    cechAmitsurComponent, Iso.trans_inv, Iso.symm_inv]

/-- For a faithfully flat affine cover, the singleton Čech complex of the additive
structure sheaf is exact in every positive degree. -/
theorem singletonGaCech_exactAt_succ [Module.FaithfullyFlat R B] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)).ExactAt (n + 1) := by
  refine HomologicalComplex.ExactAt.of_iso ?_ (singletonGaCechAmitsurIso R B)
  exact (TauCeti.Amitsur.exactAt_complex_succ B R n).map (F)

/-- For a surjective étale map of affine schemes, the singleton Čech complex of
the small étale additive structure sheaf is exact in every positive degree. -/
theorem singletonSmallEtaleGaCech_exactAt_succ
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap R B)))]
    [Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B)))] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦
      Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj
      ((Scheme.restrictSmallEtale (Spec R)).obj (Scheme.Ga (Spec R))).obj).ExactAt (n + 1) := by
  let U' : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦
    Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  have : Module.FaithfullyFlat R B :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mp
        ⟨inferInstance, inferInstance⟩)
  exact ((Scheme.Etale.forget (Spec R)).exactAt_cechComplexFunctor_obj_comp_iff U'
    (P) (fun _ _ ↦ inferInstance) (n + 1)).mpr (singletonGaCech_exactAt_succ R B n)

/-- An affine small étale object over `Spec R` is the spectrum of its global sections, with
structure map the spectrum of the induced algebra map. -/
private theorem exists_spec_iso_of_isAffine (V : (Spec R).Etale) [IsAffine V.left] :
    ∃ (D : CommAlgCat.{u} R) (e : Spec (.of D) ≅ V.left),
      Spec.map (CommRingCat.ofHom (algebraMap R D)) = e.hom ≫ V.hom := by
  let _ : Algebra R Γ(V.left, ⊤) := (Spec.preimage (V.left.isoSpec.inv ≫ V.hom)).hom.toAlgebra
  exact ⟨CommAlgCat.of R Γ(V.left, ⊤), V.left.isoSpec.symm, Spec.map_preimage _⟩

/-- Positive-degree singleton Čech exactness also holds when the affine covering
object is given intrinsically in the small étale site. -/
theorem singletonSmallEtaleGaCech_exactAt_succ_of_isAffine
    (V : (Spec R).Etale) [IsAffine V.left] [Surjective V.hom] (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ V)).obj
      ((Scheme.restrictSmallEtale (Spec R)).obj (Scheme.Ga (Spec R))).obj).ExactAt (n + 1) := by
  obtain ⟨D, e, hW⟩ := exists_spec_iso_of_isAffine R V
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap R D))) := hW ▸ inferInstance
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R D))) := hW ▸ inferInstance
  let W := Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R D)))
  let e' : W ≅ V := MorphismProperty.Over.isoMk e hW.symm
  let U₁ : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦ V
  let U₂ : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦ W
  let Q := ((Scheme.restrictSmallEtale (Spec R)).obj (Scheme.Ga (Spec R))).obj
  let α : FormalCoproduct.mk _ U₁ ⟶ FormalCoproduct.mk _ U₂ := ⟨id, fun _ ↦ e'.inv⟩
  have hα : IsIso (TauCeti.CategoryTheory.cechComplexMap Q α) :=
    TauCeti.CategoryTheory.isIso_cechComplexMap Q (fun _ : PUnit.{u + 1} ↦ e'.inv)
      fun _ _ ↦ inferInstance
  exact (singletonSmallEtaleGaCech_exactAt_succ R D n).of_iso
    (asIso (TauCeti.CategoryTheory.cechComplexMap Q α))

end AmitsurComparison

end AlgebraicGeometry
