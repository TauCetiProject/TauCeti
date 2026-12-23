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
import Mathlib.AlgebraicGeometry.Group.Affine
import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor

/-!
# The affine singleton Čech complex and the Amitsur complex

The tensor coordinates on the affine singleton Čech complex identify its differential with
the algebraic Amitsur differential. Faithfully flat exactness then gives exactness on the
small étale site for surjective affine étale covers.

The passage to the small étale site does not depend on the coefficients: for any presheaf of
abelian groups on `Spec R`-schemes, exactness of the singleton Čech complex for `Spec B` over a
faithfully flat `B` transfers to the small étale site
(`AlgebraicGeometry.singletonSmallEtaleCech_exactAt_of_algSpec`), and exactness for all such
spectra gives exactness for every affine surjective étale cover
(`AlgebraicGeometry.singletonSmallEtaleCech_exactAt_of_isAffine`).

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

section SmallEtale

/-- **Transfer of singleton Čech exactness to the small étale site.** For a surjective étale map
`Spec B → Spec R` and a presheaf `G` of abelian groups on `Spec R`-schemes, if the singleton Čech
complex of `G` for `Spec B` is exact in degree `n` whenever `B` is faithfully flat over `R`, then
so is the singleton Čech complex of the restriction of `G` to the small étale site of `Spec R`. -/
theorem singletonSmallEtaleCech_exactAt_of_algSpec (G : (Over (Spec R))ᵒᵖ ⥤ AddCommGrpCat.{u})
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap R B)))]
    [Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B)))] (n : ℕ)
    (h : ∀ [Module.FaithfullyFlat R B],
      ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj G).ExactAt n) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦
      Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj
      ((Scheme.Etale.forget (Spec R)).op ⋙ G)).ExactAt n := by
  let U' : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦
    Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  have : Module.FaithfullyFlat R B :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mp
        ⟨inferInstance, inferInstance⟩)
  exact ((Scheme.Etale.forget (Spec R)).exactAt_cechComplexFunctor_obj_comp_iff U'
    G (fun _ _ ↦ inferInstance) n).mpr h

variable {R} in
/-- **Singleton Čech exactness for an intrinsic affine étale cover.** For a presheaf `Q` of
abelian groups on the small étale site of `Spec R`, if the singleton Čech complex of `Q` is exact
in degree `n` for every surjective étale `Spec D → Spec R` given by an `R`-algebra `D`, then it is
exact in degree `n` for every surjective étale `V → Spec R` with `V` affine. -/
theorem singletonSmallEtaleCech_exactAt_of_isAffine (Q : (Spec R).Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (V : (Spec R).Etale) [IsAffine V.left] [Surjective V.hom] (n : ℕ)
    (h : ∀ (D : CommAlgCat.{u} R) [Etale (Spec.map (CommRingCat.ofHom (algebraMap R D)))]
      [Surjective (Spec.map (CommRingCat.ofHom (algebraMap R D)))],
      ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦
        Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R D))))).obj Q).ExactAt n) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ V)).obj Q).ExactAt n := by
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
  let α : FormalCoproduct.mk _ U₁ ⟶ FormalCoproduct.mk _ U₂ := ⟨id, fun _ ↦ e'.inv⟩
  have hα : IsIso (TauCeti.CategoryTheory.cechComplexMap Q α) :=
    TauCeti.CategoryTheory.isIso_cechComplexMap Q (fun _ : PUnit.{u + 1} ↦ e'.inv)
      fun _ _ ↦ inferInstance
  exact (h D).of_iso (asIso (TauCeti.CategoryTheory.cechComplexMap Q α))

end SmallEtale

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
