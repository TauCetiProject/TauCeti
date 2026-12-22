/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Relative

/-!
# The product model of the mapping cocone

`CochainComplex.mappingCocone.prodModel` has literal product terms
`A.X i × B.X (i + -1)`, for constructions that need elements as pairs, such as
componentwise maps between coefficient fibre complexes. Its differential is transported from
`mappingCocone f` via `relativeCoordinates`. In `prodModelCoordinates` it is
`(a, b) ↦ (d a, f a - d b)`, with the second output reindexed to degree `(i + 1) + -1`
(`prodModelCoordinates_d`).
`CochainComplex.mappingCocone.prodModelIsoMappingCocone` transfers results for
Mathlib’s shifted mapping cone to this product model.
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex.mappingCocone

universe u v

variable {R : Type u} [Ring R] {A B : CochainComplex (ModuleCat.{v} R) ℤ} (f : A ⟶ B)

/-- The product model of the mapping cocone, with terms `A.X i × B.X (i + -1)` and
differential transported from `mappingCocone f` in relative coordinates. -/
noncomputable def prodModel : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun i ↦ ModuleCat.of R (A.X i × B.X (i + -1)))
    (fun i ↦ (relativeCoordinates f i (i + -1) rfl).toModuleIso.inv ≫
      (mappingCocone f).d i (i + 1) ≫
      (relativeCoordinates f (i + 1) ((i + 1) + -1) rfl).toModuleIso.hom)
    (by
      intro i
      simp only [Category.assoc, Iso.hom_inv_id_assoc, d_comp_d_assoc, Limits.zero_comp,
        Limits.comp_zero])

/-- The degree `i` term of `prodModel f` is the product of the source at `i`
and the target at `i + -1`. -/
@[simp]
theorem prodModel_X (i : ℤ) : (prodModel f).X i = ModuleCat.of R (A.X i × B.X (i + -1)) := by
  rw [prodModel]

/-- Identify the degree `i` term of the product model with its pair of cochain coordinates. -/
noncomputable def prodModelCoordinates (i : ℤ) : (prodModel f).X i ≃ₗ[R] A.X i × B.X (i + -1) :=
  (eqToIso (prodModel_X f i)).toLinearEquiv

/-- The product model is isomorphic to `mappingCocone f` via inverse relative coordinates
in each degree. -/
noncomputable def prodModelIsoMappingCocone : prodModel f ≅ mappingCocone f :=
  let e (i : ℤ) := (relativeCoordinates f i (i + -1) rfl).toModuleIso
  Hom.isoOfComponents (fun i ↦ eqToIso (prodModel_X f i) ≪≫ (e i).symm)
    (by
      intro i j hij
      have hj : j = i + 1 := hij.symm
      subst j
      have hComponent (k : ℤ) :
          eqToIso (prodModel_X f k) ≪≫ (e k).symm = (e k).symm :=
        (congrArg (fun t ↦ t ≪≫ (e k).symm) (eqToIso_refl (prodModel_X f k))).trans
          (Iso.refl_trans _)
      simp only [hComponent]
      apply (e (i + 1)).eq_comp_inv.mpr
      exact (CochainComplex.of_d (fun k ↦ ModuleCat.of R (A.X k × B.X (k + -1)))
        (fun k ↦ (e k).inv ≫ (mappingCocone f).d k (k + 1) ≫ (e (k + 1)).hom) i).symm)

/-- The comparison inserts the two product coordinates into the native mapping cocone. -/
@[simp]
theorem prodModelIsoMappingCocone_hom_f_apply (i : ℤ) (x : (prodModel f).X i) :
    (prodModelIsoMappingCocone f).hom.f i x =
      (relativeCoordinates f i (i + -1) rfl).symm (prodModelCoordinates f i x) := by
  rw [prodModelIsoMappingCocone]
  simp only [Hom.isoOfComponents_hom_f, Iso.trans_hom, Iso.symm_hom, ModuleCat.comp_apply,
    LinearEquiv.toModuleIso_inv]
  have hx : (eqToIso (prodModel_X f i)).hom x = prodModelCoordinates f i x :=
    (Iso.toLinearEquiv_apply (eqToIso (prodModel_X f i)) x).symm
  rw [hx]
  exact ModuleCat.ofHom_apply _ _

/-- The inverse comparison reads off the relative coordinates of a native cocone element. -/
@[simp]
theorem prodModelIsoMappingCocone_inv_f_apply (i : ℤ) (y : (mappingCocone f).X i) :
    prodModelCoordinates f i ((prodModelIsoMappingCocone f).inv.f i y) =
      relativeCoordinates f i (i + -1) rfl y := by
  have h := HomologicalComplex.congr_hom (prodModelIsoMappingCocone f).inv_hom_id i
  have hy : (prodModelIsoMappingCocone f).hom.f i
      ((prodModelIsoMappingCocone f).inv.f i y) = y := by
    simpa only [comp_f, id_f, ModuleCat.comp_apply, ConcreteCategory.coe_id, id_eq] using
      congrArg (fun g : (mappingCocone f).X i ⟶ (mappingCocone f).X i ↦ g y) h
  rw [prodModelIsoMappingCocone_hom_f_apply] at hy
  exact (LinearEquiv.symm_apply_eq _).mp hy

/-- In product coordinates the differential is `(a, b) ↦ (d a, f a - d b)`,
with the second output reindexed to `(i + 1) + -1`. -/
theorem prodModelCoordinates_d (i : ℤ) (x : (prodModel f).X i) :
    prodModelCoordinates f (i + 1) ((prodModel f).d i (i + 1) x) =
      (A.d i (i + 1) (prodModelCoordinates f i x).1,
        (B.XIsoOfEq (by omega : i = (i + 1) + -1)).hom
          (f.f i (prodModelCoordinates f i x).1 -
            B.d (i + -1) i (prodModelCoordinates f i x).2)) := by
  let y := (prodModelIsoMappingCocone f).hom.f i x
  let z := (mappingCocone f).d i (i + 1) y
  have hcomm : z = (prodModelIsoMappingCocone f).hom.f (i + 1)
      ((prodModel f).d i (i + 1) x) := by
    simpa only [ModuleCat.comp_apply] using
      congrArg (fun g : (prodModel f).X i ⟶ (mappingCocone f).X (i + 1) ↦ g x)
        ((prodModelIsoMappingCocone f).hom.comm i (i + 1))
  have hy : relativeCoordinates f i (i + -1) rfl y = prodModelCoordinates f i x := by
    simp only [y, prodModelIsoMappingCocone_hom_f_apply, LinearEquiv.apply_symm_apply]
  have hz : relativeCoordinates f (i + 1) ((i + 1) + -1) rfl z =
      prodModelCoordinates f (i + 1) ((prodModel f).d i (i + 1) x) := by
    rw [hcomm, prodModelIsoMappingCocone_hom_f_apply, LinearEquiv.apply_symm_apply]
  calc
    _ = relativeCoordinates f (i + 1) ((i + 1) + -1) rfl z := hz.symm
    _ = Prod.map id (B.XIsoOfEq (by omega : i = (i + 1) + -1)).hom
        (relativeCoordinates f (i + 1) i (by omega) z) :=
      (relativeCoordinates_congr_q f (i + 1) (by omega) (by omega) z).symm
    _ = _ := by
      simp only [z, relativeCoordinates_d f i (i + -1) rfl, hy, Prod.map_apply, id_eq]

/-- The differential of a pair inserted into the product model, with the second coordinate
reindexed to degree `(i + 1) + -1`. -/
@[simp]
theorem d_prodModelCoordinates_symm (i : ℤ) (x : A.X i × B.X (i + -1)) :
    (prodModel f).d i (i + 1) ((prodModelCoordinates f i).symm x) =
      (prodModelCoordinates f (i + 1)).symm
        (A.d i (i + 1) x.1,
          (B.XIsoOfEq (by omega : i = (i + 1) + -1)).hom
            (f.f i x.1 - B.d (i + -1) i x.2)) := by
  apply (prodModelCoordinates f (i + 1)).injective
  simp only [prodModelCoordinates_d, LinearEquiv.apply_symm_apply]

/-- On the first coordinate, the product-model differential is the source differential. -/
@[simp]
theorem prodModelCoordinates_d_fst (i : ℤ) (x : (prodModel f).X i) :
    (prodModelCoordinates f (i + 1) ((prodModel f).d i (i + 1) x)).1 =
      A.d i (i + 1) (prodModelCoordinates f i x).1 :=
  congrArg Prod.fst (prodModelCoordinates_d f i x)

/-- On the second coordinate, the product-model differential is the image of the first
coordinate minus the target differential of the second, reindexed to degree `(i + 1) + -1`. -/
@[simp]
theorem prodModelCoordinates_d_snd (i : ℤ) (x : (prodModel f).X i) :
    (prodModelCoordinates f (i + 1) ((prodModel f).d i (i + 1) x)).2 =
      (B.XIsoOfEq (by omega : i = (i + 1) + -1)).hom
        (f.f i (prodModelCoordinates f i x).1 -
          B.d (i + -1) i (prodModelCoordinates f i x).2) :=
  congrArg Prod.snd (prodModelCoordinates_d f i x)

end CochainComplex.mappingCocone
