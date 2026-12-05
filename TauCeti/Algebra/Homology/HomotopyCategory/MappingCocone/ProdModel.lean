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
componentwise maps between coefficient fibre complexes. Its differential is
`(a, b) ↦ (d a, f a - d b)` in `CochainComplex.mappingCocone.relativeCoordinates`.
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

/-- The term of the product model is isomorphic to the module of cochain pairs. -/
noncomputable def prodModelXIso (i : ℤ) :
    (prodModel f).X i ≅ ModuleCat.of R (A.X i × B.X (i + -1)) :=
  eqToIso (prodModel_X f i)

/-- Identify the degree `i` term of the product model with its pair of cochain coordinates. -/
noncomputable def prodModelCoordinates (i : ℤ) : (prodModel f).X i ≃ₗ[R] A.X i × B.X (i + -1) :=
  (prodModelXIso f i).toLinearEquiv

/-- The forward term isomorphism reads off the pair coordinates. -/
@[simp]
theorem prodModelXIso_hom_apply (i : ℤ) (x : (prodModel f).X i) :
    (prodModelXIso f i).hom x = prodModelCoordinates f i x :=
  (Iso.toLinearEquiv_apply (prodModelXIso f i) x).symm

/-- The inverse term isomorphism inserts a pair of coordinates. -/
@[simp]
theorem prodModelXIso_inv_apply (i : ℤ) (x : A.X i × B.X (i + -1)) :
    (prodModelXIso f i).inv x = (prodModelCoordinates f i).symm x := by
  rw [prodModelCoordinates, Iso.toLinearEquiv_symm]
  exact (Iso.toLinearEquiv_apply (prodModelXIso f i).symm x).symm

/-- The product model is isomorphic to `mappingCocone f` via inverse relative coordinates
in each degree. -/
noncomputable def prodModelIsoMappingCocone : prodModel f ≅ mappingCocone f :=
  let e (i : ℤ) := (relativeCoordinates f i (i + -1) rfl).toModuleIso
  Hom.isoOfComponents (fun i ↦ prodModelXIso f i ≪≫ (e i).symm)
    (fun i j hij ↦
      have h : j = i + 1 := hij.symm
      match j, h with
      | _, rfl =>
        -- The object equalities in the components are reflexive on the literal products.
        (e (i + 1)).eq_comp_inv.mpr
          (CochainComplex.of_d (fun k ↦ ModuleCat.of R (A.X k × B.X (k + -1)))
            (fun k ↦ (e k).inv ≫ (mappingCocone f).d k (k + 1) ≫ (e (k + 1)).hom) i).symm)

/-- The comparison inserts the two product coordinates into the native mapping cocone. -/
@[simp]
theorem prodModelIsoMappingCocone_hom_f_apply (i : ℤ) (x : (prodModel f).X i) :
    (prodModelIsoMappingCocone f).hom.f i x =
      (relativeCoordinates f i (i + -1) rfl).symm (prodModelCoordinates f i x) := by
  rw [prodModelIsoMappingCocone]
  simp only [Hom.isoOfComponents_hom_f, Iso.trans_hom, Iso.symm_hom, ModuleCat.comp_apply,
    LinearEquiv.toModuleIso_inv]
  rw [prodModelXIso_hom_apply f i x]
  exact ModuleCat.ofHom_apply _ _

/-- The inverse comparison reads off the relative coordinates of a native cocone element. -/
@[simp]
theorem prodModelIsoMappingCocone_inv_f_apply (i : ℤ) (y : (mappingCocone f).X i) :
    prodModelCoordinates f i ((prodModelIsoMappingCocone f).inv.f i y) =
      relativeCoordinates f i (i + -1) rfl y := by
  rw [prodModelIsoMappingCocone]
  simp only [Hom.isoOfComponents_inv_f, Iso.trans_inv, Iso.symm_inv, ModuleCat.comp_apply,
    LinearEquiv.toModuleIso_hom]
  -- Read the evaluated module hom as a pair before rewriting with the term isomorphism.
  change prodModelCoordinates f i ((prodModelXIso f i).inv
    (relativeCoordinates f i (i + -1) rfl y)) = _
  rw [prodModelXIso_inv_apply, LinearEquiv.apply_symm_apply]

/-- In product coordinates the differential is `(a, b) ↦ (d a, f a - d b)`,
with the second output reindexed to `(i + 1) + -1`. -/
theorem prodModel_d_coordinates (i : ℤ) (x : (prodModel f).X i) :
    prodModelCoordinates f (i + 1) ((prodModel f).d i (i + 1) x) =
      (A.d i (i + 1) (prodModelCoordinates f i x).1,
        (B.XIsoOfEq (by omega : i = (i + 1) + -1)).hom
          (f.f i (prodModelCoordinates f i x).1 -
            B.d (i + -1) i (prodModelCoordinates f i x).2)) := by
  have h := congrArg (fun g : (prodModel f).X i ⟶ (mappingCocone f).X (i + 1) ↦ g x)
    ((prodModelIsoMappingCocone f).hom.comm i (i + 1))
  simp only [ModuleCat.comp_apply, prodModelIsoMappingCocone_hom_f_apply] at h
  have hq : i = (i + 1) + -1 := by omega
  rw [← LinearEquiv.apply_symm_apply (relativeCoordinates f (i + 1) ((i + 1) + -1) rfl)
    (prodModelCoordinates f (i + 1) ((prodModel f).d i (i + 1) x)), ← h,
    ← relativeCoordinates_congr_q f (i + 1) (by omega : (i + 1) + -1 = i) hq,
    relativeCoordinates_d f i (i + -1) rfl]
  simp only [LinearEquiv.apply_symm_apply, Prod.map_apply, id_eq]

/-- On the first coordinate, the product-model differential is the source differential. -/
@[simp]
theorem prodModel_d_fst_apply (i : ℤ) (x : (prodModel f).X i) :
    (prodModelCoordinates f (i + 1) ((prodModel f).d i (i + 1) x)).1 =
      A.d i (i + 1) (prodModelCoordinates f i x).1 :=
  congrArg Prod.fst (prodModel_d_coordinates f i x)

/-- On the second coordinate, the product-model differential is the image of the first
coordinate minus the target differential of the second, reindexed to degree `(i + 1) + -1`. -/
@[simp]
theorem prodModel_d_snd_apply (i : ℤ) (x : (prodModel f).X i) :
    (prodModelCoordinates f (i + 1) ((prodModel f).d i (i + 1) x)).2 =
      (B.XIsoOfEq (by omega : i = (i + 1) + -1)).hom
        (f.f i (prodModelCoordinates f i x).1 -
          B.d (i + -1) i (prodModelCoordinates f i x).2) :=
  congrArg Prod.snd (prodModel_d_coordinates f i x)

end CochainComplex.mappingCocone
