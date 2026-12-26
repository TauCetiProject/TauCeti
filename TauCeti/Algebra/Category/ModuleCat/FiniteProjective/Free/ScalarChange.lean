/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Free
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange
public import TauCeti.LinearAlgebra.Basis.Pi
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1
public import Mathlib.LinearAlgebra.Matrix.ToLin
-- `Algebra.comp_map_leftMulMatrix_mulVec_piEquivFun` is used in a proof.
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Extension and restriction of scalars of free modules

Let `f : R →+* S` be a homomorphism of possibly noncommutative rings, and let
`T_f : P ↦ P ⊗_R S` be extension of scalars on finitely generated projective right modules,
`(RingHom.op f).finiteProjectiveModulesExtendScalars`. It sends the free module `R^ι` of columns
to `S^ι`, by `v ⊗ s ↦ (f (vᵢ) s)ᵢ`, and under this identification it sends the action of an
invertible matrix `u` over `R` to the action of `f(u)`.

In the other direction, when `S` is an algebra over a commutative ring `R` with a basis `b` indexed
by `κ`, restriction of scalars along `algebraMap R S` sends `S^ι` to a module that the coordinates
in `b` identify with `R^(ι × κ)`.

## Main definitions

* `TauCeti.FiniteProjectiveRight.extendScalarsFreeLinearEquiv f ι`: the linear equivalence
  `R^ι ⊗_R S ≃ S^ι`.
* `TauCeti.FiniteProjectiveRight.extendScalarsFreeIso f ι`: the isomorphism `T_f(R^ι) ≅ S^ι` of
  finitely generated projective right `S`-modules.
* `TauCeti.FiniteProjectiveRight.restrictScalarsFreeLinearEquiv b ι`: for an algebra `S` over a
  commutative ring `R` with a basis `b` indexed by `κ`, the linear equivalence of right `R`-modules
  between `S^ι` with scalars restricted to `R` and `R^(ι × κ)`, by coordinates in `b`.
* `TauCeti.FiniteProjectiveRight.restrictScalarsFreeIso b ι hfin hproj`: the isomorphism between
  `S^ι` with scalars restricted to `R` and `R^(ι × κ)` of finitely generated projective right
  `R`-modules.

## Main results

* `TauCeti.FiniteProjectiveRight.autFreeEquiv_unitsMap_mapMatrix`: under `T_f(R^ι) ≅ S^ι`,
  extension of scalars sends the action of `u` to the action of `f(u)`.
* `TauCeti.FiniteProjectiveRight.autFreeEquiv_compGL_unitsMap_mapMatrix`: under the restriction
  isomorphism `restrictScalarsFreeIso b ι hfin hproj`, restriction of scalars sends the action of
  `u` to the action of its restriction matrix, the block flattening of the matrices in `b` of left
  multiplication by its entries.
-/

public noncomputable section

open CategoryTheory Matrix MulOpposite

namespace TauCeti

universe u

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)

namespace FiniteProjectiveRight

section Free

variable (ι : Type) [Finite ι]

/-- The linear equivalence `R^ι ⊗_R S ≃ S^ι`, `v ⊗ s ↦ (f (vᵢ) s)ᵢ`, of right `S`-modules. -/
def extendScalarsFreeLinearEquiv :
    BalancedExtension (RingHom.op f) (ι → R) ≃ₗ[Sᵐᵒᵖ] (ι → S) :=
  letI := Fintype.ofFinite ι
  (BalancedExtension.congr (RingHom.op f)
      (LinearEquiv.piCongrRight fun _ ↦ opLinearEquiv Rᵐᵒᵖ)).trans <|
    (BalancedExtension.piScalarRight (RingHom.op f) ι).trans
      (LinearEquiv.piCongrRight fun _ ↦ (opLinearEquiv Sᵐᵒᵖ).symm)

/-- `R^ι ⊗_R S ≃ S^ι` sends `v ⊗ s` to `(f (vᵢ) s)ᵢ`. -/
@[simp]
theorem extendScalarsFreeLinearEquiv_tmul (s : Sᵐᵒᵖ) (v : ι → R) :
    extendScalarsFreeLinearEquiv f ι (BalancedExtension.tmul (RingHom.op f) s v) =
      fun i ↦ f (v i) * s.unop := by
  ext i
  simp [extendScalarsFreeLinearEquiv]

/-- Extension of scalars along `f` sends the free right module `R^ι` of columns to `S^ι`. -/
def extendScalarsFreeIso :
    (RingHom.op f).finiteProjectiveModulesExtendScalars.obj (free R ι) ≅ free S ι :=
  ObjectProperty.isoMk _
    (eqToIso ((RingHom.op f).finiteProjectiveModulesExtendScalars_obj_obj (free R ι)) ≪≫
      (extendScalarsFreeLinearEquiv f ι).toModuleIso)

/-- The underlying linear map of `T_f(R^ι) ≅ S^ι` is
`TauCeti.FiniteProjectiveRight.extendScalarsFreeLinearEquiv`. -/
@[simp]
theorem extendScalarsFreeIso_hom_hom :
    (extendScalarsFreeIso f ι).hom.hom =
      eqToHom ((RingHom.op f).finiteProjectiveModulesExtendScalars_obj_obj (free R ι)) ≫
        ModuleCat.ofHom (extendScalarsFreeLinearEquiv f ι).toLinearMap := by
  simp [extendScalarsFreeIso]

end Free

/-- **Extension of scalars of the action of an invertible matrix.** Under
`T_f(R^ι) ≅ S^ι`, extension of scalars along `f` sends the action of `u ∈ GL_ι(R)` on `R^ι` to the
action of `f(u)` on `S^ι`. -/
theorem autFreeEquiv_unitsMap_mapMatrix (ι : Type) [Fintype ι] [DecidableEq ι] (u : GL ι R) :
    (autFreeEquiv S ι (Units.map f.mapMatrix.toMonoidHom u)).asIso =
      (extendScalarsFreeIso f ι).symm ≪≫
        (RingHom.op f).finiteProjectiveModulesExtendScalars.mapIso (autFreeEquiv R ι u).asIso ≪≫
          extendScalarsFreeIso f ι := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.eq_inv_comp]
  refine ObjectProperty.hom_ext _ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, extendScalarsFreeIso_hom_hom,
    RingHom.finiteProjectiveModulesExtendScalars_map_hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, cancel_epi]
  refine ModuleCat.hom_ext (BalancedExtension.hom_ext fun v ↦ funext fun i ↦ ?_)
  simp [mulVec, dotProduct]

end FiniteProjectiveRight

end TauCeti

namespace TauCeti.FiniteProjectiveRight

universe u

section RestrictScalars

variable {R S : Type u} [CommRing R] [Ring S] [Algebra R S] {κ : Type} [Finite κ]
  (b : Module.Basis κ R S) (ι : Type) [Finite ι]

/-- For an algebra `S` over a commutative ring `R` with a basis `b` indexed by `κ`, the coordinates
in `b` identify `S^ι`, with scalars restricted to `R`, with `R^(ι × κ)`, as right `R`-modules.
Additively this is `Module.Basis.piEquivFun`. -/
def restrictScalarsFreeLinearEquiv :
    (ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj (free S ι).obj ≃ₗ[Rᵐᵒᵖ]
      (ι × κ → R) :=
  { (b.piEquivFun ι).toAddEquiv with
    map_smul' c v := funext fun p ↦ by
      rw [ModuleCat.restrictScalars.smul_def]
      -- Read `v` as a column over `S`, on which `Sᵐᵒᵖ` acts coordinatewise.
      change ι → S at v
      simp [MulOpposite.smul_eq_mul_unop, ← Algebra.commutes, ← Algebra.smul_def, mul_comm] }

/-- `restrictScalarsFreeLinearEquiv b ι` sends a column over `S` to its coordinates
`Module.Basis.piEquivFun` in `b`. -/
theorem restrictScalarsFreeLinearEquiv_apply_eq_piEquivFun
    (v : (ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj (free S ι).obj) :
    restrictScalarsFreeLinearEquiv b ι v = b.piEquivFun ι v :=
  (rfl)

/-- `restrictScalarsFreeLinearEquiv b ι` sends a column over `S` to its coordinates in `b`. -/
@[simp]
theorem restrictScalarsFreeLinearEquiv_apply
    (v : (ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj (free S ι).obj)
    (p : ι × κ) :
    restrictScalarsFreeLinearEquiv b ι v p = b.repr (v p.1) p.2 :=
  b.piEquivFun_apply (M := S) v p

/-- The inverse of `restrictScalarsFreeLinearEquiv b ι` sends coordinates in `b` to the column
over `S` they describe. -/
@[simp]
theorem restrictScalarsFreeLinearEquiv_symm_apply (c : ι × κ → R) (i : ι) :
    (restrictScalarsFreeLinearEquiv b ι).symm c i = b.equivFun.symm fun k ↦ c (i, k) :=
  b.ext_elem fun k ↦ (b.repr_piEquivFun_symm_apply c i k).trans
    (by rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply])

variable (hfin : letI := (RingHom.op (algebraMap R S)).toModule; Module.Finite Rᵐᵒᵖ Sᵐᵒᵖ)
  (hproj : letI := (RingHom.op (algebraMap R S)).toModule; Module.Projective Rᵐᵒᵖ Sᵐᵒᵖ)

/-- For an algebra `S` over a commutative ring `R` with a basis `b` indexed by `κ`, restriction of
scalars along `algebraMap R S` sends the free right module `S^ι` of columns to `R^(ι × κ)`, by
coordinates in `b`. -/
def restrictScalarsFreeIso :
    ((RingHom.op (algebraMap R S)).finiteProjectiveModulesRestrictScalars hfin hproj).obj
        (free S ι) ≅ free R (ι × κ) :=
  ObjectProperty.isoMk _
    (eqToIso ((RingHom.op (algebraMap R S)).finiteProjectiveModulesRestrictScalars_obj_obj
        hfin hproj (free S ι)) ≪≫
      (restrictScalarsFreeLinearEquiv b ι).toModuleIso)

/-- The underlying linear map of `restrictScalarsFreeIso b ι hfin hproj` is
`TauCeti.FiniteProjectiveRight.restrictScalarsFreeLinearEquiv`. The module structure on its
source is named explicitly, as the one carried by restriction of scalars, so that this is the
simp-normal form `LinearEquiv.toModuleIso_hom` produces; instance search would instead find the
unfolded `Module.compHom`. -/
@[simp]
theorem restrictScalarsFreeIso_hom_hom :
    (restrictScalarsFreeIso b ι hfin hproj).hom.hom =
      eqToHom ((RingHom.op (algebraMap R S)).finiteProjectiveModulesRestrictScalars_obj_obj
          hfin hproj (free S ι)) ≫
        (@ModuleCat.ofHom Rᵐᵒᵖ _
            ((ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj (free S ι).obj)
            (ι × κ → R) (ModuleCat.isAddCommGroup _) (ModuleCat.isModule _) _ _
            (restrictScalarsFreeLinearEquiv b ι).toLinearMap :
          (ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj (free S ι).obj ⟶
            (free R (ι × κ)).obj) := by
  simp [restrictScalarsFreeIso]

end RestrictScalars

section RestrictScalarsMatrix

variable {R S : Type u} [CommRing R] [Ring S] [Algebra R S] {κ : Type} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ R S) (ι : Type) [Fintype ι] [DecidableEq ι]
  (hfin : letI := (RingHom.op (algebraMap R S)).toModule; Module.Finite Rᵐᵒᵖ Sᵐᵒᵖ)
  (hproj : letI := (RingHom.op (algebraMap R S)).toModule; Module.Projective Rᵐᵒᵖ Sᵐᵒᵖ)

/-- **Restriction of scalars of the action of an invertible matrix.** Under the identification
`restrictScalarsFreeIso b ι hfin hproj` of `S^ι` with scalars restricted to `R` with `R^(ι × κ)`,
restriction of scalars sends the action of `u ∈ GL_ι(S)` to the action of its restriction matrix,
the block flattening (`TauCeti.compGL`) of the matrix whose `(i, j)` block is the matrix in `b` of
left multiplication by `u i j`. -/
theorem autFreeEquiv_compGL_unitsMap_mapMatrix (u : GL ι S) :
    (autFreeEquiv R (ι × κ) (compGL ι κ R
        (Units.map (Algebra.leftMulMatrix b).toRingHom.mapMatrix.toMonoidHom u))).asIso =
      (restrictScalarsFreeIso b ι hfin hproj).symm ≪≫
        ((RingHom.op (algebraMap R S)).finiteProjectiveModulesRestrictScalars hfin hproj).mapIso
          (autFreeEquiv S ι u).asIso ≪≫
          restrictScalarsFreeIso b ι hfin hproj := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.eq_inv_comp]
  symm
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    RingHom.finiteProjectiveModulesRestrictScalars_map_hom, restrictScalarsFreeIso_hom_hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, cancel_epi]
  ext w : 2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.restrictScalars.map_apply,
    autFreeEquiv_asIso_hom_hom_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  rw [restrictScalarsFreeLinearEquiv_apply_eq_piEquivFun, coe_compGL]
  exact (Algebra.comp_map_leftMulMatrix_mulVec_piEquivFun b (u : Matrix ι ι S) w).symm

end RestrictScalarsMatrix

end TauCeti.FiniteProjectiveRight
