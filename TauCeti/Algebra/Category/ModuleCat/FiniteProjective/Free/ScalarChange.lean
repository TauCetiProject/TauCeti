/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Free
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange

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

## Main results

* `TauCeti.FiniteProjectiveRight.autFreeEquiv_unitsMap_mapMatrix`: under `T_f(R^ι) ≅ S^ι`,
  extension of scalars sends the action of `u` to the action of `f(u)`.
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

variable {R S : Type u} [CommRing R] [Ring S] [Algebra R S] {κ : Type} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ R S) (ι : Type) [Finite ι]

/-- For an algebra `S` over a commutative ring `R` with a basis `b` indexed by `κ`, the coordinates
in `b` identify `S^ι`, with scalars restricted to `R`, with `R^(ι × κ)`, as right `R`-modules. -/
def restrictScalarsFreeLinearEquiv :
    (ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj (free S ι).obj ≃ₗ[Rᵐᵒᵖ]
      (ι × κ → R) where
  toFun v p := b.repr (v p.1) p.2
  invFun c i := b.equivFun.symm fun k ↦ c (i, k)
  -- Addition on `S^ι` with scalars restricted is, by definition, coordinatewise.
  map_add' v w := funext fun p ↦ by
    simp [show (v + w) p.1 = v p.1 + w p.1 from rfl]
  -- `c : Rᵐᵒᵖ` acts on `S^ι` with scalars restricted, by definition, by right multiplication by
  -- `algebraMap R S c.unop` in each coordinate.
  map_smul' c v := funext fun p ↦ by
    rw [show (c • v) p.1 = v p.1 * algebraMap R S c.unop from rfl, ← Algebra.commutes,
      ← Algebra.smul_def]
    simp [mul_comm]
  left_inv v := funext fun i ↦ by simp
  right_inv c := funext fun p ↦ by simp [Finsupp.single_apply]

/-- `restrictScalarsFreeLinearEquiv b ι` sends a column over `S` to its coordinates in `b`. -/
@[simp]
theorem restrictScalarsFreeLinearEquiv_apply
    (v : (ModuleCat.restrictScalars (RingHom.op (algebraMap R S))).obj (free S ι).obj)
    (p : ι × κ) :
    restrictScalarsFreeLinearEquiv b ι v p = b.repr (v p.1) p.2 :=
  (rfl)

end RestrictScalars

end TauCeti.FiniteProjectiveRight
