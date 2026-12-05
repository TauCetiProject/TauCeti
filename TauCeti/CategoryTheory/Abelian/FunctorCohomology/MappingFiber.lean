/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Relative

/-!
# The mapping fibre complex in product coordinates

`CochainComplex.mappingFiber` uses literal products in each degree.
`CochainComplex.mappingFiberToCone` compares it with Mathlib's `CochainComplex.mappingCocone`
(the cone shifted by `-1`), using `CochainComplex.mappingCocone.relativeCoordinates` to fix
signs. In these coordinates the differential is `(a, b) ↦ (d a, f a - d b)`.
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

universe u v

variable {R : Type u} [Ring R] {A B : CochainComplex (ModuleCat.{v} R) ℤ} (f : A ⟶ B)

/-- The mapping fibre of `f`, with degree `i` term `A.X i × B.X (i + -1)` and
with the differential transported from `mappingCocone f` in relative coordinates. -/
noncomputable def mappingFiber : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun i ↦ ModuleCat.of R (A.X i × B.X (i + -1)))
    (fun i ↦ (mappingCocone.relativeCoordinates f i (i + -1) rfl).toModuleIso.inv ≫
      (mappingCocone f).d i (i + 1) ≫
      (mappingCocone.relativeCoordinates f (i + 1) ((i + 1) + -1) rfl).toModuleIso.hom)
    (by
      intro i
      simp only [Category.assoc, Iso.hom_inv_id_assoc, d_comp_d_assoc, Limits.zero_comp,
        Limits.comp_zero])

/-- The degree `i` term of `mappingFiber f` is the product of the source at `i`
and the target at `i + -1`. -/
@[simp]
theorem mappingFiber_X (i : ℤ) : (mappingFiber f).X i = ModuleCat.of R (A.X i × B.X (i + -1)) := by
  unfold mappingFiber
  rfl

/-- The mapping fibre differential is `(d a, f a - d b)`, with the second component
transported from `B.X i` to `B.X ((i + 1) + -1)`. -/
theorem mappingFiber_differential (i : ℤ) (x : A.X i × B.X (i + -1)) :
    eqToHom (mappingFiber_X f (i + 1))
        ((mappingFiber f).d i (i + 1) (eqToHom (mappingFiber_X f i).symm x)) =
      (A.d i (i + 1) x.1,
        eqToHom (congrArg B.X (by omega : i = (i + 1) + -1))
          (f.f i x.1 - B.d (i + -1) i x.2)) := by
  have transport (k : ℤ) (hk : (i + 1) + -1 = k) (y : (mappingCocone f).X (i + 1)) :
      Prod.map id (eqToHom (congrArg B.X hk.symm))
          (mappingCocone.relativeCoordinates f (i + 1) k hk y) =
        mappingCocone.relativeCoordinates f (i + 1) ((i + 1) + -1) rfl y := by
    subst k
    simp only [eqToHom_refl, ConcreteCategory.coe_id, Prod.map_id, id_eq]
  have h := transport i (by omega)
    ((mappingCocone f).d i (i + 1) ((mappingCocone.relativeCoordinates f i (i + -1) rfl).symm x))
  rw [mappingCocone.relativeCoordinates_d f i (i + -1) rfl] at h
  simp only [LinearEquiv.apply_symm_apply, Prod.map_apply, id_eq] at h
  dsimp only [mappingFiber] at ⊢
  simp only [of_d, LinearEquiv.toModuleIso_hom, LinearEquiv.toModuleIso_inv]
  exact h.symm

/-- The coordinate isomorphism to the shifted cone. It uses the inverse of
`mappingCocone.relativeCoordinates`, so the second summand enters with a minus sign. -/
noncomputable def mappingFiberToCone : mappingFiber f ≅ mappingCocone f :=
  Hom.isoOfComponents
    (fun i ↦ (mappingCocone.relativeCoordinates f i (i + -1) rfl).toModuleIso.symm)
    (by
      intro i j hij
      obtain rfl : j = i + 1 := hij.symm
      simp only [mappingFiber, of_d, Category.assoc, Iso.symm_hom, Iso.hom_inv_id,
        Category.comp_id])

/-- The comparison sends a pair to the shifted cone by inverse relative coordinates:
the source coordinate is included unchanged and the target coordinate is negated. -/
@[simp]
theorem mappingFiberToCone_hom_f_apply (i : ℤ) (x : A.X i × B.X (i + -1)) :
    (mappingFiberToCone f).hom.f i (eqToHom (mappingFiber_X f i).symm x) =
      (mappingCocone.relativeCoordinates f i (i + -1) rfl).symm x := by
  unfold mappingFiberToCone
  rfl

end CochainComplex
