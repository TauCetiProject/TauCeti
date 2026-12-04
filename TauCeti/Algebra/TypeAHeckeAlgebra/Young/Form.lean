/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.Form
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Form

/-!
# The integral Young permutation-module form

The Dipper–James row-standard basis is orthonormal for the integral form on a Young
permutation module. This is the parabolic coset form with its indices changed to tableaux;
the Hecke action is contravariant for reversal. At parameter one, the existing equivalence
with the symmetric-group Young permutation module identifies it with the tabloid form.
Thus the ambient pairing for Specht submodules specializes without dividing by a quantum
factorial, including in positive characteristic.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] (q : Rˣ) (μ : YoungDiagram)

/-- The Young permutation-module form for which the row-standard tableau basis is
orthonormal. It is the integral form, with no symmetrizer normalization inverted. -/
noncomputable abbrev youngPermutationModuleForm :
    LinearMap.BilinForm R (youngPermutationModule q (shapePartition μ)) :=
  (youngPermutationModuleBasis q μ).toDual

/-- Changing from minimal coset representatives to row-standard tableaux preserves the form. -/
theorem youngPermutationModuleForm_eq_cosetForm :
    youngPermutationModuleForm (R := R) q μ =
      (youngPermutationModuleCosetBasis q (shapePartition μ)).toDual := by
  classical
  apply (youngPermutationModuleBasis q μ).ext
  intro s
  apply (youngPermutationModuleBasis q μ).ext
  intro t
  rw [Module.Basis.toDual_apply, youngPermutationModuleBasis_eq_cosetBasis,
    youngPermutationModuleBasis_eq_cosetBasis, Module.Basis.toDual_apply]
  simp

private noncomputable def youngParabolicEquiv :
    youngPermutationModule (R := R) q (shapePartition μ) ≃ₗ[TypeAHeckeAlgebra R q μ.card]
      permutationModule (q := q) (permCoxeterSystem μ.card)
        (youngParabolicSet (shapePartition μ)) :=
  LinearEquiv.ofEq _ _ (youngPermutationModule_def q (shapePartition μ))

private theorem youngPermutationModuleForm_eq_parabolic (x y :
    youngPermutationModule (R := R) q (shapePartition μ)) :
    youngPermutationModuleForm q μ x y =
      permutationModuleForm (permCoxeterSystem μ.card) (youngParabolicSet (shapePartition μ))
        (youngParabolicEquiv q μ x) (youngParabolicEquiv q μ y) := by
  classical
  let e := (youngParabolicEquiv (R := R) q μ).restrictScalars R
  have hb (t : RowStandardTableau μ) :
      e (youngPermutationModuleBasis q μ t) =
        permutationModuleBasis (permCoxeterSystem μ.card) (youngParabolicSet (shapePartition μ))
          (RowStandardTableau.minimalCosetRepEquiv μ t) := by
    apply Subtype.ext
    simp [e, youngParabolicEquiv, LinearEquiv.coe_ofEq_apply,
      coe_youngPermutationModuleBasis, RowStandardTableau.minimalCosetRepEquiv_apply_coe,
      youngRowSymmetrizer_def]
  have h : youngPermutationModuleForm (R := R) q μ =
      (permutationModuleForm (permCoxeterSystem μ.card)
        (youngParabolicSet (shapePartition μ))).comp e.toLinearMap e.toLinearMap := by
    apply (youngPermutationModuleBasis q μ).ext
    intro s
    apply (youngPermutationModuleBasis q μ).ext
    intro t
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, hb,
      Module.Basis.toDual_apply]
    simp
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The integral Young permutation-module form is symmetric. -/
theorem youngPermutationModuleForm_isSymm :
    (youngPermutationModuleForm (R := R) q μ).IsSymm := by
  refine ⟨fun x y => ?_⟩
  rw [youngPermutationModuleForm_eq_parabolic, youngPermutationModuleForm_eq_parabolic]
  exact (permutationModuleForm_isSymm _ _).eq _ _

/-- The ambient Young permutation-module form is nondegenerate at every unit parameter. -/
theorem youngPermutationModuleForm_nondegenerate :
    (youngPermutationModuleForm (R := R) q μ).Nondegenerate := by
  let e := (youngParabolicEquiv (R := R) q μ).restrictScalars R
  have h : youngPermutationModuleForm (R := R) q μ =
      LinearMap.BilinForm.congr e.symm (permutationModuleForm
        (permCoxeterSystem μ.card) (youngParabolicSet (shapePartition μ))) := by
    ext x y
    simpa only [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm, e,
      LinearEquiv.restrictScalars_apply] using
      youngPermutationModuleForm_eq_parabolic q μ x y
  rw [h]
  exact LinearMap.BilinForm.Nondegenerate.congr e.symm
    (permutationModuleForm_nondegenerate _ _)

/-- Reversal is the adjoint of the Hecke action on the Young permutation module. -/
theorem youngPermutationModuleForm_smul (a : TypeAHeckeAlgebra R q μ.card)
    (x y : youngPermutationModule q (shapePartition μ)) :
    youngPermutationModuleForm q μ (a • x) y =
      youngPermutationModuleForm q μ x (reverse q a • y) := by
  simp only [youngPermutationModuleForm_eq_parabolic, map_smul]
  exact permutationModuleForm_smul _ _ a _ _

/-- The canonical trace restricted to a Young permutation module is its integral form
times the product of the quantum factorials of the row lengths. -/
theorem canonicalTrace_reverse_mul_youngPermutationModule
    (x y : youngPermutationModule (R := R) q (shapePartition μ)) :
    canonicalTrace (permCoxeterSystem μ.card)
        (reverse q (x : TypeAHeckeAlgebra R q μ.card) *
          (y : TypeAHeckeAlgebra R q μ.card)) =
      ((shapePartition μ).parts.map fun p =>
        ∏ d ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range d, (q : R) ^ (2 * j)).prod *
          youngPermutationModuleForm q μ x y := by
  classical
  rw [youngPermutationModuleForm_eq_parabolic]
  have h := canonicalTrace_reverse_mul_permutationModule
    (permCoxeterSystem μ.card) (youngParabolicSet (shapePartition μ))
      (youngParabolicEquiv q μ x) (youngParabolicEquiv q μ y)
  simp_rw [pow_mul] at h
  rw [sum_pow_length_parabolic_youngParabolicSet] at h
  simpa only [youngParabolicEquiv, LinearEquiv.coe_ofEq_apply, ← pow_mul] using h

/-- At parameter one, the Hecke Young permutation-module equivalence preserves the
integral form and the classical tabloid form, over every commutative coefficient ring. -/
@[simp]
theorem tabloidForm_youngPermutationModuleEquiv
    (x y : youngPermutationModule (R := R) (1 : Rˣ) (shapePartition μ)) :
    tabloidForm (shapePartition μ) (youngPermutationModuleEquiv μ x)
        (youngPermutationModuleEquiv μ y) =
      youngPermutationModuleForm 1 μ x y := by
  classical
  let e := youngPermutationModuleEquiv (R := R) μ
  have h : (tabloidForm (R := R) (shapePartition μ)).comp e.toLinearMap e.toLinearMap =
      youngPermutationModuleForm 1 μ := by
    apply (youngPermutationModuleBasis (R := R) 1 μ).ext
    intro s
    apply (youngPermutationModuleBasis (R := R) 1 μ).ext
    intro t
    dsimp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, e]
    rw [youngPermutationModuleEquiv_basis, youngPermutationModuleEquiv_basis,
      tabloidForm_basis_basis, Module.Basis.toDual_apply]
    rw [← RowStandardTableau.tabloidEquiv_apply, ← RowStandardTableau.tabloidEquiv_apply]
    simp
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

end TauCeti.TypeAHeckeAlgebra
