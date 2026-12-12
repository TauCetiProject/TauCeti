/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.Form
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Polytabloid
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Form
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Eigenline
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.ColumnAntisymmetrizer

/-!
# The integral Young permutation-module form

The Dipper–James row-standard basis is orthonormal for the integral form on a Young
permutation module. This is the parabolic coset form with its indices changed to tableaux;
the Hecke action is contravariant for reversal. At parameter one, the existing equivalence
with the symmetric-group Young permutation module identifies it with the tabloid form.
Thus the ambient pairing for Specht submodules specializes without dividing by a quantum
factorial, including in positive characteristic.

On the integral polytabloid `e = y T_d x_μ` of the polytabloid module, the form takes the value
`∑ w, (q⁻¹) ^ (2 * length w)`, the sum running over the column group of the column-reading
tableau: this is the quasi-idempotence scalar of the column antisymmetrizer `y`. In a semisimple
Hecke algebra this scalar is a unit, so the polytabloid is not isotropic.

## Main results

* `TauCeti.TypeAHeckeAlgebra.youngPermutationModuleForm_youngPolytabloid_self`: the norm of the
  polytabloid.
* `TauCeti.TypeAHeckeAlgebra.sum_pow_length_colSuperstandard_ne_zero` and
  `TauCeti.TypeAHeckeAlgebra.youngPermutationModuleForm_youngPolytabloid_self_ne_zero`: the
  quasi-idempotence scalar is nonzero, so the polytabloid is not isotropic, in a semisimple Hecke
  algebra.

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

/-- Pairing with a Dipper–James basis vector on the right gives the coordinate at that tableau. -/
theorem youngPermutationModuleForm_apply_left (x : youngPermutationModule q (shapePartition μ))
    (t : RowStandardTableau μ) :
    youngPermutationModuleForm q μ x (youngPermutationModuleBasis q μ t) =
      (youngPermutationModuleBasis q μ).repr x t :=
  Module.Basis.toDual_apply_left _ x t

/-- Pairing with a Dipper–James basis vector on the left gives the coordinate at that tableau. -/
theorem youngPermutationModuleForm_apply_right (t : RowStandardTableau μ)
    (x : youngPermutationModule q (shapePartition μ)) :
    youngPermutationModuleForm q μ (youngPermutationModuleBasis q μ t) x =
      (youngPermutationModuleBasis q μ).repr x t :=
  Module.Basis.toDual_apply_right _ t x

/-- Changing from minimal coset representatives to row-standard tableaux preserves the form. -/
theorem youngPermutationModuleForm_eq_toDual_youngPermutationModuleCosetBasis :
    youngPermutationModuleForm (R := R) q μ =
      (youngPermutationModuleCosetBasis q (shapePartition μ)).toDual := by
  classical
  exact ((youngPermutationModuleBasis q μ).toDual_comp_of_basis
    (youngPermutationModuleCosetBasis q (shapePartition μ)) (LinearEquiv.refl R _)
    (RowStandardTableau.minimalCosetRepEquiv μ)
    (youngPermutationModuleBasis_eq_cosetBasis q μ)).symm

private noncomputable def youngParabolicEquiv :
    youngPermutationModule (R := R) q (shapePartition μ) ≃ₗ[TypeAHeckeAlgebra R q μ.card]
      permutationModule (q := q) (permCoxeterSystem μ.card)
        (youngParabolicSet (shapePartition μ)) :=
  LinearEquiv.ofEq _ _ (youngPermutationModule_def q (shapePartition μ))

@[simp]
private theorem coe_youngParabolicEquiv
    (x : youngPermutationModule (R := R) q (shapePartition μ)) :
    (youngParabolicEquiv q μ x : TypeAHeckeAlgebra R q μ.card) =
      (x : TypeAHeckeAlgebra R q μ.card) := by
  simp [youngParabolicEquiv, LinearEquiv.coe_ofEq_apply]

private theorem youngPermutationModuleForm_eq_parabolic (x y :
    youngPermutationModule (R := R) q (shapePartition μ)) :
    youngPermutationModuleForm q μ x y =
      permutationModuleForm (permCoxeterSystem μ.card) (youngParabolicSet (shapePartition μ))
        (youngParabolicEquiv q μ x) (youngParabolicEquiv q μ y) := by
  classical
  -- Match the classical equality decision used in the general parabolic form, avoiding
  -- reduction of decidable permutation equality through the symbolic diagram cardinality.
  let : DecidableEq (Equiv.Perm (Fin μ.card)) := fun _ _ => Classical.propDecidable _
  let e := (youngParabolicEquiv (R := R) q μ).restrictScalars R
  have hb (t : RowStandardTableau μ) :
      e (youngPermutationModuleBasis q μ t) =
        permutationModuleBasis (permCoxeterSystem μ.card) (youngParabolicSet (shapePartition μ))
          (RowStandardTableau.minimalCosetRepEquiv μ t) := by
    apply Subtype.ext
    simp only [e, LinearEquiv.restrictScalars_apply, coe_youngParabolicEquiv,
      coe_permutationModuleBasis, coe_youngPermutationModuleBasis,
      RowStandardTableau.minimalCosetRepEquiv_apply_coe, youngRowSymmetrizer_def]
  have h := (youngPermutationModuleBasis (R := R) q μ).toDual_comp_of_basis (R := R)
      (permutationModuleBasis (q := q) (permCoxeterSystem μ.card)
        (youngParabolicSet (shapePartition μ))) e (RowStandardTableau.minimalCosetRepEquiv μ) hb
  simpa only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.restrictScalars_apply, e] using (LinearMap.congr_fun₂ h x y).symm

/-- Reversal is the adjoint of the Hecke action on the Young permutation module. -/
theorem youngPermutationModuleForm_smul (a : TypeAHeckeAlgebra R q μ.card)
    (x y : youngPermutationModule q (shapePartition μ)) :
    youngPermutationModuleForm q μ (a • x) y =
      youngPermutationModuleForm q μ x (reverse q a • y) := by
  simp only [youngPermutationModuleForm_eq_parabolic, map_smul]
  exact permutationModuleForm_smul _ _ a _ _

/-- Reversal is also the adjoint of the Hecke action in the second argument of the form. -/
theorem youngPermutationModuleForm_smul_right (a : TypeAHeckeAlgebra R q μ.card)
    (x y : youngPermutationModule q (shapePartition μ)) :
    youngPermutationModuleForm q μ x (a • y) =
      youngPermutationModuleForm q μ (reverse q a • x) y := by
  rw [youngPermutationModuleForm_smul, reverse_reverse]

/-- Every parabolic weighted sum is self-adjoint for the integral form, since reversal fixes
it. In particular this applies to row symmetrizers and column antisymmetrizers. -/
theorem youngPermutationModuleForm_parabolicEigenSum_smul (J : Set (Fin (μ.card - 1))) (a : R)
    (x y : youngPermutationModule q (shapePartition μ)) :
    youngPermutationModuleForm q μ (parabolicEigenSum (q := q) (permCoxeterSystem μ.card) J a • x)
        y =
      youngPermutationModuleForm q μ x
        (parabolicEigenSum (q := q) (permCoxeterSystem μ.card) J a • y) := by
  rw [youngPermutationModuleForm_smul, reverse_parabolicEigenSum]

/-- The orthogonal complement of a Hecke submodule of the Young permutation module for the
integral form. It is again a Hecke submodule, since reversal is adjoint to the action. -/
noncomputable def youngPermutationModuleOrthogonal
    (N : Submodule (TypeAHeckeAlgebra R q μ.card) (youngPermutationModule q (shapePartition μ))) :
    Submodule (TypeAHeckeAlgebra R q μ.card) (youngPermutationModule q (shapePartition μ)) where
  toAddSubmonoid :=
    ((youngPermutationModuleForm q μ).orthogonal (N.restrictScalars R)).toAddSubmonoid
  smul_mem' a y hy x hx := by
    rw [youngPermutationModuleForm_smul_right]
    exact hy _ (N.smul_mem _ hx)

/-- A vector lies in the Hecke orthogonal complement exactly when it pairs to zero with every
vector of the submodule. -/
@[simp]
theorem mem_youngPermutationModuleOrthogonal
    {N : Submodule (TypeAHeckeAlgebra R q μ.card) (youngPermutationModule q (shapePartition μ))}
    {y : youngPermutationModule q (shapePartition μ)} :
    y ∈ youngPermutationModuleOrthogonal q μ N ↔
      ∀ x ∈ N, youngPermutationModuleForm q μ x y = 0 :=
  Iff.rfl

/-- As a coefficient module, the Hecke orthogonal complement is the orthogonal complement of the
integral form. -/
theorem restrictScalars_youngPermutationModuleOrthogonal
    (N : Submodule (TypeAHeckeAlgebra R q μ.card) (youngPermutationModule q (shapePartition μ))) :
    (youngPermutationModuleOrthogonal q μ N).restrictScalars R =
      (youngPermutationModuleForm q μ).orthogonal (N.restrictScalars R) :=
  (rfl)

/-- The canonical trace restricted to a Young permutation module is its integral form
times the product of the quantum factorials of the row lengths evaluated at `q²`. -/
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
  have hP : (∑ v : (permCoxeterSystem μ.card).parabolic
        (youngParabolicSet (shapePartition μ)),
        (q : R) ^ (2 * (permCoxeterSystem μ.card).length v)) =
      ((shapePartition μ).parts.map fun p =>
        ∏ d ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range d, (q : R) ^ (2 * j)).prod := by
    simpa only [pow_mul] using
      sum_pow_length_parabolic_youngParabolicSet ((q : R) ^ 2) (shapePartition μ)
  rw [hP] at h
  simpa only [coe_youngParabolicEquiv] using h

/-- At parameter one, `youngPermutationModuleEquiv` is an isometry from the integral Young
permutation-module form to the classical tabloid form, over every commutative ring. -/
@[simp]
theorem tabloidForm_youngPermutationModuleEquiv
    (x y : youngPermutationModule (R := R) (1 : Rˣ) (shapePartition μ)) :
    tabloidForm (shapePartition μ) (youngPermutationModuleEquiv μ x)
        (youngPermutationModuleEquiv μ y) =
      youngPermutationModuleForm 1 μ x y := by
  classical
  have htab : tabloidForm (R := R) (shapePartition μ) =
      (TauCeti.permutationModuleBasis (R := R) (shapePartition μ)).toDual := by
    refine LinearMap.BilinForm.ext_basis (TauCeti.permutationModuleBasis _) fun i j => ?_
    rw [tabloidForm_basis_basis, Module.Basis.toDual_apply]
  rw [htab]
  exact LinearMap.congr_fun₂
    ((youngPermutationModuleBasis (R := R) 1 μ).toDual_comp_of_basis
      (TauCeti.permutationModuleBasis (shapePartition μ)) (youngPermutationModuleEquiv μ)
      (RowStandardTableau.tabloidEquiv μ) fun t => by
        rw [youngPermutationModuleEquiv_basis, RowStandardTableau.tabloidEquiv_apply]) x y

/-! ### The norm of the polytabloid -/

section Norm

open YoungTableau StandardYoungTableau

/-- **The norm of the integral polytabloid.** The integral form of the Young permutation module
takes the value `∑ w, (q⁻¹) ^ (2 * length w)` on the polytabloid, the sum running over the column
group of the column-reading tableau: this is the quasi-idempotence scalar of the column
antisymmetrizer, and the polytabloid has Dipper–James coordinate `1` at the column-reading
tableau. -/
theorem youngPermutationModuleForm_youngPolytabloid_self
    [Fintype ((permCoxeterSystem μ.card).parabolic
      (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)))] :
    youngPermutationModuleForm q μ (youngPolytabloid q μ) (youngPolytabloid q μ) =
      ∑ w : (permCoxeterSystem μ.card).parabolic
          (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)),
        (↑q⁻¹ : R) ^ (2 * (permCoxeterSystem μ.card).length w) := by
  set y := parabolicEigenSum (q := q) (permCoxeterSystem μ.card)
    (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (-(↑q⁻¹ : R))
  have he : youngPolytabloid q μ =
      y • youngPermutationModuleBasis q μ (colSuperstandard μ).toRowStandard :=
    youngPolytabloid_def q μ
  have hcoord : (youngPermutationModuleBasis q μ).repr (youngPolytabloid q μ)
      (colSuperstandard μ).toRowStandard = 1 := by
    rw [← basisTw_repr_coe_youngPermutationModule, toRowStandard_toTableau, he]
    exact basisTw_repr_parabolicEigenSum_levelParabolicSet_colIndex_smul_youngPermutationModuleBasis
      q (colSuperstandard μ) _
  rw [he, youngPermutationModuleForm_parabolicEigenSum_smul, ← mul_smul,
    parabolicEigenSum_neg_inv_mul_self, smul_assoc, ← he, map_smul,
    youngPermutationModuleForm_apply_right, hcoord, smul_eq_mul, mul_one]

end Norm

/-! ### The polytabloid is not isotropic in the semisimple case -/

section Anisotropic

open YoungTableau StandardYoungTableau

variable [Nontrivial R] {q μ}

/-- In a semisimple Hecke algebra the quasi-idempotence scalar of the column antisymmetrizer of
the column-reading tableau is nonzero. -/
theorem sum_pow_length_colSuperstandard_ne_zero
    [IsSemisimpleRing (TypeAHeckeAlgebra R q μ.card)]
    [Fintype ((permCoxeterSystem μ.card).parabolic
      (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)))] :
    ∑ w : (permCoxeterSystem μ.card).parabolic
        (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)),
      (↑q⁻¹ : R) ^ (2 * (permCoxeterSystem μ.card).length w) ≠ 0 := by
  have h := isUnit_sum_pow_length_parabolic_of_isSemisimpleRing
    (cs := permCoxeterSystem μ.card) (q := q)
    (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)) (a := -(↑q⁻¹ : R))
    (by simp [sub_mul])
  simp_rw [pow_mul, neg_sq] at h
  simp_rw [pow_mul]
  exact h.ne_zero

/-- In a semisimple Hecke algebra the polytabloid is not isotropic for the integral form. -/
theorem youngPermutationModuleForm_youngPolytabloid_self_ne_zero
    [IsSemisimpleRing (TypeAHeckeAlgebra R q μ.card)] :
    youngPermutationModuleForm q μ (youngPolytabloid q μ) (youngPolytabloid q μ) ≠ 0 := by
  let := Fintype.ofFinite ((permCoxeterSystem μ.card).parabolic
    (levelParabolicSet (colIndex (colSuperstandard μ).toTableau)))
  rw [youngPermutationModuleForm_youngPolytabloid_self]
  exact sum_pow_length_colSuperstandard_ne_zero

end Anisotropic

end TauCeti.TypeAHeckeAlgebra
