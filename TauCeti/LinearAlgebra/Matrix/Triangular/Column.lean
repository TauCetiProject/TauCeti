/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import TauCeti.Algebra.Module.Submodule.RightMultipliers
import TauCeti.Algebra.Algebra.Subalgebra.Basic

/-!
# Columns over a triangular algebra

For an `R`-algebra `D`, the matrices `[[R, 0], [D, D]]` act on the columns
whose first coordinate lies in an `R`-submodule `U` of `D`. A homomorphism
between two such modules multiplies both coordinates on the right by a single
element of `D`. The endomorphism ring is the opposite of the right order
of `U`. In particular it is the opposite of `U` itself when `U` is a subalgebra.

We use the left action of `Matrix.Module.matrixModule`. This realizes the subspace
problem for a division algebra as a problem about left modules.

## Reference

V. Dlab and C. M. Ringel, *Real subspaces of a quaternion vector space*, §1.
-/

public section

open scoped Matrix.Module

namespace TauCeti

/-- The lower triangular matrices over `D` with upper left entry in the image of `R`. -/
def lowerTriangularScalarCornerSubalgebra (R D : Type*)
    [CommSemiring R] [Semiring D] [Algebra R D] :
    Subalgebra R (Matrix (Fin 2) (Fin 2) D) where
  carrier := {A | A 0 1 = 0 ∧ A 0 0 ∈ (algebraMap R D).rangeS}
  zero_mem' := ⟨rfl, (algebraMap R D).rangeS.zero_mem⟩
  one_mem' := ⟨by simp, (algebraMap R D).rangeS.one_mem⟩
  add_mem' := by
    rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by simp [ha, hb], (algebraMap R D).rangeS.add_mem ha' hb'⟩
  mul_mem' := by
    rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, mul_zero,
      zero_mul, add_zero]
    exact ⟨trivial, (algebraMap R D).rangeS.mul_mem ha' hb'⟩
  algebraMap_mem' := by
    intro r
    simp [Matrix.algebraMap_eq_diagonal]

@[simp]
theorem mem_lowerTriangularScalarCornerSubalgebra_iff
    {R D : Type*} [CommSemiring R] [Semiring D] [Algebra R D]
    {A : Matrix (Fin 2) (Fin 2) D} :
    A ∈ lowerTriangularScalarCornerSubalgebra R D ↔
      A 0 1 = 0 ∧ A 0 0 ∈ (algebraMap R D).rangeS := Iff.rfl

end TauCeti

open TauCeti

variable {R D : Type*} [CommSemiring R] [Ring D] [Algebra R D]

/-- Scalar compatibility for the triangular action, including semiring scalars. -/
instance TauCeti.lowerTriangularScalarCornerSubalgebra.isScalarTower :
    IsScalarTower R (lowerTriangularScalarCornerSubalgebra R D) (Fin 2 → D) :=
  IsScalarTower.of_algebraMap_smul fun r v ↦ by
    funext i
    simp [Subalgebra.smul_def, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
      Algebra.smul_def]

namespace Submodule

/-- The column module `U ⊕ D` for the triangular algebra. -/
def triangularColumn (U : Submodule R D) :
    Submodule (lowerTriangularScalarCornerSubalgebra R D) (Fin 2 → D) where
  carrier := {v | v 0 ∈ U}
  zero_mem' := U.zero_mem
  add_mem' := fun hx hy ↦ U.add_mem hx hy
  smul_mem' A v hv := by
    obtain ⟨h, r, hr⟩ := mem_lowerTriangularScalarCornerSubalgebra_iff.mp A.property
    simp only [Set.mem_ofPred_eq, Subalgebra.smul_def, Matrix.Module.smul_apply,
      Fin.sum_univ_two, h, ← hr, smul_eq_mul, zero_mul, add_zero, ← Algebra.smul_def]
    exact U.smul_mem r hv

@[simp]
theorem mem_triangularColumn_iff {U : Submodule R D} {v : Fin 2 → D} :
    v ∈ U.triangularColumn ↔ v 0 ∈ U := Iff.rfl

/-- The first coordinate ranges over precisely the original submodule. -/
@[simp]
theorem range_triangularColumn_fst (U : Submodule R D) :
    Set.range (fun v : U.triangularColumn ↦ v.val 0) = U := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact mem_triangularColumn_iff.mp v.property
  · intro hx
    exact ⟨⟨![x, 0], mem_triangularColumn_iff.mpr hx⟩, rfl⟩

/-- The second coordinate is unrestricted. -/
@[simp]
theorem range_triangularColumn_snd (U : Submodule R D) :
    Set.range (fun v : U.triangularColumn ↦ v.val 1) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ ⟨⟨![0, x], by simp⟩, rfl⟩

/-- The second standard basis vector lies in every column module. -/
def triangularColumnUnit (U : Submodule R D) : U.triangularColumn :=
  ⟨![0, 1], by simp⟩

@[simp]
theorem coe_triangularColumnUnit (U : Submodule R D) :
    (U.triangularColumnUnit : Fin 2 → D) = ![0, 1] := (rfl)

private def bottomEntry (R : Type*) [CommSemiring R] [Algebra R D] (i : Fin 2) (d : D) :
    lowerTriangularScalarCornerSubalgebra R D :=
  ⟨Matrix.single 1 i d, by simp⟩

private theorem bottomEntry_smul (i : Fin 2) (d : D) (v : Fin 2 → D) :
    bottomEntry R i d • v = Pi.single 1 (d * v i) := by
  simp [bottomEntry, Subalgebra.smul_def]

variable {U V : Submodule R D}

/-- A homomorphism acts by right multiplication by its value at the second basis vector,
read in the second coordinate. -/
theorem _root_.LinearMap.triangularColumn_map_apply
    (f : U.triangularColumn →ₗ[lowerTriangularScalarCornerSubalgebra R D] V.triangularColumn)
    (v : U.triangularColumn) (i : Fin 2) :
    (f v).val i = v.val i * (f U.triangularColumnUnit).val 1 := by
  have h : bottomEntry R i (1 : D) • v =
      bottomEntry R 1 (v.val i) • U.triangularColumnUnit := by
    apply Subtype.ext
    simp [bottomEntry_smul]
  have hf := congrArg f h
  rw [map_smul, map_smul] at hf
  simpa [bottomEntry_smul] using congrArg (fun w : V.triangularColumn ↦ w.val 1) hf

private def triangularColumnMulRight (q : U.rightMultipliers V) :
    U.triangularColumn →ₗ[lowerTriangularScalarCornerSubalgebra R D] V.triangularColumn :=
  (((LinearMap.mulRight D q.val).mapMatrixModule (Fin 2)).restrictScalars
    (lowerTriangularScalarCornerSubalgebra R D)).restrict fun v hv ↦ by
      simpa using mem_rightMultipliers_iff.mp q.property (v 0) (mem_triangularColumn_iff.mp hv)

private theorem triangularColumnMulRight_apply (q : U.rightMultipliers V)
    (v : U.triangularColumn) (i : Fin 2) :
    (triangularColumnMulRight q v).val i = v.val i * q.val := by
  simp [triangularColumnMulRight]

/-- Reading off the multiplier gives all homomorphisms between column modules. -/
def triangularColumnHomEquiv (U V : Submodule R D) :
    (U.triangularColumn →ₗ[lowerTriangularScalarCornerSubalgebra R D] V.triangularColumn) ≃ₗ[R]
      U.rightMultipliers V where
  toFun f := ⟨(f U.triangularColumnUnit).val 1, by
    refine mem_rightMultipliers_iff.mpr fun x hx ↦ ?_
    obtain ⟨v, rfl⟩ := (Set.ext_iff.mp U.range_triangularColumn_fst x).mpr hx
    rw [← f.triangularColumn_map_apply]
    exact mem_triangularColumn_iff.mp (f v).property⟩
  invFun := triangularColumnMulRight
  left_inv f := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext i
    rw [triangularColumnMulRight_apply]
    exact (f.triangularColumn_map_apply v i).symm
  right_inv q := by
    apply Subtype.ext
    simp [triangularColumnMulRight_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem _root_.LinearMap.triangularColumnHomEquiv_apply
    (f : U.triangularColumn →ₗ[lowerTriangularScalarCornerSubalgebra R D] V.triangularColumn) :
    (U.triangularColumnHomEquiv V f).val = (f U.triangularColumnUnit).val 1 := (rfl)

@[simp]
theorem triangularColumnHomEquiv_symm_apply (q : U.rightMultipliers V)
    (v : U.triangularColumn) (i : Fin 2) :
    (((U.triangularColumnHomEquiv V).symm q) v).val i = v.val i * q.val :=
  triangularColumnMulRight_apply q v i

/-- Finitely many generators of the first component and the second basis vector
generate the column module, even when `D` is infinite over `R`. -/
instance finite_triangularColumn (U : Submodule R D) [Module.Finite R U] :
    Module.Finite (lowerTriangularScalarCornerSubalgebra R D) U.triangularColumn := by
  let T := lowerTriangularScalarCornerSubalgebra R D
  let e : D →ₗ[R] Fin 2 → D := LinearMap.single R (fun _ ↦ D) 0
  let W := span T (U.map e : Set (Fin 2 → D)) ⊔ span T {U.triangularColumnUnit.val}
  have he (x : D) (i : Fin 2) : e x i = if i = 0 then x else 0 := by
    simp [e, Pi.single_apply]
  have hW : U.triangularColumn = W := by
    apply le_antisymm
    · intro v hv
      refine mem_sup.mpr ⟨e (v 0), subset_span ⟨_, mem_triangularColumn_iff.mp hv, rfl⟩,
        bottomEntry R 1 (v 1) • U.triangularColumnUnit.val, ?_, ?_⟩
      · exact smul_mem _ _ (subset_span (Set.mem_singleton _))
      · funext i
        fin_cases i <;> simp [he, bottomEntry_smul]
    · refine sup_le (span_le.mpr ?_)
        ((span_singleton_le_iff_mem _ _).mpr U.triangularColumnUnit.property)
      rintro _ ⟨x, hx, rfl⟩
      apply mem_triangularColumn_iff.mpr
      simpa [he] using hx
  rw [Module.Finite.iff_fg, hW]
  exact ((Module.Finite.iff_fg.mp ‹Module.Finite R U›).map e).span.sup (fg_span_singleton _)

open MulOpposite

variable (U)

/-- Composition of column endomorphisms reverses the order of the right multipliers. -/
def triangularColumnEndEquiv :
    Module.End (lowerTriangularScalarCornerSubalgebra R D) U.triangularColumn ≃+*
      U.rightOrderᵐᵒᵖ where
  __ := ((U.triangularColumnHomEquiv U).trans
    ((LinearEquiv.ofEq _ _ U.rightMultipliers_self).trans
      U.rightOrder.toSubmoduleEquiv)).toAddEquiv.trans opAddEquiv
  map_mul' f g := by
    apply unop_injective
    apply Subtype.ext
    simpa [unop_mul, Subalgebra.coe_toSubmoduleEquiv_apply, mul_apply_eq_comp] using
      f.triangularColumn_map_apply (g U.triangularColumnUnit) 1

@[simp]
theorem triangularColumnEndEquiv_apply
    (f : Module.End (lowerTriangularScalarCornerSubalgebra R D) U.triangularColumn) :
    (U.triangularColumnEndEquiv f).unop.val = (f U.triangularColumnUnit).val 1 := by
  simp [triangularColumnEndEquiv]

@[simp]
theorem triangularColumnEndEquiv_symm_apply (q : U.rightOrderᵐᵒᵖ)
    (v : U.triangularColumn) (i : Fin 2) :
    (U.triangularColumnEndEquiv.symm q v).val i = v.val i * q.unop.val := by
  rw [LinearMap.triangularColumn_map_apply, ← triangularColumnEndEquiv_apply,
    RingEquiv.apply_symm_apply]

end Submodule

/-- If the source submodule contains one, a nonzero homomorphism to a column
defined by a division subalgebra forces inclusion in that division subalgebra. -/
theorem AlgHom.le_range_of_triangularColumn_hom_ne_zero
    {K : Type*} [DivisionSemiring K] [Algebra R K] (φ : K →ₐ[R] D) {U : Submodule R D}
    (hU : 1 ∈ U) {f : U.triangularColumn →ₗ[lowerTriangularScalarCornerSubalgebra R D]
      φ.range.toSubmodule.triangularColumn} (hf : f ≠ 0) : U ≤ φ.range.toSubmodule := by
  let e := U.triangularColumnHomEquiv φ.range.toSubmodule
  have h := Submodule.mem_rightMultipliers_iff.mp (e f).property
  have hq : (e f).val ∈ φ.range := by simpa using h 1 hU
  obtain ⟨z, hz⟩ := φ.mem_range.mp hq
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact e.map_ne_zero_iff.mpr hf (Subtype.ext (hz.symm.trans (map_zero φ)))
  intro x hx
  have hm := φ.range.mul_mem (h x hx) (φ.mem_range_self z⁻¹)
  simpa [← hz, mul_assoc, ← map_mul, hz0] using hm
