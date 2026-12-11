/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.PEL.Integral
public import TauCeti.LinearAlgebra.CoordinateLattice
public import TauCeti.LinearAlgebra.SymplecticGroup

import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# The principal Siegel integral datum

The coefficient algebra is the rationals with the identity involution, and the order is the
integers. On the standard integral coordinate lattice the alternating form has Gram matrix
`Matrix.J`. The compatible real complex structure has matrix `-Matrix.J`, so the associated
symmetric form has the identity matrix. The underlying lattice is self-dual.
-/

public section

noncomputable section

open scoped Matrix TensorProduct
open Matrix

namespace TauCeti.IntegralPELDatum

private theorem isBaseChange_coord (ι : Type*) [Finite ι] :
    IsBaseChange ℝ ((Algebra.linearMap ℚ ℝ).compLeft (ι ⊕ ι)) :=
  IsBaseChange.finitePow _ (IsBaseChange.linearMap ℚ ℝ)

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

private def siegelLattice : SymplecticOLattice StarOrder.int (ι ⊕ ι → ℚ) where
  toSubmodule :=
    { (coordinateLattice (ι ⊕ ι)).toAddSubgroup with
      smul_mem' := by
        intro a x hx
        obtain ⟨n, hn⟩ := StarOrder.mem_int.mp a.property
        -- The scalar from the order acts by its image in the rationals.
        change (a : ℚ) • x ∈ coordinateLattice (ι ⊕ ι)
        rw [← hn, Int.cast_smul_eq_zsmul]
        exact (coordinateLattice (ι ⊕ ι)).smul_mem n hx }
  isFullLattice := (inferInstance : (coordinateLattice (ι ⊕ ι)).IsFullLattice ℚ)
  pairing := toBilin' (Matrix.J ι ℚ)
  isAlt := isAlt_toBilin'_J ι ℚ
  nondegenerate := nondegenerate_toBilin'_J ι ℚ
  integral := by
    intro x hx y hy
    choose a ha using (mem_coordinateLattice_iff (ι ⊕ ι)).mp hx
    choose b hb using (mem_coordinateLattice_iff (ι ⊕ ι)).mp hy
    have h := (algebraMap ℤ ℚ).map_toBilin'_apply (Matrix.J ι ℤ) a b
    rw [map_J] at h
    exact Submodule.mem_one.mpr ⟨toBilin' (Matrix.J ι ℤ) a b, by
      simpa only [Function.comp_def, algebraMap_int_eq, Int.coe_castRingHom, ha, hb] using h⟩
  adjoint := by
    intro a x y
    -- Both order actions are by the same rational scalar, since the involution is trivial.
    change toBilin' (Matrix.J ι ℚ) ((a : ℚ) • x) y =
      toBilin' (Matrix.J ι ℚ) x (star (a : ℚ) • y)
    simp

private theorem realPairing_coord (x y : ℝ ⊗[ℚ] (ι ⊕ ι → ℚ)) :
    (siegelLattice ι).realSymplecticForm x y =
      toBilin' (Matrix.J ι ℝ) ((isBaseChange_coord ι).equiv x)
        ((isBaseChange_coord ι).equiv y) := by
  -- Express the real form through its underlying bilinear form to apply scalar extension.
  change (siegelLattice ι).realSymplecticForm.toBilinForm x y = _
  rw [SymplecticOLattice.realSymplecticForm_toBilinForm]
  apply (IsBaseChange.bilinForm_baseChange (isBaseChange_coord ι)
    (toBilin' (Matrix.J ι ℚ)) (toBilin' (Matrix.J ι ℝ)) ?_ x y).symm
  intro u v
  -- Write the coordinatewise inclusion as function composition to use the matrix map lemma.
  change toBilin' (Matrix.J ι ℝ) (algebraMap ℚ ℝ ∘ u) (algebraMap ℚ ℝ ∘ v) = _
  simpa only [map_J] using
    ((algebraMap ℚ ℝ).map_toBilin'_apply (Matrix.J ι ℚ) u v).symm

private def siegelComplexStructure : AlmostComplexStructure (ℝ ⊗[ℚ] (ι ⊕ ι → ℚ)) where
  toLinearMap := (isBaseChange_coord ι).equiv.symm.conj ((-Matrix.J ι ℝ).mulVecLin)
  square_neg := by
    rw [← LinearEquiv.conj_comp, ← mulVecLin_mul, neg_mul_neg, J_squared,
      ← Matrix.toLin'_apply', map_neg, Matrix.toLin'_apply', mulVecLin_one, map_neg,
      LinearEquiv.conj_id]

private theorem coord_siegelComplexStructure (x : ℝ ⊗[ℚ] (ι ⊕ ι → ℚ)) :
    (isBaseChange_coord ι).equiv (siegelComplexStructure ι x) =
      (-Matrix.J ι ℝ) *ᵥ (isBaseChange_coord ι).equiv x := by
  simp [siegelComplexStructure, LinearEquiv.conj_apply_apply, neg_mulVec]

private theorem siegel_compatible :
    (siegelLattice ι).realSymplecticForm.Compatible (siegelComplexStructure ι) := by
  refine .of_tames ((SymplecticForm.invariant_iff _ _).mpr fun x y ↦ ?_) (fun x hx ↦ ?_)
  · rw [realPairing_coord, realPairing_coord, coord_siegelComplexStructure,
      coord_siegelComplexStructure, ← mulVecLin_apply, ← mulVecLin_apply,
      ← LinearMap.BilinForm.comp_apply, toBilin'_comp]
    simp [J_transpose, J_squared]
  · rw [realPairing_coord, coord_siegelComplexStructure, toBilin'_apply',
      mulVec_mulVec, mul_neg, J_squared, neg_neg, one_mulVec]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) (Ne.symm ?_)
    exact fun hz ↦ hx (((isBaseChange_coord ι).equiv.map_eq_zero_iff).mp
      (dotProduct_self_eq_zero.mp hz))

/-- The principal Siegel datum on the doubled index, with Gram matrix `Matrix.J`
and complex structure of matrix `-Matrix.J`. -/
def siegel : IntegralPELDatum StarOrder.int (ι ⊕ ι → ℚ) where
  star_pos b hb := by
    simpa [Algebra.trace_self_apply] using mul_self_pos.2 hb
  lattice := siegelLattice ι
  J := siegelComplexStructure ι
  commute_J b := by
    have hb : baseChangeToModuleEnd ℚ ℝ ℚ (ι ⊕ ι → ℚ) b =
        algebraMap ℝ _ (algebraMap ℚ ℝ b) := by
      have hs : DistribSMul.toLinearMap ℚ (ι ⊕ ι → ℚ) b = b • 1 := by
        ext x j
        simp
      rw [baseChangeToModuleEnd_apply, hs, LinearMap.baseChange_smul, LinearMap.baseChange_one,
        Algebra.algebraMap_eq_smul_one, algebraMap_smul]
    rw [hb]
    exact Algebra.commutes _ _
  compatible := siegel_compatible ι

/-- The underlying lattice of the principal Siegel datum is the standard coordinate lattice. -/
@[simp]
theorem siegel_lattice : (siegel ι).lattice.lattice = coordinateLattice (ι ⊕ ι) := by
  ext x
  rw [SymplecticOLattice.mem_lattice]
  rfl

/-- The rational pairing of the principal Siegel datum has Gram matrix `Matrix.J`. -/
@[simp]
theorem siegel_pairing : (siegel ι).lattice.pairing = toBilin' (Matrix.J ι ℚ) := (rfl)

/-- The Siegel complex structure extends the action of the rational matrix `-Matrix.J`. -/
@[simp]
theorem siegel_J_tmul (r : ℝ) (x : ι ⊕ ι → ℚ) :
    (siegel ι).J (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] (-Matrix.J ι ℚ *ᵥ x) := by
  -- Expose the complex-structure field so its coordinate formula matches the goal.
  change siegelComplexStructure ι (r ⊗ₜ[ℚ] x) = _
  apply (isBaseChange_coord ι).equiv.injective
  rw [coord_siegelComplexStructure, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul]
  -- The coordinate inclusion in the base change is the pointwise scalar map.
  change -Matrix.J ι ℝ *ᵥ (r • (algebraMap ℚ ℝ ∘ x)) =
    r • (algebraMap ℚ ℝ ∘ (-Matrix.J ι ℚ *ᵥ x))
  have h := funext ((algebraMap ℚ ℝ).map_mulVec (-Matrix.J ι ℚ) x)
  rw [Matrix.map_neg _ (map_neg (algebraMap ℚ ℝ)), map_J] at h
  rw [mulVec_smul, ← h]
  simp only [Function.comp_def]

/-- The principal Siegel lattice has dual index one. -/
@[simp]
theorem siegel_dualIndex : (siegel ι).lattice.dualIndex = 1 := by
  apply (siegel ι).lattice.dualIndex_eq_one_iff.mpr
  refine le_antisymm (fun x hx ↦ ?_) (siegel ι).lattice.le_dual
  rw [← (siegel ι).lattice.mem_lattice, siegel_lattice, mem_coordinateLattice_iff]
  intro i
  let y : ι ⊕ ι → ℤ := -Matrix.J ι ℤ *ᵥ Pi.single i 1
  have hy : (fun j ↦ (y j : ℚ)) ∈ (siegel ι).lattice.toSubmodule := by
    rw [← (siegel ι).lattice.mem_lattice, siegel_lattice, mem_coordinateLattice_iff]
    exact fun j ↦ ⟨y j, rfl⟩
  have hi := (siegel ι).lattice.mem_dual.mp hx _ hy
  have hy' : Matrix.J ι ℚ *ᵥ (fun j ↦ (y j : ℚ)) = Pi.single i 1 := by
    have h : (fun j ↦ (y j : ℚ)) =
        -Matrix.J ι ℚ *ᵥ (fun j ↦ ((Pi.single i 1 : ι ⊕ ι → ℤ) j : ℚ)) := by
      have hJmap : (-Matrix.J ι ℤ).map (Int.castRingHom ℚ) = -Matrix.J ι ℚ := by
        rw [Matrix.map_neg _ (map_neg (Int.castRingHom ℚ)), map_J]
      have h := funext ((Int.castRingHom ℚ).map_mulVec (-Matrix.J ι ℤ) (Pi.single i 1))
      rw [hJmap] at h
      simpa only [Function.comp_def, Int.coe_castRingHom] using h
    have hsingle : (fun j ↦ ((Pi.single i 1 : ι ⊕ ι → ℤ) j : ℚ)) = Pi.single i 1 := by
      funext j
      by_cases hij : j = i <;> simp [hij]
    rw [h, hsingle, mulVec_mulVec, mul_neg, J_squared, neg_neg, one_mulVec]
  rw [siegel_pairing, toBilin'_apply', hy', dotProduct_single, mul_one] at hi
  exact Submodule.mem_one.mp hi

end TauCeti.IntegralPELDatum
