/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeMul

import TauCeti.Algebra.Module.Primitive.Matrix

/-!
# The double coset `SL(2, ℤ) · diag(1, n) · SL(2, ℤ)`

At level one the double coset `SL(2, ℤ) diag(1, n) SL(2, ℤ)` in `GL(2, ℚ)` consists of the
primitive integral matrices of determinant `n`. Its right cosets `SL(2, ℤ) A` are therefore
represented by the primitive upper-triangular matrices `FixedDetMatrices.primitiveReps n`, each
exactly once. Every `diag(1, n) γ` with `γ ∈ SL(2, ℤ)` is primitive of determinant `n`, so
`SL(2, ℤ)` on the left moves it into `primitiveReps n`
(`FixedDetMatrices.exists_smul_mem_primitiveReps`). Conversely every primitive matrix of
determinant `n` lies in the double coset
(`HeckeRing.GL2.mem_doubleCoset_natDiagGL_Gamma1_of_primitive` at level one). Two representatives
in one right coset are equal (`FixedDetMatrices.eq_of_smul_eq_of_mem_reps`).

## Main results

* `HeckeRing.GL2.doubleCoset_natDiagGL_Gamma1_one_eq_iUnion`: `SL(2, ℤ) diag(1, n) SL(2, ℤ)` is
  the union of the right cosets `SL(2, ℤ) A` over `A ∈ primitiveReps n`.
* `HeckeRing.GL2.op_toGL_smul_Gamma1_one_injective`: these right cosets are distinct.
* `FixedDetMatrices.toGL_scalarRep`: the scalar representative `p` of determinant `p²` is
  `diag(p, p)` in `GL(2, ℚ)`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.3: Proposition 3.32, the description of a double coset by its elementary divisors, which at
  level one makes `SL(2, ℤ) diag(1, n) SL(2, ℤ)` the set of primitive integral matrices of
  determinant `n`.
-/

public section

open Matrix CongruenceSubgroup DoubleCoset FixedDetMatrices HeckeRing.GLn
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups Pointwise

namespace HeckeRing.GL2

variable (n : ℕ) [NeZero n]

/-- For `γ ∈ SL(2, ℤ)`, the integral matrix `diag(1, n) γ` is primitive of determinant `n`, so it
lies in the right coset `SL(2, ℤ) A` of a primitive representative `A`. -/
private theorem exists_natDiagGL_mul_eq_mapGL_mul_toGL (γ : SL(2, ℤ)) :
    ∃ (A : primitiveReps (n : ℤ)) (σ : SL(2, ℤ)), natDiagGL 2 ![1, n] * mapGL ℚ γ =
      mapGL ℚ σ * toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A.val := by
  obtain ⟨X, hX⟩ : ∃ X : FixedDetMatrix (Fin 2) ℤ n, X.val = !![1, 0; 0, (n : ℤ)] * γ :=
    ⟨⟨_, by rw [det_mul, det_fin_two_of, Matrix.SpecialLinearGroup.det_coe]; ring⟩, rfl⟩
  have hprim : TauCeti.IsPrimitive X.val := by
    rw [hX, ← SpecialLinearGroup.coe_GL_coe_matrix, Units.isPrimitive_mul_units_iff]
    exact TauCeti.isPrimitive_def.mpr
      ⟨(entryAddMonoidHom ℤ (0 : Fin 2) (0 : Fin 2)).toIntLinearMap, by simp⟩
  have hdiag : natDiagGL 2 ![1, n] * mapGL ℚ γ =
      toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) X := by
    ext : 1
    rw [Units.val_mul, coe_natDiagGL_one_eq_map (NeZero.pos n),
      SpecialLinearGroup.mapGL_coe_matrix, coe_toGL, hX]
    simpa using (Matrix.map_mul (f := Int.castRingHom ℚ) (L := !![1, 0; 0, (n : ℤ)])
      (M := (γ : Matrix (Fin 2) (Fin 2) ℤ))).symm
  obtain ⟨σ, hσ⟩ := exists_smul_mem_primitiveReps (Int.natCast_ne_zero.2 (NeZero.ne n)) hprim
  refine ⟨⟨σ • X, hσ⟩, σ⁻¹, ?_⟩
  rw [hdiag, FixedDetMatrices.toGL_smul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
    one_mul]

/-- **`SL(2, ℤ) diag(1, n) SL(2, ℤ)` is the union of the right cosets `SL(2, ℤ) A` of the
primitive representatives `A ∈ primitiveReps n`.** Every `diag(1, n) γ` is moved into
`primitiveReps n` by `SL(2, ℤ)` on the left, and conversely every primitive integral matrix of
determinant `n` lies in the double coset (`mem_doubleCoset_natDiagGL_Gamma1_of_primitive` at
level one). -/
theorem doubleCoset_natDiagGL_Gamma1_one_eq_iUnion :
    doubleCoset (natDiagGL 2 ![1, n]) ((Gamma1 1).map (mapGL ℚ)) ((Gamma1 1).map (mapGL ℚ)) =
      ⋃ A : primitiveReps (n : ℤ),
        MulOpposite.op (toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A.val) •
          ((Gamma1 1).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  refine DoubleCoset.doubleCoset_eq_iUnion_rightCosets_of_forall_exists _ _ _ _
    (fun g hg ↦ ?_) fun A ↦ ?_
  · obtain ⟨γ, -, rfl⟩ := Subgroup.mem_map.mp hg
    obtain ⟨A, σ, h⟩ := exists_natDiagGL_mul_eq_mapGL_mul_toGL n γ
    exact ⟨A, mapGL ℚ σ,
      Subgroup.mem_map_of_mem _ (Gamma_le_Gamma1 1 (Gamma_one_top ▸ Subgroup.mem_top σ)), h⟩
  · refine mem_doubleCoset_natDiagGL_Gamma1_of_primitive n (coe_toGL _ A.val)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (by rw [det_toGL, Int.cast_natCast])
      fun p hp h ↦ hp.ne_one ?_
    obtain ⟨h00, h01, h10, h11⟩ := h
    refine (mem_primitiveReps.mp A.property).right.eq_one_of_natCast_dvd_entries fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    exacts [h00, h01, h10, h11]

/-- **The right cosets `SL(2, ℤ) A` of distinct primitive representatives are distinct**: two
matrices of `reps n` in one `SL(2, ℤ)`-orbit are equal (`eq_of_smul_eq_of_mem_reps`). -/
theorem op_toGL_smul_Gamma1_one_injective :
    Function.Injective fun A : primitiveReps (n : ℤ) ↦
      MulOpposite.op (toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A.val) •
        ((Gamma1 1).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  intro A B h
  obtain ⟨γ, -, hγ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff _).mp h)
  refine Subtype.ext (eq_of_smul_eq_of_mem_reps (g := γ) (mem_primitiveReps.mp A.property).left
    (mem_primitiveReps.mp B.property).left
    (toGL_injective (Int.natCast_ne_zero.2 (NeZero.ne n)) ?_))
  rw [FixedDetMatrices.toGL_smul, hγ, inv_mul_cancel_right]

end HeckeRing.GL2

namespace FixedDetMatrices

/-- The scalar representative `p` of determinant `p²` is `diag(p, p)` in `GL(2, ℚ)`. -/
theorem toGL_scalarRep (p : ℕ) [NeZero p] :
    toGL (Int.natCast_ne_zero.2 (NeZero.ne (p ^ 2))) (scalarRep p) = natDiagGL 2 ![p, p] := by
  ext i j
  rw [coe_toGL, natDiagGL_coe 2 ![p, p] fun i ↦ by fin_cases i <;> simp [NeZero.pos p]]
  fin_cases i <;> fin_cases j <;> simp

end FixedDetMatrices
