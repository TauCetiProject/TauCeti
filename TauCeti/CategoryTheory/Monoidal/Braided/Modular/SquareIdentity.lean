/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.Character

/-!
# The square of the S-matrix of a modular category

Let `C` be a braided spherical fusion category over an algebraically closed field `k`, with
S-matrix `S`, duality matrix `E`, dimensions `d_i` of the simple classes, and global dimension
`D = ∑ i, d_i ^ 2`, read in `k` through `End (𝟙_ C) ≃ₐ[k] k`. This file proves that when `S` is
invertible (that is, when `C` is modular),

`∑ i, d_i * S_ia = D * δ_{a,0}`, `S * S = D • E`, `D ≠ 0`, `S * S * E = D • 1`,
`S⁻¹ = D⁻¹ • (E * S)`, and `S ^ 4 = D ^ 2 • 1`,

following Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.14.2. No assumption on the characteristic
of `k`, or on positivity or reality of the dimensions, is made.

## Main declarations

* `TauCeti.sMatrix_mul_sum_simpleDim_mul_sMatrix`: `S_ja * v_a = d_j * d_a * v_a` for
  `v_a = ∑ i, d_i * S_ia`, without invertibility of `S`;
* `IsUnit.sum_simpleDim_mul_sMatrix`: the orthogonality relation `∑ i, d_i * S_ia = D * δ_{a,0}`
  for a modular category;
* `IsUnit.sMatrix_mul_sMatrix`: **the square identity** `S * S = D • E`, and
  `IsUnit.sMatrix_mul_sMatrix_mul_dualMatrix`: its orthogonality form `S * S * E = D • 1`;
* `IsUnit.endAlgEquivOfSimple_globalDim_ne_zero`: the global dimension of a modular category is
  nonzero;
* `IsUnit.inv_sMatrix`, `IsUnit.sMatrix_pow_four`: `S⁻¹ = D⁻¹ • (E * S)` and `S ^ 4 = D ^ 2 • 1`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.14,
  especially Proposition 8.14.2
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory Matrix

universe w v u

namespace TauCeti

section Braided

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] [Fintype (SimpleClasses C)]

/-- In a braided spherical fusion category, for all simple classes `j` and `a`, the
dimension-weighted column sum `v_a = ∑ i, d_i * S_ia` satisfies `S_ja * v_a = d_j * d_a * v_a`.
This does not assume that the S-matrix is invertible. -/
theorem sMatrix_mul_sum_simpleDim_mul_sMatrix (j a : SimpleClasses C) :
    sMatrix k C j a * ∑ i : SimpleClasses C, simpleDim k C i * sMatrix k C i a =
      simpleDim k C j * simpleDim k C a *
        ∑ i : SimpleClasses C, simpleDim k C i * sMatrix k C i a := by
  calc sMatrix k C j a * ∑ i : SimpleClasses C, simpleDim k C i * sMatrix k C i a
      = ∑ i : SimpleClasses C, simpleDim k C i * (sMatrix k C j a * sMatrix k C i a) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : SimpleClasses C, simpleDim k C i * (simpleDim k C a *
          ∑ b : SimpleClasses C, (fusionCoeff k j i b : k) * sMatrix k C b a) := by
        simp_rw [sMatrix_mul_sMatrix_eq_simpleDim_mul_sum_fusionCoeff]
    _ = simpleDim k C a * ∑ b : SimpleClasses C,
          (∑ i : SimpleClasses C, (fusionCoeff k j i b : k) * simpleDim k C i) *
            sMatrix k C b a := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = simpleDim k C j * simpleDim k C a *
          ∑ i : SimpleClasses C, simpleDim k C i * sMatrix k C i a := by
        simp_rw [sum_fusionCoeff_mul_simpleDim_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring

variable [DecidableEq (SimpleClasses C)]

/-- **Orthogonality of the dimension row** (Etingof–Gelaki–Nikshych–Ostrik, proof of
Proposition 8.14.2): if the S-matrix of a braided spherical fusion category is invertible, then
`∑ i, d_i * S_ia` is the global dimension `D` when `a` is the class of the tensor unit, and `0`
otherwise. -/
theorem _root_.IsUnit.sum_simpleDim_mul_sMatrix (hS : IsUnit (sMatrix k C))
    (a : SimpleClasses C) :
    ∑ i : SimpleClasses C, simpleDim k C i * sMatrix k C i a =
      if a = SimpleClasses.classOf (𝟙_ C) then
        endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) else 0 := by
  split_ifs with ha
  · simp_rw [ha, sMatrix_classOf_unit_right, endAlgEquivOfSimple_globalDim_eq_sum_sq_simpleDim, sq]
  · by_contra hv
    refine ha <| (Matrix.linearIndependent_rows_of_isUnit hS).eq_of_smul_apply_eq_smul_apply
      1 (simpleDim k C a) a (SimpleClasses.classOf (𝟙_ C)) one_ne_zero (funext fun j ↦ ?_)
    have h := mul_right_cancel₀ hv (sMatrix_mul_sum_simpleDim_mul_sMatrix j a)
    rw [Pi.smul_apply, Pi.smul_apply, one_smul, smul_eq_mul, Matrix.row_apply, Matrix.row_apply,
      sMatrix_comm, h, sMatrix_classOf_unit, mul_comm]

/-- **The square identity for the S-matrix** (Etingof–Gelaki–Nikshych–Ostrik,
Proposition 8.14.2): if the S-matrix of a braided spherical fusion category over an algebraically
closed field is invertible, then `S * S = D • E`, where `D` is the global dimension and `E` is the
duality matrix. -/
theorem _root_.IsUnit.sMatrix_mul_sMatrix (hS : IsUnit (sMatrix k C)) :
    sMatrix k C * sMatrix k C =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) • dualMatrix k C := by
  ext j m
  calc (sMatrix k C * sMatrix k C) j m
      = ∑ i : SimpleClasses C, sMatrix k C j i * sMatrix k C m i := by
        simp_rw [Matrix.mul_apply, sMatrix_comm _ m]
    _ = ∑ b : SimpleClasses C, (fusionCoeff k j m b : k) *
          ∑ i : SimpleClasses C, simpleDim k C i * sMatrix k C i b := by
        simp_rw [sMatrix_mul_sMatrix_eq_simpleDim_mul_sum_fusionCoeff, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [sMatrix_comm b i]; ring
    _ = (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) • dualMatrix k C) j m := by
        simp only [hS.sum_simpleDim_mul_sMatrix, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, fusionCoeff_classOf_unit, Matrix.smul_apply, smul_eq_mul]
        by_cases h : j = m.dual
        · rw [ite_eq_left h, dualMatrix_apply_of_iso C ((SimpleClasses.eq_dual_iff m j).1 h),
            Nat.cast_one, one_mul, mul_one]
        · rw [ite_eq_right h,
            dualMatrix_apply_of_not_iso C (mt (SimpleClasses.eq_dual_iff m j).2 h),
            Nat.cast_zero, zero_mul, mul_zero]

/-- The global dimension of a braided spherical fusion category with invertible S-matrix is
nonzero. -/
theorem _root_.IsUnit.endAlgEquivOfSimple_globalDim_ne_zero (hS : IsUnit (sMatrix k C)) :
    endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) ≠ 0 := by
  intro h
  have h0 : sMatrix k C * sMatrix k C = 0 := by rw [hS.sMatrix_mul_sMatrix, h, zero_smul]
  have : Nonempty (SimpleClasses C) := ⟨SimpleClasses.classOf (𝟙_ C)⟩
  exact (hS.mul hS).ne_zero h0

/-- **Orthogonality of the S-matrix** (Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.14.2): if
the S-matrix of a braided spherical fusion category is invertible, then
`∑ i, S_ji * S_{i m*} = D * δ_jm`, that is, `S * S * E = D • 1`. -/
theorem _root_.IsUnit.sMatrix_mul_sMatrix_mul_dualMatrix (hS : IsUnit (sMatrix k C)) :
    sMatrix k C * sMatrix k C * dualMatrix k C =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) • 1 := by
  rw [hS.sMatrix_mul_sMatrix, mul_dualMatrix]
  ext i j
  rw [Matrix.submatrix_apply, id, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, dualMatrix_apply_of_iso C
      ((SimpleClasses.eq_dual_iff j.dual i).1 (by rw [h, SimpleClasses.dual_dual]))]
  · rw [ite_eq_right h, dualMatrix_apply_of_not_iso C
      (mt (SimpleClasses.eq_dual_iff j.dual i).2 (by rw [SimpleClasses.dual_dual]; exact h))]

/-- **The inverse of the S-matrix**: if the S-matrix of a braided spherical fusion category is
invertible, then `S⁻¹ = D⁻¹ • (E * S)`, where `D` is the global dimension and `E` is the duality
matrix. -/
theorem _root_.IsUnit.inv_sMatrix (hS : IsUnit (sMatrix k C)) :
    (sMatrix k C)⁻¹ = (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)))⁻¹ •
      (dualMatrix k C * sMatrix k C) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, (commute_dualMatrix_sMatrix (k := k) (C := C)).eq, ← Matrix.mul_assoc,
    hS.sMatrix_mul_sMatrix_mul_dualMatrix, smul_smul,
    inv_mul_cancel₀ hS.endAlgEquivOfSimple_globalDim_ne_zero, one_smul]

/-- If the S-matrix of a braided spherical fusion category is invertible, then
`S ^ 4 = D ^ 2 • 1`, where `D` is the global dimension. -/
theorem _root_.IsUnit.sMatrix_pow_four (hS : IsUnit (sMatrix k C)) :
    sMatrix k C ^ 4 = endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) ^ 2 • 1 := by
  have h4 : (4 : ℕ) = 2 + 2 := by norm_num
  calc sMatrix k C ^ 4
      = sMatrix k C * sMatrix k C * (sMatrix k C * sMatrix k C) := by rw [h4, pow_add, sq]
    _ = sMatrix k C * sMatrix k C *
          (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) • dualMatrix k C) := by
        rw [← hS.sMatrix_mul_sMatrix]
    _ = endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) ^ 2 • 1 := by
        rw [Matrix.mul_smul, hS.sMatrix_mul_sMatrix_mul_dualMatrix, smul_smul, sq]

end Braided

end TauCeti
