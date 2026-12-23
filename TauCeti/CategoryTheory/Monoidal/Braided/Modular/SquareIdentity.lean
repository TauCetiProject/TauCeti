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

`S * S = D • E`, `D ≠ 0`, `S * S * E = D • 1`, `S⁻¹ = D⁻¹ • (E * S)` and `S ^ 4 = D ^ 2 • 1`,

following Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.14.2. No assumption on the characteristic
of `k`, or on positivity or reality of the dimensions, is made.

The proof combines the fusion-character identity `S_ja * S_ia = d_a * ∑ b, N_{ji}^b * S_ba` with
the dimension identity `∑ i, N_{ji}^b * d_i = d_j * d_b`, which comes from Frobenius reciprocity
`N_{ji}^b = N_{j* b}^i` and `d_{j*} = d_j`. Together they show that the vector
`v_a = ∑ i, d_i * S_ia` satisfies `S_ja * v_a = d_j * d_a * v_a` for every `j`. If `v_a ≠ 0`, the
row of `S` at `a` is then `d_a` times the row at the unit class, so invertibility of `S` forces
`a` to be the unit class. This gives the orthogonality relation `∑ i, d_i * S_ia = D * δ_{a,0}`.
Applying the fusion-character identity once more,
`(S * S)_jm = ∑ i, S_ji * S_mi = ∑ b, N_{jm}^b * ∑ i, d_i * S_bi = D * N_{jm}^0`, and
`N_{jm}^0 = δ_{j,m*}` is the entry of `E`.

Multiplying by `E` dualizes an index, `(E * A)_ij = A_{i* j}` and `(A * E)_ij = A_{i j*}`, and
`S_{i* j*} = S_ij` in a spherical category, so `E` commutes with `S` before modularity is assumed.
Since `i** = i`, the square identity then gives `S * S * E = D • 1`, from which the inverse and
`S ^ 4` follow.

## Main declarations

* `TauCeti.simpleDim_dual`, `TauCeti.sMatrix_dual_dual`: in a spherical category, `d_{i*} = d_i`
  and `S_{i* j*} = S_ij`;
* `TauCeti.sum_fusionCoeff_mul_simpleDim`, `TauCeti.sum_fusionCoeff_mul_simpleDim_right`:
  `∑ b, N_{ij}^b * d_b = d_i * d_j` and, in a spherical category, `∑ i, N_{ji}^b * d_i = d_j * d_b`;
* `TauCeti.endAlgEquivOfSimple_globalDim_eq_sum_sq_simpleDim`: `D = ∑ i, d_i ^ 2`;
* `TauCeti.dualMatrix_apply_eq_ite`, `TauCeti.dualMatrix_mul`, `TauCeti.mul_dualMatrix`: the
  entries of `E`, and multiplying by `E` dualizes an index;
* `TauCeti.commute_dualMatrix_sMatrix`: `E * S = S * E`;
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

universe w w' v u

namespace TauCeti

section Duality

variable (k : Type w) [Field k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-- The entry `E_ij` of the duality matrix is `1` if `i` is the dual class of `j`, and `0`
otherwise. -/
theorem dualMatrix_apply_eq_ite [DecidableEq (SimpleClasses C)] (i j : SimpleClasses C) :
    dualMatrix k C i j = if i = j.dual then 1 else 0 := by
  split_ifs with h
  · exact dualMatrix_apply_of_iso C ((SimpleClasses.eq_dual_iff j i).1 h)
  · exact dualMatrix_apply_of_not_iso C (mt (SimpleClasses.eq_dual_iff j i).2 h)

variable [Fintype (SimpleClasses C)]

/-- Multiplying by the duality matrix on the right dualizes the column index:
`(A * E)_ij = A_{i j*}`. -/
theorem mul_dualMatrix (A : Matrix (SimpleClasses C) (SimpleClasses C) k) :
    A * dualMatrix k C = A.submatrix id SimpleClasses.dual := by
  classical
  ext i j
  simp_rw [Matrix.mul_apply, dualMatrix_apply_eq_ite, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.submatrix_apply, id]

/-- Multiplying by the duality matrix on the left dualizes the row index:
`(E * A)_ij = A_{i* j}`. -/
theorem dualMatrix_mul [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    (A : Matrix (SimpleClasses C) (SimpleClasses C) k) :
    dualMatrix k C * A = A.submatrix SimpleClasses.dual id := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_eq_single i.dual]
  · rw [dualMatrix_apply_eq_ite, SimpleClasses.dual_dual, ite_eq_left rfl, one_mul]
  · intro l _ hl
    rw [dualMatrix_apply_eq_ite, ite_eq_right (fun h ↦ hl (by rw [h, SimpleClasses.dual_dual])),
      zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end Duality

section Spherical

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategory C] [SphericalCategory C] [Linear k C] [Simple (𝟙_ C)]
  [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- In a spherical category, a simple class and its dual have the same dimension:
`d_{i*} = d_i`. -/
@[simp]
theorem simpleDim_dual (i : SimpleClasses C) : simpleDim k C i.dual = simpleDim k C i := by
  rw [(SimpleClasses.dualReprIso i).simpleDim_eq_of_iso, leftDim_rightDual, ← leftDim_eq_rightDim,
    simpleDim_def]

/-- In a braided spherical category, dualizing both indices preserves the S-matrix:
`S_{i* j*} = S_ij`. -/
@[simp]
theorem sMatrix_dual_dual [BraidedCategory C] (i j : SimpleClasses C) :
    sMatrix k C i.dual j.dual = sMatrix k C i j :=
  (SimpleClasses.dualReprIso i).sMatrix_eq_of_iso_rightDual (SimpleClasses.dualReprIso j)

variable [BraidedCategory C] [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)]

/-- In a braided spherical fusion category, the duality matrix commutes with the S-matrix:
`S_{i* j} = S_{i j*}`. -/
theorem commute_dualMatrix_sMatrix : Commute (dualMatrix k C) (sMatrix k C) := by
  ext i j
  rw [dualMatrix_mul, mul_dualMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply, id, id,
    ← sMatrix_dual_dual, SimpleClasses.dual_dual]

end Spherical

section Dimensions

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]

/-- The left dimension character takes the value `d_i` on the basis element of a simple class. -/
theorem SplitK0.leftDimChar_simpleBasis [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]
    [EssentiallySmall.{w'} C] (i : SimpleClasses C) :
    SplitK0.leftDimChar k C (SplitK0.simpleBasis C i) = simpleDim k C i := by
  rw [SplitK0.simpleBasis_apply, SplitK0.leftDimChar_of, simpleDim_def]

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClasses C)]

/-- The dimensions of the simple classes are multiplicative along the fusion rules:
`∑ b, N_{ij}^b * d_b = d_i * d_j`. -/
theorem sum_fusionCoeff_mul_simpleDim (i j : SimpleClasses C) :
    ∑ b : SimpleClasses C, (fusionCoeff k i j b : k) * simpleDim k C b =
      simpleDim k C i * simpleDim k C j := by
  have : EssentiallySmall.{max u v} C := essentiallySmall_of_small_of_locallySmall C
  have h := congrFun (SplitK0.fusionMatrix_map_mulVec_ringHom k
    (SplitK0.leftDimChar k C : SplitK0.{max u v} C →+* k) i) j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, fusionMatrix_apply,
    SplitK0.leftDimChar_simpleBasis, Pi.smul_apply, smul_eq_mul] at h
  rw [h, mul_comm]

/-- In a spherical fusion category, summing the fusion coefficients over the right tensor factor
against the dimensions also multiplies the dimensions: `∑ i, N_{ji}^b * d_i = d_j * d_b`. -/
theorem sum_fusionCoeff_mul_simpleDim_right [SphericalCategory C] (j b : SimpleClasses C) :
    ∑ i : SimpleClasses C, (fusionCoeff k j i b : k) * simpleDim k C i =
      simpleDim k C j * simpleDim k C b := by
  simp_rw [← fusionCoeff_dual_left k j b, sum_fusionCoeff_mul_simpleDim, simpleDim_dual]

omit [IsFiniteSemisimpleCategory C] in
/-- In a spherical fusion category, the global dimension, read in `k`, is the sum of the squares
of the dimensions of the simple classes: `D = ∑ i, d_i ^ 2`. -/
theorem endAlgEquivOfSimple_globalDim_eq_sum_sq_simpleDim [SphericalCategory C] :
    endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) =
      ∑ i : SimpleClasses C, simpleDim k C i ^ 2 := by
  have : EssentiallySmall.{max u v} C := essentiallySmall_of_small_of_locallySmall C
  rw [globalDim_eq_sum_leftDimChar_smul.{max u v} k, End.of_smul, End.of_id, map_smul, map_one,
    smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← SplitK0.dual_of, SplitK0.leftDimChar_dual, ← SplitK0.leftDimChar_eq_rightDimChar,
    SplitK0.leftDimChar_of, ← simpleDim_def, sq]

end Dimensions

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
        simp_rw [hS.sum_simpleDim_mul_sMatrix, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, fusionCoeff_classOf_unit, Matrix.smul_apply,
          dualMatrix_apply_eq_ite, smul_eq_mul]
        split_ifs <;> simp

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
  rw [Matrix.submatrix_apply, id, Matrix.smul_apply, Matrix.smul_apply, dualMatrix_apply_eq_ite,
    SimpleClasses.dual_dual, Matrix.one_apply]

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
  rw [show 4 = 2 + 2 from rfl, pow_add, sq,
    congrArg (sMatrix k C * sMatrix k C * ·) hS.sMatrix_mul_sMatrix, Matrix.mul_smul,
    hS.sMatrix_mul_sMatrix_mul_dualMatrix, smul_smul, sq]

end Braided

end TauCeti
