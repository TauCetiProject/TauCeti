/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.Character

/-!
# The square of the S-matrix and the Verlinde formula

Let `C` be a braided spherical fusion category over an algebraically closed field `k`, with
S-matrix `S = TauCeti.sMatrix k C`, dimensions `d = TauCeti.simpleDim k C`, duality matrix
`E = TauCeti.dualMatrix k C` and global dimension `D = dim C`, read in `k`. In a spherical category
`D = ∑ i, d_i ^ 2`.

Without assuming that `S` is invertible, the fusion-character identity
`S_ji * S_ai = d_i * ∑ b, N_{ja}^b * S_bi` gives `(S * S)_ja = ∑ b, N_{ja}^b * w_b`, where
`w = S *ᵥ d`, and `S_jb * w_b = d_j * d_b * w_b` for all `j` and `b`; the second identity uses
Frobenius reciprocity and `d_{j*} = d_j`. The unit coordinate of `w` is `D`.

If `S` is invertible (that is, `C` is modular), the row of `S` at `b` cannot be proportional to
its unit row unless `b` is the unit class, so `w_b = 0` for every other class `b`. Since
`N_{ja}^𝟙 = 1` exactly when `j = a*`, this gives the square identity `S ^ 2 = D • E`
(Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.14.2). Consequently `D ≠ 0`, `S⁻¹ = D⁻¹ • (E * S)`,
`S ^ 4 = D ^ 2 • 1`, and the Verlinde formula expresses the fusion coefficients through `S`:

`N_{ij}^l = D⁻¹ * ∑ a, S_ai * S_aj * S_{a l*} / d_a`

(Etingof–Gelaki–Nikshych–Ostrik, Corollary 8.14.4). Moreover `S` simultaneously diagonalizes the
fusion matrices: `S⁻¹ * N_i * S = diag (S_il / d_l)`, where row `j`, column `l` of `N_i` is
`N_{ij}^l` (Etingof–Gelaki–Nikshych–Ostrik, Corollary 8.14.5). None of these statements needs `k`
to have characteristic zero: the nonvanishing of `D` follows from the invertibility of `S`.

## Main declarations

* `TauCeti.endAlgEquivOfSimple_globalDim_eq_sum_simpleDim_sq`: `D = ∑ i, d_i ^ 2` in a spherical
  category;
* `TauCeti.sMatrix_mul_sMatrix_apply`, `TauCeti.sMatrix_mul_mulVec_simpleDim`: the pre-modular
  identities above;
* `IsUnit.sMatrix_mulVec_simpleDim`: for modular `C`, `S *ᵥ d` is `D` times the unit basis vector;
* `IsUnit.sMatrix_sq`: the square identity `S ^ 2 = D • E`;
* `IsUnit.globalDim_ne_zero_of_sMatrix`, `IsUnit.inv_sMatrix`, `IsUnit.sMatrix_pow_four`:
  `D ≠ 0`, `S⁻¹ = D⁻¹ • (E * S)` and `S ^ 4 = D ^ 2 • 1`;
* `IsUnit.fusionCoeff_eq_sum_sMatrix`, `IsUnit.finrank_hom_eq_sum_sMatrix`: the Verlinde formula;
* `IsUnit.inv_sMatrix_mul_fusionMatrix_mul_sMatrix`: simultaneous diagonalization of the fusion
  matrices.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.14,
  especially Proposition 8.14.2 and Corollaries 8.14.4 and 8.14.5
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory Matrix

universe w v u

namespace TauCeti

variable {k : Type w} [Field k] [IsAlgClosed k]

section GlobalDim

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategory C] [SphericalCategory C] [Linear k C] [MonoidalLinear k C]
  [Limits.HasKernels C] [Limits.HasBinaryBiproducts C] [Simple (𝟙_ C)]
  [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)] [Fintype (SimpleClasses C)]

/-- In a spherical category, the global dimension, read in `k`, is the sum of the squares of the
dimensions of the simple classes. -/
theorem endAlgEquivOfSimple_globalDim_eq_sum_simpleDim_sq :
    endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) = ∑ i, simpleDim k C i ^ 2 := by
  have : EssentiallySmall.{max u v} C := essentiallySmall_of_small_of_locallySmall C
  rw [globalDim_eq_sum_leftDimChar_smul k, End.of_smul, End.of_id, map_smul, map_one, smul_eq_mul,
    mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SplitK0.leftDimChar_of, SplitK0.leftDimChar_of, leftDim_rightDual, ← leftDim_eq_rightDim,
    ← simpleDim_def, sq]

end GlobalDim

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)]

section Premodular

/-- In a braided pivotal fusion category, the entries of `S * S` are
`(S * S)_ja = ∑ b, N_{ja}^b * (S *ᵥ d)_b`. -/
theorem sMatrix_mul_sMatrix_apply (j a : SimpleClasses C) :
    (sMatrix k C * sMatrix k C) j a =
      ∑ b, (fusionCoeff k j a b : k) * (sMatrix k C *ᵥ simpleDim k C) b := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sMatrix_comm i a, sMatrix_mul_sMatrix_eq_simpleDim_mul_sum_fusionCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C] in
/-- The unit coordinate of `S *ᵥ d` is the sum of the squares of the dimensions. -/
@[simp]
theorem sMatrix_mulVec_simpleDim_classOf_unit :
    (sMatrix k C *ᵥ simpleDim k C) (SimpleClasses.classOf (𝟙_ C)) = ∑ i, simpleDim k C i ^ 2 := by
  simp [Matrix.mulVec, dotProduct, sq]

variable [SphericalCategory C]

/-- In a braided spherical fusion category, `S_jb * (S *ᵥ d)_b = d_j * d_b * (S *ᵥ d)_b`: if the
coordinate `(S *ᵥ d)_b` is nonzero, then the row of `S` at `b` is `d_b` times the row of
dimensions. -/
theorem sMatrix_mul_mulVec_simpleDim (j b : SimpleClasses C) :
    sMatrix k C j b * (sMatrix k C *ᵥ simpleDim k C) b =
      simpleDim k C j * simpleDim k C b * (sMatrix k C *ᵥ simpleDim k C) b := by
  -- By Frobenius reciprocity `N_{ji}^c = N_{j* c}^i`, so the dimension character gives
  -- `∑ i, N_{ji}^c * d_i = d_{j*} * d_c = d_j * d_c`.
  have hdim (c : SimpleClasses C) :
      ∑ i, (fusionCoeff k j i c : k) * simpleDim k C i = simpleDim k C j * simpleDim k C c := by
    have h := sum_fusionCoeff_mul_sMatrix (k := k) j.dual c (SimpleClasses.classOf (𝟙_ C))
    simp only [sMatrix_classOf_unit_right, simpleDim_classOf_unit, div_one] at h
    rw [← j.dualReprIso.simpleDim_eq_of_iso_rightDual, ← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← fusionCoeff_dual_left k j.dual i c, SimpleClasses.dual_dual_of_pivotal]
  calc sMatrix k C j b * (sMatrix k C *ᵥ simpleDim k C) b
      = ∑ i, sMatrix k C j b * sMatrix k C i b * simpleDim k C i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, sMatrix_comm b, mul_assoc]
    _ = ∑ i, ∑ c, simpleDim k C b * (fusionCoeff k j i c : k) * sMatrix k C c b *
          simpleDim k C i := by
        simp only [sMatrix_mul_sMatrix_eq_simpleDim_mul_sum_fusionCoeff, Finset.mul_sum,
          Finset.sum_mul, mul_assoc]
    _ = ∑ c, simpleDim k C b * (∑ i, (fusionCoeff k j i c : k) * simpleDim k C i) *
          sMatrix k C c b := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = simpleDim k C j * simpleDim k C b * (sMatrix k C *ᵥ simpleDim k C) b := by
        simp only [hdim, Matrix.mulVec, dotProduct, Finset.mul_sum, sMatrix_comm b]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring

end Premodular

section Modular

variable [SphericalCategory C] [DecidableEq (SimpleClasses C)]

/-- If the S-matrix is invertible, then `S *ᵥ d` is the global dimension times the basis vector of
the unit class: `∑ i, S_bi * d_i = 0` for every simple class `b` other than the unit class. -/
theorem _root_.IsUnit.sMatrix_mulVec_simpleDim (hS : IsUnit (sMatrix k C)) :
    sMatrix k C *ᵥ simpleDim k C = Pi.single (SimpleClasses.classOf (𝟙_ C))
      (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C))) := by
  rw [endAlgEquivOfSimple_globalDim_eq_sum_simpleDim_sq]
  ext b
  by_cases hb : b = SimpleClasses.classOf (𝟙_ C)
  · rw [hb, Pi.single_eq_same, sMatrix_mulVec_simpleDim_classOf_unit]
  rw [Pi.single_eq_of_ne hb]
  by_contra h
  -- Otherwise the row of `S` at `b` would be `d_b` times the unit row, contradicting invertibility.
  refine hb ((Matrix.linearIndependent_rows_of_isUnit hS).eq_of_smul_apply_eq_smul_apply 1
    (simpleDim k C b) b _ one_ne_zero (funext fun j ↦ ?_))
  rw [Pi.smul_apply, Pi.smul_apply, one_smul, smul_eq_mul, row_apply, row_apply,
    sMatrix_classOf_unit, sMatrix_comm b j,
    mul_comm (simpleDim k C b)]
  exact mul_right_cancel₀ h (sMatrix_mul_mulVec_simpleDim j b)

/-- **The square identity** (Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.14.2): in a braided
spherical fusion category with invertible S-matrix, `S ^ 2 = D • E`, where `D` is the global
dimension and `E` is the duality matrix. -/
theorem _root_.IsUnit.sMatrix_sq (hS : IsUnit (sMatrix k C)) :
    sMatrix k C ^ 2 =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) • dualMatrix k C := by
  ext j a
  rw [sq, sMatrix_mul_sMatrix_apply, hS.sMatrix_mulVec_simpleDim, dualMatrix_eq_submatrix_one]
  simp [Pi.single_apply, Matrix.one_apply, mul_comm]

/-- In a braided spherical fusion category with invertible S-matrix, the global dimension is
nonzero. -/
theorem _root_.IsUnit.globalDim_ne_zero_of_sMatrix (hS : IsUnit (sMatrix k C)) :
    endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) ≠ 0 := by
  have : Nonempty (SimpleClasses C) := ⟨SimpleClasses.classOf (𝟙_ C)⟩
  intro h
  have h2 := hS.pow 2
  rw [hS.sMatrix_sq, h, zero_smul] at h2
  exact not_isUnit_zero h2

/-- **The inverse of the S-matrix**: if `S` is invertible, then `S⁻¹ = D⁻¹ • (E * S)`. -/
theorem _root_.IsUnit.inv_sMatrix (hS : IsUnit (sMatrix k C)) :
    (sMatrix k C)⁻¹ =
      (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)))⁻¹ •
        (dualMatrix k C * sMatrix k C) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_assoc, ← sq, hS.sMatrix_sq, Matrix.mul_smul,
    dualMatrix_mul_dualMatrix, smul_smul, inv_mul_cancel₀ hS.globalDim_ne_zero_of_sMatrix, one_smul]

/-- **The fourth power of the S-matrix**: if `S` is invertible, then `S ^ 4 = D ^ 2 • 1`. -/
theorem _root_.IsUnit.sMatrix_pow_four (hS : IsUnit (sMatrix k C)) :
    sMatrix k C ^ 4 =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) ^ 2 •
        (1 : Matrix (SimpleClasses C) (SimpleClasses C) k) := by
  rw [show 4 = 2 * 2 by norm_num, pow_mul, hS.sMatrix_sq, smul_pow, dualMatrix_sq]

/-- **The Verlinde formula** (Etingof–Gelaki–Nikshych–Ostrik, Corollary 8.14.4): in a braided
spherical fusion category with invertible S-matrix,
`N_{ij}^l = D⁻¹ * ∑ a, S_ai * S_aj * S_{a l*} / d_a`. -/
theorem _root_.IsUnit.fusionCoeff_eq_sum_sMatrix (hS : IsUnit (sMatrix k C))
    (i j l : SimpleClasses C) :
    (fusionCoeff k i j l : k) =
      (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)))⁻¹ *
        ∑ a, sMatrix k C a i * sMatrix k C a j * sMatrix k C a l.dual / simpleDim k C a := by
  rw [eq_inv_mul_iff_mul_eq₀ hS.globalDim_ne_zero_of_sMatrix]
  calc endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) * fusionCoeff k i j l
      = ∑ b, (fusionCoeff k i j b : k) * (sMatrix k C ^ 2) b l.dual := by
        rw [hS.sMatrix_sq, dualMatrix_eq_submatrix_one]
        simp [Matrix.one_apply, mul_comm]
    _ = ∑ a, (∑ b, (fusionCoeff k i j b : k) * sMatrix k C b a) * sMatrix k C a l.dual := by
        simp only [sq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [sum_fusionCoeff_mul_sMatrix, sMatrix_comm i a, sMatrix_comm j a]
        ring

/-- **The Verlinde formula in Hom-dimension form**: in a braided spherical fusion category with
invertible S-matrix,
`finrank k (S_l ⟶ S_i ⊗ S_j) = D⁻¹ * ∑ a, S_ai * S_aj * S_{a l*} / d_a`. -/
theorem _root_.IsUnit.finrank_hom_eq_sum_sMatrix (hS : IsUnit (sMatrix k C))
    (i j l : SimpleClasses C) :
    (Module.finrank k (l.repr ⟶ i.repr ⊗ j.repr) : k) =
      (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)))⁻¹ *
        ∑ a, sMatrix k C a i * sMatrix k C a j * sMatrix k C a l.dual / simpleDim k C a := by
  rw [← fusionCoeff_eq_finrank_hom, hS.fusionCoeff_eq_sum_sMatrix]

omit [SphericalCategory C] in
/-- **Simultaneous diagonalization of the fusion matrices** (Etingof–Gelaki–Nikshych–Ostrik,
Corollary 8.14.5): if the S-matrix is invertible, then `S⁻¹ * N_i * S = diag (S_il / d_l)`, where
row `j`, column `l` of `N_i` is `N_{ij}^l`. -/
theorem _root_.IsUnit.inv_sMatrix_mul_fusionMatrix_mul_sMatrix (hS : IsUnit (sMatrix k C))
    (i : SimpleClasses C) :
    (sMatrix k C)⁻¹ * (fusionMatrix k i).map (Nat.cast : ℕ → k) * sMatrix k C =
      Matrix.diagonal fun l ↦ sMatrix k C i l / simpleDim k C l := by
  rw [Matrix.mul_assoc, fusionMatrix_map_mul_sMatrix, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hS), Matrix.one_mul]

end Modular

end TauCeti
