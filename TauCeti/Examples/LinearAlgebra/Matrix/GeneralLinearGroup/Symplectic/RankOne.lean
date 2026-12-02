/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Algebra.Lie.Symplectic.SpecialLinear
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Unitary
import TauCeti.Algebra.Lie.SpecialLinear.Killing
import TauCeti.Algebra.Lie.Symplectic.Killing
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# `Sp(2, ℝ)`, `O(2)` and `GL(1, ℂ)` in rank one, and the Killing forms of `𝔰𝔭(2)` and `𝔰𝔭(4)`

Inside the real `2 × 2` matrices, indexed by `Fin 1 ⊕ Fin 1` with `J = [[0, -1], [1, 0]]`, three
conditions are in play: being symplectic, `Aᵀ J A = J`; being orthogonal, `A Aᵀ = 1`; and
commuting with `J`, that is, being the realification of a complex `1 × 1` matrix. Any two of them
imply the third (`Matrix.symplecticGroup_inf_orthogonalGroup`,
`Matrix.symplecticGroup_inf_centralizer_J`, `Matrix.orthogonalGroup_inf_centralizer_J`), and in rank
one each pairwise intersection is `SO(2)`, the realification of `U(1)`. This file checks that no
single condition suffices:

* `diag(1, -1)` is orthogonal, but has determinant `-1`, so is not symplectic, and does not
  commute with `J`;
* `diag(2, 1/2)` has determinant `1`, so is symplectic since `Sp(2, ℝ) = SL(2, ℝ)`
  (`Matrix.mem_symplecticGroup_iff_det_eq_one`), but is neither orthogonal nor commuting with `J`;
* the realification `2 • 1` of the complex scalar `2` commutes with `J`, but has determinant `4`,
  so is not symplectic, and is not orthogonal.

The realification of `e^(iθ)` is the rotation `[[cos θ, -sin θ], [sin θ, cos θ]]`, an element of
`SO(2)`.

On the Lie algebra side, `𝔰𝔭(2, ℝ) = 𝔰𝔩(2, ℝ)` (`LieAlgebra.Symplectic.sp_eq_sl`), and both
Killing forms are `4 trace (X Y)`, the classical Killing form of `𝔰𝔩(2)`. For `𝔰𝔭(4, ℝ) ⊆ 𝔰𝔩(4, ℝ)`
the Killing form of `𝔰𝔭(4)` is `6 trace (X Y)`, whereas the Killing form `8 trace (X Y)` of
`𝔰𝔩(4)` restricts to a different form on `𝔰𝔭(4)`: the Killing form of a Lie subalgebra need not be
the restriction of the ambient Killing form.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics 9, Springer, 1972, §1.2 and §5.1.
-/

public section

open Matrix LieAlgebra LieAlgebra.Symplectic LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.SymplecticRankOne

/-- **`diag(1, -1)` is orthogonal, but neither symplectic nor commuting with `J`.** -/
theorem mem_orthogonalGroup_and_not_mem_symplecticGroup_and_not_commute_J :
    (fromBlocks !![1] 0 0 !![-1] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈
        orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      (fromBlocks !![1] 0 0 !![-1] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉
        symplecticGroup (Fin 1) ℝ ∧
      ¬ Commute (J (Fin 1) ℝ) (fromBlocks !![1] 0 0 !![-1]) := by
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, Function.swap]
  · rw [mem_symplecticGroup_iff_det_eq_one, det_fromBlocks_zero₂₁]
    norm_num
  · have h₀₁ := congr_fun₂ h.eq (Sum.inl 0) (Sum.inr 0)
    norm_num [J, fromBlocks_multiply] at h₀₁

/-- **`diag(2, 1/2)` is symplectic, but neither orthogonal nor commuting with `J`.** -/
theorem mem_symplecticGroup_and_not_mem_orthogonalGroup_and_not_commute_J :
    (fromBlocks !![2] 0 0 !![1 / 2] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈
        symplecticGroup (Fin 1) ℝ ∧
      (fromBlocks !![2] 0 0 !![1 / 2] : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉
        orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      ¬ Commute (J (Fin 1) ℝ) (fromBlocks !![2] 0 0 !![1 / 2]) := by
  refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_symplecticGroup_iff_det_eq_one, det_fromBlocks_zero₂₁]
    norm_num
  · rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply,
      ← fromBlocks_one] at h
    have h₀₀ := congr_fun₂ h (Sum.inl 0) (Sum.inl 0)
    norm_num [vecHead, Function.swap] at h₀₀
  · have h₀₁ := congr_fun₂ h.eq (Sum.inl 0) (Sum.inr 0)
    norm_num [J, fromBlocks_multiply] at h₀₁

/-- The realification of the complex scalar `2` is `2 • 1`. -/
theorem realify_two : (2 : Matrix (Fin 1) (Fin 1) ℂ).realify = 2 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply]

/-- **The realification `2 • 1` of the complex scalar `2` commutes with `J`, but is neither
symplectic nor orthogonal.** -/
theorem commute_J_and_not_mem_symplecticGroup_and_not_mem_orthogonalGroup :
    Commute (J (Fin 1) ℝ) (2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∧
      (2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉ symplecticGroup (Fin 1) ℝ ∧
      (2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉ orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ := by
  refine ⟨realify_two ▸ commute_J_realify _, ?_, fun h ↦ ?_⟩
  · rw [mem_symplecticGroup_iff_det_eq_one, ← diagonal_ofNat, det_diagonal]
    norm_num
  · rw [mem_orthogonalGroup_iff, ← diagonal_ofNat, diagonal_transpose, diagonal_mul_diagonal,
      ← diagonal_one, diagonal_eq_diagonal_iff] at h
    norm_num at h

/-- **Each pairwise intersection of `Sp(2, ℝ)`, `O(2)` and `GL(1, ℂ)` is `SO(2)`.** -/
theorem inf_eq_specialOrthogonalGroup :
    symplecticGroup (Fin 1) ℝ ⊓ orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ =
        specialOrthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      symplecticGroup (Fin 1) ℝ ⊓ Submonoid.centralizer {J (Fin 1) ℝ} =
        specialOrthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ⊓ Submonoid.centralizer {J (Fin 1) ℝ} =
        specialOrthogonalGroup (Fin 1 ⊕ Fin 1) ℝ := by
  simp only [symplecticGroup_inf_orthogonalGroup, symplecticGroup_inf_centralizer_J,
    orthogonalGroup_inf_centralizer_J, map_realifyAlgHom_unitaryGroup_eq_specialOrthogonalGroup,
    and_self]

/-- **The realification of `e^(iθ)` is the rotation by `θ`**, `[[cos θ, -sin θ], [sin θ, cos θ]]`.
-/
theorem realify_exp_mul_I_smul_one (θ : ℝ) :
    (Complex.exp (θ * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).realify =
      fromBlocks !![Real.cos θ] !![-Real.sin θ] !![Real.sin θ] !![Real.cos θ] := by
  rw [realify_smul_one]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [J, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The rotation by `θ` lies in `SO(2)`. -/
theorem rotation_mem_specialOrthogonalGroup (θ : ℝ) :
    (fromBlocks !![Real.cos θ] !![-Real.sin θ] !![Real.sin θ] !![Real.cos θ] :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈
      specialOrthogonalGroup (Fin 1 ⊕ Fin 1) ℝ := by
  rw [← realify_exp_mul_I_smul_one, ← map_realifyAlgHom_unitaryGroup_eq_specialOrthogonalGroup]
  refine ⟨_, ?_, realifyAlgHom_apply _⟩
  rw [SetLike.mem_coe, mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  simp

/-- **The Killing form of `𝔰𝔭(2, ℝ)` is `4 trace (X Y)`**, the classical Killing form of
`𝔰𝔩(2, ℝ)`, which restricts to it along `𝔰𝔭(2, ℝ) = 𝔰𝔩(2, ℝ)`. -/
theorem killingForm_sp_fin_one_apply (X Y : sp (Fin 1) ℝ) :
    killingForm ℝ (sp (Fin 1) ℝ) X Y =
        4 * ((X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * Y).trace ∧
      killingForm ℝ (sl (Fin 1 ⊕ Fin 1) ℝ) (LieSubalgebra.inclusion sp_le_sl X)
          (LieSubalgebra.inclusion sp_le_sl Y) =
        killingForm ℝ (sp (Fin 1) ℝ) X Y := by
  refine ⟨?_, ?_⟩
  · rw [Symplectic.killingForm_apply]
    norm_num
  · exact LinearMap.congr_fun₂ (killingForm_sl_compl₁₂_inclusion_eq_iff.mpr (by simp)) X Y

/-- **The Killing form of `𝔰𝔭(4, ℝ)` is `6 trace (X Y)`, whereas the Killing form of `𝔰𝔩(4, ℝ)`
restricts to `8 trace (X Y)` on `𝔰𝔭(4, ℝ)`.** -/
theorem killingForm_sp_fin_two_apply (X Y : sp (Fin 2) ℝ) :
    killingForm ℝ (sp (Fin 2) ℝ) X Y =
        6 * ((X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) * Y).trace ∧
      killingForm ℝ (sl (Fin 2 ⊕ Fin 2) ℝ) (LieSubalgebra.inclusion sp_le_sl X)
          (LieSubalgebra.inclusion sp_le_sl Y) =
        8 * ((X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) * Y).trace := by
  refine ⟨?_, ?_⟩
  · rw [Symplectic.killingForm_apply]
    norm_num
  · rw [SpecialLinear.killingForm_apply]
    norm_num

/-- **The Killing form of `𝔰𝔭(4, ℝ)` is not the restriction of the Killing form of `𝔰𝔩(4, ℝ)`.** -/
theorem killingForm_sl_compl₁₂_inclusion_ne_killingForm_sp_fin_two :
    (killingForm ℝ (sl (Fin 2 ⊕ Fin 2) ℝ)).compl₁₂
        (LieSubalgebra.inclusion (sp_le_sl (l := Fin 2))).toLinearMap
        (LieSubalgebra.inclusion sp_le_sl).toLinearMap ≠ killingForm ℝ (sp (Fin 2) ℝ) := by
  rw [Ne, killingForm_sl_compl₁₂_inclusion_eq_iff]
  simp

end TauCeti.Examples.SymplecticRankOne
