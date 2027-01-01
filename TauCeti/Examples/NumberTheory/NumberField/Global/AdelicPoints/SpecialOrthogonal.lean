/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.DetKernel.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Reductive
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.DetKernel.Reductive
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup

/-!
# Example: the class number of the special orthogonal group of a rational quadratic form

Let `d₁, …, dₙ` be nonzero rational numbers, and let `SO(d)` be the special orthogonal group over
`ℚ` of the symmetric matrix `C = diag(d₁, …, dₙ)`, which consists of the matrices `g` of determinant
`1` with `g C gᵀ = C`. Every nondegenerate quadratic form over `ℚ` has such a matrix in a suitable
basis. The group `SO(d)` is reductive. Let `a = diag(|d₁|^(-1/2), …, |dₙ|^(-1/2))`. Then
`a C aᵀ` is the diagonal matrix `s` of the signs of the `dᵢ`, so `a SO(d)(ℝ) a⁻¹` is the special
orthogonal group of `s`. This group is stable under transposition, because `s² = 1`. So reduction
theory applies, and `SO(d)(ℚ)\SO(d)(𝔸_f)/U` is finite for every open subgroup `U`. If `U` is the
stabilizer of a lattice, this is the theorem that a proper genus contains finitely many proper
classes of lattices.
-/

public section

open Matrix NumberField
open TauCeti TauCeti.AdelicPoints TauCeti.PointTopology
open TauCeti.ConstantForm

namespace TauCeti.SpecialOrthogonalExample

variable {n : ℕ} {d : Fin n → ℚ}

/-- The matrix `diag(|d₁|^(-1/2), …, |dₙ|^(-1/2))`, for nonzero `dᵢ`. -/
private noncomputable def scaling (hd : ∀ i, d i ≠ 0) : GL (Fin n) ℝ :=
  GeneralLinearGroup.diagonal fun i ↦
    Units.mk0 (√|(d i : ℝ)|)⁻¹ (inv_ne_zero (Real.sqrt_ne_zero'.2 (by simpa using hd i)))

/-- **Self-adjointness of the real points.** Let `a = diag(|d₁|^(-1/2), …, |dₙ|^(-1/2))`. Then
`a SO(d)(ℝ) a⁻¹` is stable under transposition. -/
private theorem star_mem_map_conj_scaling (hd : ∀ i, d i ≠ 0) {x : GL (Fin n) ℝ}
    (hx : x ∈ (GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal ℚ n (diagonal d)) ℝ).map
      (MulAut.conj (scaling hd)).toMonoidHom) :
    star x ∈ (GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal ℚ n (diagonal d)) ℝ).map
      (MulAut.conj (scaling hd)).toMonoidHom := by
  have hd' (i : Fin n) : (d i : ℝ) ≠ 0 := Rat.cast_ne_zero.2 (hd i)
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i ↦ (d i : ℝ)⁻¹
  have hD : IsUnit D := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ (inv_ne_zero (hd' i)).isUnit)
  have hDinv : D⁻¹ = (diagonal d).map (algebraMap ℚ ℝ) := by
    rw [diagonal_map (map_zero _)]
    exact inv_eq_left_inv (by simp [D, diagonal_mul_diagonal, hd'])
  -- In the coordinates given by `a` the form `D` becomes the diagonal matrix `s` of signs.
  let s := star (((scaling hd)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * D *
    (((scaling hd)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have hs : s * s = 1 := by
    have hsd : s = diagonal fun i ↦ |(d i : ℝ)| * (d i : ℝ)⁻¹ := by
      have ha : (((scaling hd)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
          diagonal fun i ↦ √|(d i : ℝ)| := by
        rw [scaling, ← map_inv, GeneralLinearGroup.coe_diagonal_apply]
        simp
      simp only [s, D, ha, star_eq_conjTranspose, diagonal_conjTranspose, star_trivial,
        diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i ↦ ?_)
      rw [mul_right_comm, Real.mul_self_sqrt (abs_nonneg _)]
    rw [hsd, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i ↦ ?_)
    grind [hd' i]
  have hmem (g : GL (Fin n) ℝ) :
      g ∈ GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal ℚ n (diagonal d)) ℝ ↔
        g ∈ unitaryGroupOf D ∧ (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    rw [mem_hopfIdealPointsSubgroup_detKernelHopfIdeal_iff, mem_unitaryGroupOf_iff' hD, hDinv,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hconj (g : GL (Fin n) ℝ) :
      (scaling hd)⁻¹ * g * scaling hd ∈ unitaryGroupOf D ↔ g ∈ unitaryGroupOf s :=
    (mem_unitaryGroupOf_star_inv_mul_mul_inv_iff_of_mul_eq_mul (by simp [mul_assoc])).symm
  have hdet (g : GL (Fin n) ℝ) : (((scaling hd)⁻¹ * g * scaling hd : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).det = (g : Matrix (Fin n) (Fin n) ℝ).det :=
    det_units_conj' _ _
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hmem, hconj, hdet] at hx ⊢
  refine ⟨(star_mem_unitaryGroupOf_iff_of_mul_self_eq_one hs).2 hx.1, ?_⟩
  rw [Units.coe_star, star_eq_conjTranspose, det_conjTranspose, hx.2, star_one]

/-- **Finiteness of the class number of a special orthogonal group.** Let `d₁, …, dₙ` be nonzero
rational numbers, and let `SO(d)` be the special orthogonal group of `diag(d₁, …, dₙ)`. Then
`SO(d)(ℚ)\SO(d)(𝔸_f)/U` is finite for every open subgroup `U`. -/
theorem finite_classSet (hd : ∀ i, d i ≠ 0)
    {U : Subgroup (FiniteAdelicPoints ℤ ℚ (detKernelCoordinateHopfAlgebra ℚ n (diagonal d)))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ
      (detKernelCoordinateHopfAlgebra ℚ n (diagonal d))))) : Finite (ClassSet U) := by
  have hred := reductiveCommHopfAlgProperty_finiteTypeDetKernelCoordinateHopfAlgebra (k := ℚ)
    (isSymm_diagonal d) (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i)
  have hlin := (linearlyReductiveCommHopfAlgProperty_iff ℚ _).1 hred.linearlyReductive
  rw [finiteTypeDetKernelCoordinateHopfAlgebra_obj] at hlin
  refine finite_classSet_of_isLinearlyReductive (a := scaling hd)
    (e := GeneralLinear.ClosedImmersion.ofHopfIdeal (detKernelHopfIdeal ℚ n (diagonal d))) hlin
    ?_ hU
  rw [GeneralLinear.ClosedImmersion.range_onPoints_ofHopfIdeal]
  exact fun _ ↦ star_mem_map_conj_scaling hd

end TauCeti.SpecialOrthogonalExample
