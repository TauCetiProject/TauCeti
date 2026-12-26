/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.CStarAlgebra.Matrix.Schatten
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Normed.Module.RademacherSum.Signs

/-!
# Matrices with the Schatten `p`-norm

For a finite index type `n` and `1 ≤ p ≤ ∞`, `TauCeti.SchattenMatrix n p` is the space of
`n × n` complex matrices with the Schatten `p`-norm `‖x‖_p = (∑ᵢ σᵢ(x)ᵖ)^(1/p)`, the `ℓᵖ` norm
of the singular values (the operator norm when `p = ∞`). This is the noncommutative `Lᵖ` space
of the matrix algebra with its unnormalized trace. The norm is
`TauCeti.UnitarilyInvariantSeminorm.schatten` applied to `Matrix.toEuclideanLin x`, and the
matrices are identified with `SchattenMatrix n p` by the linear equivalence
`TauCeti.SchattenMatrix.ofMatrix`, so that the same matrix can be measured in several Schatten
norms at once, as the complex interpolation of the Schatten classes requires.

Besides the unitary invariance `‖U x V‖_p = ‖x‖_p`, this file computes the norm of a diagonal
matrix, `‖diag(a)‖_p = ‖a‖_{ℓᵖ}`, and proves the pinching inequality
`‖(xᵢᵢ)ᵢ‖_{ℓᵖ} ≤ ‖x‖_p`: the diagonal part of `x` is the average of the conjugates `D x D` over
the diagonal sign matrices `D`, each of which has the norm of `x`. With the singular value
decomposition `x = U diag(σ) V`, these say that `a ↦ U diag(a) V` embeds `ℓᵖ` isometrically into
`SchattenMatrix n p`, with the contraction `y ↦ ((U⋆ y V⋆)ᵢᵢ)ᵢ` as a left inverse, for every `p`
simultaneously.

## Main declarations

* `TauCeti.SchattenMatrix`: the `n × n` complex matrices with the Schatten `p`-norm, a
  finite-dimensional complex Banach space.
* `TauCeti.SchattenMatrix.norm_ofMatrix`: `‖x‖_p` is the Schatten seminorm of
  `Matrix.toEuclideanLin x`, and `TauCeti.SchattenMatrix.norm_ofMatrix_of_ne_top` writes it as
  `(∑ᵢ σᵢ(x)ᵖ)^(1/p)` for finite `p`.
* `TauCeti.SchattenMatrix.norm_ofMatrix_unitary_mul`,
  `TauCeti.SchattenMatrix.norm_ofMatrix_mul_unitary`: unitary invariance.
* `TauCeti.SchattenMatrix.norm_ofMatrix_diagonal`: `‖diag(a)‖_p = ‖a‖_{ℓᵖ}`.
* `TauCeti.SchattenMatrix.norm_toLp_diag_le`: the pinching inequality `‖(xᵢᵢ)ᵢ‖_{ℓᵖ} ≤ ‖x‖_p`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2
  (unitarily invariant norms) and Problem II.5.5 (pinching).
* B. Simon, *Trace Ideals and Their Applications*, second edition, Mathematical Surveys and
  Monographs 120, American Mathematical Society, 2005, Chapter 2.
-/

public section

noncomputable section

open Matrix
open scoped ENNReal

namespace TauCeti

/-- The `n × n` complex matrices, to be normed by the Schatten `p`-norm
`‖x‖_p = (∑ᵢ σᵢ(x)ᵖ)^(1/p)` (the operator norm when `p = ∞`). Matrices enter through the linear
equivalence `TauCeti.SchattenMatrix.ofMatrix`. -/
def SchattenMatrix (n : Type*) (_p : ℝ≥0∞) : Type _ := Matrix n n ℂ

variable (n : Type*) (p : ℝ≥0∞)

namespace SchattenMatrix

instance : AddCommGroup (SchattenMatrix n p) := inferInstanceAs (AddCommGroup (Matrix n n ℂ))

instance : Module ℂ (SchattenMatrix n p) := inferInstanceAs (Module ℂ (Matrix n n ℂ))

/-- The identification of the `n × n` complex matrices with `SchattenMatrix n p`. -/
def ofMatrix : Matrix n n ℂ ≃ₗ[ℂ] SchattenMatrix n p := LinearEquiv.refl ℂ (Matrix n n ℂ)

variable {n p}

instance [Finite n] : FiniteDimensional ℂ (SchattenMatrix n p) :=
  inferInstanceAs (FiniteDimensional ℂ (Matrix n n ℂ))

variable [Fintype n] [DecidableEq n] [Fact (1 ≤ p)]

instance : NormedAddCommGroup (SchattenMatrix n p) := AddGroupNorm.toNormedAddCommGroup
  { toFun x := UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n) p
      (toEuclideanLin ((ofMatrix n p).symm x))
    map_zero' := by simp
    add_le' x y := by
      rw [map_add, map_add]
      exact map_add_le_add _ _ _
    neg' x := by rw [map_neg, map_neg, map_neg_eq_map]
    eq_zero_of_map_eq_zero' x h := by
      simpa using (UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff p).mp h }

/-- **The Schatten `p`-norm** of `x` is the Schatten seminorm of the operator `x` on
`EuclideanSpace ℂ n`. -/
theorem norm_ofMatrix (x : Matrix n n ℂ) :
    ‖ofMatrix n p x‖ = UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ n)
      (EuclideanSpace ℂ n) p (toEuclideanLin x) :=
  (rfl)

instance : NormedSpace ℂ (SchattenMatrix n p) where
  norm_smul_le c x := by
    obtain ⟨x, rfl⟩ := (ofMatrix n p).surjective x
    rw [← map_smul, norm_ofMatrix, norm_ofMatrix, map_smul, map_smul_eq_mul]

instance : CompleteSpace (SchattenMatrix n p) := FiniteDimensional.completeSpace ℂ _

/-- For finite `p`, `‖x‖_p = (∑ᵢ σᵢ(x)ᵖ)^(1/p)`, where `σᵢ(x)` are the singular values of `x`. -/
theorem norm_ofMatrix_of_ne_top (hp : p ≠ ∞) (x : Matrix n n ℂ) :
    ‖ofMatrix n p x‖ =
      ((toEuclideanLin x).singularValues.sum fun _ s ↦ s ^ p.toReal) ^ (1 / p.toReal) := by
  rw [norm_ofMatrix, UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp]

/-- `‖x‖_∞` is the operator norm of `x` on `EuclideanSpace ℂ n`. -/
theorem norm_ofMatrix_top (x : Matrix n n ℂ) :
    ‖ofMatrix n ∞ x‖ = ‖LinearMap.toContinuousLinearMap (toEuclideanLin x)‖ := by
  rw [norm_ofMatrix, UnitarilyInvariantSeminorm.schatten_top,
    UnitarilyInvariantSeminorm.opNorm_apply]

/-- For finite `p`, the Schatten norm is the Schatten gauge `TauCeti.matrixLpGauge` of the
corresponding C⋆-matrix. -/
theorem norm_ofMatrix_eq_matrixLpGauge (q : NNReal) [Fact (1 ≤ (q : ℝ≥0∞))]
    (x : CStarMatrix n n ℂ) :
    ‖ofMatrix n q (CStarMatrix.ofMatrix.symm x)‖ = matrixLpGauge q x := by
  rw [matrixLpGauge_eq_schatten, CStarMatrix.coe_toEuclideanCLM_eq_toEuclideanLin, norm_ofMatrix]

open scoped ComplexOrder in
/-- The Schatten `∞`-norm is the C⋆-norm of the corresponding C⋆-matrix. -/
theorem norm_ofMatrix_top_eq_norm (x : CStarMatrix n n ℂ) :
    ‖ofMatrix n ∞ (CStarMatrix.ofMatrix.symm x)‖ = ‖x‖ := by
  rw [norm_ofMatrix_top, ← CStarMatrix.norm_toEuclideanCLM]
  congr 1
  exact ContinuousLinearMap.coe_injective
    (by rw [LinearMap.coe_toContinuousLinearMap, CStarMatrix.coe_toEuclideanCLM_eq_toEuclideanLin])

/-! ### Unitary invariance -/

/-- The Schatten norm of a matrix depends only on its singular values. -/
theorem norm_ofMatrix_eq_of_singularValues_eq {x y : Matrix n n ℂ}
    (h : (toEuclideanLin x).singularValues = (toEuclideanLin y).singularValues) :
    ‖ofMatrix n p x‖ = ‖ofMatrix n p y‖ := by
  rw [norm_ofMatrix, norm_ofMatrix, UnitarilyInvariantSeminorm.schatten_apply,
    UnitarilyInvariantSeminorm.schatten_apply, h]

/-- **Unitary invariance of the Schatten norm**, on the left: `‖U x‖_p = ‖x‖_p`. -/
@[simp]
theorem norm_ofMatrix_unitary_mul (U : unitaryGroup n ℂ) (x : Matrix n n ℂ) :
    ‖ofMatrix n p ((U : Matrix n n ℂ) * x)‖ = ‖ofMatrix n p x‖ :=
  norm_ofMatrix_eq_of_singularValues_eq (singularValues_toEuclideanLin_unitary_mul x U)

/-- **Unitary invariance of the Schatten norm**, on the right: `‖x V‖_p = ‖x‖_p`. -/
@[simp]
theorem norm_ofMatrix_mul_unitary (x : Matrix n n ℂ) (V : unitaryGroup n ℂ) :
    ‖ofMatrix n p (x * (V : Matrix n n ℂ))‖ = ‖ofMatrix n p x‖ :=
  norm_ofMatrix_eq_of_singularValues_eq (singularValues_toEuclideanLin_mul_unitary x V)

/-! ### Diagonal matrices and the pinching inequality -/

/-- The `ℓᵖ` norm of a family of complex numbers is that of the family of their absolute
values. -/
private theorem norm_toLp_norm {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    ‖WithLp.toLp p (fun i ↦ ‖a i‖)‖ = ‖WithLp.toLp p a‖ := by
  rcases p.dichotomy with rfl | hp
  · simp [PiLp.norm_eq_ciSup]
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    simp [PiLp.norm_eq_sum hp0]

/-- **The Schatten norm of a diagonal matrix** is the `ℓᵖ` norm of its diagonal:
`‖diag(a)‖_p = ‖a‖_{ℓᵖ}`. -/
@[simp]
theorem norm_ofMatrix_diagonal (a : n → ℂ) :
    ‖ofMatrix n p (diagonal a)‖ = ‖WithLp.toLp p a‖ := by
  -- List the indices by decreasing absolute value of the entries; the singular values of the
  -- diagonal matrix are then the absolute values of the entries in this order.
  have hm : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let π : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ≃ n :=
    (finCongr hm).trans ((Tuple.sortDesc fun k ↦ ‖a (e k)‖).trans e)
  have hanti : Antitone fun k ↦ ‖a (π k)‖ := fun k l hkl ↦
    Tuple.antitone_sortDesc (fun k ↦ ‖a (e k)‖) (by simpa using hkl)
  have hσ (k : Fin (Module.finrank ℂ (EuclideanSpace ℂ n))) :
      (toEuclideanLin (diagonal a)).singularValues k = ‖a (π k)‖ := by
    rw [toEuclideanLin_eq_toLin_orthonormal, singularValues_toLin_diagonal _ a π hanti k]
  rw [norm_ofMatrix, UnitarilyInvariantSeminorm.schatten_apply]
  simp_rw [hσ]
  rw [norm_toLp_norm (fun k ↦ a (π k)),
    ← (LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ π).norm_map]
  congr 1
  ext i
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- The diagonal sign matrix of a sign vector `ε`. -/
private def signDiagonal (ε : n → ℤˣ) : Matrix n n ℂ := diagonal fun i ↦ ((ε i : ℤ) : ℂ)

private theorem signDiagonal_mem_unitaryGroup (ε : n → ℤˣ) :
    signDiagonal ε ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, signDiagonal, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  convert diagonal_one with i
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

/-- Averaging the conjugates `D x D` over the diagonal sign matrices `D` keeps exactly the
diagonal of `x`. -/
private theorem sum_signDiagonal_mul_mul_signDiagonal (x : Matrix n n ℂ) :
    ∑ ε : n → ℤˣ, signDiagonal ε * x * signDiagonal ε =
      (Fintype.card (n → ℤˣ) : ℂ) • diagonal fun i ↦ x i i := by
  ext i j
  have h := sum_units_smul_units_smul i j (x i j)
  simp only [Units.smul_def, zsmul_eq_mul] at h
  simp only [signDiagonal, Matrix.sum_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    diagonal_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun ε _ ↦ (by ring :
    ((ε i : ℤ) : ℂ) * x i j * ((ε j : ℤ) : ℂ) = ((ε i : ℤ) : ℂ) * (((ε j : ℤ) : ℂ) * x i j)), h]
  split_ifs with hij
  · subst hij
    simp [nsmul_eq_mul]
  · simp

/-- **The pinching inequality.** The diagonal of a matrix has `ℓᵖ` norm at most the Schatten
`p`-norm of the matrix: `‖(xᵢᵢ)ᵢ‖_{ℓᵖ} ≤ ‖x‖_p`. -/
theorem norm_toLp_diag_le (x : Matrix n n ℂ) :
    ‖WithLp.toLp p (fun i ↦ x i i)‖ ≤ ‖ofMatrix n p x‖ := by
  rw [← norm_ofMatrix_diagonal]
  have hcard : (0 : ℝ) < Fintype.card (n → ℤˣ) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hcard
  calc (Fintype.card (n → ℤˣ) : ℝ) * ‖ofMatrix n p (diagonal fun i ↦ x i i)‖
      = ‖ofMatrix n p (∑ ε : n → ℤˣ, signDiagonal ε * x * signDiagonal ε)‖ := by
        rw [sum_signDiagonal_mul_mul_signDiagonal, map_smul, norm_smul, Complex.norm_natCast]
    _ ≤ ∑ ε : n → ℤˣ, ‖ofMatrix n p (signDiagonal ε * x * signDiagonal ε)‖ := by
        rw [map_sum]
        exact norm_sum_le _ _
    _ = (Fintype.card (n → ℤˣ) : ℝ) * ‖ofMatrix n p x‖ := by
        rw [Finset.sum_congr rfl fun ε _ ↦
          (norm_ofMatrix_mul_unitary _ ⟨_, signDiagonal_mem_unitaryGroup ε⟩).trans
            (norm_ofMatrix_unitary_mul ⟨_, signDiagonal_mem_unitaryGroup ε⟩ x)]
        simp

end SchattenMatrix

end TauCeti
