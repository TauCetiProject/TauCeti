/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.StandardSubspace.Data
public import TauCeti.Analysis.Matrix.RowMajor.Frobenius

/-!
# Modular data for a nontracial state on two by two matrices

Take the density matrix `h = diag(2/3, 1/3)`. Right multiplication by its positive square root
embeds the Hermitian matrices as a standard real subspace of the Hilbert–Schmidt space. We
identify its modular conjugation with matrix adjoint and compute its modular group on the
upper off-diagonal matrix unit.

The sum of the real projections onto the subspace and its multiple by `i` has eigenvalues
`2/3` and `4/3` on the upper and lower off-diagonal units respectively. The phase on the
upper unit is `2^(it)`. Reversing the order of the two imaginary powers would give `2^(-it)`.

The bounded projection convention follows Rieffel and van Daele, *A bounded operator approach
to Tomita–Takesaki theory*, §§2–3.
-/

open Complex ClosedSubmodule EuclideanSpace
open scoped Matrix ComplexConjugate InnerProductSpace Real

namespace TauCeti.Modular.MatrixTwo

noncomputable section

/-- The Hilbert–Schmidt space in matrix-entry coordinates. -/
public abbrev H := EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- The density matrix with unequal diagonal weights. -/
public def density : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2 / 3, 1 / 3]

private def columnScale : Fin 2 → ℂ := ![(Real.sqrt (2 / 3) : ℂ), Real.sqrt (1 / 3)]

/-- The positive square root of the chosen density. -/
public def sqrtDensity : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal columnScale

/-- The diagonal state has weights `2/3` and `1/3`. -/
public theorem density_def : density = Matrix.diagonal ![2 / 3, 1 / 3] := (rfl)

/-- The entries of the positive diagonal square root. -/
public theorem sqrtDensity_def :
    sqrtDensity = Matrix.diagonal ![(Real.sqrt (2 / 3) : ℂ), Real.sqrt (1 / 3)] := (rfl)

/-- The chosen square root squares to the density. -/
@[simp] public theorem sqrtDensity_mul_self : sqrtDensity * sqrtDensity = density := by
  rw [sqrtDensity_def, Matrix.diagonal_mul_diagonal', density_def]
  congr 1
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← ofReal_mul] <;>
    rw [Real.mul_self_sqrt (by norm_num)] <;> norm_num

-- A vector in the weighted real subspace is determined by two real diagonal entries
-- and one complex upper entry. The lower entry is its conjugate scaled by √2.
private def weightedReal : Submodule ℝ H where
  carrier := {x | (x (0, 0)).im = 0 ∧ (x (1, 1)).im = 0 ∧
    x (1, 0) = (Real.sqrt 2 : ℂ) * conj (x (0, 1))}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx₀, hx₁, hx⟩ ⟨hy₀, hy₁, hy⟩
    simp [hx₀, hx₁, hx, hy₀, hy₁, hy, mul_add]
  smul_mem' := by
    rintro r x ⟨hx₀, hx₁, hx⟩
    simp [hx₀, hx₁, hx, real_smul, mul_left_comm]

private def K : ClosedSubmodule ℝ H :=
  ⟨weightedReal, weightedReal.isClosed_of_finiteDimensional⟩

private theorem mem_K {x : H} : x ∈ K ↔
    (x (0, 0)).im = 0 ∧ (x (1, 1)).im = 0 ∧ x (1, 0) = (Real.sqrt 2 : ℂ) * conj (x (0, 1)) :=
  Iff.rfl

private def offProjection (x : H) : ℂ :=
  (x (0, 1) + (Real.sqrt 2 : ℂ) * conj (x (1, 0))) / 3

private def project (x : H) : H :=
  toMatrix.symm !![(x (0, 0)).re, offProjection x;
    (Real.sqrt 2 : ℂ) * conj (offProjection x), (x (1, 1)).re]

private theorem inner_coordinates (x y : H) : inner ℂ x y =
    conj (x (0, 0)) * y (0, 0) + conj (x (0, 1)) * y (0, 1) +
      (conj (x (1, 0)) * y (1, 0) + conj (x (1, 1)) * y (1, 1)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_prod_type, Fin.sum_univ_two]

-- The normal equation for the upper entry is `3u = x₀₁ + √2 conj(x₁₀)`.
private theorem starProjection_eq_project (x : H) : K.toSubmodule.starProjection x = project x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · apply mem_K.mpr
    simp [project]
  · intro y hy
    obtain ⟨hy₀, hy₁, hy⟩ := mem_K.mp hy
    rw [inner_real_eq_re_inner, inner_coordinates]
    simp [project, hy, hy₀, hy₁]
    simp only [offProjection, div_re, div_im, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
      ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero,
      show (3 : ℂ).re = 3 by norm_num, show (3 : ℂ).im = 0 by norm_num,
      show normSq (3 : ℂ) = 9 by norm_num]
    have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination
      ((x (0, 1)).re + √2 * (x (1, 0)).re) * (y (0, 1)).re / (-3) * h +
      ((x (0, 1)).im - √2 * (x (1, 0)).im) * (y (0, 1)).im / (-3) * h

private theorem columnScale_ne_zero (j : Fin 2) : columnScale j ≠ 0 := by
  fin_cases j <;> simp [columnScale]

@[simp] private theorem conj_columnScale (j : Fin 2) : conj (columnScale j) = columnScale j := by
  fin_cases j <;> simp [columnScale]

private theorem columnScale_zero : columnScale 0 = (Real.sqrt 2 : ℂ) * columnScale 1 := by
  simp [columnScale, div_eq_mul_inv]

private theorem mul_sqrtDensity_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * sqrtDensity) i j = A i j * columnScale j := by
  rw [sqrtDensity, Matrix.mul_diagonal]

private theorem mem_K_iff (x : H) : x ∈ K ↔ ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
    A.IsHermitian ∧ toMatrix x = A * sqrtDensity := by
  constructor
  · intro hx
    obtain ⟨hx₀, hx₁, hx⟩ := mem_K.mp hx
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => x (i, j) / columnScale j
    have hab : Aᴴ 1 0 = A 1 0 := by
      simp only [Matrix.conjTranspose_apply, Complex.star_def, A, Matrix.of_apply]
      rw [map_div₀, conj_columnScale, hx, columnScale_zero]
      have ha : (Real.sqrt 2 : ℂ) ≠ 0 := by positivity
      field_simp [ha, columnScale_ne_zero]
    refine ⟨A, Matrix.IsHermitian.ext (fun i j => ?_), Matrix.ext (fun i j => ?_)⟩
    · fin_cases i <;> fin_cases j
      · simp [A, conj_eq_iff_im.mpr hx₀]
      · simpa using (congrArg conj hab).symm
      · exact hab
      · simp [A, conj_eq_iff_im.mpr hx₁]
    · simp [A, mul_sqrtDensity_apply, div_mul_cancel₀ _ (columnScale_ne_zero _)]
  · rintro ⟨A, hA, hX⟩
    have h (i j) : x (i, j) = A i j * columnScale j := by
      rw [← toMatrix_apply, hX, mul_sqrtDensity_apply]
    have hs (i j) : conj (A j i) = A i j := hA.apply i j
    apply mem_K.mpr
    refine ⟨conj_eq_iff_im.mp ?_, conj_eq_iff_im.mp ?_, ?_⟩
    · rw [h, map_mul, conj_columnScale, hs]
    · rw [h, map_mul, conj_columnScale, hs]
    · rw [h, h, map_mul, conj_columnScale, hs, columnScale_zero]
      ring

private theorem projectionSum_coordinates (x : H) :
    K.projectionSum x =
      toMatrix.symm !![x (0, 0), (2 / 3 : ℂ) * x (0, 1); (4 / 3 : ℂ) * x (1, 0), x (1, 1)] := by
  rw [ClosedSubmodule.projectionSum_apply, K.starProjection_mulI_apply,
    starProjection_eq_project, starProjection_eq_project]
  apply PiLp.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · apply Complex.ext <;> simp [project]
  · simp [project, offProjection, map_mul, map_div₀]
    ring_nf
    rw [I_sq]
    ring
  · have ha : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]
    simp [project, offProjection, map_mul, map_div₀]
    ring_nf
    rw [I_sq, ha, map_ofNat]
    ring
  · apply Complex.ext <;> simp [project]

-- The square of the projection difference is `R(2 - R)` for the projection sum `R`.
-- Its diagonal weights are 1 and both off-diagonal weights are 8/9.
private theorem injective_projectionSub : Function.Injective K.projectionSub := by
  intro x y h
  have h₂ := congrArg K.projectionSub h
  rw [K.projectionSub_projectionSub_apply, K.projectionSub_projectionSub_apply] at h₂
  apply PiLp.ext
  rintro ⟨i, j⟩
  have hij := congrArg (fun z : H => z (i, j)) h₂
  fin_cases i <;> fin_cases j <;>
    simp [-ClosedSubmodule.projectionSum_apply, projectionSum_coordinates,
      ContinuousLinearMap.ofNat_apply, two_smul] at hij ⊢ <;> grind

/-- The weighted Hermitian subspace is standard. -/
public def standard : StandardSubspace H := by
  have h := K.injective_starProjection_sub_starProjection_mulI_iff.mp (by
    have he : ⇑(K.toSubmodule.starProjection - K.mulI.toSubmodule.starProjection) =
        K.projectionSub := funext fun x => (K.projectionSub_apply x).symm
    rw [he]
    exact injective_projectionSub)
  exact ⟨K, h.1, h.2⟩

private theorem standard_toClosedSubmodule : standard.toClosedSubmodule = K := (rfl)

/-- This standard subspace consists of Hermitian matrices times the square root of the density. -/
public theorem mem_standard_iff (x : H) : x ∈ standard.toClosedSubmodule ↔
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsHermitian ∧ toMatrix x = A * sqrtDensity :=
  mem_K_iff x

private theorem matrixAdjoint_mem_symplComp (x : H) :
    x ∈ K ↔ matrixAdjoint x ∈ K.symplComp := by
  -- Orthogonality to iK is detected by projecting onto iK.
  rw [ClosedSubmodule.symplComp, ← K.mulI.mem_orthogonal_toSubmodule_iff,
    ← K.mulI.toSubmodule.starProjection_apply_eq_zero_iff]
  rw [K.starProjection_mulI_apply,
    starProjection_eq_project, neg_eq_zero, smul_eq_zero_iff_right I_ne_zero, mem_K]
  have h₀ : project (I • matrixAdjoint x) (0, 0) = (x (0, 0)).im := by
    simp [project]
  have h₁ : project (I • matrixAdjoint x) (1, 1) = (x (1, 1)).im := by
    simp [project]
  have ho : offProjection (I • matrixAdjoint x) =
      I * (conj (x (1, 0)) - (Real.sqrt 2 : ℂ) * x (0, 1)) / 3 := by
    simp [offProjection, map_mul]
    ring
  constructor
  · rintro ⟨hx₀, hx₁, hx⟩
    have he : offProjection (I • matrixAdjoint x) = 0 := by
      rw [ho, hx]
      simp [map_mul]
    apply PiLp.ext
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · simpa [hx₀] using h₀
    · simpa [project] using he
    · simp [project, he]
    · simpa [hx₁] using h₁
  · intro hx
    have he : offProjection (I • matrixAdjoint x) = 0 := by
      simpa [project] using congrArg (fun v : H => v (0, 1)) hx
    rw [ho, div_eq_zero_iff, mul_eq_zero] at he
    have h := sub_eq_zero.mp ((he.resolve_right (by norm_num)).resolve_left I_ne_zero)
    refine ⟨?_, ?_, ?_⟩
    · simpa [hx] using h₀.symm
    · simpa [hx] using h₁.symm
    · simpa [map_mul] using congrArg conj h

private theorem inner_matrixAdjoint_nonneg {x : H} (hx : x ∈ K) :
    0 ≤ (inner ℂ x (matrixAdjoint x)).re := by
  obtain ⟨hx₀, hx₁, hx⟩ := mem_K.mp hx
  rw [inner_coordinates]
  simp only [matrixAdjoint_apply, hx, add_re, mul_re, mul_im, conj_re, conj_im, ofReal_re,
    ofReal_im, zero_mul, sub_zero, hx₀, hx₁, neg_zero, mul_zero]
  nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg (x (0, 1)).re),
    mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg (x (0, 1)).im),
    sq_nonneg (x (0, 0)).re, sq_nonneg (x (1, 1)).re]

/-- The canonical modular conjugation is matrix adjoint in Hilbert–Schmidt coordinates. -/
@[simp] public theorem modularConjugation_eq_matrixAdjoint :
    standard.modularConjugation = matrixAdjoint :=
  (standard.eq_modularConjugation_iff.mpr
    ⟨matrixAdjoint_matrixAdjoint, matrixAdjoint_mem_symplComp,
      fun _ hy => inner_matrixAdjoint_nonneg hy⟩).symm

/-- The upper off-diagonal matrix unit has projection sum eigenvalue (2/3). -/
@[simp↓] public theorem projectionSum_single_01 :
    standard.toClosedSubmodule.projectionSum (single (0, 1) 1) = (2 / 3 : ℂ) • single (0, 1) 1 := by
  rw [standard_toClosedSubmodule, projectionSum_coordinates]
  apply PiLp.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp

/-- The lower off-diagonal matrix unit has projection sum eigenvalue (4/3). -/
@[simp↓] public theorem projectionSum_single_10 :
    standard.toClosedSubmodule.projectionSum (single (1, 0) 1) = (4 / 3 : ℂ) • single (1, 0) 1 := by
  rw [standard_toClosedSubmodule, projectionSum_coordinates]
  apply PiLp.ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp

/-- The upper off-diagonal matrix unit acquires the phase (2^{it}). -/
@[simp] public theorem modularGroup_single_01 (t : ℝ) :
    standard.modularGroup t (single (0, 1) 1) =
      (2 : ℂ) ^ ((t : ℂ) * Complex.I) • single (0, 1) 1 := by
  have h : standard.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart
      (single (0, 1) 1) = (1 / 3 : ℂ) • single (0, 1) 1 := by
    rw [ClosedSubmodule.complexLinearPart_starProjection_apply,
      ← ClosedSubmodule.projectionSum_apply, projectionSum_single_01, ← Complex.coe_smul, smul_smul]
    norm_num
  rw [standard.hasBorelPhase_modularGroup.apply_of_apply_eq_smul h t,
    show (1 - (1 / 3 : ℂ)) / (1 / 3) = 2 by norm_num, Complex.norm_ofNat]
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), ofReal_mul,
    ofReal_log (by norm_num : (0 : ℝ) ≤ 2), ofReal_ofNat]
  congr 2
  ring

end

end TauCeti.Modular.MatrixTwo
