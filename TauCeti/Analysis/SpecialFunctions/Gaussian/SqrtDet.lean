/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Gaussian.QuadraticForm

/-!
# The square root of the determinant defined by a Gaussian integral

Let `M` be a complex symmetric matrix, indexed by a finite type `ι`, whose real part is positive
definite. The set of these matrices is convex and `det M ≠ 0` on it, so `det` has exactly one
continuous square root there with the value `1` at `M = 1`. This file constructs it as the
reciprocal of a Gaussian integral,
`sqrtDet M = (∫ exp (-π x·Mx) dx)⁻¹` over `ι → ℝ`,
and evaluates the Gaussian integral with a complex linear term,
`∫ exp (-π x·Mx + 2π c·x) dx = (sqrtDet M)⁻¹ exp (π c·M⁻¹c)`.

For at most two dimensions `sqrtDet M` is the principal square root of `det M`. From three
dimensions on it is not: at `M = z • 1` it is `(√z)ⁿ`, while the principal square root of `zⁿ` can
be `-(√z)ⁿ`.

The proofs diagonalize the real and the imaginary part of `M` simultaneously
(`Matrix.PosDef.exists_simultaneous_diagonal_real`), which makes the integral a product of
one-dimensional ones. Real positive-definite matrices with a complex linear term are treated in
`TauCeti.Analysis.SpecialFunctions.Gaussian.QuadraticForm`.

## Main declarations

* `TauCeti.sqrtDet`, with `TauCeti.sqrtDet_def`: the reciprocal of the Gaussian integral.
* `TauCeti.sqrtDet_sq`: it is a square root of the determinant; `TauCeti.sqrtDet_ne_zero` and
  `TauCeti.det_ne_zero_of_isSymm_of_posDef_re`: neither vanishes.
* `TauCeti.integral_cexp_neg_pi_quadratic_add`: the Gaussian integral with a linear term.
* `TauCeti.sqrtDet_diagonal`, `TauCeti.sqrtDet_map_ofReal`, `TauCeti.sqrtDet_one`: its values at
  diagonal matrices, at real matrices, where it is the positive root, and at `1`.
* `TauCeti.continuousOn_sqrtDet`, `TauCeti.eqOn_sqrtDet_of_continuousOn`: it is continuous, and it
  is the only continuous square root of the determinant with value `1` at `1`.
* `TauCeti.sqrtDet_eq_cpow_of_card_le_two`: in at most two dimensions it is the principal root.
* `TauCeti.exists_schwartzMap_eq_cexp_neg_pi_quadratic`: `x ↦ exp (-π x·Mx)` is a Schwartz function.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Grundlehren 256,
  Springer, 1983, (3.4.1) (p. 85) and Theorem 7.6.1 (p. 206).
-/

public section

open Complex Filter Matrix MeasureTheory Set
open scoped Real Topology SchwartzMap

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The continuous square root of the determinant on the complex symmetric matrices with
positive-definite real part, normalised to be `1` at `M = 1`: the reciprocal of the Gaussian
integral `∫ exp (-π x·Mx) dx` over `ι → ℝ`. -/
noncomputable def sqrtDet (M : Matrix ι ι ℂ) : ℂ :=
  (∫ x : ι → ℝ, cexp (-π * ((fun i ↦ (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x i : ℂ)))))⁻¹

/-- `sqrtDet M` is the reciprocal of the Gaussian integral of `exp (-π x·Mx)`. -/
theorem sqrtDet_def (M : Matrix ι ι ℂ) :
    sqrtDet M =
      (∫ x : ι → ℝ, cexp (-π * ((fun i ↦ (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x i : ℂ)))))⁻¹ := (rfl)

section Diagonalization

variable [DecidableEq ι] {M : Matrix ι ι ℂ} {P : GL ι ℝ} {d : ι → ℂ}

/-- A symmetric `M` with positive-definite real part is diagonalized by a real congruence, with
diagonal entries of real part `1`. -/
private theorem exists_diagonalization (hM : M.IsSymm) (hre : (M.map re).PosDef) :
    ∃ (P : GL ι ℝ) (d : ι → ℂ), (∀ i, (d i).re = 1) ∧
      (ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ * M * ofRealHom.mapMatrix (P : Matrix ι ι ℝ) =
        diagonal d := by
  have him : (M.map im).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hM.eq]
  obtain ⟨P, l, h1, h2⟩ := hre.exists_simultaneous_diagonal_real him
  refine ⟨P, fun i ↦ 1 + I * l i, by simp, ?_⟩
  have hsplit : M = ofRealHom.mapMatrix (M.map re) + I • ofRealHom.mapMatrix (M.map im) := by
    ext i j
    simp [mul_comm I, re_add_im]
  have ht : (ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ = ofRealHom.mapMatrix (P : Matrix ι ι ℝ)ᵀ :=
    rfl
  rw [hsplit, ht, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul, h1, h2, map_one]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- The quadratic form of `M` at `x = Py`. -/
private theorem dotProduct_mulVec_mulVec
    (h : (ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ * M * ofRealHom.mapMatrix (P : Matrix ι ι ℝ) =
      diagonal d) (y : ι → ℝ) :
    (fun i ↦ ((((P : Matrix ι ι ℝ) *ᵥ y) i : ℝ) : ℂ)) ⬝ᵥ
        (M *ᵥ fun i ↦ ((((P : Matrix ι ι ℝ) *ᵥ y) i : ℝ) : ℂ)) = ∑ i, d i * (y i : ℂ) ^ 2 := by
  have hv : (fun i ↦ ((((P : Matrix ι ι ℝ) *ᵥ y) i : ℝ) : ℂ)) =
      ofRealHom.mapMatrix (P : Matrix ι ι ℝ) *ᵥ fun i ↦ (y i : ℂ) :=
    funext fun i ↦ RingHom.map_mulVec ofRealHom _ _ i
  rw [hv, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
    h, dotProduct_comm]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The Gaussian integral after the change of variables `x = Py`. -/
private theorem integral_eq_prod (hd : ∀ i, (d i).re = 1)
    (h : (ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ * M * ofRealHom.mapMatrix (P : Matrix ι ι ℝ) =
      diagonal d) (c : ι → ℂ) :
    ∫ x : ι → ℝ, cexp (-π * ((fun i ↦ (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x i : ℂ))) +
        2 * π * (c ⬝ᵥ fun i ↦ (x i : ℂ))) =
      |(P : Matrix ι ι ℝ).det| * ∏ i, ((d i)⁻¹ ^ (2⁻¹ : ℂ) *
        cexp (π * (((ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ *ᵥ c) i ^ 2 / d i))) := by
  have hP : (P : Matrix ι ι ℝ).det ≠ 0 := P.isUnit.map detMonoidHom |>.ne_zero
  have hd0 (i : ι) : d i ≠ 0 := fun h0 ↦ by simpa [h0] using hd i
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hP
  have key := integral_map (μ := volume) (φ := mulVecLin (P : Matrix ι ι ℝ))
    (f := fun x : ι → ℝ ↦ cexp (-π * ((fun i ↦ (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x i : ℂ))) +
        2 * π * (c ⬝ᵥ fun i ↦ (x i : ℂ)))) (by fun_prop) (by fun_prop)
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at key
  have hlin (y : ι → ℝ) : c ⬝ᵥ (fun i ↦ ((((P : Matrix ι ι ℝ) *ᵥ y) i : ℝ) : ℂ)) =
      ∑ i, ((ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ *ᵥ c) i * y i := by
    have hv : (fun i ↦ ((((P : Matrix ι ι ℝ) *ᵥ y) i : ℝ) : ℂ)) =
        ofRealHom.mapMatrix (P : Matrix ι ι ℝ) *ᵥ fun i ↦ (y i : ℂ) :=
      funext fun i ↦ RingHom.map_mulVec ofRealHom _ _ i
    rw [hv, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
  have hG := GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun i ↦ π * d i)
    (fun i ↦ by simp [hd i, Real.pi_pos])
    (fun i ↦ 2 * π * ((ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ *ᵥ c) i)
  have hint (y : ι → ℝ) : cexp (-π * ((fun i ↦ ((mulVecLin (P : Matrix ι ι ℝ) y i : ℝ) : ℂ)) ⬝ᵥ
      (M *ᵥ fun i ↦ ((mulVecLin (P : Matrix ι ι ℝ) y i : ℝ) : ℂ))) +
        2 * π * (c ⬝ᵥ fun i ↦ ((mulVecLin (P : Matrix ι ι ℝ) y i : ℝ) : ℂ))) =
      cexp (-∑ i, π * d i * (y i : ℂ) ^ 2 +
        ∑ i, 2 * π * ((ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ *ᵥ c) i * y i) := by
    simp only [mulVecLin_apply]
    rw [dotProduct_mulVec_mulVec h, hlin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [neg_mul, mul_assoc]
  simp only [hint] at key
  rw [hG] at key
  have habs : |(P : Matrix ι ι ℝ).det| ≠ 0 := abs_ne_zero.mpr hP
  rw [← inv_smul_smul₀ habs (∫ x : ι → ℝ, _), smul_comm, key, real_smul]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have := hd0 i
  congr 2
  · field_simp
  · norm_num
  · field_simp
    ring

/-- `sqrtDet` in terms of a diagonalization. -/
private theorem sqrtDet_eq (hd : ∀ i, (d i).re = 1)
    (h : (ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ * M * ofRealHom.mapMatrix (P : Matrix ι ι ℝ) =
      diagonal d) :
    sqrtDet M = (|(P : Matrix ι ι ℝ).det| * ∏ i, (d i)⁻¹ ^ (2⁻¹ : ℂ))⁻¹ := by
  simpa [sqrtDet_def] using congrArg (·⁻¹) (integral_eq_prod hd h 0)

/-- The quadratic form of `M⁻¹` in terms of a diagonalization of `M`. -/
private theorem dotProduct_inv_mulVec (hd : ∀ i, (d i).re = 1)
    (h : (ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ * M * ofRealHom.mapMatrix (P : Matrix ι ι ℝ) =
      diagonal d) (c : ι → ℂ) :
    c ⬝ᵥ (M⁻¹ *ᵥ c) = ∑ i, ((ofRealHom.mapMatrix (P : Matrix ι ι ℝ))ᵀ *ᵥ c) i ^ 2 / d i := by
  have hd0 (i : ι) : d i ≠ 0 := fun h0 ↦ by simpa [h0] using hd i
  set Q := ofRealHom.mapMatrix (P : Matrix ι ι ℝ)
  have hR : (ofRealHom.mapMatrix ((P⁻¹ : GL ι ℝ) : Matrix ι ι ℝ))ᵀ * Qᵀ = 1 := by
    rw [← transpose_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
      transpose_one]
  have hinv : M⁻¹ = Q * diagonal (fun i ↦ (d i)⁻¹) * Qᵀ := by
    refine inv_eq_right_inv ?_
    rw [← Matrix.one_mul (M * _), ← hR, Matrix.mul_assoc _ Qᵀ, ← Matrix.mul_assoc Qᵀ,
      ← Matrix.mul_assoc (Qᵀ * M), ← Matrix.mul_assoc (Qᵀ * M), h, diagonal_mul_diagonal]
    simp [hd0]
  rw [hinv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_diagonal]
  ring

end Diagonalization

/-- `sqrtDet M` is a square root of `det M`, for `M` symmetric with positive-definite real part. -/
theorem sqrtDet_sq [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsSymm) (hre : (M.map re).PosDef) :
    sqrtDet M ^ 2 = M.det := by
  obtain ⟨P, d, hd, h⟩ := exists_diagonalization hM hre
  have hP : (P : Matrix ι ι ℝ).det ≠ 0 := P.isUnit.map detMonoidHom |>.ne_zero
  have hdet := congrArg det h
  rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, det_diagonal, ofRealHom_eq_coe] at hdet
  have hP' : ((P : Matrix ι ι ℝ).det : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP
  have hsq (z : ℂ) : (z ^ (2⁻¹ : ℂ)) ^ 2 = z := cpow_ofNat_inv_pow z 2
  rw [sqrtDet_eq hd h, inv_pow, mul_pow, ← ofReal_pow, sq_abs, ← Finset.prod_pow]
  simp only [hsq]
  rw [Finset.prod_inv_distrib, ← hdet, ofReal_pow]
  field_simp

/-- A complex symmetric matrix with positive-definite real part is nonsingular. Symmetry is needed:
`!![1, I; -I, 1]` has real part `1` and determinant `0`. -/
theorem det_ne_zero_of_isSymm_of_posDef_re [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsSymm)
    (hre : (M.map re).PosDef) : M.det ≠ 0 := by
  obtain ⟨P, d, hd, h⟩ := exists_diagonalization hM hre
  have hdet := congrArg det h
  rw [det_mul, det_mul, det_diagonal] at hdet
  intro h0
  rw [h0, mul_zero, zero_mul] at hdet
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hdet.symm
  simpa [hi] using hd i

/-- The symmetric part `N` of a matrix `M` with positive quadratic form of `Re M` has the same
quadratic form and positive-definite real part. -/
private theorem exists_isSymm_forall_dotProduct_mulVec_eq {M : Matrix ι ι ℂ}
    (hM : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M.map re *ᵥ x)) :
    ∃ N : Matrix ι ι ℂ, N.IsSymm ∧ (N.map re).PosDef ∧
      ∀ v : ι → ℂ, v ⬝ᵥ (N *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
  have hq (v : ι → ℂ) : v ⬝ᵥ (((2⁻¹ : ℝ) • (M + Mᵀ)) *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
    rw [smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec,
      real_smul]
    push_cast
    ring
  have hsymm : ((2⁻¹ : ℝ) • (M + Mᵀ)).IsSymm := (isSymm_add_transpose_self M).smul _
  refine ⟨_, hsymm, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_, hq⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hsymm.eq]
  · have hre (N : Matrix ι ι ℂ) :
        x ⬝ᵥ (N.map re *ᵥ x) = ((fun i ↦ (x i : ℂ)) ⬝ᵥ (N *ᵥ fun i ↦ (x i : ℂ))).re := by
      simp [dotProduct, mulVec]
    rw [star_trivial, hre, hq, ← hre]
    exact hM x hx

/-- `sqrtDet M ≠ 0` if the quadratic form of `Re M` is positive on nonzero real vectors. -/
theorem sqrtDet_ne_zero {M : Matrix ι ι ℂ}
    (hM : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M.map re *ᵥ x)) : sqrtDet M ≠ 0 := by
  classical
  obtain ⟨N, hN, hre, hq⟩ := exists_isSymm_forall_dotProduct_mulVec_eq hM
  have hMN : sqrtDet M = sqrtDet N := by simp only [sqrtDet_def, hq]
  refine hMN ▸ fun h ↦ det_ne_zero_of_isSymm_of_posDef_re hN hre ?_
  rw [← sqrtDet_sq hN hre, h, zero_pow two_ne_zero]

/-- **Gaussian integral of a complex quadratic form with a linear term.** For `M` symmetric with
positive-definite real part and `c : ι → ℂ`,
`∫ exp (-π x·Mx + 2π c·x) dx = (sqrtDet M)⁻¹ exp (π c·M⁻¹c)` over `ι → ℝ`, without complex
conjugation in `c·M⁻¹c`. -/
theorem integral_cexp_neg_pi_quadratic_add [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsSymm)
    (hre : (M.map re).PosDef) (c : ι → ℂ) :
    ∫ x : ι → ℝ, cexp (-π * ((fun i ↦ (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x i : ℂ))) +
        2 * π * (c ⬝ᵥ fun i ↦ (x i : ℂ))) =
      (sqrtDet M)⁻¹ * cexp (π * (c ⬝ᵥ (M⁻¹ *ᵥ c))) := by
  obtain ⟨P, d, hd, h⟩ := exists_diagonalization hM hre
  rw [integral_eq_prod hd h, sqrtDet_eq hd h, dotProduct_inv_mulVec hd h, inv_inv,
    Finset.prod_mul_distrib, Finset.mul_sum, Complex.exp_sum, mul_assoc]

/-- At a diagonal matrix with entries of positive real part, `sqrtDet` is the product of the
principal square roots of the entries. -/
theorem sqrtDet_diagonal [DecidableEq ι] {d : ι → ℂ} (hd : ∀ i, 0 < (d i).re) :
    sqrtDet (diagonal d) = ∏ i, d i ^ (2⁻¹ : ℂ) := by
  have hG := GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun i ↦ π * d i)
    (fun i ↦ by simp [hd i, Real.pi_pos]) 0
  have hint (x : ι → ℝ) : -∑ i, π * d i * (x i : ℂ) ^ 2 + ∑ i, (0 : ι → ℂ) i * x i =
      -π * ((fun i ↦ (x i : ℂ)) ⬝ᵥ (diagonal d *ᵥ fun i ↦ (x i : ℂ))) := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, dotProduct,
      mulVec_diagonal, neg_mul, Finset.mul_sum, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by ring)
  simp only [hint] at hG
  rw [sqrtDet_def, hG, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdi : d i ≠ 0 := fun h0 ↦ by simpa [h0] using hd i
  have harg : arg (d i) ≠ π := fun h0 ↦ by
    have := (arg_eq_pi_iff.mp h0).1
    linarith [hd i]
  rw [show (π : ℂ) / (π * d i) = (d i)⁻¹ by field_simp, one_div, inv_cpow _ _ harg]
  simp

/-- At a real positive-definite matrix `A`, `sqrtDet` is the positive square root of `det A`. -/
theorem sqrtDet_map_ofReal [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    sqrtDet (A.map ((↑) : ℝ → ℂ)) = (√A.det : ℝ) := by
  have hq (x : ι → ℝ) : cexp (-π * ((fun i ↦ (x i : ℂ)) ⬝ᵥ
      (A.map ((↑) : ℝ → ℂ) *ᵥ fun i ↦ (x i : ℂ)))) =
      (Real.exp (-(π * (x ⬝ᵥ (A *ᵥ x)))) : ℝ) := by
    push_cast [dotProduct, mulVec, map_apply]
    rw [neg_mul]
  have hs : sqrtDet (A.map ((↑) : ℝ → ℂ)) =
      ((∫ x : ι → ℝ, Real.exp (-(π * (x ⬝ᵥ (A *ᵥ x)))))⁻¹ : ℝ) := by
    rw [sqrtDet_def, ofReal_inv, ← integral_complex_ofReal]
    simp only [hq]
  have hsymm : (A.map ((↑) : ℝ → ℂ)).IsSymm := by
    have := hA.1
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [IsSymm, ← transpose_map, this]
  have hsq := sqrtDet_sq hsymm (by simpa [Matrix.map_map, Function.comp_def] using hA)
  have hdet : (A.map ((↑) : ℝ → ℂ)).det = (A.det : ℂ) := (ofRealHom.map_det A).symm
  rw [hs, hdet, ← ofReal_pow, ofReal_inj] at hsq
  rw [hs, ofReal_inj, ← hsq, Real.sqrt_sq (inv_nonneg.mpr (integral_nonneg fun _ ↦
    (Real.exp_pos _).le))]

/-- The normalisation `sqrtDet 1 = 1`. -/
@[simp]
theorem sqrtDet_one [DecidableEq ι] : sqrtDet (1 : Matrix ι ι ℂ) = 1 := by
  simpa using sqrtDet_map_ofReal (ι := ι) PosDef.one

/-- `sqrtDet` is continuous on the matrices `M` such that the quadratic form of `Re M` is positive
on nonzero real vectors. -/
theorem continuousOn_sqrtDet :
    ContinuousOn (sqrtDet (ι := ι))
      {M | ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M.map re *ᵥ x)} := by
  classical
  intro M₀ hM₀
  refine ContinuousWithinAt.inv₀ ?_ fun h ↦ sqrtDet_ne_zero hM₀ (by
    rw [sqrtDet_def, h, _root_.inv_zero])
  have : FirstCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℂ))
  obtain ⟨t, ht, hev⟩ := exists_pos_eventually_re_add_smul_pos (𝕜 := ℝ) (l := 𝓝 M₀)
    (G := fun M ↦ M.map re) (D := fun _ ↦ -1)
    ((continuous_id.matrix_map continuous_re).tendsto M₀) tendsto_const_nhds
    fun x hx ↦ by simpa using hM₀ x hx
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ Real.exp (-(π * t * ∑ i, x i ^ 2))) (.of_forall fun M ↦ by fun_prop) ?_ ?_
    (ae_of_all _ fun x ↦ ?_)
  · refine (hev.filter_mono nhdsWithin_le_nhds).mono fun M hMt ↦ ae_of_all _ fun x ↦ ?_
    have hre : ((fun i ↦ (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x i : ℂ))).re = x ⬝ᵥ (M.map re *ᵥ x) := by
      simp [dotProduct, mulVec, Finset.mul_sum]
    rw [norm_exp, Real.exp_le_exp, neg_mul, neg_re, re_ofReal_mul, hre, neg_le_neg_iff, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have h := hMt x hx
      simp only [star_trivial, RCLike.re_to_real, neg_mulVec, one_mulVec, dotProduct_neg,
        mul_neg] at h
      have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
      rw [hxx] at h
      linarith
  · have h := (GaussianFourier.integrable_cexp_neg_sum_mul_add (ι := ι)
      (b := fun _ ↦ ((π * t : ℝ) : ℂ)) (fun _ ↦ by simpa using by positivity) 0).norm
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp [norm_exp, ← ofReal_pow, Finset.mul_sum]
  · refine Continuous.continuousWithinAt ?_
    fun_prop

/-- **Uniqueness of the branch.** On the symmetric matrices with positive-definite real part,
`sqrtDet` is the only continuous square root of the determinant with the value `1` at `1`. -/
theorem eqOn_sqrtDet_of_continuousOn [DecidableEq ι] {s : Matrix ι ι ℂ → ℂ}
    (hs : ContinuousOn s {M | M.IsSymm ∧ (M.map re).PosDef})
    (hsq : ∀ M : Matrix ι ι ℂ, M.IsSymm → (M.map re).PosDef → s M ^ 2 = M.det) (h1 : s 1 = 1) :
    EqOn s sqrtDet {M | M.IsSymm ∧ (M.map re).PosDef} := by
  have hconv : Convex ℝ {M : Matrix ι ι ℂ | M.IsSymm ∧ (M.map re).PosDef} := by
    refine convex_iff_forall_pos.mpr fun M hM N hN a b ha hb _ ↦ ⟨?_, ?_⟩
    · exact (hM.1.smul a).add (hN.1.smul b)
    · have hmap : (a • M + b • N).map re = a • M.map re + b • N.map re := by
        ext i j
        simp
      rw [hmap]
      exact (hM.2.smul ha).add (hN.2.smul hb)
  have hpos {M : Matrix ι ι ℂ} (hM : (M.map re).PosDef) (x : ι → ℝ) (hx : x ≠ 0) :
      0 < x ⬝ᵥ (M.map re *ᵥ x) := by simpa using hM.dotProduct_mulVec_pos hx
  refine hconv.isPreconnected.eq_of_sq_eq hs
    (continuousOn_sqrtDet.mono fun M hM ↦ hpos hM.2) (fun M hM ↦ ?_)
    (fun hM ↦ sqrtDet_ne_zero (hpos hM.2)) (y := 1) ⟨isSymm_one, ?_⟩ (by simp [h1])
  · simp only [Pi.pow_apply]
    rw [hsq M hM.1 hM.2, sqrtDet_sq hM.1 hM.2]
  · simpa using PosDef.one (n := ι) (R := ℝ)

/-- A product of at most two complex numbers of argument in `(-π/4, π/4)` has positive real part. -/
private theorem re_prod_pos_of_card_le_two (hι : Fintype.card ι ≤ 2) {w : ι → ℂ}
    (hw : ∀ i, |(w i).im| < (w i).re) : 0 < (∏ i, w i).re := by
  rw [← (Fintype.equivFin ι).symm.prod_comp]
  have hw' (j) := hw ((Fintype.equivFin ι).symm j)
  generalize (Fintype.equivFin ι).symm = e at hw' ⊢
  generalize Fintype.card ι = n at *
  interval_cases n
  · simp
  · simpa using (abs_nonneg _).trans_lt (hw' 0)
  · rw [Fin.prod_univ_two, mul_re]
    have h0 := hw' 0
    have h1 := hw' 1
    have := mul_lt_mul'' h0 h1 (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul] at this
    linarith [le_abs_self ((w (e 0)).im * (w (e 1)).im)]

/-- In at most two dimensions `sqrtDet M` is the principal square root of `det M`. This fails in
three dimensions. -/
theorem sqrtDet_eq_cpow_of_card_le_two [DecidableEq ι] (hι : Fintype.card ι ≤ 2)
    {M : Matrix ι ι ℂ} (hM : M.IsSymm) (hre : (M.map re).PosDef) :
    sqrtDet M = M.det ^ (2⁻¹ : ℂ) := by
  obtain ⟨P, d, hd, h⟩ := exists_diagonalization hM hre
  have hP : (P : Matrix ι ι ℝ).det ≠ 0 := P.isUnit.map detMonoidHom |>.ne_zero
  have hw (i : ι) : |((d i)⁻¹ ^ (2⁻¹ : ℂ)).im| < ((d i)⁻¹ ^ (2⁻¹ : ℂ)).re := by
    have hpos : 0 < ((d i)⁻¹).re := by
      rw [inv_re, hd i]
      exact one_div_pos.mpr (normSq_pos.mpr fun h0 ↦ by simpa [h0] using hd i)
    have hsq := congrArg re (cpow_ofNat_inv_pow (d i)⁻¹ 2)
    rw [sq, mul_re] at hsq
    refine abs_lt_of_sq_lt_sq (by linarith) ?_
    rw [cpow_inv_two_re]
    positivity
  have hpos : 0 < (sqrtDet M).re := by
    rw [sqrtDet_eq hd h, inv_re, re_ofReal_mul]
    have := mul_pos (abs_pos.mpr hP) (re_prod_pos_of_card_le_two hι hw)
    refine div_pos this (normSq_pos.mpr fun h0 ↦ this.ne' ?_)
    rw [← re_ofReal_mul, h0, zero_re]
  rw [← sqrtDet_sq hM hre]
  exact (sq_cpow_two_inv hpos).symm

/-- If the quadratic form of `Re M` is positive on nonzero real vectors, then
`x ↦ exp (-π x·Mx)` is a Schwartz function. -/
theorem exists_schwartzMap_eq_cexp_neg_pi_quadratic {M : Matrix ι ι ℂ}
    (hM : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M.map re *ᵥ x)) :
    ∃ g : 𝓢(EuclideanSpace ℝ ι, ℂ), ∀ x, g x =
      cexp (-π * ((fun i ↦ (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x i : ℂ)))) := by
  classical
  obtain ⟨N, hN, hre, hMN⟩ := exists_isSymm_forall_dotProduct_mulVec_eq hM
  simp only [← hMN]
  obtain ⟨P, d, hd, h⟩ := exists_diagonalization hN hre
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := (EuclideanSpace.equiv ι ℝ).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (ι → ℝ)
      (GeneralLinearGroup.toLin P⁻¹)).toContinuousLinearEquiv
  have he (x : EuclideanSpace ℝ ι) : (P : Matrix ι ι ℝ) *ᵥ e x = x := by
    have : e x = ((P⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) *ᵥ x := rfl
    rw [this, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have hb (i : ι) : 0 < (π * d i).re := by simp [hd i, Real.pi_pos]
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
    (SchwartzMap.piProd fun i ↦ SchwartzMap.gaussian (hb i)), fun x ↦ ?_⟩
  have hq := dotProduct_mulVec_mulVec h (e x)
  rw [he x] at hq
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.piProd_apply, hq]
  simp only [SchwartzMap.gaussian_apply]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, ← ofReal_pow, sq_abs, ofReal_pow]
  ring

end TauCeti
