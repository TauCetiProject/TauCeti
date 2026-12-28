/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The Gram determinant and zero intensity for random linear combinations

For a linear combination of differentiable functions with random coefficients of covariance
`S`, the value and derivative at `t` have covariance matrix `Vᵀ * S * V`, where
`V = TauCeti.valueDerivMatrix φ t`. The Gram expression in the Edelman–Kostlan zero density
tests whether this pair is nondegenerate, even when `S` is singular.

The Edelman–Kostlan zero intensity `Matrix.zeroIntensity` is `√(zeroGram) / (π q(v,v))`, where
`q(v,v)` is the variance of the random function at `t`. Where `q(v,v) > 0` and the coefficient
vector is centred Gaussian with covariance `S`, it is the expected number of zeros per unit length
(`TauCeti.lintegral_encard_zeros_eq`).

## Main results

* `Matrix.IsHermitian.det_transpose_mul_mul_valueDerivMatrix` identifies the determinant
  of this block with `Matrix.zeroGram` for symmetric `S`.
* `Matrix.PosSemidef.zeroGram_nonneg` shows that the Gram expression is nonnegative for
  positive semidefinite `S`.
* `Matrix.PosSemidef.posDef_transpose_mul_mul_valueDerivMatrix_iff` characterizes positive
  definiteness of the block by strict positivity of the Gram expression for positive
  semidefinite `S`.
* `Matrix.PosDef.zeroGram_pos_iff` shows that for positive definite `S` the Gram expression is
  positive exactly when the value and derivative vectors are linearly independent, that is,
  when `TauCeti.valueDerivMatrix φ t` has injective `mulVec`.
* `Matrix.IsHermitian.zeroIntensity_mul` shows that multiplying all functions by a common
  differentiable function without zeros does not change the zero intensity.
* `Matrix.IsHermitian.zeroIntensity_eq_sqrt_deriv_normalized_div_pi` is the geometric form of the
  zero intensity: it is `1/π` times the speed of the curve `v / |v|` on the unit sphere of `q`.
* `Matrix.zeroIntensity_le` bounds the zero intensity by `π⁻¹ (q(w,w) / q(v,v))^{1/2}`, the ratio
  of the lengths in the form `q` of the derivative and value vectors, divided by `π`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*,
  Theorem 3.1 and equation (7), for the zero density.
-/

public section

noncomputable section

open Matrix
open scoped Topology

variable {ι : Type*}

namespace TauCeti

variable (φ : ι → ℝ → ℝ) (t : ℝ)

/-- The two columns are the values of the functions at `t` and their derivatives at `t`. -/
def valueDerivMatrix : Matrix ι (Fin 2) ℝ :=
  (Matrix.of ![fun i ↦ φ i t, fun i ↦ deriv (φ i) t])ᵀ

/-- Column zero contains the values and column one the derivatives. -/
@[simp] theorem col_valueDerivMatrix (j : Fin 2) :
    (valueDerivMatrix φ t).col j = ![fun i ↦ φ i t, fun i ↦ deriv (φ i) t] j := by
  rw [valueDerivMatrix, col_transpose, row_of]

/-- The entry in row `i` is the value or derivative of `φ i`, according to the column. -/
@[simp] theorem valueDerivMatrix_apply (i : ι) (j : Fin 2) :
    valueDerivMatrix φ t i j = ![fun k ↦ φ k t, fun k ↦ deriv (φ k) t] j i := by
  rw [← col_apply (valueDerivMatrix φ t), col_valueDerivMatrix]

end TauCeti

open TauCeti

namespace Matrix

variable [Fintype ι]

/-- The Gram expression `q(v,v) q(w,w) - q(v,w)²` for the value and derivative vectors
`v` and `w`, where `q(x,y) = x ⬝ᵥ S *ᵥ y`. -/
def zeroGram (S : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  let v := fun i ↦ φ i t
  let w := fun i ↦ deriv (φ i) t
  (v ⬝ᵥ S *ᵥ v) * (w ⬝ᵥ S *ᵥ w) - (v ⬝ᵥ S *ᵥ w) ^ 2

/-- The zero-count Gram expression in terms of the component functions. -/
theorem zeroGram_def (S : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (t : ℝ) :
    S.zeroGram φ t =
      ((φ · t) ⬝ᵥ S *ᵥ (φ · t)) *
        ((fun i ↦ deriv (φ i) t) ⬝ᵥ S *ᵥ (fun i ↦ deriv (φ i) t)) -
        ((φ · t) ⬝ᵥ S *ᵥ (fun i ↦ deriv (φ i) t)) ^ 2 := (rfl)

/-- The Edelman–Kostlan zero intensity `√(zeroGram S φ t) / (π q(v, v))` of
`t ↦ ∑ i, a i * φ i t`, for a centred Gaussian coefficient vector `a` with covariance `S`. Where
`q(v, v) = 0` its value is `0`. -/
def zeroIntensity (S : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (S.zeroGram φ t) / (Real.pi * ((φ · t) ⬝ᵥ S *ᵥ (φ · t)))

/-- The zero intensity in terms of the Gram expression and the variance `q(v, v)`. -/
theorem zeroIntensity_def (S : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (t : ℝ) :
    S.zeroIntensity φ t =
      Real.sqrt (S.zeroGram φ t) / (Real.pi * ((φ · t) ⬝ᵥ S *ᵥ (φ · t))) := (rfl)

variable {S : Matrix ι ι ℝ}

/-- For symmetric `S`, the Gram expression is the determinant of the value–derivative block. -/
theorem IsHermitian.det_transpose_mul_mul_valueDerivMatrix (hS : S.IsHermitian)
    (φ : ι → ℝ → ℝ) (t : ℝ) :
    ((valueDerivMatrix φ t)ᵀ * S * valueDerivMatrix φ t).det = S.zeroGram φ t := by
  rw [← conjTranspose_eq_transpose_of_trivial,
    (isHermitian_conjTranspose_mul_mul (valueDerivMatrix φ t) hS).det_fin_two]
  simp [↓conjTranspose_mul_mul_apply, zeroGram_def]

/-- The Gram expression is nonnegative for a positive semidefinite coefficient matrix. -/
theorem PosSemidef.zeroGram_nonneg (hS : S.PosSemidef) (φ : ι → ℝ → ℝ) (t : ℝ) :
    0 ≤ S.zeroGram φ t := by
  simpa [zeroGram_def, sub_nonneg, sq] using
    hS.normSq_star_dotProduct_mulVec_le (φ · t) (fun i ↦ deriv (φ i) t)

/-- The zero intensity is nonnegative for a positive semidefinite coefficient matrix. -/
theorem PosSemidef.zeroIntensity_nonneg (hS : S.PosSemidef) (φ : ι → ℝ → ℝ) (t : ℝ) :
    0 ≤ S.zeroIntensity φ t :=
  div_nonneg (Real.sqrt_nonneg _) (mul_nonneg Real.pi_pos.le (by
    simpa using hS.dotProduct_mulVec_nonneg (φ · t)))

/-- For positive semidefinite `S`, the value–derivative block is positive definite exactly
when the Gram expression is positive. -/
@[simp]
theorem PosSemidef.posDef_transpose_mul_mul_valueDerivMatrix_iff (hS : S.PosSemidef)
    (φ : ι → ℝ → ℝ) (t : ℝ) :
    ((valueDerivMatrix φ t)ᵀ * S * valueDerivMatrix φ t).PosDef ↔ 0 < S.zeroGram φ t := by
  rw [← hS.isHermitian.det_transpose_mul_mul_valueDerivMatrix,
    ← conjTranspose_eq_transpose_of_trivial]
  exact ⟨fun h ↦ h.det_pos, fun h ↦
    (hS.conjTranspose_mul_mul_same _).posDef_iff_det_ne_zero.mpr h.ne'⟩

/-- For positive definite `S`, the Gram expression is positive exactly when the value and
derivative vectors are linearly independent, that is, when the value–derivative matrix has
injective `mulVec`. -/
theorem PosDef.zeroGram_pos_iff (hS : S.PosDef) (φ : ι → ℝ → ℝ) (t : ℝ) :
    0 < S.zeroGram φ t ↔ Function.Injective (valueDerivMatrix φ t).mulVec := by
  rw [← hS.posSemidef.posDef_transpose_mul_mul_valueDerivMatrix_iff,
    ← conjTranspose_eq_transpose_of_trivial]
  exact ⟨fun h _ _ hxy ↦ h.mulVec_injective (by simp only [← mulVec_mulVec, hxy]),
    hS.conjTranspose_mul_mul_same⟩

/-- Where the Gram expression is positive, so is the variance `q(v, v)`. -/
theorem PosSemidef.dotProduct_mulVec_pos_of_zeroGram_pos (hS : S.PosSemidef) {φ : ι → ℝ → ℝ}
    {t : ℝ} (h : 0 < S.zeroGram φ t) : 0 < (φ · t) ⬝ᵥ S *ᵥ (φ · t) := by
  have hq : 0 ≤ (φ · t) ⬝ᵥ S *ᵥ (φ · t) := by simpa using hS.dotProduct_mulVec_nonneg (φ · t)
  refine hq.lt_of_ne' fun h0 ↦ ?_
  rw [zeroGram_def, h0, zero_mul, zero_sub] at h
  exact absurd h (neg_nonpos.2 (sq_nonneg _)).not_gt

/-- The Gram expression at `t` depends only on the functions near `t`. -/
theorem zeroGram_congr (S : Matrix ι ι ℝ) {φ ψ : ι → ℝ → ℝ} {t : ℝ} (h : ∀ i, φ i =ᶠ[𝓝 t] ψ i) :
    S.zeroGram φ t = S.zeroGram ψ t := by
  simp only [zeroGram_def, (h _).eq_of_nhds, (h _).deriv_eq]

/-- The zero intensity at `t` depends only on the functions near `t`. -/
theorem zeroIntensity_congr (S : Matrix ι ι ℝ) {φ ψ : ι → ℝ → ℝ} {t : ℝ}
    (h : ∀ i, φ i =ᶠ[𝓝 t] ψ i) : S.zeroIntensity φ t = S.zeroIntensity ψ t := by
  simp only [zeroIntensity_def, S.zeroGram_congr h, (h _).eq_of_nhds]

/-- Multiplying all functions by a common function `c` multiplies the Gram expression by `c⁴`: the
derivative of `c` contributes a multiple of the value vector, which the Gram determinant ignores. -/
theorem IsHermitian.zeroGram_mul (hS : S.IsHermitian) {φ : ι → ℝ → ℝ} {c : ℝ → ℝ} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hφ : ∀ i, DifferentiableAt ℝ (φ i) t) :
    S.zeroGram (fun i s ↦ c s * φ i s) t = c t ^ 4 * S.zeroGram φ t := by
  set v := (φ · t)
  set w := fun i ↦ deriv (φ i) t
  have hval : (fun i ↦ c t * φ i t) = c t • v := by
    ext i
    simp [v]
  have hder : (fun i ↦ deriv (fun s ↦ c s * φ i s) t) = deriv c t • v + c t • w := by
    ext i
    simp [v, w, deriv_fun_mul hc (hφ i)]
  have hsymm : w ⬝ᵥ S *ᵥ v = v ⬝ᵥ S *ᵥ w := hS.isSymm.dotProduct_mulVec_comm
  rw [zeroGram_def, zeroGram_def, hval, hder]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsymm]
  ring

/-- **The zero intensity is invariant under rescaling.** Multiplying all functions by a common
function `c` that does not vanish at `t` does not change the zeros of their linear combinations near
`t`, nor the zero intensity at `t`. -/
theorem IsHermitian.zeroIntensity_mul (hS : S.IsHermitian) {φ : ι → ℝ → ℝ} {c : ℝ → ℝ} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hct : c t ≠ 0) (hφ : ∀ i, DifferentiableAt ℝ (φ i) t) :
    S.zeroIntensity (fun i s ↦ c s * φ i s) t = S.zeroIntensity φ t := by
  have hval : (fun i ↦ c t * φ i t) = c t • (φ · t) := by
    ext i
    simp
  rw [zeroIntensity_def, zeroIntensity_def, hS.zeroGram_mul hc hφ, hval,
    show c t ^ 4 = (c t ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _), mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]
  field_simp

private theorem IsHermitian.hasDerivAt_dotProduct_mulVec_self (hS : S.IsHermitian)
    {φ : ι → ℝ → ℝ} {t : ℝ} (hφ : ∀ i, DifferentiableAt ℝ (φ i) t) :
    HasDerivAt (fun s ↦ (φ · s) ⬝ᵥ S *ᵥ (φ · s))
      (2 * ((φ · t) ⬝ᵥ S *ᵥ (fun i ↦ deriv (φ i) t))) t := by
  simpa using hS.isSymm.hasDerivAt_dotProduct_mulVec_self_of_entries (M := fun _ ↦ S) (M' := 0)
    (fun _ _ ↦ hasDerivAt_const t _) (hasDerivAt_pi.2 fun i ↦ (hφ i).hasDerivAt)

/-- If the variance is `1` near `t`, the value and derivative vectors at `t` are orthogonal in the
form `q`, so the zero intensity is `π⁻¹` times the length of the derivative vector. -/
private theorem IsHermitian.zeroIntensity_eq_of_eventuallyEq_one (hS : S.IsHermitian)
    {ψ : ι → ℝ → ℝ} {t : ℝ} (hψ : ∀ i, DifferentiableAt ℝ (ψ i) t)
    (h1 : (fun s ↦ (ψ · s) ⬝ᵥ S *ᵥ (ψ · s)) =ᶠ[𝓝 t] fun _ ↦ 1) :
    S.zeroIntensity ψ t =
      √((fun i ↦ deriv (ψ i) t) ⬝ᵥ S *ᵥ (fun i ↦ deriv (ψ i) t)) / Real.pi := by
  have horth : (ψ · t) ⬝ᵥ S *ᵥ (fun i ↦ deriv (ψ i) t) = 0 := by
    simpa using (hS.hasDerivAt_dotProduct_mulVec_self hψ).unique
      ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h1)
  rw [zeroIntensity_def, zeroGram_def, horth, h1.eq_of_nhds]
  simp

/-- **The zero intensity is `1/π` times the speed of the normalized curve.** Let `S` be a symmetric
matrix, `q(x, y) = x ⬝ᵥ S *ᵥ y` and `|x| = √(q(x, x))`, and let `v(s) = (φ i s)ᵢ` be the curve of
the vectors of values. Where `q(v, v)` is positive, the zero intensity is `π⁻¹ |u'|` for the curve
`u = v / |v|`, which satisfies `q(u, u) = 1`. If `S` is positive definite, `q` is an inner product,
`u` is a curve on its unit sphere and `|u'|` is the speed of `u`.

The positivity hypothesis cannot be dropped: for `S = 1` and the functions `t²` and `t³`, which both
vanish at `0`, the zero intensity at `0` is `0`. However, `u(s) = (1, s) / √(1 + s²)` for `s ≠ 0`,
and the derivative at `0` of its second component is `1`. -/
theorem IsHermitian.zeroIntensity_eq_sqrt_deriv_normalized_div_pi (hS : S.IsHermitian)
    {φ : ι → ℝ → ℝ} {t : ℝ} (hφ : ∀ i, DifferentiableAt ℝ (φ i) t)
    (hq : 0 < (φ · t) ⬝ᵥ S *ᵥ (φ · t)) :
    S.zeroIntensity φ t =
      √((fun i ↦ deriv (fun s ↦ (√((φ · s) ⬝ᵥ S *ᵥ (φ · s)))⁻¹ * φ i s) t) ⬝ᵥ
        S *ᵥ (fun i ↦ deriv (fun s ↦ (√((φ · s) ⬝ᵥ S *ᵥ (φ · s)))⁻¹ * φ i s) t)) / Real.pi := by
  have hd := (hS.hasDerivAt_dotProduct_mulVec_self hφ).differentiableAt
  have hc : DifferentiableAt ℝ (fun s ↦ (√((φ · s) ⬝ᵥ S *ᵥ (φ · s)))⁻¹) t :=
    (hd.sqrt hq.ne').inv (Real.sqrt_pos.2 hq).ne'
  rw [← hS.zeroIntensity_mul hc (inv_pos.2 (Real.sqrt_pos.2 hq)).ne' hφ]
  refine hS.zeroIntensity_eq_of_eventuallyEq_one (fun i ↦ hc.mul (hφ i)) ?_
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hq)] with s hs
  have hval (c : ℝ) : (fun i ↦ c * φ i s) = c • (φ · s) := by
    ext i
    simp
  rw [hval, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hs.le, inv_mul_cancel₀ hs.ne']

/-- The zero intensity is at most `π⁻¹ (q(w,w) / q(v,v))^{1/2}`, where `v` and `w` are the value
and derivative vectors: dropping the projection term `q(v,w)²` of the Gram expression can only
increase it. -/
theorem zeroIntensity_le (S : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (t : ℝ) :
    S.zeroIntensity φ t ≤
      √(((fun i ↦ deriv (φ i) t) ⬝ᵥ S *ᵥ (fun i ↦ deriv (φ i) t)) /
        ((φ · t) ⬝ᵥ S *ᵥ (φ · t))) / Real.pi := by
  set q := (φ · t) ⬝ᵥ S *ᵥ (φ · t)
  set r := (fun i ↦ deriv (φ i) t) ⬝ᵥ S *ᵥ (fun i ↦ deriv (φ i) t)
  have hG : S.zeroGram φ t ≤ q * r := by
    rw [zeroGram_def]
    exact sub_le_self _ (sq_nonneg _)
  rw [zeroIntensity, mul_comm Real.pi, ← div_div]
  rcases le_or_gt q 0 with hq | hq
  · exact (div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hq) Real.pi_pos.le).trans
      (by positivity)
  · gcongr
    calc √(S.zeroGram φ t) / q ≤ √(q * r) / q := by gcongr
      _ = √(r / q) := by
        rw [Real.sqrt_mul hq.le, Real.sqrt_div' _ hq.le, mul_comm, mul_div_assoc,
          Real.sqrt_div_self', mul_one_div]

end Matrix
