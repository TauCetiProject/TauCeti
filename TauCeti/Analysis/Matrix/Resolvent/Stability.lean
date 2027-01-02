/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm.Compression
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.LinearAlgebra.Matrix.SecularEquation
import TauCeti.MeasureTheory.Measure.ResolventTransform.Real
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Stability of Hermitian matrix resolvents

For `R_A(z) = (A - z • 1)⁻¹`, the resolvent identity controls changes in the matrix and
spectral parameter. For Hermitian `A` and `B` and non-real `z` and `w`,

`‖R_A(z) - R_B(w)‖ ≤ |Im z|⁻¹ ‖(B - A) + (z - w) • 1‖ |Im w|⁻¹`.

The two useful specializations bound perturbations of the matrix at fixed `z`, and changes of
the spectral parameter at fixed `A`. The bounds use the Euclidean operator norm and also cover
empty matrices; an entrywise corollary follows from the operator-norm estimate.

## Main results

* `Matrix.inv_sub_smul_one_sub_inv_sub_smul_one`: the algebraic resolvent identity.
* `Matrix.IsHermitian.inv_sub_smul_one_sub_inv_sub_smul_one`: the joint resolvent identity.
* `Matrix.IsHermitian.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_add`: a joint bound in terms
  of the sizes of the two perturbations.
* `Matrix.IsHermitian.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_matrix` and
  `Matrix.IsHermitian.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter`: fixed-parameter
  and fixed-matrix specializations.
* `Matrix.IsHermitian.norm_inv_sub_smul_one_apply_sub_inv_sub_smul_one_apply_le`: the entrywise
  joint bound.
* `Matrix.IsHermitian.norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le`: the fixed-parameter
  bound for the sesquilinear forms `v* R_A(z) w` of the resolvent.
* `Matrix.IsHermitian.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_div`: the Lipschitz bound
  `‖R_A(z) - R_A(w)‖ ≤ ‖z - w‖ / (δ δ')` for `z` and `w` at distances at least `δ` and `δ'` from
  the eigenvalues, also at real parameters.
* `Matrix.IsHermitian.norm_conjTranspose_mul_inv_mul_sub_sub_smul_le`: the error of the first-order
  expansion `Uᴴ R_A(ρ) U + (z - ρ) Uᴴ R_A(ρ)² U` of the compressed resolvent `Uᴴ R_A(z) U` at a real
  `ρ` away from the eigenvalues, as a multiple of the norm of its derivative `Uᴴ R_A(ρ)² U`.
* `Matrix.IsHermitian.norm_conjTranspose_mul_inv_mul_sub_le`: a bound for the difference
  `Uᴴ R_A(z) U - Uᴴ R_A(z₀) U` as a multiple of `‖R_A(z₀) U‖ ^ 2`.
* `Matrix.IsHermitian.norm_sub_mul_l2_opNorm_inv_sub_smul_one_mul_sq_le`: conversely, a bound for
  `‖R_A(ρ) U‖ ^ 2` at a real `ρ` by the difference of the compressed resolvents at two parameters
  near `ρ`.
* `Matrix.exists_eventually_l2_opNorm_inv_sub_smul_one_mul_le`: if compressed resolvents converge at
  parameters arbitrarily close to `z₀`, and the eigenvalues eventually stay away from `z₀`, then the
  matrices `R_A(z₀) U` are eventually bounded.
* `Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_le_nhds`: limits of the compressed
  resolvents `Uᴴ R_A(z) U` extend from parameters `z` near `z₀` to `z₀` itself, if the eigenvalues
  of the Hermitian matrices eventually stay away from `z₀`. The matrices `U` need not be bounded.
  `Matrix.tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds` is the case of a single
  column, for the scalars `uᴴ R_A(z) u`.
* `Matrix.tendsto_conjTranspose_mul_inv_sub_ofReal_smul_one_mul_of_notMem_support`: the case of a
  real point `x` and limits `m(z) • M` at the parameters `z` near `x` in the upper half-plane, where
  `m` is the resolvent transform of a finite measure whose support does not contain `x`.
* `Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul`: for Hermitian matrices whose
  eigenvalues eventually stay away from `ρ`, if the compressed resolvents `Uᴴ R_A(x) U` tend to
  `L x` at every real `x` near `ρ` and `L` is differentiable at `ρ`, then `Uᴴ R_A(ρ)² U` tends to
  the derivative of `L` at `ρ`. The matrices `U` need not be bounded. The case `L x = s x • 1` is
  `Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul_of_smul_one`.
* `Matrix.ne_zero_of_tendsto_conjTranspose_mul_inv_sub_smul_one_mul`: in this case the derivative of
  `s` at `ρ` is not `0` if `s` takes another value than `s ρ` at some real point away from the
  eigenvalues.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, §2.4.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  {A B : Matrix n n 𝕜} {z w : 𝕜}

/-- Joint stability of the resolvent under matrix and spectral-parameter perturbations. -/
theorem norm_inv_sub_smul_one_sub_inv_sub_smul_one_le
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : RCLike.im z ≠ 0) (hw : RCLike.im w ≠ 0) :
    ‖(A - z • 1)⁻¹ - (B - w • 1)⁻¹‖ ≤
      |RCLike.im z|⁻¹ * ‖(B - A) + (z - w) • 1‖ * |RCLike.im w|⁻¹ := by
  rw [hA.inv_sub_smul_one_sub_inv_sub_smul_one hB hz hw]
  calc
    ‖(A - z • 1)⁻¹ * ((B - A) + (z - w) • 1) * (B - w • 1)⁻¹‖ ≤
        ‖(A - z • 1)⁻¹‖ * ‖(B - A) + (z - w) • 1‖ * ‖(B - w • 1)⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ |RCLike.im z|⁻¹ * ‖(B - A) + (z - w) • 1‖ * |RCLike.im w|⁻¹ := by
      gcongr
      · exact hA.l2_opNorm_inv_sub_smul_one_le hz
      · exact hB.l2_opNorm_inv_sub_smul_one_le hw

/-- A joint bound in terms of the separate sizes of the two perturbations. -/
theorem norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_add
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : RCLike.im z ≠ 0) (hw : RCLike.im w ≠ 0) :
    ‖(A - z • 1)⁻¹ - (B - w • 1)⁻¹‖ ≤
      |RCLike.im z|⁻¹ * (‖B - A‖ + ‖z - w‖) * |RCLike.im w|⁻¹ := by
  have hmid : ‖(B - A) + (z - w) • (1 : Matrix n n 𝕜)‖ ≤ ‖B - A‖ + ‖z - w‖ := by
    calc
      _ ≤ ‖B - A‖ + ‖(z - w) • (1 : Matrix n n 𝕜)‖ := norm_add_le _ _
      _ = ‖B - A‖ + ‖z - w‖ * ‖(1 : Matrix n n 𝕜)‖ := by rw [norm_smul]
      _ ≤ ‖B - A‖ + ‖z - w‖ :=
        add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) Matrix.l2_opNorm_one_le) _
  exact (hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le hB hz hw).trans (by
    gcongr)

/-- The joint stability bound also holds for every resolvent entry. -/
theorem norm_inv_sub_smul_one_apply_sub_inv_sub_smul_one_apply_le
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : RCLike.im z ≠ 0) (hw : RCLike.im w ≠ 0) (i j : n) :
    ‖(A - z • 1)⁻¹ i j - (B - w • 1)⁻¹ i j‖ ≤
      |RCLike.im z|⁻¹ * (‖B - A‖ + ‖z - w‖) * |RCLike.im w|⁻¹ := by
  exact (Matrix.norm_apply_le_l2_opNorm
    ((A - z • 1)⁻¹ - (B - w • 1)⁻¹) i j).trans
      (hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_add hB hz hw)

/-- At fixed spectral parameter, the resolvent is Lipschitz in the Hermitian matrix. -/
theorem norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_matrix
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : RCLike.im z ≠ 0) :
    ‖(A - z • 1)⁻¹ - (B - z • 1)⁻¹‖ ≤
      |RCLike.im z|⁻¹ * ‖B - A‖ * |RCLike.im z|⁻¹ := by
  simpa using hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le hB hz hz

/-- At a fixed non-real parameter, the sesquilinear form `v* R_A(z) w` of the resolvent is
Lipschitz in the matrix: replacing `A` by `B` moves it by at most
`‖v‖ |Im z|⁻¹ ‖B - A‖ |Im z|⁻¹ ‖w‖`, for the Euclidean norms of `v` and `w`. -/
theorem norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : RCLike.im z ≠ 0) (v w : n → 𝕜) :
    ‖star v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ w - star v ⬝ᵥ (B - z • 1)⁻¹ *ᵥ w‖ ≤
      ‖WithLp.toLp 2 v‖ * (|RCLike.im z|⁻¹ * ‖B - A‖ * |RCLike.im z|⁻¹) *
        ‖WithLp.toLp 2 w‖ := by
  rw [← dotProduct_sub, ← sub_mulVec]
  refine (norm_star_dotProduct_mulVec_le_l2_opNorm _ v w).trans ?_
  gcongr
  exact hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_matrix hB hz

/-- The resolvent is Lipschitz in the spectral parameter away from the real axis. -/
theorem norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter
    (hA : A.IsHermitian) (hz : RCLike.im z ≠ 0) (hw : RCLike.im w ≠ 0) :
    ‖(A - z • 1)⁻¹ - (A - w • 1)⁻¹‖ ≤
      |RCLike.im z|⁻¹ * ‖z - w‖ * |RCLike.im w|⁻¹ := by
  simpa using hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_add hA hz hw

/-- **The resolvent is Lipschitz in the spectral parameter away from the spectrum.** If `z` and `w`
have distances at least `δ > 0` and `δ' > 0` from every eigenvalue of the Hermitian matrix `A`, then
`‖(A - z)⁻¹ - (A - w)⁻¹‖ ≤ ‖z - w‖ / (δ δ')`. The parameters may be real. -/
theorem norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_div (hA : A.IsHermitian) {δ δ' : ℝ}
    (hδ : 0 < δ) (hδ' : 0 < δ') (hz : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - z‖)
    (hw : ∀ j, δ' ≤ ‖(hA.eigenvalues j : 𝕜) - w‖) :
    ‖(A - z • 1)⁻¹ - (A - w • 1)⁻¹‖ ≤ ‖z - w‖ / (δ * δ') := by
  rw [Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq (iff_of_true
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_forall_le_norm_sub hδ hz))
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_forall_le_norm_sub hδ' hw))),
    norm_smul, div_eq_mul_inv, mul_inv]
  gcongr
  exact norm_mul_le_of_le (hA.l2_opNorm_inv_sub_smul_one_le_inv hδ hz)
    (hA.l2_opNorm_inv_sub_smul_one_le_inv hδ' hw)

/-- At the zero matrix, `R(i) - R(-i) = 2i I`, checking the sign convention. -/
example :
    ((0 : Matrix (Fin 1) (Fin 1) ℂ) - Complex.I • 1)⁻¹ -
      ((0 : Matrix (Fin 1) (Fin 1) ℂ) - (-Complex.I) • 1)⁻¹ =
        (2 * Complex.I) • 1 := by
  have hp : ((0 : Matrix (Fin 1) (Fin 1) ℂ) - Complex.I • 1)⁻¹ = Complex.I • 1 := by
    apply Matrix.inv_eq_right_inv
    simp [smul_smul, Complex.I_mul_I]
  have hm : ((0 : Matrix (Fin 1) (Fin 1) ℂ) - (-Complex.I) • 1)⁻¹ =
      -Complex.I • 1 := by
    apply Matrix.inv_eq_right_inv
    simp [smul_smul, Complex.I_mul_I]
  rw [hp, hm, ← sub_smul]
  congr 1
  ring

end Matrix.IsHermitian

open Matrix in
/-- **First-order expansion of a compressed resolvent.** Let `A` be a Hermitian matrix whose
eigenvalues have distance at least `δ > 0` from the real number `ρ` and at least `δ' > 0` from the
number `z`. The compressed resolvent `Uᴴ (A - z)⁻¹ U` differs from
`Uᴴ (A - ρ)⁻¹ U + (z - ρ) Uᴴ (A - ρ)⁻² U` by at most `‖z - ρ‖² / δ'` times the norm of
`Uᴴ (A - ρ)⁻² U`. -/
theorem Matrix.IsHermitian.norm_conjTranspose_mul_inv_mul_sub_sub_smul_le {𝕜 n m : Type*}
    [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (U : Matrix n m 𝕜) {δ δ' ρ : ℝ} {z : 𝕜} (hδ : 0 < δ)
    (hρ : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - (ρ : 𝕜)‖) (hδ' : 0 < δ')
    (hz : ∀ j, δ' ≤ ‖(hA.eigenvalues j : 𝕜) - z‖) :
    ‖Uᴴ * (A - z • 1)⁻¹ * U - Uᴴ * (A - (ρ : 𝕜) • 1)⁻¹ * U -
        (z - ρ) • (Uᴴ * ((A - (ρ : 𝕜) • 1)⁻¹ * (A - (ρ : 𝕜) • 1)⁻¹) * U)‖ ≤
      ‖z - ρ‖ ^ 2 * δ'⁻¹ * ‖Uᴴ * ((A - (ρ : 𝕜) • 1)⁻¹ * (A - (ρ : 𝕜) • 1)⁻¹) * U‖ := by
  have hiff := iff_of_true
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_forall_le_norm_sub hδ' hz))
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_forall_le_norm_sub hδ hρ))
  have h₁ := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq hiff
  have h₂ := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq hiff.symm
  have hR' := hA.l2_opNorm_inv_sub_smul_one_le_inv hδ' hz
  have hR : (A - (ρ : 𝕜) • 1)⁻¹ᴴ = (A - (ρ : 𝕜) • 1)⁻¹ := hA.isHermitian_inv_sub_ofReal_smul_one ρ
  rw [← neg_sub, ← neg_sub z, neg_smul, neg_inj] at h₂
  set R := (A - (ρ : 𝕜) • 1)⁻¹
  set R' := (A - z • 1)⁻¹
  set c := z - ρ
  -- With `W = R U`, the compressed square is `Wᴴ W` and the remainder is `c² • Wᴴ R' W`.
  have hS : Uᴴ * (R * R) * U = (R * U)ᴴ * (R * U) :=
    hA.conjTranspose_mul_inv_sub_smul_one_mul_self_mul U ρ
  have h : R' - R - c • (R * R) = c ^ 2 • (R * R' * R) := by
    rw [h₁, ← smul_sub, ← Matrix.sub_mul, h₂, Matrix.smul_mul, smul_smul, sq]
  have hrem : Uᴴ * R' * U - Uᴴ * R * U - c • (Uᴴ * (R * R) * U) =
      c ^ 2 • ((R * U)ᴴ * R' * (R * U)) :=
    calc
      _ = Uᴴ * (R' - R - c • (R * R)) * U := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by
        simp only [h, conjTranspose_mul, hR, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  rw [hrem, norm_smul, norm_pow, hS, l2_opNorm_conjTranspose_mul_self, mul_assoc (‖c‖ ^ 2)]
  gcongr
  exact (l2_opNorm_conjTranspose_mul_mul_le le_rfl hR' le_rfl).trans_eq (by ring)

namespace Matrix.IsHermitian

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A : Matrix n n 𝕜} (hA : A.IsHermitian) (U : Matrix n m 𝕜)

include hA

/-- **Compressed resolvents at two parameters.** For a Hermitian matrix `A` whose eigenvalues have
distance at least `δ > 0` from `z₀` and at least `δ' > 0` from `z`, the norm of the difference of
the compressed resolvents `Uᴴ (A - z)⁻¹ U` and `Uᴴ (A - z₀)⁻¹ U` is at most
`‖z - z₀‖ (1 + ‖z - z₀‖ / δ')` times the squared norm of `(A - z₀)⁻¹ U`. -/
theorem norm_conjTranspose_mul_inv_mul_sub_le {δ δ' : ℝ} {z₀ z : 𝕜} (hδ : 0 < δ)
    (hz₀ : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - z₀‖) (hδ' : 0 < δ')
    (hz : ∀ j, δ' ≤ ‖(hA.eigenvalues j : 𝕜) - z‖) :
    ‖Uᴴ * (A - z • 1)⁻¹ * U - Uᴴ * (A - z₀ • 1)⁻¹ * U‖ ≤
      ‖z - z₀‖ * (1 + ‖z - z₀‖ * δ'⁻¹) * ‖(A - z₀ • 1)⁻¹ * U‖ ^ 2 := by
  have hres := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq (iff_of_true
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_forall_le_norm_sub hδ' hz))
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_forall_le_norm_sub hδ hz₀)))
  have hR := hA.l2_opNorm_inv_sub_smul_one_le_inv hδ' hz
  have hRU := l2_opNorm_conjTranspose_mul_of_isStarNormal
    (isStarNormal_inv_sub_smul_one hA.isSelfAdjoint.isStarNormal z) U
  set R := (A - z • 1)⁻¹
  set W := (A - z₀ • 1)⁻¹ * U
  have hsub : Uᴴ * R * U - Uᴴ * (A - z₀ • 1)⁻¹ * U = (z - z₀) • ((Rᴴ * U)ᴴ * W) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hres]
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  have hU : R * U = W + (z - z₀) • (R * W) := by
    rw [← sub_eq_iff_eq_add', ← Matrix.sub_mul, hres, Matrix.smul_mul, Matrix.mul_assoc]
  have hle : ‖R * U‖ ≤ (1 + ‖z - z₀‖ * δ'⁻¹) * ‖W‖ := by
    rw [hU, add_mul, one_mul, mul_assoc]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    gcongr
    exact l2_opNorm_mul_le_of_le hR le_rfl
  rw [hsub, norm_smul, mul_assoc, sq, ← mul_assoc _ ‖W‖]
  gcongr
  refine l2_opNorm_mul_le_of_le ?_ le_rfl
  rwa [l2_opNorm_conjTranspose, hRU]

/-- **A bound from two parameters near a real point.** If the eigenvalues of `A` have distance at
least `δ > 0` from the real number `ρ`, and if `‖z - ρ‖ ≤ δ / 8` and `‖w - ρ‖ ≤ ‖z - ρ‖ / 8`, then
`‖z - ρ‖` times the squared norm of `(A - ρ)⁻¹ U` is at most twice the norm of the difference of the
compressed resolvents at `z` and `w`. -/
theorem norm_sub_mul_l2_opNorm_inv_sub_smul_one_mul_sq_le {δ ρ : ℝ} (hδ : 0 < δ)
    (hρ : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - (ρ : 𝕜)‖) {z w : 𝕜} (hz : ‖z - ρ‖ ≤ δ / 8)
    (hw : ‖w - ρ‖ ≤ ‖z - ρ‖ / 8) :
    ‖z - ρ‖ * ‖(A - (ρ : 𝕜) • 1)⁻¹ * U‖ ^ 2 ≤
      2 * ‖Uᴴ * (A - z • 1)⁻¹ * U - Uᴴ * (A - w • 1)⁻¹ * U‖ := by
  have hgap {y : 𝕜} (hy : ‖y - ρ‖ ≤ δ / 8) (j : n) : δ / 2 ≤ ‖(hA.eigenvalues j : 𝕜) - y‖ :=
    (by linarith : δ / 2 ≤ δ - δ / 8).trans (hA.sub_le_norm_eigenvalues_sub hρ hy j)
  have hquarter {y : 𝕜} (hy : ‖y - ρ‖ ≤ δ / 8) : ‖y - ρ‖ * (δ / 2)⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (half_pos hδ)]
    linarith
  have hw' : ‖w - ρ‖ ≤ δ / 8 := by linarith [norm_nonneg (z - (ρ : 𝕜))]
  have h₁ := hA.norm_conjTranspose_mul_inv_mul_sub_sub_smul_le U hδ hρ (half_pos hδ) (hgap hz)
  have h₂ := hA.norm_conjTranspose_mul_inv_mul_sub_le U hδ hρ (half_pos hδ) (hgap hw')
  have hS : ‖Uᴴ * ((A - (ρ : 𝕜) • 1)⁻¹ * (A - (ρ : 𝕜) • 1)⁻¹) * U‖ =
      ‖(A - (ρ : 𝕜) • 1)⁻¹ * U‖ ^ 2 := by
    rw [hA.conjTranspose_mul_inv_sub_smul_one_mul_self_mul, l2_opNorm_conjTranspose_mul_self, sq]
  rw [← hS] at h₂ ⊢
  set S := Uᴴ * ((A - (ρ : 𝕜) • 1)⁻¹ * (A - (ρ : 𝕜) • 1)⁻¹) * U
  set F := fun y : 𝕜 ↦ Uᴴ * (A - y • 1)⁻¹ * U
  have h₃ : ‖z - ρ‖ * ‖S‖ ≤ ‖F z - F w‖ + ‖F w - F ρ‖ + ‖F z - F ρ - (z - ρ) • S‖ := by
    have h : (z - (ρ : 𝕜)) • S = F z - F w + (F w - F ρ) - (F z - F ρ - (z - ρ) • S) := by abel
    rw [← norm_smul]
    exact (congrArg norm h).trans_le ((norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _))
  have h₄ : ‖F z - F ρ - (z - ρ) • S‖ ≤ ‖z - ρ‖ * (1 / 4) * ‖S‖ :=
    h₁.trans (by rw [sq, mul_assoc ‖z - (ρ : 𝕜)‖]; gcongr; exact hquarter hz)
  have h₅ : ‖F w - F ρ‖ ≤ ‖z - ρ‖ / 8 * (1 + 1 / 4) * ‖S‖ :=
    h₂.trans (by gcongr; exact hquarter hw')
  linarith [mul_nonneg (norm_nonneg (z - (ρ : 𝕜))) (norm_nonneg S)]

end Matrix.IsHermitian

section Extension

open Filter Matrix Topology

variable {𝕜 κ m : Type*} [RCLike 𝕜] {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)] {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian)
  {U : ∀ k, Matrix (ι k) m 𝕜} {δ : ℝ} {z₀ : 𝕜} {l' : Filter 𝕜} {M : 𝕜 → Matrix m m 𝕜}

include hH

/-- If compressed resolvents `Uᴴ (H k - z)⁻¹ U` converge at parameters `z ≠ z₀` arbitrarily close to
`z₀`, and the eigenvalues of `H k` stay away from `z₀`, then the matrices `(H k - z₀)⁻¹ U` are
eventually bounded. -/
theorem Matrix.exists_eventually_l2_opNorm_inv_sub_smul_one_mul_le [Fintype m] [DecidableEq m]
    (hδ : 0 < δ) (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - z₀‖) (hl' : l' ≤ 𝓝 z₀)
    (hM : ∀ᶠ z in l', Tendsto (fun k ↦ (U k)ᴴ * (H k - z • 1)⁻¹ * U k) l (𝓝 (M z)))
    (hne : ∃ᶠ z in l', z ≠ z₀) :
    ∃ K, ∀ᶠ k in l, ‖(H k - z₀ • 1)⁻¹ * U k‖ ≤ K := by
  -- It suffices to bound the squared norms.
  suffices h : ∃ K, ∀ᶠ k in l, ‖(H k - z₀ • 1)⁻¹ * U k‖ ^ 2 ≤ K from
    h.imp' Real.sqrt fun K hK ↦ hK.mono fun k hk ↦ Real.le_sqrt_of_sq_le hk
  have hball {r : ℝ} (hr : 0 < r) : ∀ᶠ z in l', ‖z - z₀‖ ≤ r :=
    hl' (mem_of_superset (Metric.closedBall_mem_nhds z₀ hr) fun z ↦ mem_closedBall_iff_norm.1)
  by_cases him : RCLike.im z₀ = 0
  · -- At a real `z₀`, two parameters give the bound.
    obtain ⟨ρ, rfl⟩ : ∃ ρ : ℝ, (ρ : 𝕜) = z₀ := ⟨RCLike.re z₀, RCLike.conj_eq_iff_re.1
      (RCLike.conj_eq_iff_im.2 him)⟩
    obtain ⟨z, hz, hzM, hzδ⟩ :=
      (hne.and_eventually (hM.and (hball (by positivity : 0 < δ / 8)))).exists
    have hz₀ : 0 < ‖z - ρ‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have : l'.NeBot := hne.neBot
    obtain ⟨w, hwM, hw⟩ := (hM.and (hball (by positivity : 0 < ‖z - ρ‖ / 8))).exists
    refine ⟨‖z - ρ‖⁻¹ * (2 * (‖M z - M w‖ + 1)), ?_⟩
    filter_upwards [hgap, (hzM.sub hwM).norm.eventually_le_const (lt_add_one _)] with k hk hk'
    rw [le_inv_mul_iff₀ hz₀]
    exact ((hH k).norm_sub_mul_l2_opNorm_inv_sub_smul_one_mul_sq_le (U k) hδ hk hzδ hw).trans
      (by gcongr)
  · -- At a non-real `z₀`, the Ward identity at `z₀` and one parameter give the bound.
    have him₀ : 0 < |RCLike.im z₀| := abs_pos.2 him
    obtain ⟨z, -, hzM, hzδ, hzi⟩ := (hne.and_eventually (hM.and ((hball (half_pos hδ)).and
      (hball (div_pos him₀ four_pos))))).exists
    refine ⟨(|RCLike.im z₀| / 2)⁻¹ * (‖M z‖ + 1), ?_⟩
    filter_upwards [hgap, hzM.norm.eventually_le_const (lt_add_one _)] with k hk hk'
    have hzk := (hH k).sub_le_norm_eigenvalues_sub hk hzδ
    rw [sub_half] at hzk
    have h₁ := (hH k).abs_im_mul_l2_opNorm_inv_sub_smul_one_mul_sq_le (U k) z₀
    have h₂ := (hH k).norm_conjTranspose_mul_inv_mul_sub_le (U k) hδ hk (half_pos hδ) hzk
    have h₃ : ‖z - z₀‖ * (δ / 2)⁻¹ ≤ 1 := by
      rwa [← div_eq_mul_inv, div_le_one₀ (half_pos hδ)]
    have h₄ : ‖z - z₀‖ * (1 + ‖z - z₀‖ * (δ / 2)⁻¹) ≤ |RCLike.im z₀| / 4 * (1 + 1) := by gcongr
    rw [le_inv_mul_iff₀ (half_pos him₀)]
    have h₅ := norm_sub_norm_le ((U k)ᴴ * (H k - z₀ • 1)⁻¹ * U k) ((U k)ᴴ * (H k - z • 1)⁻¹ * U k)
    rw [norm_sub_rev] at h₅
    linarith [mul_le_mul_of_nonneg_right h₄ (sq_nonneg ‖(H k - z₀ • 1)⁻¹ * U k‖)]

/-- The case of finitely many columns of
`Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_le_nhds`, where the compressed resolvents
have an operator norm. -/
private theorem tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_finite [Finite m] (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - z₀‖) [l'.NeBot] (hl' : l' ≤ 𝓝 z₀)
    {M₀ : Matrix m m 𝕜}
    (hM : ∀ᶠ z in l', Tendsto (fun k ↦ (U k)ᴴ * (H k - z • 1)⁻¹ * U k) l (𝓝 (M z)))
    (hM₀ : Tendsto M l' (𝓝 M₀)) :
    Tendsto (fun k ↦ (U k)ᴴ * (H k - z₀ • 1)⁻¹ * U k) l (𝓝 M₀) := by
  classical
  have := Fintype.ofFinite m
  by_cases hne : ∃ᶠ z in l', z ≠ z₀
  · obtain ⟨K, hK⟩ := exists_eventually_l2_opNorm_inv_sub_smul_one_mul_le hH hδ hgap hl' hM hne
    have hc : Continuous fun z : 𝕜 ↦ ‖z - z₀‖ * (1 + ‖z - z₀‖ * (δ / 2)⁻¹) * K ^ 2 := by fun_prop
    refine TauCeti.tendsto_of_eventually_dist_le (F := fun z k ↦ (U k)ᴴ * (H k - z • 1)⁻¹ * U k)
      (u := fun z ↦ ‖z - z₀‖ * (1 + ‖z - z₀‖ * (δ / 2)⁻¹) * K ^ 2) hM hM₀
      ((hc.tendsto' z₀ 0 (by simp)).mono_left hl') ?_
    have hball : ∀ᶠ z in l', ‖z - z₀‖ < δ / 2 :=
      hl' (mem_of_superset (Metric.ball_mem_nhds z₀ (half_pos hδ)) fun z ↦ mem_ball_iff_norm.1)
    filter_upwards [hball.prod_mk (hK.and hgap)] with ⟨z, k⟩ ⟨hz, hKk, hk⟩
    have hzk := (hH k).sub_le_norm_eigenvalues_sub hk hz.le
    rw [sub_half] at hzk
    rw [dist_comm, dist_eq_norm]
    exact ((hH k).norm_conjTranspose_mul_inv_mul_sub_le (U k) hδ hk (half_pos hδ) hzk).trans
      (by gcongr)
  · -- If the filter is carried by `z₀`, there is nothing to extend.
    have hz₀ : ∀ᶠ z in l', z = z₀ := by simpa using hne
    obtain ⟨_, hzM, rfl⟩ := (hM.and hz₀).exists
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hz₀.mono fun z hz ↦ by rw [hz])) hM₀ ▸ hzM

/-- **Limits of compressed resolvents extend to spectral parameters away from the spectrum.** Let
the eigenvalues of the Hermitian matrices `H k` eventually have distance at least `δ > 0` from `z₀`.
If the compressed resolvents `Uᴴ (H k - z)⁻¹ U` tend to `M z` for the spectral parameters `z` of
some nontrivial filter converging to `z₀`, and if `M` tends to `M₀` along that filter, then
`Uᴴ (H k - z₀)⁻¹ U` tends to `M₀`. The point `z₀` may be real and the filter may be carried by
non-real parameters. The matrices `U k` need not be bounded, and the limits are entrywise if they
have infinitely many columns. -/
theorem Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_le_nhds (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - z₀‖) [l'.NeBot] (hl' : l' ≤ 𝓝 z₀)
    {M₀ : Matrix m m 𝕜}
    (hM : ∀ᶠ z in l', Tendsto (fun k ↦ (U k)ᴴ * (H k - z • 1)⁻¹ * U k) l (𝓝 (M z)))
    (hM₀ : Tendsto M l' (𝓝 M₀)) :
    Tendsto (fun k ↦ (U k)ᴴ * (H k - z₀ • 1)⁻¹ * U k) l (𝓝 M₀) := by
  -- It suffices to treat two columns at a time.
  refine tendsto_iff_tendsto_apply.2 fun i j ↦ ?_
  have hsub (z : 𝕜) (k : κ) : ((U k).submatrix id ![i, j])ᴴ * (H k - z • 1)⁻¹ *
      (U k).submatrix id ![i, j] =
        ((U k)ᴴ * (H k - z • 1)⁻¹ * U k).submatrix ![i, j] ![i, j] :=
    conjTranspose_submatrix_id_mul_mul_submatrix_id _ _ _
  have hc : Continuous fun A : Matrix m m 𝕜 ↦ A.submatrix ![i, j] ![i, j] :=
    continuous_id.matrix_submatrix _ _
  have h := tendsto_iff_tendsto_apply.1 (tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_finite hH
    (U := fun k ↦ (U k).submatrix id ![i, j]) hδ hgap hl'
    (hM.mono fun z hz ↦ ((hc.tendsto _).comp hz).congr fun k ↦ (hsub z k).symm)
    ((hc.tendsto _).comp hM₀)) 0 1
  simp only [hsub] at h
  simpa using h

/-- **Limits of isotropic resolvents extend to spectral parameters away from the spectrum.** This is
the case of a single column `u k` of
`Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_le_nhds`: if the scalars
`uᴴ (H k - z)⁻¹ u` tend to `s z` for the parameters `z` of a nontrivial filter converging to `z₀`,
along which `s` tends to `s₀`, then `uᴴ (H k - z₀)⁻¹ u` tends to `s₀`. The vectors `u k` need not be
bounded. -/
theorem Matrix.tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds {u : ∀ k, ι k → 𝕜}
    (hδ : 0 < δ) (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - z₀‖) [l'.NeBot]
    (hl' : l' ≤ 𝓝 z₀) {s : 𝕜 → 𝕜} {s₀ : 𝕜}
    (hs : ∀ᶠ z in l', Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - z • 1)⁻¹ *ᵥ u k) l (𝓝 (s z)))
    (hs₀ : Tendsto s l' (𝓝 s₀)) :
    Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - z₀ • 1)⁻¹ *ᵥ u k) l (𝓝 s₀) := by
  have h := tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_le_nhds hH
    (U := fun k ↦ replicateCol Unit (u k)) hδ hgap hl' (hs.mono fun z hz ↦ by
      simpa only [conjTranspose_replicateCol_mul_mul_replicateCol] using
        hz.smul_const (1 : Matrix Unit Unit 𝕜)) (hs₀.smul_const 1)
  simpa only [conjTranspose_replicateCol_mul_mul_replicateCol, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] using tendsto_iff_tendsto_apply.1 h () ()

end Extension

open Filter Matrix MeasureTheory Topology in
/-- **Limits of compressed resolvents extend to the real axis off the support.** Let `m` be the
resolvent transform of a finite measure `μ` on the real line, let `x` be a real number off the
support of `μ`, and let the eigenvalues of the Hermitian matrices `H k` eventually have distance at
least `δ > 0` from `x`. If `Uᴴ (H k - z)⁻¹ U` tends to `m(z) • M` at every `z` near `x` in the upper
half-plane, then it tends to `m(x) • M` at `z = x`. The matrices `U k` need not be bounded. -/
theorem Matrix.tendsto_conjTranspose_mul_inv_sub_ofReal_smul_one_mul_of_notMem_support
    {κ m : Type*} {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {H : ∀ k, Matrix (ι k) (ι k) ℂ} (hH : ∀ k, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m ℂ}
    {M : Matrix m m ℂ} {μ : Measure ℝ} [IsFiniteMeasure μ] {x δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : ℂ) - (x : ℂ)‖) (hx : x ∉ μ.support)
    (hiso : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ), Tendsto (fun k ↦
      (U k)ᴴ * (H k - z • 1)⁻¹ * U k) l (𝓝 (resolventTransform μ z • M))) :
    Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : ℂ) • 1)⁻¹ * U k) l
      (𝓝 (((resolventTransform μ x : ℝ) : ℂ) • M)) := by
  have hcont : ContinuousAt (resolventTransform μ : ℂ → ℂ) (x : ℂ) := by
    refine (hasDerivAt_resolventTransform (x : ℂ) ?_).continuousAt
    rintro ⟨t, ht, htx⟩
    rw [Complex.coe_algebraMap, Complex.ofReal_inj] at htx
    exact hx (htx ▸ ht)
  have hne : (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
    simp
  rw [← Measure.resolventTransform_ofReal]
  exact tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_le_nhds hH hδ hgap
    nhdsWithin_le_nhds hiso ((hcont.tendsto.mono_left nhdsWithin_le_nhds).smul_const M)

open Filter Matrix Topology in
/-- **Compressed squares of resolvents.** Let the eigenvalues of the Hermitian matrices `H k`
eventually have distance at least `δ > 0` from the real number `ρ`, and let the compressed
resolvents `Uᴴ (H k - x)⁻¹ U` tend to `L x` at every real `x` in a neighbourhood of `ρ`. If `L` has
derivative `L'` at `ρ`, then `Uᴴ (H k - ρ)⁻² U` tends to `L'`. The matrices `U k` need not be
bounded. -/
theorem Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul {𝕜 κ m : Type*} [RCLike 𝕜]
    [Finite m] {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian)
    {U : ∀ k, Matrix (ι k) m 𝕜} {δ ρ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ : 𝕜)‖)
    {L : ℝ → Matrix m m 𝕜} {L' : Matrix m m 𝕜} (hL : ∀ᶠ x : ℝ in 𝓝 ρ,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 (L x)))
    (hL' : HasDerivAt L L' ρ) :
    Tendsto (fun k ↦ (U k)ᴴ * ((H k - (ρ : 𝕜) • 1)⁻¹ * (H k - (ρ : 𝕜) • 1)⁻¹) * U k) l (𝓝 L') := by
  classical
  have := Fintype.ofFinite m
  let := Matrix.l2OpNormedSpaceReal (m := m) (n := m) (𝕜 := 𝕜)
  set S := fun k ↦ (U k)ᴴ * ((H k - (ρ : 𝕜) • 1)⁻¹ * (H k - (ρ : 𝕜) • 1)⁻¹) * U k
  -- Compare with the difference quotients of the compressed resolvents at the steps `h ↓ 0`.
  set q := fun (h : ℝ) k ↦ h⁻¹ • ((U k)ᴴ * (H k - ((ρ + h : ℝ) : 𝕜) • 1)⁻¹ * U k -
    (U k)ᴴ * (H k - (ρ : 𝕜) • 1)⁻¹ * U k)
  have hq : ∀ᶠ h in 𝓝[>] (0 : ℝ), Tendsto (q h) l (𝓝 (h⁻¹ • (L (ρ + h) - L ρ))) := by
    filter_upwards [nhdsWithin_le_nhds
      (((continuous_const_add ρ).tendsto' 0 ρ (add_zero ρ)).eventually hL)] with h hh
    exact (hh.sub hL.self_of_nhds).const_smul _
  -- The first-order expansion at `z = ρ + h` bounds the error of the difference quotient.
  have hquot {h : ℝ} (hh : 0 < h) (hhδ : h ≤ δ / 2) {k : κ}
      (hk : ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ : 𝕜)‖) :
      ‖S k - q h k‖ ≤ h * (δ / 2)⁻¹ * ‖S k‖ := by
    have hz : ((ρ + h : ℝ) : 𝕜) - ρ = (h : 𝕜) := by rw [← RCLike.ofReal_sub, add_sub_cancel_left]
    have hnorm : ‖(h : 𝕜)‖ = h := RCLike.norm_of_nonneg hh.le
    have hgap' := (hH k).sub_le_norm_eigenvalues_sub (η := δ / 2) hk (by rwa [hz, hnorm])
    rw [sub_half] at hgap'
    have hle :=
      (hH k).norm_conjTranspose_mul_inv_mul_sub_sub_smul_le (U k) hδ hk (half_pos hδ) hgap'
    rw [hz, hnorm, ← RCLike.real_smul_eq_coe_smul h] at hle
    refine le_of_mul_le_mul_left ?_ hh
    calc
      h * ‖S k - q h k‖ = ‖h • q h k - h • S k‖ := by
        rw [norm_sub_rev, ← smul_sub, norm_smul_of_nonneg hh.le]
      _ ≤ h ^ 2 * (δ / 2)⁻¹ * ‖S k‖ := by simpa only [q, smul_inv_smul₀ hh.ne'] using hle
      _ = h * (h * (δ / 2)⁻¹ * ‖S k‖) := by ring
  -- A single step `h₀ ≤ δ / 4` bounds the compressed squares.
  obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ k in l, ‖S k‖ ≤ K := by
    obtain ⟨h₀, hqh₀, hh₀, hh₀δ⟩ :=
      (hq.and (Ioc_mem_nhdsGT (by positivity : 0 < δ / 4))).exists
    refine ⟨2 * (‖h₀⁻¹ • (L (ρ + h₀) - L ρ)‖ + 1), ?_⟩
    filter_upwards [hgap, hqh₀.norm.eventually_le_const (lt_add_one _)] with k hk hqk
    have hhalf : h₀ * (δ / 2)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (half_pos hδ)]
      linarith
    linarith [norm_sub_norm_le (S k) (q h₀ k), hquot hh₀ (by linarith) hk,
      mul_le_mul_of_nonneg_right hhalf (norm_nonneg (S k))]
  refine TauCeti.tendsto_of_eventually_dist_le (l := 𝓝[>] (0 : ℝ)) (F := q)
    (u := fun h ↦ h * (δ / 2)⁻¹ * K) hq hL'.tendsto_slope_zero_right ?_ ?_
  · have hc : Continuous fun h : ℝ ↦ h * (δ / 2)⁻¹ * K := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Set.Ioc 0 (δ / 2) := Ioc_mem_nhdsGT (half_pos hδ)
  filter_upwards [hsmall.prod_mk (hK.and hgap)] with ⟨h, k⟩ ⟨⟨hh, hhδ⟩, hSk, hk⟩
  rw [dist_eq_norm]
  refine (hquot hh hhδ hk).trans ?_
  gcongr

open Filter Matrix Topology in
/-- **Compressed squares of resolvents, isotropic case.** Let the eigenvalues of the Hermitian
matrices `H k` eventually have distance at least `δ > 0` from the real number `ρ`, and let
`Uᴴ (H k - x)⁻¹ U` tend to `s x • 1` at every real `x` in a neighbourhood of `ρ`. If `s` has
derivative `s'` at `ρ`, then `Uᴴ (H k - ρ)⁻² U` tends to `s' • 1`. -/
theorem Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul_of_smul_one
    {𝕜 κ m : Type*} [RCLike 𝕜] [Finite m] [DecidableEq m] {l : Filter κ} {ι : κ → Type*}
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] {H : ∀ k, Matrix (ι k) (ι k) 𝕜}
    (hH : ∀ k, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m 𝕜} {δ ρ s' : ℝ} {s : ℝ → ℝ} (hδ : 0 < δ)
    (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ : 𝕜)‖) (hs : ∀ᶠ x : ℝ in 𝓝 ρ,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hs' : HasDerivAt s s' ρ) :
    Tendsto (fun k ↦ (U k)ᴴ * ((H k - (ρ : 𝕜) • 1)⁻¹ * (H k - (ρ : 𝕜) • 1)⁻¹) * U k) l
      (𝓝 ((s' : 𝕜) • 1)) := by
  have := Fintype.ofFinite m
  refine tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul hH hδ hgap hs ?_
  let := Matrix.l2OpNormedSpaceReal (m := m) (n := m) (𝕜 := 𝕜)
  simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hs'.smul_const (1 : Matrix m m 𝕜)

open Filter Matrix Topology in
/-- **The derivative of an isotropic limit of compressed resolvents does not vanish.** Let the
eigenvalues of the Hermitian matrices `H k` eventually have distance at least `δ > 0` from the real
number `ρ` and at least `δ' > 0` from the real number `x`. Let `Uᴴ (H k - y)⁻¹ U` tend to `s y • 1`
for `y = x` and for every real `y` in a neighbourhood of `ρ`, and let `s` have derivative `s'` at
`ρ`. If `s x ≠ s ρ`, then `s' ≠ 0`. -/
theorem Matrix.ne_zero_of_tendsto_conjTranspose_mul_inv_sub_smul_one_mul {𝕜 κ m : Type*} [RCLike 𝕜]
    [Finite m] [Nonempty m] [DecidableEq m] {l : Filter κ} [l.NeBot] {ι : κ → Type*}
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] {H : ∀ k, Matrix (ι k) (ι k) 𝕜}
    (hH : ∀ k, (H k).IsHermitian) {U : ∀ k, Matrix (ι k) m 𝕜} {δ δ' ρ x s' : ℝ} {s : ℝ → ℝ}
    (hδ : 0 < δ) (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ : 𝕜)‖)
    (hs : ∀ᶠ y : ℝ in 𝓝 ρ,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (y : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s y : 𝕜) • 1)))
    (hs' : HasDerivAt s s' ρ) (hδ' : 0 < δ')
    (hgap' : ∀ᶠ k in l, ∀ j, δ' ≤ ‖((hH k).eigenvalues j : 𝕜) - (x : 𝕜)‖)
    (hx : Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 ((s x : 𝕜) • 1)))
    (hne : s x ≠ s ρ) : s' ≠ 0 := by
  have := Fintype.ofFinite m
  rintro rfl
  have hS := tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul_of_smul_one hH hδ hgap hs hs'
  rw [RCLike.ofReal_zero, zero_smul] at hS
  -- The difference of the compressed resolvents at `x` and `ρ` is at most a multiple of the
  -- compressed square of the resolvent at `ρ`, which tends to `0`.
  have hdiff := squeeze_zero_norm' ((hgap.and hgap').mono fun k hk ↦
    ((hH k).norm_conjTranspose_mul_inv_mul_sub_le (U k) hδ hk.1 hδ' hk.2).trans_eq (by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self,
        ← (hH k).conjTranspose_mul_inv_sub_smul_one_mul_self_mul]))
    (by simpa using hS.norm.const_mul (‖(x : 𝕜) - ρ‖ * (1 + ‖(x : 𝕜) - ρ‖ * δ'⁻¹)))
  have h₀ := tendsto_nhds_unique (hx.sub hs.self_of_nhds) hdiff
  rw [← sub_smul, smul_eq_zero_iff_left one_ne_zero, sub_eq_zero] at h₀
  exact hne (RCLike.ofReal_injective h₀)
