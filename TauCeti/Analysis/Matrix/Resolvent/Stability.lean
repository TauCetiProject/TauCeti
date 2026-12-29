/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm.Compression
import TauCeti.LinearAlgebra.Matrix.SecularEquation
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
* `Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul`: for Hermitian matrices whose
  eigenvalues eventually stay away from `ρ` and bounded `U`, if the compressed resolvents
  `Uᴴ R_A(x) U` tend to `L x` at every real `x` near `ρ` and `L` is differentiable at `ρ`, then
  `Uᴴ R_A(ρ)² U` tends to the derivative of `L` at `ρ`.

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

open Filter Matrix Topology in
/-- **Compressed squares of resolvents.** Let the eigenvalues of the Hermitian matrices `H k`
eventually have distance at least `δ > 0` from the real number `ρ`, let the norms of `U k` be
bounded, and let the compressed resolvents `Uᴴ (H k - x)⁻¹ U` tend to `L x` at every real `x` in a
neighbourhood of `ρ`. If `L` has derivative `L'` at `ρ`, then `Uᴴ (H k - ρ)⁻² U` tends to `L'`. -/
theorem Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_self_mul {𝕜 κ m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian)
    {U : ∀ k, Matrix (ι k) m 𝕜} {D δ ρ : ℝ} (hU : ∀ᶠ k in l, ‖U k‖ ≤ D)
    (hδ : 0 < δ) (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ : 𝕜)‖)
    {L : ℝ → Matrix m m 𝕜} {L' : Matrix m m 𝕜} (hL : ∀ᶠ x : ℝ in 𝓝 ρ,
      Tendsto (fun k ↦ (U k)ᴴ * (H k - (x : 𝕜) • 1)⁻¹ * U k) l (𝓝 (L x)))
    (hL' : HasDerivAt L L' ρ) :
    Tendsto (fun k ↦ (U k)ᴴ * ((H k - (ρ : 𝕜) • 1)⁻¹ * (H k - (ρ : 𝕜) • 1)⁻¹) * U k) l (𝓝 L') := by
  let := Matrix.l2OpNormedSpaceReal (m := m) (n := m) (𝕜 := 𝕜)
  -- Compare with the difference quotients of the compressed resolvents at the steps `h ↓ 0`.
  refine TauCeti.tendsto_of_eventually_dist_le (l := 𝓝[>] (0 : ℝ))
    (F := fun h k ↦ h⁻¹ • ((U k)ᴴ * (H k - ((ρ + h : ℝ) : 𝕜) • 1)⁻¹ * U k -
      (U k)ᴴ * (H k - (ρ : 𝕜) • 1)⁻¹ * U k))
    (u := fun h ↦ D * (h / (δ / 2 * δ) * δ⁻¹) * D) ?_ hL'.tendsto_slope_zero_right ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds
      (((continuous_const_add ρ).tendsto' 0 ρ (add_zero ρ)).eventually hL)] with h hh
    exact (hh.sub hL.self_of_nhds).const_smul _
  · have hc : Continuous fun h : ℝ ↦ D * (h / (δ / 2 * δ) * δ⁻¹) * D := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  -- For `0 < h < δ / 2` the point `ρ + h` has distance at least `δ / 2` from the eigenvalues.
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Set.Ioo 0 (δ / 2) := Ioo_mem_nhdsGT (half_pos hδ)
  filter_upwards [hsmall.prod_mk (hU.and hgap)] with ⟨h, k⟩ ⟨⟨hh, hhδ⟩, hUk, hk⟩
  have hk' (j) : δ / 2 ≤ ‖((hH k).eigenvalues j : 𝕜) - ((ρ + h : ℝ) : 𝕜)‖ := by
    have := (hk j).trans (norm_sub_le_norm_sub_add_norm_sub _ ((ρ + h : ℝ) : 𝕜) _)
    rw [← RCLike.ofReal_sub (ρ + h), add_sub_cancel_left, RCLike.norm_ofReal, abs_of_pos hh] at this
    linarith
  have hunit {z : 𝕜} {ε : ℝ} (hε : 0 < ε) (hz : ∀ j, ε ≤ ‖((hH k).eigenvalues j : 𝕜) - z‖) :=
    isUnit_sub_smul_one_of_notMem_spectrum ((hH k).notMem_spectrum_of_forall_le_norm_sub hε hz)
  have hres := inv_sub_smul_one_sub_inv_sub_smul_one_eq
    (iff_of_true (hunit (half_pos hδ) hk') (hunit hδ hk))
  have hnorm := (hH k).norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_div (half_pos hδ) hδ hk' hk
  rw [← RCLike.ofReal_sub, add_sub_cancel_left] at hres hnorm
  rw [RCLike.norm_ofReal, abs_of_pos hh] at hnorm
  set R := (H k - (ρ : 𝕜) • 1)⁻¹
  set R' := (H k - ((ρ + h : ℝ) : 𝕜) • 1)⁻¹
  have hquot : h⁻¹ • (R' - R) = R' * R := by
    rw [hres, ← RCLike.real_smul_eq_coe_smul, inv_smul_smul₀ hh.ne']
  have hdiff : (U k)ᴴ * (R * R) * U k - h⁻¹ • ((U k)ᴴ * R' * U k - (U k)ᴴ * R * U k) =
      -((U k)ᴴ * ((R' - R) * R) * U k) := by
    have h1 : h⁻¹ • ((U k)ᴴ * R' * U k - (U k)ᴴ * R * U k) = (U k)ᴴ * (R' * R) * U k := by
      simp only [← hquot, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [h1, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [dist_eq_norm, hdiff, norm_neg]
  exact l2_opNorm_conjTranspose_mul_mul_le hUk (norm_mul_le_of_le hnorm
    ((hH k).l2_opNorm_inv_sub_smul_one_le_inv hδ hk)) hUk
