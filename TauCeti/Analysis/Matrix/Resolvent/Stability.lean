/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Calculus.Deriv.Mul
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
* `Matrix.IsHermitian.norm_conjTranspose_mul_inv_mul_inv_mul_sub_le`: the error of a difference
  quotient of the compressed resolvent `x ↦ Uᴴ R_A(x) U` at a real `ρ` away from the eigenvalues, as
  a multiple of the norm of its derivative `Uᴴ R_A(ρ)² U`.
* `Matrix.IsHermitian.norm_conjTranspose_mul_inv_mul_sub_le`: a bound for the difference
  `Uᴴ R_A(z) U - Uᴴ R_A(ρ) U` as a multiple of the norm of the same derivative.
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
/-- For a Hermitian matrix `A` whose eigenvalues have distance at least `δ > 0` from the real number
`ρ`, the difference quotient of `x ↦ Uᴴ (A - x)⁻¹ U` at `ρ` with step `0 < h ≤ δ / 2` differs from
`Uᴴ (A - ρ)⁻² U` by at most `2 h / δ` times the norm of `Uᴴ (A - ρ)⁻² U`. -/
theorem Matrix.IsHermitian.norm_conjTranspose_mul_inv_mul_inv_mul_sub_le {𝕜 n m : Type*}
    [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (U : Matrix n m 𝕜) {δ ρ h : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - (ρ : 𝕜)‖) (hh : 0 < h) (hhδ : h ≤ δ / 2) :
    ‖Uᴴ * ((A - (ρ : 𝕜) • 1)⁻¹ * (A - (ρ : 𝕜) • 1)⁻¹) * U -
        h⁻¹ • (Uᴴ * (A - ((ρ + h : ℝ) : 𝕜) • 1)⁻¹ * U - Uᴴ * (A - (ρ : 𝕜) • 1)⁻¹ * U)‖ ≤
      h * (δ / 2)⁻¹ * ‖Uᴴ * ((A - (ρ : 𝕜) • 1)⁻¹ * (A - (ρ : 𝕜) • 1)⁻¹) * U‖ := by
  let := Matrix.l2OpNormedSpaceReal (m := m) (n := m) (𝕜 := 𝕜)
  -- The point `ρ + h` has distance at least `δ / 2` from the eigenvalues.
  have hgap' := hA.sub_le_norm_eigenvalues_sub (y := ((ρ + h : ℝ) : 𝕜)) (η := δ / 2) hgap (by
    rwa [← RCLike.ofReal_sub, add_sub_cancel_left, RCLike.norm_ofReal, abs_of_pos hh])
  rw [sub_half] at hgap'
  have hunit {z : 𝕜} {ε : ℝ} (hε : 0 < ε) (hz : ∀ j, ε ≤ ‖(hA.eigenvalues j : 𝕜) - z‖) :=
    isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_forall_le_norm_sub hε hz)
  have hiff := iff_of_true (hunit (half_pos hδ) hgap') (hunit hδ hgap)
  have h₁ := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq hiff
  have h₂ := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq hiff.symm
  have hR' := hA.l2_opNorm_inv_sub_smul_one_le_inv (half_pos hδ) hgap'
  have hR : (A - (ρ : 𝕜) • 1)⁻¹ᴴ = (A - (ρ : 𝕜) • 1)⁻¹ := by
    rw [hA.conjTranspose_inv_sub_smul_one, RCLike.conj_ofReal]
  rw [← RCLike.ofReal_sub, add_sub_cancel_left, ← RCLike.real_smul_eq_coe_smul h] at h₁
  rw [← RCLike.ofReal_sub, sub_add_cancel_left, ← RCLike.real_smul_eq_coe_smul (-h)] at h₂
  set R := (A - (ρ : 𝕜) • 1)⁻¹
  set R' := (A - ((ρ + h : ℝ) : 𝕜) • 1)⁻¹
  -- With `W = R U`, the compressed square is `Wᴴ W` and the difference is `-h • Wᴴ R' W`.
  have hS : Uᴴ * (R * R) * U = (R * U)ᴴ * (R * U) := by
    simp only [conjTranspose_mul, hR, Matrix.mul_assoc]
  have hquot : h⁻¹ • (Uᴴ * R' * U - Uᴴ * R * U) = Uᴴ * (R' * R) * U := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, h₁, Matrix.mul_smul, Matrix.smul_mul,
      inv_smul_smul₀ hh.ne']
  have hdiff : Uᴴ * (R * R) * U - Uᴴ * (R' * R) * U = -h • ((R * U)ᴴ * R' * (R * U)) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, h₂]
    simp only [conjTranspose_mul, hR, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  rw [hquot, hdiff, norm_smul, norm_neg, Real.norm_of_nonneg hh.le, hS,
    l2_opNorm_conjTranspose_mul_self, mul_assoc h]
  gcongr
  exact (l2_opNorm_conjTranspose_mul_mul_le le_rfl hR' le_rfl).trans_eq (by ring)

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
  -- A single step `h₀ ≤ δ / 4` bounds the compressed squares.
  obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ k in l, ‖S k‖ ≤ K := by
    obtain ⟨h₀, hqh₀, hh₀, hh₀δ⟩ :=
      (hq.and (Ioc_mem_nhdsGT (by positivity : 0 < δ / 4))).exists
    refine ⟨2 * (‖h₀⁻¹ • (L (ρ + h₀) - L ρ)‖ + 1), ?_⟩
    filter_upwards [hgap, hqh₀.norm.eventually_le_const (lt_add_one _)] with k hk hqk
    have hle : ‖S k - q h₀ k‖ ≤ h₀ * (δ / 2)⁻¹ * ‖S k‖ :=
      (hH k).norm_conjTranspose_mul_inv_mul_inv_mul_sub_le (U k) hδ hk hh₀ (by linarith)
    have hhalf : h₀ * (δ / 2)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (half_pos hδ)]
      linarith
    linarith [norm_sub_norm_le (S k) (q h₀ k),
      mul_le_mul_of_nonneg_right hhalf (norm_nonneg (S k))]
  refine TauCeti.tendsto_of_eventually_dist_le (l := 𝓝[>] (0 : ℝ)) (F := q)
    (u := fun h ↦ h * (δ / 2)⁻¹ * K) hq hL'.tendsto_slope_zero_right ?_ ?_
  · have hc : Continuous fun h : ℝ ↦ h * (δ / 2)⁻¹ * K := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Set.Ioc 0 (δ / 2) := Ioc_mem_nhdsGT (half_pos hδ)
  filter_upwards [hsmall.prod_mk (hK.and hgap)] with ⟨h, k⟩ ⟨⟨hh, hhδ⟩, hSk, hk⟩
  rw [dist_eq_norm]
  refine ((hH k).norm_conjTranspose_mul_inv_mul_inv_mul_sub_le (U k) hδ hk hh hhδ).trans ?_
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

open Matrix in
/-- For a Hermitian matrix `A` whose eigenvalues have distance at least `δ > 0` from the real number
`ρ` and at least `δ' > 0` from the number `z`, the norm of the difference of the compressed
resolvents `Uᴴ (A - z)⁻¹ U` and `Uᴴ (A - ρ)⁻¹ U` is at most `‖z - ρ‖ (1 + ‖z - ρ‖ / δ')` times the
norm of `Uᴴ (A - ρ)⁻² U`. -/
theorem Matrix.IsHermitian.norm_conjTranspose_mul_inv_mul_sub_le {𝕜 n m : Type*}
    [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (U : Matrix n m 𝕜) {δ δ' ρ : ℝ} {z : 𝕜} (hδ : 0 < δ)
    (hρ : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - (ρ : 𝕜)‖) (hδ' : 0 < δ')
    (hz : ∀ j, δ' ≤ ‖(hA.eigenvalues j : 𝕜) - z‖) :
    ‖Uᴴ * (A - z • 1)⁻¹ * U - Uᴴ * (A - (ρ : 𝕜) • 1)⁻¹ * U‖ ≤
      ‖z - ρ‖ * (1 + ‖z - ρ‖ * δ'⁻¹) *
        ‖Uᴴ * ((A - (ρ : 𝕜) • 1)⁻¹ * (A - (ρ : 𝕜) • 1)⁻¹) * U‖ := by
  have hiff := iff_of_true
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_forall_le_norm_sub hδ' hz))
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_forall_le_norm_sub hδ hρ))
  have h₁ := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq hiff
  have h₂ := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq hiff.symm
  have hR' := hA.l2_opNorm_inv_sub_smul_one_le_inv hδ' hz
  have hR : (A - (ρ : 𝕜) • 1)⁻¹ᴴ = (A - (ρ : 𝕜) • 1)⁻¹ := by
    rw [hA.conjTranspose_inv_sub_smul_one, RCLike.conj_ofReal]
  rw [← neg_sub, ← neg_sub z, neg_smul, neg_inj] at h₂
  set R := (A - (ρ : 𝕜) • 1)⁻¹
  set R' := (A - z • 1)⁻¹
  set c := z - ρ
  -- With `W = R U`, the difference is `c • Wᴴ (1 + c R') W`, and the compressed square is `Wᴴ W`.
  have hdiff : Uᴴ * R' * U - Uᴴ * R * U = c • ((R * U)ᴴ * (1 + c • R') * (R * U)) := by
    have h : R' = R * (1 + c • R') := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← h₂, add_sub_cancel]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, h₁]
    nth_rw 1 [h]
    simp only [conjTranspose_mul, hR, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  have hS : Uᴴ * (R * R) * U = (R * U)ᴴ * (R * U) := by
    simp only [conjTranspose_mul, hR, Matrix.mul_assoc]
  rw [hdiff, norm_smul, hS, l2_opNorm_conjTranspose_mul_self, mul_assoc ‖c‖]
  gcongr
  exact (l2_opNorm_conjTranspose_mul_mul_le le_rfl (norm_add_le_of_le l2_opNorm_one_le
    ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left hR' (norm_nonneg _)))) le_rfl).trans_eq
      (by ring)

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
    (hH k).norm_conjTranspose_mul_inv_mul_sub_le (U k) hδ hk.1 hδ' hk.2)
    (by simpa using hS.norm.const_mul (‖(x : 𝕜) - ρ‖ * (1 + ‖(x : 𝕜) - ρ‖ * δ'⁻¹)))
  have h₀ := tendsto_nhds_unique (hx.sub hs.self_of_nhds) hdiff
  rw [← sub_smul, smul_eq_zero_iff_left one_ne_zero, sub_eq_zero] at h₀
  exact hne (RCLike.ofReal_injective h₀)
