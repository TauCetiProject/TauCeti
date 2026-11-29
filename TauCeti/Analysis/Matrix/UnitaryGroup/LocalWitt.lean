/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Normed.Algebra.SquareRoot
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Star
import TauCeti.Analysis.Matrix.ContDiff

/-!
# Smooth local Witt extension for nondegenerate frames

Near a frame `X` with invertible Gram matrix for a Hermitian form `J`, a smooth family of
`J`-unitary matrices carries the column space of `X` onto each nearby column space. The
projectors of the two frames give an intertwiner, which is normalized by the square root near
`1`, as in Kato's intertwining construction for nearby projections (*Perturbation Theory for
Linear Operators*). This does not require the ambient form to be nondegenerate.

This is the local Witt statement `New.Exchange.exists_contDiff_witt` in
`grh/src/New/Determinant/Exchange/RealVectors.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`).
-/

public section

open Filter Topology TauCeti
open scoped Matrix.Norms.Frobenius Matrix ContDiff

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

-- The Hermitian projection onto the columns, at frames with invertible Gram matrix.
private noncomputable def frameProjector (J : Matrix n n 𝕜) (X : Matrix n m 𝕜) : Matrix n n 𝕜 :=
  X * ((Xᴴ * J * X)⁻¹ * (Xᴴ * J))

omit [DecidableEq n] in
private theorem frameProjector_mul_frame {J : Matrix n n 𝕜} {X : Matrix n m 𝕜}
    (hX : IsUnit (Xᴴ * J * X)) : frameProjector J X * X = X := by
  calc
    frameProjector J X * X = X * ((Xᴴ * J * X)⁻¹ * (Xᴴ * J * X)) := by
      simp only [frameProjector, Matrix.mul_assoc]
    _ = X := by rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hX), Matrix.mul_one]

omit [DecidableEq n] in
private theorem frameProjector_idempotent {J : Matrix n n 𝕜} {X : Matrix n m 𝕜}
    (hX : IsUnit (Xᴴ * J * X)) : frameProjector J X * frameProjector J X = frameProjector J X := by
  conv_lhs =>
    arg 2
    rw [frameProjector]
  rw [← Matrix.mul_assoc, frameProjector_mul_frame hX]
  rfl

omit [DecidableEq n] in
private theorem star_frameProjector_mul {J : Matrix n n 𝕜} (hJ : J.IsHermitian)
    (X : Matrix n m 𝕜) : star (frameProjector J X) * J = J * frameProjector J X := by
  simp [frameProjector, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv,
    hJ.eq, Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq m] in
private theorem contDiff_frameAdjoint (J : Matrix n n 𝕜) :
    ContDiff ℝ ω (fun Y : Matrix n m 𝕜 ↦ Yᴴ * J) := by
  have hstar : ContDiff ℝ ω (fun Y : Matrix n m 𝕜 ↦ Yᴴ) :=
    (LinearMap.toContinuousLinearMap (conjTransposeLinearEquiv n m ℝ 𝕜).toLinearMap).contDiff
  exact contDiff_frobenius_mul.comp (hstar.prodMk contDiff_const)

omit [DecidableEq n] in
private theorem contDiffAt_frameProjector {J : Matrix n n 𝕜} {X : Matrix n m 𝕜}
    (hX : IsUnit (Xᴴ * J * X)) : ContDiffAt ℝ ω (frameProjector J) X := by
  have hG := contDiff_frobenius_mul.comp ((contDiff_frameAdjoint J).prodMk
    (contDiff_id (E := Matrix n m 𝕜)))
  have hinv : ContDiffAt ℝ ω (fun Y : Matrix n m 𝕜 ↦ (Yᴴ * J * Y)⁻¹) X := by
    simp only [nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℝ hX.unit).comp X hG.contDiffAt
  exact contDiff_frobenius_mul.contDiffAt.comp X (contDiffAt_id.prodMk
    (contDiff_frobenius_mul.contDiffAt.comp X
      (hinv.prodMk (contDiff_frameAdjoint J).contDiffAt)))

section Transport

variable {J P Q : Matrix n n 𝕜}

private noncomputable def projectorIntertwiner (P Q : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Q * P + (1 - Q) * (1 - P)

private noncomputable def projectorGram (P Q : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  P * Q * P + (1 - P) * (1 - Q) * (1 - P)

private theorem projectorIntertwiner_mul (hP : P * P = P) (hQ : Q * Q = Q) :
    projectorIntertwiner P Q * P = Q * projectorIntertwiner P Q := by
  have hp : (1 - P) * P = 0 := by simp [sub_mul, hP]
  have hq : Q * (1 - Q) = 0 := by simp [mul_sub, hQ]
  simp only [projectorIntertwiner, add_mul, mul_add, Matrix.mul_assoc, hp, hP, mul_zero, add_zero]
  rw [← Matrix.mul_assoc Q Q P, ← Matrix.mul_assoc Q (1 - Q), hQ, hq, zero_mul, add_zero]

private theorem star_projectorIntertwiner_mul (hP : star P * J = J * P)
    (hQ : star Q * J = J * Q) (hQQ : Q * Q = Q) :
    star (projectorIntertwiner P Q) * J * projectorIntertwiner P Q = J * projectorGram P Q := by
  have h₁ : (1 - Q) * (1 - Q) = 1 - Q := by
    simp [mul_sub, sub_mul, hQQ]
  have h₂ : (1 - Q) * Q = 0 := by simp [sub_mul, hQQ]
  have h₃ : Q * (1 - Q) = 0 := by simp [mul_sub, hQQ]
  have hP' : star (1 - P) * J = J * (1 - P) := by simp [sub_mul, mul_sub, hP]
  have hQ' : star (1 - Q) * J = J * (1 - Q) := by simp [sub_mul, mul_sub, hQ]
  have h : star (projectorIntertwiner P Q) * J =
      J * (P * Q + (1 - P) * (1 - Q)) := by
    simp only [projectorIntertwiner, star_add, star_mul, add_mul, mul_add, Matrix.mul_assoc,
      hQ, hQ', ← Matrix.mul_assoc _ J, hP, hP']
  rw [h, Matrix.mul_assoc, projectorIntertwiner, projectorGram]
  congr 1
  simp only [add_mul, mul_add, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q Q P, ← Matrix.mul_assoc Q (1 - Q),
    ← Matrix.mul_assoc (1 - Q) Q, ← Matrix.mul_assoc (1 - Q) (1 - Q), hQQ, h₁, h₂, h₃]
  simp

private theorem commute_projectorGram (hP : P * P = P) : Commute P (projectorGram P Q) := by
  have hp : (1 - P) * P = 0 := by simp [sub_mul, hP]
  have hp' : P * (1 - P) = 0 := by simp [mul_sub, hP]
  simp [Commute, SemiconjBy, projectorGram, add_mul, mul_add, Matrix.mul_assoc, hp,
    ← Matrix.mul_assoc P P, ← Matrix.mul_assoc P (1 - P), hP, hp']

-- The binomial series is real, so the square root is self-adjoint for the same form.
private theorem star_sqrtNearOne_mul {H : Matrix n n 𝕜} (h : ‖H - 1‖ < 1)
    (hHJ : star H * J = J * H) : star (sqrtNearOne _ H) * J = J * sqrtNearOne _ H := by
  have hs : SemiconjBy J (H - 1) (star (H - 1)) := by
    simp [SemiconjBy, mul_sub, sub_mul, hHJ]
  have hsum := hasSum_sqrtNearOne h
  refine (hsum.star.mul_right J).unique ((hsum.mul_left J).congr_fun fun i ↦ ?_)
  simpa only [star_smul, star_trivial, star_pow, Matrix.smul_mul, Matrix.mul_smul] using
    (congrArg (fun Z : Matrix n n 𝕜 ↦ Ring.choose (2⁻¹ : ℝ) i • Z) (hs.pow_right i).eq).symm

private theorem projectorTransport (hJ : J.IsHermitian) (hP : P * P = P) (hQ : Q * Q = Q)
    (hPJ : star P * J = J * P) (hQJ : star Q * J = J * Q)
    (hH : ‖projectorGram P Q - 1‖ < 1) :
    let K := projectorIntertwiner P Q * Ring.inverse (sqrtNearOne _ (projectorGram P Q))
    star K * J * K = J ∧ K * P = Q * K := by
  intro K
  let R := sqrtNearOne _ (projectorGram P Q)
  have hsq : R * R = projectorGram P Q := mul_self_sqrtNearOne hH
  have hR : IsUnit R := by
    rw [← isUnit_mul_self_iff, hsq, ← sub_sub_cancel 1 (projectorGram P Q)]
    exact isUnit_one_sub_of_norm_lt_one (by simpa only [norm_sub_rev] using hH)
  have hgram := star_projectorIntertwiner_mul hPJ hQJ hQ
  have hsym : star (projectorGram P Q) * J = J * projectorGram P Q := by
    have h := congrArg star hgram
    simp only [star_mul, hJ.isSelfAdjoint.star_eq, star_star, Matrix.mul_assoc] at h
    rw [← h, ← Matrix.mul_assoc, hgram]
  have hroot : star R * J = J * R := star_sqrtNearOne_mul hH hsym
  have hRinv : R * Ring.inverse R = 1 := Ring.mul_inverse_cancel _ hR
  have hc : Commute (Ring.inverse R) P := by
    have hPR : Commute P (sqrtNearOne _ (projectorGram P Q)) := by
      rw [sqrtNearOne_eq_tsum]
      refine Commute.tsum_right _ fun i ↦ ?_
      have hP₁ := (commute_projectorGram (Q := Q) hP).sub_right (Commute.one_right P)
      exact (hP₁.pow_right i).smul_right _
    have hu : Commute (↑hR.unit) P := by simpa only [IsUnit.unit_spec] using hPR.symm
    have hinv := hu.units_inv_left
    simpa only [← Ring.inverse_unit, IsUnit.unit_spec] using hinv
  constructor
  · calc
      star K * J * K = star (Ring.inverse R) * (J * (R * R)) * Ring.inverse R := by
        rw [star_mul, Matrix.mul_assoc (star (Ring.inverse R))]
        have heq := hgram.trans (congrArg (J * ·) hsq.symm)
        simpa only [Matrix.mul_assoc] using
          congrArg (fun A ↦ star (Ring.inverse R) * A * Ring.inverse R) heq
      _ = star (R * Ring.inverse R) * J * (R * Ring.inverse R) := by
        simp only [star_mul, Matrix.mul_assoc, hroot]
      _ = J := by simp [hRinv]
  · dsimp only [K]
    rw [Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc, projectorIntertwiner_mul hP hQ,
      Matrix.mul_assoc]

end Transport

-- A projection intertwiner sends the source columns onto the target columns.
private theorem exists_frame_coordinates {J K : Matrix n n 𝕜} {X Y : Matrix n m 𝕜}
    (hY : IsUnit (Yᴴ * J * Y)) (hK : IsUnit K)
    (h : K * frameProjector J X = frameProjector J Y * K) :
    ∃ C : Matrix m m 𝕜, Y = K * X * C := by
  let Z := K⁻¹ * Y
  have hKZ : K * Z = Y := by
    rw [show Z = K⁻¹ * Y from rfl, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hK), Matrix.one_mul]
  refine ⟨(Xᴴ * J * X)⁻¹ * Xᴴ * J * Z, ?_⟩
  calc
    Y = frameProjector J Y * (K * Z) := by rw [hKZ, frameProjector_mul_frame hY]
    _ = K * frameProjector J X * Z := by rw [← Matrix.mul_assoc, ← h]
    _ = _ := by simp only [frameProjector, Matrix.mul_assoc]

-- First construct the section on a neighborhood, without extending its domain.
private theorem exists_local_frame_transport {J : Matrix n n 𝕜} (hJ : J.IsHermitian)
    {X : Matrix n m 𝕜} (hX : IsUnit (Xᴴ * J * X)) :
    ∃ K : Matrix n m 𝕜 → Matrix n n 𝕜, K X = 1 ∧ ContDiffAt ℝ ω K X ∧
      ∀ᶠ Y in 𝓝 X, IsUnit (K Y) ∧ star (K Y) * J * K Y = J ∧
        ∃ C : Matrix m m 𝕜, Y = K Y * X * C := by
  let P := frameProjector J X
  let Q : Matrix n m 𝕜 → Matrix n n 𝕜 := frameProjector J
  let H := fun Y ↦ projectorGram P (Q Y)
  let R := fun Y ↦ sqrtNearOne _ (H Y)
  let K := fun Y ↦ projectorIntertwiner P (Q Y) * Ring.inverse (R Y)
  have hP : P * P = P := frameProjector_idempotent hX
  have hPP : (1 - P) * (1 - P) = 1 - P := by simp [mul_sub, sub_mul, hP]
  have hQX : Q X = P := rfl
  have hH₁ : H X = 1 := by simp [H, hQX, projectorGram, hP, hPP]
  have hR₁ : R X = 1 := by simp [R, hH₁]
  have hK₁ : K X = 1 := by simp [K, hQX, hR₁, projectorIntertwiner, hP, hPP]
  have hQc := contDiffAt_frameProjector hX
  have hPc : ContDiffAt ℝ ω (fun _ : Matrix n m 𝕜 ↦ P) X := contDiffAt_const
  have hP' := contDiffAt_const (c := (1 : Matrix n n 𝕜) - P) (x := X) (n := ω) (𝕜 := ℝ)
  have hQ' := (contDiffAt_const (c := (1 : Matrix n n 𝕜))).sub hQc
  have hH : ContDiffAt ℝ ω H X :=
    ((hPc.mul hQc).mul hPc).add ((hP'.mul hQ').mul hP')
  have hroot : ContDiffAt ℝ ω (sqrtNearOne (Matrix n n 𝕜)) (H X) := by
    rw [hH₁]
    exact analyticAt_sqrtNearOne.contDiffAt
  have hR : ContDiffAt ℝ ω R X := hroot.comp X hH
  have hInv : ContDiffAt ℝ ω (Ring.inverse : Matrix n n 𝕜 → Matrix n n 𝕜) (R X) := by
    rw [hR₁]
    exact contDiffAt_ringInverse ℝ (1 : (Matrix n n 𝕜)ˣ)
  have hRinv : ContDiffAt ℝ ω (fun Y ↦ Ring.inverse (R Y)) X := hInv.comp X hR
  have hK : ContDiffAt ℝ ω K X := ((hQc.mul hPc).add (hQ'.mul hP')).mul hRinv
  refine ⟨K, hK₁, hK, ?_⟩
  have hHball : ∀ᶠ Y in 𝓝 X, ‖H Y - 1‖ < 1 := by
    have hmem : Metric.ball (1 : Matrix n n 𝕜) 1 ∈ 𝓝 (H X) := by
      rw [hH₁]
      exact Metric.ball_mem_nhds _ zero_lt_one
    have hpre : ∀ᶠ Y in 𝓝 X, H Y ∈ Metric.ball 1 1 := hH.continuousAt hmem
    exact hpre.mono fun _ hy ↦ by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hKu : ∀ᶠ Y in 𝓝 X, IsUnit (K Y) :=
    hK.continuousAt (Units.isOpen.mem_nhds (by rw [hK₁]; exact isUnit_one))
  have hG := contDiff_frobenius_mul.comp ((contDiff_frameAdjoint J).prodMk
    (contDiff_id (E := Matrix n m 𝕜)))
  have hXu := hG.continuous.continuousAt (x := X) (Units.isOpen.mem_nhds hX)
  filter_upwards [hHball, hKu, hXu] with Y hHY hKY hY
  obtain ⟨hunit, hcomm⟩ := projectorTransport hJ hP (frameProjector_idempotent hY)
    (star_frameProjector_mul hJ X) (star_frameProjector_mul hJ Y) hHY
  exact ⟨hKY, hunit, exists_frame_coordinates hY hKY hcomm⟩

/-- A nondegenerate frame `X` for a Hermitian form `J` can be moved to the column space of each
nearby frame by `J`-unitary matrices depending smoothly on the new frame. The family is defined
and smooth on the whole matrix space and takes the value `1` at `X`. No nonsingularity of `J`
is required outside the column space of `X`. -/
theorem IsHermitian.exists_contDiff_local_witt {J : Matrix n n 𝕜} (hJ : J.IsHermitian)
    {X : Matrix n m 𝕜} (hX : IsUnit (Xᴴ * J * X)) :
    ∃ g : Matrix n m 𝕜 → unitaryGroupOf J, g X = 1 ∧
      ContDiff ℝ ∞ (fun Y ↦ ((g Y : GL n 𝕜) : Matrix n n 𝕜)) ∧
      ∀ᶠ Y in 𝓝 X, ∃ C : Matrix m m 𝕜, Y = ((g Y : GL n 𝕜) : Matrix n n 𝕜) * X * C := by
  classical
  obtain ⟨K, hK₁, hK, hprop⟩ := exists_local_frame_transport hJ hX
  obtain ⟨U, hU, hKs⟩ := hK.contDiffOn (m := ∞) (by simp) (fun _ ↦ rfl)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hprop)
  let b : ContDiffBump X := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  -- Compress the whole matrix space into the valid neighborhood, fixing the inner ball.
  let f := fun Y ↦ X + b Y • (Y - X)
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  have hfmem (Y : Matrix n m 𝕜) : f Y ∈ Metric.ball X ε := by
    rw [Metric.mem_ball, dist_eq_norm, show f Y - X = b Y • (Y - X) by simp [f], norm_smul,
      Real.norm_of_nonneg b.nonneg, ← dist_eq_norm]
    by_cases hy : dist Y X < ε
    · exact (mul_le_of_le_one_left dist_nonneg b.le_one).trans_lt hy
    · simp [b.zero_of_le_dist (le_of_not_gt hy), hε]
  have hfix : ∀ᶠ Y in 𝓝 X, f Y = Y := by
    filter_upwards [Metric.closedBall_mem_nhds X (half_pos hε)] with Y hy
    simp [f, b.one_of_mem_closedBall hy]
  let u (Y : Matrix n m 𝕜) : IsUnit (K (f Y)) ∧ star (K (f Y)) * J * K (f Y) = J ∧
      ∃ C : Matrix m m 𝕜, f Y = K (f Y) * X * C := (hball (hfmem Y)).2
  let g (Y : Matrix n m 𝕜) : unitaryGroupOf J :=
    ⟨(u Y).1.unit, mem_unitaryGroupOf_iff.mpr (u Y).2.1⟩
  have hg (Y : Matrix n m 𝕜) : ((g Y : GL n 𝕜) : Matrix n n 𝕜) = K (f Y) := (u Y).1.unit_spec
  refine ⟨g, ?_, ?_, ?_⟩
  · apply Subtype.ext
    apply Units.ext
    rw [hg, hfix.self_of_nhds, hK₁]
    rfl
  · simpa only [hg, Function.comp_def] using hKs.comp_contDiff hf fun Y ↦ (hball (hfmem Y)).1
  · filter_upwards [hfix] with Y hY
    simpa only [hg, hY] using (u Y).2.2

end Matrix
