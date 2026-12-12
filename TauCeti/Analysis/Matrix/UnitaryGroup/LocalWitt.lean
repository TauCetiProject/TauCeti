/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Analysis.Matrix.Hermitian.FrameProjector
import TauCeti.Analysis.Normed.Algebra.IdempotentIntertwiner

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

-- A projection intertwiner sends the source columns onto the target columns.
private theorem exists_frame_coordinates {J K : Matrix n n 𝕜} {X Y : Matrix n m 𝕜}
    (hY : IsUnit (Yᴴ * J * Y)) (hK : IsUnit K)
    (h : K * frameProjector J X = frameProjector J Y * K) :
    ∃ C : Matrix m m 𝕜, Y = K * X * C := by
  let Z := K⁻¹ * Y
  have hKZ : K * Z = Y := by
    dsimp only [Z]
    rw [← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hK), Matrix.one_mul]
  refine ⟨(Xᴴ * J * X)⁻¹ * Xᴴ * J * Z, ?_⟩
  calc
    Y = frameProjector J Y * (K * Z) := by rw [hKZ, frameProjector_mul_frame hY]
    _ = K * frameProjector J X * Z := by rw [← Matrix.mul_assoc, ← h]
    _ = _ := by simp only [frameProjector_def, Matrix.mul_assoc]

-- First construct the section on a neighborhood, without extending its domain.
private theorem exists_local_frame_transport {J : Matrix n n 𝕜} (hJ : J.IsHermitian)
    {X : Matrix n m 𝕜} (hX : IsUnit (Xᴴ * J * X)) :
    ∃ K : Matrix n m 𝕜 → Matrix n n 𝕜, K X = 1 ∧ ContDiffAt ℝ ω K X ∧
      ∀ᶠ Y in 𝓝 X, IsUnit (K Y) ∧ star (K Y) * J * K Y = J ∧
        ∃ C : Matrix m m 𝕜, Y = K Y * X * C := by
  let P := frameProjector J X
  let Q : Matrix n m 𝕜 → Matrix n n 𝕜 := frameProjector J
  let H := fun Y ↦ 1 - (P - Q Y) ^ 2
  let R := fun Y ↦ sqrtNearOne _ (H Y)
  let K := fun Y ↦ intertwiner P (Q Y) * Ring.inverse (R Y)
  have hP : IsIdempotentElem P := isIdempotentElem_frameProjector J X
  have hQX : Q X = P := rfl
  have hH₁ : H X = 1 := by simp [H, hQX]
  have hR₁ : R X = 1 := by simp [R, hH₁]
  have hK₁ : K X = 1 := by simp [K, hQX, hR₁, hP.intertwiner_self]
  have hQc := contDiffAt_frameProjector hX
  have hPc : ContDiffAt ℝ ω (fun _ : Matrix n m 𝕜 ↦ P) X := contDiffAt_const
  have hP' := contDiffAt_const (c := (1 : Matrix n n 𝕜) - P) (x := X) (n := ω) (𝕜 := ℝ)
  have hQ' := (contDiffAt_const (c := (1 : Matrix n n 𝕜))).sub hQc
  have hH : ContDiffAt ℝ ω H X := contDiffAt_const.sub ((hPc.sub hQc).pow 2)
  have hroot : ContDiffAt ℝ ω (sqrtNearOne (Matrix n n 𝕜)) (H X) := by
    rw [hH₁]
    exact analyticAt_sqrtNearOne.contDiffAt
  have hR : ContDiffAt ℝ ω R X := hroot.comp X hH
  have hInv : ContDiffAt ℝ ω (Ring.inverse : Matrix n n 𝕜 → Matrix n n 𝕜) (R X) := by
    rw [hR₁]
    exact contDiffAt_ringInverse ℝ (1 : (Matrix n n 𝕜)ˣ)
  have hRinv : ContDiffAt ℝ ω (fun Y ↦ Ring.inverse (R Y)) X := hInv.comp X hR
  have hK : ContDiffAt ℝ ω K X := by
    simpa only [K, intertwiner_def] using ((hQc.mul hPc).add (hQ'.mul hP')).mul hRinv
  refine ⟨K, hK₁, hK, ?_⟩
  have hHball : ∀ᶠ Y in 𝓝 X, ‖H Y - 1‖ < 1 := by
    have hmem : Metric.ball (1 : Matrix n n 𝕜) 1 ∈ 𝓝 (H X) := by
      rw [hH₁]
      exact Metric.ball_mem_nhds _ zero_lt_one
    have hpre : ∀ᶠ Y in 𝓝 X, H Y ∈ Metric.ball 1 1 := hH.continuousAt hmem
    exact hpre.mono fun _ hy ↦ by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hKu : ∀ᶠ Y in 𝓝 X, IsUnit (K Y) :=
    hK.continuousAt (Units.isOpen.mem_nhds (by rw [hK₁]; exact isUnit_one))
  have hXu := (contDiff_frobenius_conjTranspose_mul_mul (k := ω) J).continuous.continuousAt
    (x := X) (Units.isOpen.mem_nhds hX)
  filter_upwards [hHball, hKu, hXu] with Y hHY hKY hY
  have hD : ‖(P - Q Y) ^ 2‖ < 1 := by simpa only [H, sub_sub_cancel_left, norm_neg] using hHY
  have hQY : IsIdempotentElem (Q Y) := isIdempotentElem_frameProjector J Y
  have hunit := hP.star_intertwiner_mul_inverse_sqrtNearOne_mul_mul hQY
    (star_frameProjector_mul hJ X) (star_frameProjector_mul hJ Y) hD
  have hcomm := hP.intertwiner_mul_inverse_sqrtNearOne_mul hQY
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
    by_cases hy : Y ∈ Metric.ball X ε
    · exact (convex_ball X ε).add_smul_sub_mem (Metric.mem_ball_self hε) hy ⟨b.nonneg, b.le_one⟩
    · simpa only [f, b.zero_of_le_dist (le_of_not_gt hy), zero_smul, add_zero] using
        Metric.mem_ball_self hε
  have hfix : ∀ᶠ Y in 𝓝 X, f Y = Y := by
    filter_upwards [b.eventuallyEq_one] with Y hy
    simp [f, hy]
  let u (Y : Matrix n m 𝕜) : IsUnit (K (f Y)) ∧ star (K (f Y)) * J * K (f Y) = J ∧
      ∃ C : Matrix m m 𝕜, f Y = K (f Y) * X * C := (hball (hfmem Y)).2
  let g (Y : Matrix n m 𝕜) : unitaryGroupOf J :=
    ⟨(u Y).1.unit, mem_unitaryGroupOf_iff.mpr (by simpa only [IsUnit.unit_spec] using (u Y).2.1)⟩
  have hg (Y : Matrix n m 𝕜) : ((g Y : GL n 𝕜) : Matrix n n 𝕜) = K (f Y) := (u Y).1.unit_spec
  refine ⟨g, ?_, ?_, ?_⟩
  · apply Subtype.ext
    apply Units.ext
    simp only [hg, hfix.self_of_nhds, hK₁, OneMemClass.coe_one, Units.val_one]
  · simpa only [hg, Function.comp_def] using hKs.comp_contDiff hf fun Y ↦ (hball (hfmem Y)).1
  · filter_upwards [hfix] with Y hY
    simpa only [hg, hY] using (u Y).2.2

end Matrix
