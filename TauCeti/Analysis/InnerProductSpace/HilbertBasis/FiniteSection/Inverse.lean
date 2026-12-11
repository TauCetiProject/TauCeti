/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Corner
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Stability

/-!
# Inverses of finite sections, extended by zero

Let `T` be a bounded operator on a Hilbert space with a Hilbert basis `b` indexed by `ℕ`, let
`Aₙ = T.finiteSection b n` be its compression to the first `n + 1` coordinates, and let `Jₙ` be
the inclusion of these coordinates. The finite-section method solves `T x = y` approximately by
`xₙ = Jₙ Aₙ⁻¹ Jₙ† y`. This file packages the operator `Bₙ = Jₙ Aₙ⁻¹ Jₙ†` as
`ContinuousLinearMap.finiteInverseExtension`, using the totalized inverse `Ring.inverse`, so that
`Bₙ = 0` when `Aₙ` is singular.

On the finite corner `Bₙ` inverts the zero-extended finite section `Pₙ T Pₙ` whenever `Aₙ` is
invertible, and it vanishes on the orthogonal complement of the corner. Its adjoint is the
extended inverse of the adjoint finite section. When the finite sections are stable, `Bₙ`
converges strongly to `T⁻¹`, and its adjoint converges strongly to `(T⁻¹)†`. The convergence
tolerates perturbed right-hand sides: if the truncations `Pₙ yₙ` converge to `y`, then
`Bₙ yₙ → T⁻¹ y`, with an explicit error bound on every stable index. For `T = 1` the extended
inverses are the coordinate projections `Pₙ`, which converge strongly but not in norm to `1`,
since `‖1 - Pₙ‖ = 1`.

## Main definitions

* `ContinuousLinearMap.finiteInverseExtension T b n`: the operator `Jₙ Aₙ⁻¹ Jₙ†`.

## Main results

* `ContinuousLinearMap.finiteInverseExtension_comp_zeroExtendedFiniteSection` and
  `ContinuousLinearMap.zeroExtendedFiniteSection_comp_finiteInverseExtension`: `Bₙ` inverts
  `Pₙ T Pₙ` on the finite corner.
* `ContinuousLinearMap.adjoint_finiteInverseExtension`: `Bₙ†` is the extended inverse for `T†`.
* `ContinuousLinearMap.norm_finiteInverseExtension_apply_sub_le`: the error estimate
  `‖Bₙ y - x‖ ≤ (1 + M ‖T‖) ‖x - Pₙ x‖ + M ‖Pₙ (y - T x)‖` when `‖Aₙ⁻¹‖ ≤ M`.
* `ContinuousLinearMap.tendsto_finiteInverseExtension`: strong convergence `Bₙ → T⁻¹` under
  stability, and `ContinuousLinearMap.tendsto_adjoint_finiteInverseExtension` for the adjoints.
* `ContinuousLinearMap.finiteInverseExtension_id`: the extended inverses of the identity are the
  projections `Pₙ`, which do not converge to `1` in norm, by
  `HilbertBasis.norm_one_sub_finiteProjection`.

## References

* A. Böttcher, *C*-Algebras in Numerical Analysis*, Irish Math. Soc. Bulletin 45 (2000),
  57–133, §1, Propositions 1.1–1.3.
* A. Böttcher and B. Silbermann, *Introduction to Large Truncated Toeplitz Matrices*,
  Sections 1.4 and 2.1.
-/

public section

open Filter Topology TauCeti

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

namespace ContinuousLinearMap

variable {T : H →L[𝕜] H} {b : HilbertBasis ℕ 𝕜 H} {n : ℕ}

variable (T b n) in
/-- The inverse of the `n`-th finite section `Aₙ` of `T`, extended by zero to the whole Hilbert
space: the operator `Jₙ Aₙ⁻¹ Jₙ†`, where `Jₙ` includes the first `n + 1` coordinates. The inverse
is the totalized `Ring.inverse`, so this operator is `0` when `Aₙ` is not invertible. -/
noncomputable def finiteInverseExtension : H →L[𝕜] H :=
  (b.finiteInclusion n).cornerEmbedding (Ring.inverse (T.finiteSection b n))

variable (T b n) in
/-- The extended inverse is the extension by zero of the inverse finite section. -/
theorem finiteInverseExtension_def :
    T.finiteInverseExtension b n =
      (b.finiteInclusion n).cornerEmbedding (Ring.inverse (T.finiteSection b n)) :=
  (rfl)

variable (T b n) in
/-- The extended inverse solves the finite system for the restricted coordinates and includes
the solution. -/
theorem finiteInverseExtension_apply (y : H) :
    T.finiteInverseExtension b n y =
      b.finiteInclusion n (Ring.inverse (T.finiteSection b n) (b.coordinateCutoff n y)) := by
  simp only [finiteInverseExtension, LinearIsometry.cornerEmbedding_apply_apply,
    HilbertBasis.adjoint_finiteInclusion]

/-- The extended inverse of a singular finite section is zero. -/
@[simp]
theorem finiteInverseExtension_of_not_isUnit (h : ¬IsUnit (T.finiteSection b n)) :
    T.finiteInverseExtension b n = 0 := by
  rw [finiteInverseExtension, Ring.inverse_non_unit _ h, map_zero]

variable (T b n) in
/-- Compressing the extended inverse recovers the inverse finite section. -/
@[simp]
theorem finiteSection_finiteInverseExtension :
    (T.finiteInverseExtension b n).finiteSection b n = Ring.inverse (T.finiteSection b n) :=
  b.finiteSection_cornerEmbedding n _

variable (T b n) in
/-- Extension by zero does not change the norm of the inverse finite section. -/
@[simp]
theorem norm_finiteInverseExtension_eq :
    ‖T.finiteInverseExtension b n‖ = ‖Ring.inverse (T.finiteSection b n)‖ := by
  rw [finiteInverseExtension, LinearIsometry.norm_map]

variable (T b n) in
/-- The adjoint of the extended inverse is the extended inverse of the adjoint operator. -/
@[simp]
theorem adjoint_finiteInverseExtension :
    (T.finiteInverseExtension b n).adjoint = T.adjoint.finiteInverseExtension b n := by
  rw [finiteInverseExtension, LinearIsometry.adjoint_cornerEmbedding, ← ringInverse_adjoint,
    adjoint_finiteSection, finiteInverseExtension]

variable (T b n) in
/-- The extended inverse vanishes on the orthogonal complement of the finite corner. -/
@[simp]
theorem finiteInverseExtension_comp_finiteProjection :
    T.finiteInverseExtension b n ∘L b.finiteProjection n = T.finiteInverseExtension b n := by
  rw [finiteInverseExtension, ← b.cornerEmbedding_one_eq_finiteProjection,
    ← LinearIsometry.cornerEmbedding_comp, ← mul_def, mul_one]

variable (T b n) in
/-- The extended inverse takes values in the finite corner. -/
@[simp]
theorem finiteProjection_comp_finiteInverseExtension :
    b.finiteProjection n ∘L T.finiteInverseExtension b n = T.finiteInverseExtension b n := by
  rw [finiteInverseExtension, ← b.cornerEmbedding_one_eq_finiteProjection,
    ← LinearIsometry.cornerEmbedding_comp, ← mul_def, one_mul]

/-- If the `n`-th finite section is invertible, the extended inverse is a left inverse of the
zero-extended finite section on the finite corner. -/
theorem finiteInverseExtension_comp_zeroExtendedFiniteSection
    (hu : IsUnit (T.finiteSection b n)) :
    T.finiteInverseExtension b n ∘L T.zeroExtendedFiniteSection b n = b.finiteProjection n := by
  rw [finiteInverseExtension, zeroExtendedFiniteSection_def, ← LinearIsometry.cornerEmbedding_comp,
    ← mul_def, Ring.inverse_mul_cancel _ hu, b.cornerEmbedding_one_eq_finiteProjection]

/-- If the `n`-th finite section is invertible, the extended inverse is a right inverse of the
zero-extended finite section on the finite corner. -/
theorem zeroExtendedFiniteSection_comp_finiteInverseExtension
    (hu : IsUnit (T.finiteSection b n)) :
    T.zeroExtendedFiniteSection b n ∘L T.finiteInverseExtension b n = b.finiteProjection n := by
  rw [finiteInverseExtension, zeroExtendedFiniteSection_def, ← LinearIsometry.cornerEmbedding_comp,
    ← mul_def, Ring.mul_inverse_cancel _ hu, b.cornerEmbedding_one_eq_finiteProjection]

variable (b n) in
/-- The extended inverses of the identity are the finite-coordinate projections. -/
@[simp]
theorem finiteInverseExtension_id :
    (ContinuousLinearMap.id 𝕜 H).finiteInverseExtension b n = b.finiteProjection n := by
  rw [finiteInverseExtension, finiteSection_id, ← one_def, Ring.inverse_one,
    b.cornerEmbedding_one_eq_finiteProjection]

/-- The error estimate of the finite-section method with a perturbed right-hand side: if the
`n`-th finite section `Aₙ` is invertible with `‖Aₙ⁻¹‖ ≤ M`, then the approximate solution
`Bₙ y`, computed from any right-hand side `y` in place of the exact one `T x`, satisfies
`‖Bₙ y - x‖ ≤ (1 + M ‖T‖) ‖x - Pₙ x‖ + M ‖Pₙ (y - T x)‖`. -/
theorem norm_finiteInverseExtension_apply_sub_le {M : ℝ} (hu : IsUnit (T.finiteSection b n))
    (hn : ‖Ring.inverse (T.finiteSection b n)‖ ≤ M) (x y : H) :
    ‖T.finiteInverseExtension b n y - x‖ ≤
      (1 + M * ‖T‖) * ‖x - b.finiteProjection n x‖ + M * ‖b.finiteProjection n (y - T x)‖ := by
  set B := T.finiteInverseExtension b n
  have hB : B (y - T x) = B (b.finiteProjection n (y - T x)) :=
    (DFunLike.congr_fun (T.finiteInverseExtension_comp_finiteProjection b n) _).symm
  have hsplit : B y - x = B (b.finiteProjection n (y - T x)) + (B (T x) - x) := by
    rw [← hB, map_sub, sub_add_sub_cancel]
  have hpert : ‖B (b.finiteProjection n (y - T x))‖ ≤ M * ‖b.finiteProjection n (y - T x)‖ :=
    (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_finiteInverseExtension_eq T b n).trans_le hn) (norm_nonneg _))
  have hexact : ‖B (T x) - x‖ ≤ (1 + M * ‖T‖) * ‖x - b.finiteProjection n x‖ := by
    simpa [B, finiteInverseExtension_apply] using norm_finiteSection_solution_sub_le hu hn x
  rw [hsplit]
  linarith [norm_add_le (B (b.finiteProjection n (y - T x))) (B (T x) - x)]

/-- Convergence of the finite-section method with perturbed right-hand sides: if the finite
sections of `T` are stable and the truncations `Pₙ yₙ` of the right-hand sides converge to `y`,
then the approximate solutions `Bₙ yₙ` converge to `T⁻¹ y`. -/
theorem tendsto_finiteInverseExtension_apply_of_tendsto
    (h : IsStableSequence (T.finiteSection b)) {y : ℕ → H} {z : H}
    (hy : Tendsto (fun n ↦ b.finiteProjection n (y n)) atTop (𝓝 z)) :
    Tendsto (fun n ↦ T.finiteInverseExtension b n (y n)) atTop (𝓝 (Ring.inverse T z)) := by
  obtain ⟨M, hM⟩ := (isStableSequence_def _).mp h
  set x := Ring.inverse T z
  have hx : T x = z := apply_ringInverse_apply (isUnit_of_isStableSequence_finiteSection h) z
  -- Both error terms of `norm_finiteInverseExtension_apply_sub_le` tend to zero.
  have hP : Tendsto (fun n ↦ b.finiteProjection n x) atTop (𝓝 x) := b.tendsto_finiteProjection x
  have hrhs : Tendsto (fun n ↦ b.finiteProjection n (y n - T x)) atTop (𝓝 0) := by
    simpa [hx] using hy.sub (b.tendsto_finiteProjection z)
  have hbound : Tendsto (fun n ↦ (1 + M * ‖T‖) * ‖x - b.finiteProjection n x‖ +
      M * ‖b.finiteProjection n (y n - T x)‖) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x)).sub hP).norm.const_mul (1 + M * ‖T‖)).add
      (hrhs.norm.const_mul M)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hM.mono fun n ⟨hu, hn⟩ ↦ norm_finiteInverseExtension_apply_sub_le hu hn x (y n)) hbound

/-- Under stability of the finite sections, the extended inverses converge strongly to the
inverse of `T`. -/
theorem tendsto_finiteInverseExtension (h : IsStableSequence (T.finiteSection b)) (y : H) :
    Tendsto (fun n ↦ T.finiteInverseExtension b n y) atTop (𝓝 (Ring.inverse T y)) :=
  tendsto_finiteInverseExtension_apply_of_tendsto h (b.tendsto_finiteProjection y)

/-- Under stability of the finite sections, the adjoints of the extended inverses converge
strongly to the adjoint of the inverse of `T`. -/
theorem tendsto_adjoint_finiteInverseExtension (h : IsStableSequence (T.finiteSection b))
    (y : H) :
    Tendsto (fun n ↦ (T.finiteInverseExtension b n).adjoint y) atTop
      (𝓝 ((Ring.inverse T).adjoint y)) := by
  have h' : IsStableSequence (T.adjoint.finiteSection b) := by
    simpa only [star_eq_adjoint, adjoint_finiteSection] using isStableSequence_star_iff.mpr h
  simpa only [adjoint_finiteInverseExtension, ringInverse_adjoint] using
    tendsto_finiteInverseExtension h' y

end ContinuousLinearMap
