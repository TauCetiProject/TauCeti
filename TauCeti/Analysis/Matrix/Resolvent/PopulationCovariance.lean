/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Resolvent.Companion
public import TauCeti.Analysis.Matrix.SampleCovariance.SelfConsistency
import TauCeti.Analysis.Complex.OneAddOfRealMul.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.TraceMoments
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Integral.OneAddOfRealMul.WeakConvergence

/-!
# The resolvent of a sample covariance matrix with a population covariance

Let `Y` be a `p × n` data matrix with columns `yₖ`, let `S = Y Yᴴ / n` be its sample covariance and
`R = (S - z • 1)⁻¹` its resolvent at a non-real `z`. If the columns are independent with population
covariance `T`, then `R` is close to the matrix `Q = (-z • (1 + s • T))⁻¹`, where `s` is the
companion transform `Matrix.companionTransform` of `Y`, the normalized resolvent trace of
`Yᴴ Y / n`. This file proves the deterministic part of that statement, an identity for
`tr (B (R - Q))` with an explicit bound.

Let `Sₖ` be the leave-one-out matrix, `Rₖ = (Sₖ - z • 1)⁻¹` and `C = B Q`. Then
`tr (B (R - Q)) - z (s_Y - s) tr (T R C)` is a sum over the columns of the errors
`n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))`, each with a rank-one correction of order `1 / n`, and with
weights of modulus at most `|z| / |Im z|`. So the average
`n⁻¹ (tr (B (R - Q)) - z (s_Y - s) tr (T R C))` is at most `|z| / |Im z|` times the largest column
error, up to a term of order `1 / n`. Here `s` is any parameter for which `-z • (1 + s • T)` is
invertible, so `C` can be kept deterministic, and independent of `yₖ`, while `s_Y` is random.

## Main definitions

* `Matrix.resolventDeterministicEquivalent T s z`: the matrix `(-z • (1 + s • T))⁻¹`.
* `Matrix.populationCovarianceColumnError T Y C z`: the column errors
  `k ↦ n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))`.

## Main results

* `Matrix.trace_mul_inv_sampleCovariance_sub_resolventDeterministicEquivalent_sub`: the exact
  identity for `tr (B (R - Q))`.
* `Matrix.norm_trace_mul_inv_sampleCovariance_sub_resolventDeterministicEquivalent_sub_le`: its
  error bound.
* `Matrix.norm_trace_mul_inv_sampleCovariance_sub_resolventDeterministicEquivalent_le`: the
  resulting quantitative deterministic equivalent.
* `Matrix.PosSemidef.inv_mul_trace_resolventDeterministicEquivalent`: the normalized trace of `Q`
  as an integral against the spectral measure of `T`.
* `Matrix.smul_mul_resolventDeterministicEquivalent`: `s • (T * Q) = -z⁻¹ • 1 - Q`.
* `Matrix.tendsto_inv_mul_trace_mul_resolventDeterministicEquivalent`: for `Im z > 0`, `s ≠ 0` and
  `0 ≤ Im (z s)`, if the spectral measures of positive semidefinite matrices `Tᵢ` tend weakly to
  `ν`, then the normalized traces of `Tᵢ Qᵢ` tend to `-z⁻¹ ∫ t / (1 + t s) dν`.
* `Matrix.PosSemidef.norm_resolventDeterministicEquivalent_le`: `‖Q‖ ≤ 1 / Im z` for positive
  semidefinite `T`, `Im z > 0` and `0 ≤ Im (z s)`.

## References

* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), 611–677, §3.1.
* Z. D. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed.,
  Springer, 2010, Chapter 4.
-/

public section

noncomputable section

namespace Matrix

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {p n : Type*} [Fintype p] [DecidableEq p] [Fintype n]

/-! ### The deterministic equivalent -/

/-- The matrix `(-z • (1 + s • T))⁻¹`. When `T` is the population covariance and `s` solves the
limiting equation of the companion transform, it is the deterministic equivalent of the resolvent
of the sample covariance. -/
def resolventDeterministicEquivalent (T : Matrix p p ℂ) (s z : ℂ) : Matrix p p ℂ :=
  (-z • (1 + s • T))⁻¹

/-- The defining formula of `Matrix.resolventDeterministicEquivalent`. -/
theorem resolventDeterministicEquivalent_def (T : Matrix p p ℂ) (s z : ℂ) :
    resolventDeterministicEquivalent T s z = (-z • (1 + s • T))⁻¹ :=
  (rfl)

variable {T : Matrix p p ℂ} {s s' z : ℂ}

/-- The spectral form of `-z • (1 + s • T)` for a Hermitian matrix `T`. -/
private lemma neg_smul_one_add_smul_eq (hT : T.IsHermitian) (s z : ℂ) :
    -z • (1 + s • T) = Unitary.conjStarAlgAut ℂ _ hT.eigenvectorUnitary
      (diagonal fun j ↦ -z * (1 + hT.eigenvalues j * s)) := by
  have h : (diagonal fun j ↦ -z * (1 + hT.eigenvalues j * s)) =
      -z • (1 + s • diagonal (RCLike.ofReal ∘ hT.eigenvalues)) := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_add, ← diagonal_smul]
    simp [mul_comm s]
  rw [h, map_smul, map_add, map_smul, map_one, ← hT.spectral_theorem]

/-- For positive semidefinite `T`, `Im z > 0` and `0 ≤ Im (z s)`, the matrix `-z • (1 + s • T)` is
invertible. -/
theorem PosSemidef.isUnit_neg_smul_one_add_smul (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) : IsUnit (-z • (1 + s • T)) := by
  rw [neg_smul_one_add_smul_eq hT.isHermitian]
  refine IsUnit.map _ ((isUnit_iff_isUnit_det _).2 ?_)
  rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun j _ ↦ mul_ne_zero (neg_ne_zero.2 (Complex.ne_zero_of_im_pos hz))
    (Complex.one_add_ofReal_mul_ne_zero hz hs (hT.eigenvalues_nonneg j))

/-- For positive semidefinite `T`, `Im z > 0` and `0 ≤ Im (z s)`, the deterministic equivalent
`(-z • (1 + s • T))⁻¹` is conjugate to a diagonal matrix. -/
private lemma PosSemidef.resolventDeterministicEquivalent_eq (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) :
    resolventDeterministicEquivalent T s z =
      Unitary.conjStarAlgAut ℂ _ hT.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ (-z * (1 + hT.isHermitian.eigenvalues j * s))⁻¹) := by
  rw [resolventDeterministicEquivalent_def, neg_smul_one_add_smul_eq hT.isHermitian]
  refine inv_eq_right_inv ?_
  rw [← map_mul, diagonal_mul_diagonal, ← map_one (Unitary.conjStarAlgAut ℂ _
    hT.isHermitian.eigenvectorUnitary), ← diagonal_one]
  congr 2
  ext j
  exact mul_inv_cancel₀ (mul_ne_zero (neg_ne_zero.2 (Complex.ne_zero_of_im_pos hz))
    (Complex.one_add_ofReal_mul_ne_zero hz hs (hT.eigenvalues_nonneg j)))

/-- For positive semidefinite `T`, `Im z > 0` and `0 ≤ Im (z s)`, the deterministic equivalent
`(-z • (1 + s • T))⁻¹` has Euclidean operator norm at most `1 / Im z`. -/
theorem PosSemidef.norm_resolventDeterministicEquivalent_le (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) : ‖resolventDeterministicEquivalent T s z‖ ≤ z.im⁻¹ := by
  rw [hT.resolventDeterministicEquivalent_eq hz hs, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  have hz0 := norm_pos_iff.2 (Complex.ne_zero_of_im_pos hz)
  rw [mul_inv, norm_mul, norm_inv, norm_neg, inv_mul_le_iff₀ hz0, ← div_eq_mul_inv]
  exact Complex.norm_inv_one_add_ofReal_mul_le hz hs (hT.eigenvalues_nonneg j)

/-- For positive semidefinite `T`, `Im z > 0` and `0 ≤ Im (z s)`, the normalized trace of the
deterministic equivalent `(-z • (1 + s • T))⁻¹` is `-z⁻¹` times the integral of `(1 + t s)⁻¹`
against the empirical spectral measure of `T`. -/
theorem PosSemidef.inv_mul_trace_resolventDeterministicEquivalent [Nonempty p]
    (hT : T.PosSemidef) (hz : 0 < z.im) (hs : 0 ≤ (z * s).im) :
    (Fintype.card p : ℂ)⁻¹ * (resolventDeterministicEquivalent T s z).trace =
      -z⁻¹ * ∫ t, (1 + (t : ℂ) * s)⁻¹
        ∂(T.spectralMeasure hT.isHermitian : MeasureTheory.Measure ℝ) := by
  rw [hT.resolventDeterministicEquivalent_eq hz hs, integral_spectralMeasure,
    Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.star_mul_self_of_mem hT.isHermitian.eigenvectorUnitary.property, one_mul,
    trace_diagonal, Complex.real_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_inv, inv_neg]
  push_cast
  ring

/-- If `-z • (1 + s • T)` is invertible, the deterministic equivalent `Q = (-z • (1 + s • T))⁻¹`
satisfies `s • (T * Q) = -z⁻¹ • 1 - Q`. -/
theorem smul_mul_resolventDeterministicEquivalent (hQ : IsUnit (-z • (1 + s • T))) :
    s • (T * resolventDeterministicEquivalent T s z) =
      -z⁻¹ • (1 : Matrix p p ℂ) - resolventDeterministicEquivalent T s z := by
  rcases isEmpty_or_nonempty p with hp | hp
  · exact Subsingleton.elim _ _
  have hz : z ≠ 0 := by
    rintro rfl
    simp at hQ
  have h := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hQ)
  rw [← resolventDeterministicEquivalent_def, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul] at h
  rw [← h, smul_smul, neg_mul_neg, inv_mul_cancel₀ hz, one_smul, add_sub_cancel_left]

section Limit

open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} {l : Filter ι} {q : ι → Type*} [∀ i, Fintype (q i)] [∀ i, DecidableEq (q i)]
  [∀ i, Nonempty (q i)] {ν : ProbabilityMeasure ℝ}

/-- Let `Im z > 0`, `s ≠ 0` and `0 ≤ Im (z s)`. If the spectral measures of positive semidefinite
matrices `Tᵢ` tend weakly to `ν`, then the normalized traces of the products of `Tᵢ` with the
deterministic equivalents `(-z • (1 + s • Tᵢ))⁻¹` tend to `-z⁻¹ ∫ t / (1 + t s) dν`. -/
theorem tendsto_inv_mul_trace_mul_resolventDeterministicEquivalent
    {T : ∀ i, Matrix (q i) (q i) ℂ} (hT : ∀ i, (T i).PosSemidef)
    (hν : Tendsto (fun i ↦ (T i).spectralMeasure (hT i).isHermitian) l (𝓝 ν)) (hz : 0 < z.im)
    (hs₀ : s ≠ 0) (hs : 0 ≤ (z * s).im) :
    Tendsto (fun i ↦ (Fintype.card (q i) : ℂ)⁻¹ *
      (T i * resolventDeterministicEquivalent (T i) s z).trace) l
        (𝓝 (-z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * s) ∂(ν : Measure ℝ))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hν₀ := TauCeti.ae_nonneg_of_tendsto_spectralMeasure (.of_forall hT) hν
  have hz₀ := Complex.ne_zero_of_im_pos hz
  have hint : Integrable (fun t : ℝ ↦ (1 + (t : ℂ) * s)⁻¹) (ν : Measure ℝ) :=
    .of_bound (by fun_prop : Measurable fun t : ℝ ↦ (1 + (t : ℂ) * s)⁻¹).aestronglyMeasurable
      (‖z‖ / z.im) (hν₀.mono fun t ht ↦ Complex.norm_inv_one_add_ofReal_mul_le hz hs ht)
  have hker : ∫ t : ℝ, (t : ℂ) / (1 + t * s) ∂(ν : Measure ℝ) =
      s⁻¹ * (1 - ∫ t : ℝ, (1 + (t : ℂ) * s)⁻¹ ∂(ν : Measure ℝ)) := by
    have h : ∀ᵐ t : ℝ ∂(ν : Measure ℝ),
        (t : ℂ) / (1 + t * s) = s⁻¹ * (1 - (1 + (t : ℂ) * s)⁻¹) := hν₀.mono fun t ht ↦ by
      have := Complex.one_add_ofReal_mul_ne_zero hz hs ht
      field_simp
      ring
    rw [integral_congr_ae h, integral_const_mul, integral_sub (integrable_const _) hint]
    simp
  rw [hker]
  refine (((TauCeti.tendsto_integral_inv_one_add_ofReal_mul_const hν hz hs
    (.of_forall fun i ↦ (hT i).ae_mem_Ici_spectralMeasure)).const_sub 1).const_mul
      s⁻¹).const_mul (-z⁻¹) |>.congr fun i ↦ ?_
  have htr := congrArg ((Fintype.card (q i) : ℂ)⁻¹ * trace ·)
    (smul_mul_resolventDeterministicEquivalent ((hT i).isUnit_neg_smul_one_add_smul hz hs))
  simp only [trace_smul, trace_sub, trace_one, smul_eq_mul, mul_sub,
    (hT i).inv_mul_trace_resolventDeterministicEquivalent hz hs] at htr
  refine mul_left_cancel₀ hs₀ ?_
  rw [mul_left_comm s (Fintype.card (q i) : ℂ)⁻¹, htr]
  have hq : (Fintype.card (q i) : ℂ) ≠ 0 := by simp
  field_simp
  ring

end Limit

/-- For positive semidefinite `T` and `Im z > 0`, the deterministic equivalent
`(-z • (1 + s • T))⁻¹` is Lipschitz in the parameter `s` on the region `0 ≤ Im (z s)`, with constant
`|z| ‖T‖ / (Im z)²`. -/
theorem PosSemidef.norm_resolventDeterministicEquivalent_sub_le (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) (hs' : 0 ≤ (z * s').im) :
    ‖resolventDeterministicEquivalent T s z - resolventDeterministicEquivalent T s' z‖ ≤
      ‖z‖ * ‖T‖ * z.im⁻¹ ^ 2 * ‖s - s'‖ := by
  have h : resolventDeterministicEquivalent T s z - resolventDeterministicEquivalent T s' z =
      (z * (s - s')) •
        (resolventDeterministicEquivalent T s z * T * resolventDeterministicEquivalent T s' z) := by
    rw [resolventDeterministicEquivalent_def, resolventDeterministicEquivalent_def,
      Matrix.inv_sub_inv (iff_of_true (hT.isUnit_neg_smul_one_add_smul hz hs)
        (hT.isUnit_neg_smul_one_add_smul hz hs')), ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    module
  rw [h, norm_smul, norm_mul]
  calc _ ≤ ‖z‖ * ‖s - s'‖ * (z.im⁻¹ * ‖T‖ * z.im⁻¹) := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hT.norm_resolventDeterministicEquivalent_le hz hs)
            (norm_nonneg _)))
          (hT.norm_resolventDeterministicEquivalent_le hz hs') (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- The trace form of the Lipschitz bound for the deterministic equivalent in the parameter `s`. -/
private lemma PosSemidef.norm_trace_mul_resolventDeterministicEquivalent_sub_le (B : Matrix p p ℂ)
    (hT : T.PosSemidef) (hz : 0 < z.im) (hs : 0 ≤ (z * s).im) (hs' : 0 ≤ (z * s').im) :
    ‖(B * (resolventDeterministicEquivalent T s z -
      resolventDeterministicEquivalent T s' z)).trace‖ ≤
        Fintype.card p * (‖z‖ * ‖T‖ * ‖B‖ * z.im⁻¹ ^ 2) * ‖s - s'‖ := by
  refine (norm_trace_le_card_mul_l2_opNorm _).trans ((mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (hT.norm_resolventDeterministicEquivalent_sub_le hz hs hs') (norm_nonneg B)))
    (Nat.cast_nonneg _)).trans_eq ?_)
  ring

/-! ### The trace identity -/

section TraceIdentity

variable [DecidableEq n]

/-- The error of the `k`-th column of `Y` in the trace identity for the population covariance `T`
and the test matrix `C`: the difference `n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))`, where `Rₖ` is the
resolvent of the sample covariance of `Y` with its `k`-th column removed. -/
def populationCovarianceColumnError (T : Matrix p p ℂ) (Y : Matrix p n ℂ) (C : Matrix p p ℂ)
    (z : ℂ) (k : n) : ℂ :=
  (Fintype.card n : ℂ)⁻¹ *
    (star (Y.col k) ⬝ᵥ (((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * C) *ᵥ Y.col k) -
      (T * (sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * C).trace)

/-- The defining formula of `Matrix.populationCovarianceColumnError`. -/
theorem populationCovarianceColumnError_def (T : Matrix p p ℂ) (Y : Matrix p n ℂ)
    (C : Matrix p p ℂ) (z : ℂ) (k : n) :
    populationCovarianceColumnError T Y C z k = (Fintype.card n : ℂ)⁻¹ *
      (star (Y.col k) ⬝ᵥ (((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * C) *ᵥ Y.col k) -
        (T * (sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * C).trace) :=
  (rfl)

/-- For the identity population and the test matrix `1`, the column error is the one in the
self-consistent equation of the Marchenko–Pastur law. -/
@[simp]
theorem populationCovarianceColumnError_one_one (Y : Matrix p n ℂ) (z : ℂ) (k : n) :
    populationCovarianceColumnError 1 Y 1 z k = sampleCovarianceResolventColumnError Y z k := by
  rw [populationCovarianceColumnError_def, sampleCovarianceResolventColumnError_def, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

/-- For data `Y = A X` with population covariance `A Aᴴ`, the column error is the centered quadratic
form in the column `xₖ` of `X` with the matrix `n⁻¹ Aᴴ Rₖ C A`, which does not depend on `xₖ`. -/
theorem populationCovarianceColumnError_mul_conjTranspose_mul {m : Type*} [Fintype m]
    (A : Matrix p m ℂ) (X : Matrix m n ℂ) (C : Matrix p p ℂ) (z : ℂ) (k : n) :
    let M := (Fintype.card n : ℂ)⁻¹ •
      (Aᴴ * (sampleCovariance (A * X.updateCol k 0) - z • 1)⁻¹ * C * A)
    populationCovarianceColumnError (A * Aᴴ) (A * X) C z k =
      star (X.col k) ⬝ᵥ (M *ᵥ X.col k) - M.trace := by
  intro M
  have hY : (A * X).updateCol k 0 = A * X.updateCol k 0 := by
    rw [mul_updateCol, mulVec_zero]
  set R := (sampleCovariance (A * X.updateCol k 0) - z • 1)⁻¹
  have hq : star (A *ᵥ X.col k) ⬝ᵥ (R * C) *ᵥ (A *ᵥ X.col k) =
      star (X.col k) ⬝ᵥ (Aᴴ * R * C * A) *ᵥ X.col k := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  have ht : (A * Aᴴ * R * C).trace = (Aᴴ * R * C * A).trace := by
    rw [Matrix.trace_mul_comm _ A]
    simp only [Matrix.mul_assoc]
  rw [populationCovarianceColumnError_def, hY, col_mul_eq_mulVec_col, hq, ht, smul_mulVec,
    dotProduct_smul, trace_smul, smul_eq_mul, smul_eq_mul, mul_sub]

/-- **Trace identity for a population covariance.** Let `S = Y Yᴴ / n`, `R = (S - z • 1)⁻¹`,
`Q = (-z • (1 + s • T))⁻¹` and `C = B Q`. For non-real `z` and every parameter `s` for which
`-z • (1 + s • T)` is invertible, the trace `tr (B (R - Q))` minus `z (s_Y - s) tr (T R C)`, where
`s_Y` is the companion transform, is a weighted sum over the columns of
`n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))` and of the rank-one terms `n⁻¹ tr (T (Rₖ - R) C)`. -/
theorem trace_mul_inv_sampleCovariance_sub_resolventDeterministicEquivalent_sub
    (Y : Matrix p n ℂ) (B : Matrix p p ℂ) (hz : z.im ≠ 0) (hQ : IsUnit (-z • (1 + s • T))) :
    (B * ((sampleCovariance Y - z • 1)⁻¹ - resolventDeterministicEquivalent T s z)).trace -
        z * (companionTransform Y z - s) *
          (T * (sampleCovariance Y - z • 1)⁻¹ *
            (B * resolventDeterministicEquivalent T s z)).trace =
      -∑ k, (1 + (Fintype.card n : ℂ)⁻¹ *
          (star (Y.col k) ⬝ᵥ ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ *ᵥ Y.col k)))⁻¹ *
        (populationCovarianceColumnError T Y (B * resolventDeterministicEquivalent T s z) z k +
          (Fintype.card n : ℂ)⁻¹ * (T * ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ -
            (sampleCovariance Y - z • 1)⁻¹) *
              (B * resolventDeterministicEquivalent T s z)).trace) := by
  set S := sampleCovariance Y
  set R := (S - z • 1)⁻¹ with hR
  set Q := resolventDeterministicEquivalent T s z with hQdef
  set u : n → ℂ := fun k ↦ (1 + (Fintype.card n : ℂ)⁻¹ *
    (star (Y.col k) ⬝ᵥ ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ *ᵥ Y.col k)))⁻¹
  have hu : (Fintype.card n : ℂ) * (z * companionTransform Y z) = -∑ k, u k :=
    card_mul_mul_companionTransform Y hz
  -- The resolvent identity `R - Q = -Q (S + z s T) R`.
  have hres : R - Q = -(Q * (S + (z * s) • T) * R) := by
    rw [← neg_sub Q R, hQdef, resolventDeterministicEquivalent_def, hR, Matrix.inv_sub_inv
      (iff_of_true hQ ((isHermitian_sampleCovariance Y).isUnit_sub_smul_one_of_im_ne_zero hz))]
    congr 3
    module
  -- Each column contributes `uₖ n⁻¹ yₖᴴ Rₖ C yₖ`.
  have hcol (k : n) : star (Y.col k) ⬝ᵥ ((R * (B * Q)) *ᵥ Y.col k) = u k *
      (star (Y.col k) ⬝ᵥ (((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * (B * Q)) *ᵥ
        Y.col k)) := by
    rw [dotProduct_mulVec, dotProduct_mulVec, ← vecMul_vecMul _ R (B * Q),
      star_col_vecMul_inv_sampleCovariance_sub_smul_one Y k hz, ← vecMul_vecMul _ _ (B * Q),
      smul_vecMul, smul_dotProduct, smul_eq_mul]
  have htr : (B * (R - Q)).trace = -(∑ k, (Fintype.card n : ℂ)⁻¹ * (u k * (star (Y.col k) ⬝ᵥ
      (((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * (B * Q)) *ᵥ Y.col k)))) -
        z * s * (T * R * (B * Q)).trace := by
    have h₁ : (B * (Q * (S + (z * s) • T) * R)).trace =
        (S * (R * (B * Q))).trace + z * s * (T * R * (B * Q)).trace := by
      rw [show B * (Q * (S + (z * s) • T) * R) = B * Q * ((S + (z * s) • T) * R) by
        simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.add_mul, Matrix.add_mul,
        trace_add, smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul, Matrix.mul_assoc S]
    rw [hres, Matrix.mul_neg, trace_neg, h₁, trace_sampleCovariance_mul]
    simp only [hcol]
    ring
  have hsY : z * companionTransform Y z = -∑ k, (Fintype.card n : ℂ)⁻¹ * u k := by
    rcases isEmpty_or_nonempty n
    · simp [companionTransform_def]
    · rw [← Finset.mul_sum, ← mul_neg, ← hu, inv_mul_cancel_left₀ (by simp)]
  have hsum : -(∑ k, u k * (populationCovarianceColumnError T Y (B * Q) z k +
      (Fintype.card n : ℂ)⁻¹ * (T * ((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ - R) *
        (B * Q)).trace)) = -(∑ k, (Fintype.card n : ℂ)⁻¹ * (u k * (star (Y.col k) ⬝ᵥ
          (((sampleCovariance (Y.updateCol k 0) - z • 1)⁻¹ * (B * Q)) *ᵥ Y.col k)))) +
            (∑ k, (Fintype.card n : ℂ)⁻¹ * u k) * (T * R * (B * Q)).trace := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [populationCovarianceColumnError_def, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    ring
  rw [hsum, htr, mul_sub, sub_mul, hsY]
  ring

/-- **Error bound in the trace identity for a population covariance.** Suppose that `Im z ≠ 0` and
that `-z • (1 + s • T)` is invertible. Let `R`, `Q`, `C` and `s_Y` be as in the trace identity. If
the column errors `n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))` have modulus at most `ε`, then the average
`n⁻¹ (tr (B (R - Q)) - z (s_Y - s) tr (T R C))` has modulus at most
`(|z| / |Im z|) (ε + ‖T‖ ‖C‖ / (n |Im z|))`. -/
theorem norm_trace_mul_inv_sampleCovariance_sub_resolventDeterministicEquivalent_sub_le [Nonempty n]
    (Y : Matrix p n ℂ) (B : Matrix p p ℂ) (hz : z.im ≠ 0) (hQ : IsUnit (-z • (1 + s • T)))
    {ε : ℝ} (hε : ∀ k,
      ‖populationCovarianceColumnError T Y (B * resolventDeterministicEquivalent T s z) z k‖ ≤ ε) :
    (Fintype.card n : ℝ)⁻¹ *
        ‖(B * ((sampleCovariance Y - z • 1)⁻¹ - resolventDeterministicEquivalent T s z)).trace -
          z * (companionTransform Y z - s) *
            (T * (sampleCovariance Y - z • 1)⁻¹ *
              (B * resolventDeterministicEquivalent T s z)).trace‖ ≤
      ‖z‖ / |z.im| * (ε + (Fintype.card n : ℝ)⁻¹ *
        (‖T‖ * ‖B * resolventDeterministicEquivalent T s z‖ * |z.im|⁻¹)) := by
  have hn : (0 : ℝ) < Fintype.card n := by positivity
  rw [trace_mul_inv_sampleCovariance_sub_resolventDeterministicEquivalent_sub Y B hz hQ, norm_neg,
    inv_mul_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
    (Finset.sum_const _ |>.trans (by rw [Finset.card_univ, nsmul_eq_mul])).le)
  rw [norm_mul]
  refine mul_le_mul
    (norm_inv_one_add_mul_dotProduct_inv_sampleCovariance_updateCol_sub_smul_one_mulVec_le Y k hz)
    ((norm_add_le _ _).trans (add_le_add (hε k) ?_)) (norm_nonneg _) (by positivity)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (norm_trace_mul_inv_sampleCovariance_updateCol_sub_mul_le T Y _ k hz) (by positivity)

/-- **Deterministic equivalent, quantitative form.** Let `T` be positive semidefinite, `Im z > 0`,
and let `s` and `s'` lie in the region `0 ≤ Im (z s)`. If the column errors for the test matrix
`C = B (-z • (1 + s' • T))⁻¹` are at most `ε`, then the average `n⁻¹ tr (B (R - Q))`, where `R` is
the resolvent of the sample covariance of `Y` and `Q = (-z • (1 + s • T))⁻¹`, is controlled by `ε`,
`1 / n` and the distances of the companion transform `s_Y` to `s'` and of `s'` to `s`. The parameter
`s` may depend on `Y`, for instance `s = s_Y`, while the test matrix `C` only involves `s'`. -/
theorem norm_trace_mul_inv_sampleCovariance_sub_resolventDeterministicEquivalent_le [Nonempty n]
    (Y : Matrix p n ℂ) (B : Matrix p p ℂ) (hT : T.PosSemidef) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) (hs' : 0 ≤ (z * s').im) {ε : ℝ} (hε : ∀ k,
      ‖populationCovarianceColumnError T Y (B * resolventDeterministicEquivalent T s' z) z k‖ ≤ ε) :
    (Fintype.card n : ℝ)⁻¹ *
        ‖(B * ((sampleCovariance Y - z • 1)⁻¹ - resolventDeterministicEquivalent T s z)).trace‖ ≤
      ‖z‖ / z.im * (ε + (Fintype.card n : ℝ)⁻¹ * (‖T‖ * ‖B‖ * z.im⁻¹ ^ 2)) +
        Fintype.card p / Fintype.card n * (‖z‖ * ‖T‖ * ‖B‖ * z.im⁻¹ ^ 2) *
          (‖companionTransform Y z - s'‖ + ‖s' - s‖) := by
  have hR := (isHermitian_sampleCovariance Y).l2_opNorm_inv_sub_smul_one_le hz.ne'
  have hQ := hT.norm_resolventDeterministicEquivalent_le hz hs'
  have h := norm_trace_mul_inv_sampleCovariance_sub_resolventDeterministicEquivalent_sub_le Y B
    hz.ne' (hT.isUnit_neg_smul_one_add_smul hz hs') hε
  simp only [RCLike.im_eq_complex_im, abs_of_pos hz] at h hR
  have hC : ‖B * resolventDeterministicEquivalent T s' z‖ ≤ ‖B‖ * z.im⁻¹ :=
    (norm_mul_le _ _).trans (by gcongr)
  set R := (sampleCovariance Y - z • 1)⁻¹
  set C := B * resolventDeterministicEquivalent T s' z
  set δ := z * (companionTransform Y z - s') * (T * R * C).trace
  -- Replace `s` by `s'` in `Q`, and remove the term `δ` of the trace identity.
  have hsplit : (B * (R - resolventDeterministicEquivalent T s z)).trace =
      ((B * (R - resolventDeterministicEquivalent T s' z)).trace - δ) + δ +
        (B * (resolventDeterministicEquivalent T s' z -
          resolventDeterministicEquivalent T s z)).trace := by
    rw [sub_add_cancel, ← trace_add, ← Matrix.mul_add, sub_add_sub_cancel]
  have hδ : ‖δ‖ ≤
      Fintype.card p * (‖z‖ * ‖T‖ * ‖B‖ * z.im⁻¹ ^ 2) * ‖companionTransform Y z - s'‖ := by
    have hTRC : ‖(T * R * C).trace‖ ≤ Fintype.card p * (‖T‖ * z.im⁻¹ * (‖B‖ * z.im⁻¹)) :=
      (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul ((norm_mul_le _ _).trans (by gcongr)) hC (norm_nonneg _) (by positivity)))
        (Nat.cast_nonneg _))
    rw [norm_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left hTRC (by positivity)).trans_eq ?_
    ring
  have hB := hT.norm_trace_mul_resolventDeterministicEquivalent_sub_le B hz hs' hs
  have h₁ : (Fintype.card n : ℝ)⁻¹ *
      ‖(B * (R - resolventDeterministicEquivalent T s' z)).trace - δ‖ ≤
      ‖z‖ / z.im * (ε + (Fintype.card n : ℝ)⁻¹ * (‖T‖ * ‖B‖ * z.im⁻¹ ^ 2)) := by
    refine h.trans ?_
    have : ‖T‖ * ‖C‖ * z.im⁻¹ ≤ ‖T‖ * ‖B‖ * z.im⁻¹ ^ 2 := by
      calc _ ≤ ‖T‖ * (‖B‖ * z.im⁻¹) * z.im⁻¹ := by gcongr
        _ = _ := by ring
    gcongr
  rw [hsplit]
  calc _ ≤ (Fintype.card n : ℝ)⁻¹ *
        (‖(B * (R - resolventDeterministicEquivalent T s' z)).trace - δ‖ + ‖δ‖ +
          ‖(B * (resolventDeterministicEquivalent T s' z -
            resolventDeterministicEquivalent T s z)).trace‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
        rw [mul_add, mul_add, add_assoc]
        refine add_le_add h₁ ((add_le_add (mul_le_mul_of_nonneg_left hδ (by positivity))
          (mul_le_mul_of_nonneg_left hB (by positivity))).trans_eq ?_)
        ring

end TraceIdentity

end Matrix
