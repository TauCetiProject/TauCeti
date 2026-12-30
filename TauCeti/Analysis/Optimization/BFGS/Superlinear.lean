/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.BFGS.Basic
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.RelativeNormBound
import TauCeti.Analysis.InnerProductSpace.SecantTerm
import TauCeti.Analysis.Matrix.LogDet.TraceInequality
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.QuasiNewton.TraceDet
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Superlinear convergence of the BFGS method

Let positive definite matrices `B k` be related by BFGS updates along steps `s k` with gradient
changes `y k`, and let `H` be a positive definite matrix. If `‖y k - H (s k)‖ ≤ δ k ‖s k‖` with
`∑ δ k` convergent, then the *Dennis–Moré condition* `‖(B k - H) (s k)‖ / ‖s k‖ → 0` holds. The
matrices `B k` themselves need not converge to `H`.

For `H = 1` the proof follows `ψ k = trace (B k) - log (det (B k))`. The update changes `ψ` by
`Φ (y k) - Φ (B k (s k))`, where `Φ b = ‖b‖² / ⟪b, s k⟫ - log (⟪b, s k⟫ / ‖s k‖²) - 1`
(`Matrix.trace_sub_log_det_bfgsUpdate`). The first term is at most a multiple of `δ k`, the
second is nonnegative, and `ψ` is bounded below. So the terms `Φ (B k (s k))` are summable, and a
small value of `Φ` forces `B k (s k)` to be close to `s k`
(`TauCeti.norm_sub_le_sqrt_mul_of_inner_pos`). The general case reduces to this one by the change of
variables with `H ^ (-1/2)`.

Along a run of the BFGS method that converges to a point `x⋆` with positive definite Hessian,
Lipschitz at `x⋆`, the hypothesis on `y k` holds with `δ k` a multiple of
`‖x (k + 1) - x⋆‖ + ‖x k - x⋆‖`. So if `∑ ‖x k - x⋆‖` converges, then the Dennis–Moré condition
holds with the Hessian at `x⋆`. It follows that `x⋆` is a stationary point, that unit steps are
eventually Wolfe steps, and that taking them gives superlinear convergence.

## Main results

* `Matrix.tendsto_norm_sub_div_of_bfgsUpdate`: the Dennis–Moré condition for a sequence of BFGS
  updates with summable relative errors.
* `TauCeti.IsBFGSRun.superlinear`: the Dennis–Moré condition, the acceptance of the unit step and
  superlinear convergence for a run of the BFGS method.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, §6.4:
  Assumption 6.2 and (6.52), p. 156, and Theorem 6.6 with its proof, pp. 158–160.
* J. E. Dennis and J. J. Moré, *A characterization of superlinear convergence and its application
  to quasi-Newton methods*, Math. Comp. 28 (1974), 549–560.
-/

public section

open Filter Topology
open scoped Gradient RealInnerProductSpace Matrix MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Matrix

/-- `Matrix.trace_sub_log_det_bfgsUpdate` for vectors of Euclidean space. -/
private theorem trace_sub_log_det_bfgsUpdate_ofLp {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (hdet : B.det ≠ 0) {s y : EuclideanSpace ℝ ι} (hs : ⟪toEuclideanCLM (𝕜 := ℝ) B s, s⟫ ≠ 0)
    (hsy : ⟪y, s⟫ ≠ 0) :
    (bfgsUpdate B s.ofLp y.ofLp).trace - Real.log (bfgsUpdate B s.ofLp y.ofLp).det =
      B.trace - Real.log B.det + (‖y‖ ^ 2 / ⟪y, s⟫ - Real.log (⟪y, s⟫ / ‖s‖ ^ 2) - 1) -
        (‖toEuclideanCLM (𝕜 := ℝ) B s‖ ^ 2 / ⟪toEuclideanCLM (𝕜 := ℝ) B s, s⟫ -
          Real.log (⟪toEuclideanCLM (𝕜 := ℝ) B s, s⟫ / ‖s‖ ^ 2) - 1) := by
  simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_toEuclideanCLM] at hs hsy ⊢
  rw [dotProduct_comm] at hsy
  rw [trace_sub_log_det_bfgsUpdate hB hdet hs hsy,
    dotProduct_comm s.ofLp y.ofLp]

/-- The Dennis–Moré condition for a sequence of BFGS updates whose gradient changes are nearly equal
to the steps. -/
private theorem tendsto_norm_sub_div_of_bfgsUpdate_one {B : ℕ → Matrix ι ι ℝ}
    {s y : ℕ → EuclideanSpace ℝ ι} {δ : ℕ → ℝ} (hB : ∀ k, (B k).PosDef)
    (hupd : ∀ k, B (k + 1) = bfgsUpdate (B k) (s k).ofLp (y k).ofLp) (hδ : Summable δ)
    (hδ0 : ∀ k, 0 ≤ δ k) (hδ1 : ∀ k, δ k ≤ 1 / 2) (h : ∀ k, ‖y k - s k‖ ≤ δ k * ‖s k‖) :
    Tendsto (fun k ↦ ‖toEuclideanCLM (𝕜 := ℝ) (B k) (s k) - s k‖ / ‖s k‖) atTop (𝓝 0) := by
  set ψ : ℕ → ℝ := fun k ↦ (B k).trace - Real.log (B k).det with hψ
  set a : ℕ → ℝ := fun k ↦ 9 * δ k - (ψ (k + 1) - ψ k)
  -- The terms `a k` are nonnegative and control the Dennis–Moré quotients.
  have hstep (k : ℕ) : 0 ≤ a k ∧ ‖toEuclideanCLM (𝕜 := ℝ) (B k) (s k) - s k‖ / ‖s k‖ ≤
      √(a k) * (3 + 2 * √(a k)) := by
    by_cases hs : s k = 0
    · have : ψ (k + 1) = ψ k := by simp [hψ, hupd k, hs]
      have ha0 : 0 ≤ a k := by linarith [hδ0 k]
      refine ⟨ha0, ?_⟩
      rw [hs, norm_zero, div_zero]
      positivity
    have hsn : 0 < ‖s k‖ := norm_pos_iff.2 hs
    have hinner : 0 < ⟪toEuclideanCLM (𝕜 := ℝ) (B k) (s k), s k⟫ := by
      rw [real_inner_comm, inner_toEuclideanCLM]
      simpa using (hB k).dotProduct_mulVec_pos (x := (s k).ofLp) (by simpa using hs)
    have hys : 0 < ⟪y k, s k⟫ :=
      (mul_pos (by linarith [hδ1 k]) (pow_pos hsn 2)).trans_le
        (TauCeti.mul_norm_sq_le_inner_of_norm_sub_le (h k))
    have hid := trace_sub_log_det_bfgsUpdate_ofLp (hB k).isHermitian.isSymm (hB k).det_pos.ne'
      hinner.ne' hys.ne'
    rw [← hupd k] at hid
    have hy := TauCeti.norm_sq_div_inner_sub_log_sub_one_le hs (by linarith [hδ1 k]) (h k)
    have hy9 : δ k * (4 + δ k) / (1 - δ k) ≤ 9 * δ k := by
      rw [div_le_iff₀ (by linarith [hδ1 k])]
      nlinarith [hδ0 k, hδ1 k]
    have hnn := TauCeti.norm_sq_div_inner_sub_log_sub_one_nonneg hinner
    have hle : ‖toEuclideanCLM (𝕜 := ℝ) (B k) (s k)‖ ^ 2 /
        ⟪toEuclideanCLM (𝕜 := ℝ) (B k) (s k), s k⟫ -
          Real.log (⟪toEuclideanCLM (𝕜 := ℝ) (B k) (s k), s k⟫ / ‖s k‖ ^ 2) - 1 ≤ a k := by
      linarith
    refine ⟨hnn.trans hle, (div_le_iff₀ hsn).2 ?_⟩
    refine (TauCeti.norm_sub_le_sqrt_mul_of_inner_pos hinner).trans ?_
    gcongr
  -- `ψ k` stays above the dimension, so the sum of the terms `a k` telescopes to a bounded one.
  have hlow (k : ℕ) : 0 ≤ ψ k := by
    have hlog := (hB k).log_re_det_le_re_trace_sub_card
    simp only [RCLike.re_to_real] at hlog
    linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hsum := (TauCeti.summable_and_tsum_le_sub_of_add_le
    (e := fun k ↦ ψ k - 9 * ∑ i ∈ Finset.range k, δ i) (m := -(9 * ∑' i, δ i))
    (fun k ↦ (hstep k).1) (fun k ↦ by rw [Finset.sum_range_succ]; linarith)
    fun k ↦ by linarith [hlow k, hδ.sum_le_tsum (Finset.range k) fun i _ ↦ hδ0 i]).1
  have hlim : Tendsto (fun k ↦ √(a k) * (3 + 2 * √(a k))) atTop (𝓝 0) := by
    have := hsum.tendsto_atTop_zero.sqrt
    simpa using this.mul ((this.const_mul 2).const_add 3)
  exact squeeze_zero (fun k ↦ by positivity) (fun k ↦ (hstep k).2) hlim

/-- The Dennis–Moré quotient of `M` and `H` at `v` is at most a multiple of the quotient of
`Pᵀ M P` and the identity at `Q v`, when `P Q = 1` and `Pᵀ H P = 1`. -/
private theorem norm_sub_div_le_of_transpose_mul_mul_eq_one {P Q H : Matrix ι ι ℝ}
    (hPQ : P * Q = 1) (hPH : Pᵀ * H * P = 1) (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ‖toEuclideanCLM (𝕜 := ℝ) M v - toEuclideanCLM (𝕜 := ℝ) H v‖ / ‖v‖ ≤
      ‖toEuclideanCLM (𝕜 := ℝ) Qᵀ‖ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ *
        (‖toEuclideanCLM (𝕜 := ℝ) (Pᵀ * M * P) (toEuclideanCLM (𝕜 := ℝ) Q v) -
          toEuclideanCLM (𝕜 := ℝ) Q v‖ / ‖toEuclideanCLM (𝕜 := ℝ) Q v‖) := by
  let T : Matrix ι ι ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := toEuclideanCLM (𝕜 := ℝ)
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hT (A C : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) : T A (T C w) = T (A * C) w := by
    simp only [T, map_mul]; rfl
  have h1T (w : EuclideanSpace ℝ ι) : T 1 w = w := by simp only [T, map_one]; rfl
  have hQP : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  have hQv : ‖T Q v‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦ hv <| by
    rw [← h1T v, ← hPQ, ← hT, h0, map_zero]
  have hM (A : Matrix ι ι ℝ) : T (Pᵀ * A * P) (T Q v) = T Pᵀ (T A v) := by
    rw [hT, hT, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hQ : T Q v = T Pᵀ (T H v) := by rw [← hM, hPH, h1T]
  set e := ‖T (Pᵀ * M * P) (T Q v) - T Q v‖ with he
  -- `Qᵀ` takes the difference in the new variables back to `M v - H v`.
  have h1 : ‖T M v - T H v‖ ≤ ‖T Qᵀ‖ * e := by
    rw [he, hM, hQ, ← map_sub]
    simpa only [hT Qᵀ, hQP, h1T] using (T Qᵀ).le_opNorm (T Pᵀ (T M v - T H v))
  rw [div_le_iff₀ (norm_pos_iff.2 hv)]
  calc ‖T M v - T H v‖ ≤ ‖T Qᵀ‖ * (e / ‖T Q v‖) * ‖T Q v‖ := by
        rwa [mul_assoc, div_mul_cancel₀ _ hQv]
    _ ≤ ‖T Qᵀ‖ * (e / ‖T Q v‖) * (‖T Q‖ * ‖v‖) := by
        gcongr
        exact (T Q).le_opNorm v
    _ = ‖T Qᵀ‖ * ‖T Q‖ * (e / ‖T Q v‖) * ‖v‖ := by ring

/-- **The Dennis–Moré condition for BFGS updates** (Nocedal–Wright, Theorem 6.6). Let positive
definite matrices `B k` be related, for large `k`, by BFGS updates along steps `s k` with gradient
changes `y k`, let `H` be positive definite, and let `‖y k - H (s k)‖ ≤ δ k ‖s k‖` for large `k`,
with `∑ δ k` convergent. Then `‖B k (s k) - H (s k)‖ / ‖s k‖ → 0`. Steps `s k = 0` are allowed; the
quotient is then `0`. -/
theorem tendsto_norm_sub_div_of_bfgsUpdate {B : ℕ → Matrix ι ι ℝ} {H : Matrix ι ι ℝ}
    {s y : ℕ → EuclideanSpace ℝ ι} {δ : ℕ → ℝ} (hH : H.PosDef) (hB : ∀ᶠ k in atTop, (B k).PosDef)
    (hupd : ∀ᶠ k in atTop, B (k + 1) = bfgsUpdate (B k) (s k).ofLp (y k).ofLp) (hδ : Summable δ)
    (h : ∀ᶠ k in atTop, ‖y k - toEuclideanCLM (𝕜 := ℝ) H (s k)‖ ≤ δ k * ‖s k‖) :
    Tendsto (fun k ↦ ‖toEuclideanCLM (𝕜 := ℝ) (B k) (s k) - toEuclideanCLM (𝕜 := ℝ) H (s k)‖ /
      ‖s k‖) atTop (𝓝 0) := by
  -- A change of variables `P` with `Pᵀ H P = 1`, and its inverse `Q`.
  obtain ⟨P, Q, hPQ, hPH⟩ : ∃ P Q : Matrix ι ι ℝ, P * Q = 1 ∧ Pᵀ * H * P = 1 := by
    refine ⟨(CFC.sqrt H)⁻¹, CFC.sqrt H, nonsing_inv_mul _ hH.isUnit_det_sqrt, ?_⟩
    rw [← conjTranspose_eq_transpose_of_trivial, hH.conjTranspose_inv_sqrt_mul_mul_inv_sqrt]
  let T : Matrix ι ι ℝ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := toEuclideanCLM (𝕜 := ℝ)
  -- In the new variables `H` becomes the identity, and `B k` becomes `Pᵀ (B k) P`.
  have hT (A C : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : T A (T C v) = T (A * C) v := by
    simp only [T, map_mul]; rfl
  have hPQv (v : EuclideanSpace ℝ ι) : T P (T Q v) = v := by
    rw [hT, hPQ]; simp only [T, map_one]; rfl
  have hQ (v : EuclideanSpace ℝ ι) : T Q v = T Pᵀ (T H v) := by
    rw [hT, ← Matrix.mul_one (Pᵀ * H), ← hPQ, ← Matrix.mul_assoc, hPH, Matrix.one_mul]
  have hPv (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ‖T P‖ * ‖T Q v‖ := by
    simpa only [hPQv] using (T P).le_opNorm (T Q v)
  -- The error in the new variables is at most `C |δ k|`.
  set C := ‖T Pᵀ‖ * ‖T P‖
  have hδ' : Summable fun k ↦ C * |δ k| := hδ.abs.mul_left C
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hB.and (hupd.and (h.and
    (hδ'.tendsto_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)))))
  have key := tendsto_norm_sub_div_of_bfgsUpdate_one (B := fun k ↦ Pᵀ * B (k + N) * P)
    (s := fun k ↦ T Q (s (k + N))) (y := fun k ↦ T Pᵀ (y (k + N)))
    (δ := fun k ↦ C * |δ (k + N)|) (fun k ↦ ?_) (fun k ↦ ?_) ((summable_nat_add_iff N).2 hδ')
    (fun k ↦ by positivity) (fun k ↦ (hN _ (Nat.le_add_left N k)).2.2.2) (fun k ↦ ?_)
  · -- Return to the original variables.
    exact (tendsto_add_atTop_iff_nat N).1 (squeeze_zero (fun k ↦ by positivity)
      (fun k ↦ norm_sub_div_le_of_transpose_mul_mul_eq_one hPQ hPH (B (k + N)) (s (k + N)))
      (by simpa only [mul_zero] using key.const_mul (‖T Qᵀ‖ * ‖T Q‖)))
  · exact ((hN _ (Nat.le_add_left N k)).1.conjTranspose_mul_mul_same
      (mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one Q hPQ)))
  · rw [Nat.add_right_comm, (hN _ (Nat.le_add_left N k)).2.1]
    simp only [T, ofLp_toEuclideanCLM, bfgsUpdate_transpose_mul_mul, mulVec_mulVec, hPQ, one_mulVec]
  · rw [hQ, ← map_sub]
    calc _ ≤ ‖T Pᵀ‖ * ‖y (k + N) - T H (s (k + N))‖ := (T Pᵀ).le_opNorm _
      _ ≤ ‖T Pᵀ‖ * (|δ (k + N)| * (‖T P‖ * ‖T Q (s (k + N))‖)) := by
          gcongr
          exact ((hN _ (Nat.le_add_left N k)).2.2.1.trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))).trans
              (mul_le_mul_of_nonneg_left (hPv _) (abs_nonneg _))
      _ = C * |δ (k + N)| * ‖T Pᵀ (T H (s (k + N)))‖ := by rw [← hQ]; ring

end Matrix

namespace TauCeti

open Matrix

/-- **Superlinear convergence of the BFGS method** (Nocedal–Wright, Theorem 6.6). Let `f` be `C²`,
let `x k` be the points of a BFGS run with Wolfe steps, `c₁ < 1/2` and `0 < c₂ < 1`, let
`∑ ‖x k - x⋆‖` converge, and let the Hessian of `f` be positive definite at `x⋆` and Lipschitz
at `x⋆`. Then the matrices satisfy the Dennis–Moré condition
`‖(B k - ∇² f x⋆) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ → 0`, the unit step is eventually a Wolfe
step, and if `α k = 1` eventually, then `‖x (k + 1) - x⋆‖ / ‖x k - x⋆‖ → 0`. The point `x⋆` is
stationary by `TauCeti.IsBFGSRun.gradient_eq_zero_of_tendsto`. -/
theorem IsBFGSRun.superlinear {f : EuclideanSpace ℝ ι → ℝ} {c₁ c₂ : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {α : ℕ → ℝ} {xs : EuclideanSpace ℝ ι}
    (hrun : IsBFGSRun f c₁ c₂ x B α) (hc₁ : c₁ < 1 / 2) (hc₂ : 0 < c₂) (hc₂' : c₂ < 1)
    (hf : ContDiff ℝ 2 f)
    (hpd : ∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ f) xs v, v⟫)
    (hlip : ∃ L : ℝ, ∀ᶠ y in 𝓝 xs,
      ‖fderiv ℝ (∇ f) y - fderiv ℝ (∇ f) xs‖ ≤ L * ‖y - xs‖)
    (hsum : Summable fun k ↦ ‖x k - xs‖) :
    Tendsto (fun k ↦ ‖toEuclideanCLM (𝕜 := ℝ) (B k) (x (k + 1) - x k) -
        fderiv ℝ (∇ f) xs (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, IsWolfeStep f c₁ c₂ (x k) (bfgsDirection (B k) (∇ f (x k))) 1) ∧
      ((∀ᶠ k in atTop, α k = 1) →
        Tendsto (fun k ↦ ‖x (k + 1) - xs‖ / ‖x k - xs‖) atTop (𝓝 0)) := by
  have hdg : Differentiable ℝ (∇ f) := (hf.gradient_right le_rfl).differentiable one_ne_zero
  have hlim : Tendsto x atTop (𝓝 xs) := tendsto_iff_norm_sub_tendsto_zero.2 hsum.tendsto_atTop_zero
  suffices hdm : Tendsto (fun k ↦ ‖toEuclideanCLM (𝕜 := ℝ) (B k) (x (k + 1) - x k) -
      fderiv ℝ (∇ f) xs (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0) from
    ⟨hdm, hrun.eventually_isWolfeStep_one_and_superlinear hc₁ hc₂ hf hlim
      (hrun.gradient_eq_zero_of_tendsto hc₂' hdg.continuous.continuousAt hlim hpd hdm) hpd hdm⟩
  -- The matrix `H` of the Hessian at `x⋆` is positive definite.
  obtain ⟨H, hH⟩ : ∃ H : Matrix ι ι ℝ, toEuclideanCLM (𝕜 := ℝ) H = fderiv ℝ (∇ f) xs :=
    (toEuclideanCLM (𝕜 := ℝ)).surjective _
  have hHpd : H.PosDef := by
    have hsymm := isSymmetric_of_hasFDerivAt_gradient
      (.of_forall fun y ↦ hf.differentiable two_ne_zero y) (hdg xs).hasFDerivAt
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun v hv ↦ ?_⟩
    · refine EquivLike.injective (toEuclideanCLM (n := ι) (𝕜 := ℝ)) ?_
      rw [← star_eq_conjTranspose, map_star, hH]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hsymm
    · have := hpd (WithLp.toLp 2 v) (by simpa using hv)
      rwa [← hH, real_inner_comm, inner_toEuclideanCLM, ← star_trivial v] at this
  rw [← hH]
  -- Near `x⋆` the gradient changes satisfy the secant equation of `H` up to a summable error.
  obtain ⟨L, hL⟩ := hlip
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hL
  have hmem : ∀ᶠ k in atTop, ‖x k - xs‖ ≤ r := by
    filter_upwards [hlim.eventually (Metric.closedBall_mem_nhds xs hr)] with k hk
    simpa [dist_eq_norm] using hk
  refine tendsto_norm_sub_div_of_bfgsUpdate (y := fun k ↦ ∇ f (x (k + 1)) - ∇ f (x k))
    (δ := fun k ↦ |L| * (‖x (k + 1) - xs‖ + ‖x k - xs‖)) hHpd (.of_forall (hrun.posDef hc₂'))
    (.of_forall hrun.update) ((((summable_nat_add_iff 1).2 hsum).add hsum).mul_left _) ?_
  filter_upwards [hmem, (tendsto_add_atTop_nat 1).eventually hmem] with k hk hk'
  have hrem := norm_sub_sub_fderiv_sub_le_mul (fun y _ ↦ hdg y) (fun y hy ↦ hball hy) hk' hk
  rw [add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right] at hrem
  rw [hH]
  refine hrem.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact mul_le_mul (le_abs_self L) (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
    (le_max_of_le_left (norm_nonneg _)) (abs_nonneg L)

end TauCeti
