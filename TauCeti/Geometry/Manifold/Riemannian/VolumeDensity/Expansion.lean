/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Derivative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness

/-!
# Curvature correction to the exponential volume density

The volume density in normal coordinates is the square root of the determinant of the
exponential pullback metric. The derivative of this matrix function at the identity is half
the trace. The Ricci tensor and its covariant derivative give the quadratic and cubic
corrections, respectively.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Asymptotics Bundle CovariantDerivative Filter Metric Set
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace TauCeti.Manifold

private theorem exists_abs_sqrt_det_sub_trace_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ δ > 0, ∃ C > 0, ∀ A : Matrix ι ι ℝ, ‖A - 1‖ < δ →
      |Real.sqrt A.det - 1 - Matrix.trace (A - 1) / 2| ≤ C * ‖A - 1‖ ^ 2 := by
  have hdet : (1 : Matrix ι ι ℝ).det ≠ 0 := by simp
  have hf : ContDiffAt ℝ 2 (fun A : Matrix ι ι ℝ ↦ Real.sqrt A.det) 1 :=
    Matrix.contDiff_det.contDiffAt.sqrt hdet
  have hF := (Matrix.hasFDerivAt_det_one (n := ι) (𝕜 := ℝ)).sqrt hdet
  obtain ⟨C, hC, hTaylor⟩ := (hf.isBigO_sub_sum_iteratedFDeriv (n := 1)).exists_pos
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hTaylor.bound
  refine ⟨δ, hδ, C, hC, fun A hA ↦ ?_⟩
  have h := hbound A (by simpa only [Metric.mem_ball, dist_eq_norm] using hA)
  have htrace : (((1 / 2 : ℝ) • Matrix.traceCLM ι ℝ ℝ) (A - 1)) = Matrix.trace (A - 1) / 2 := by
    -- Evaluate the scalar multiple on the direction before rewriting the trace.
    change (1 / 2 : ℝ) * Matrix.traceCLM ι ℝ ℝ (A - 1) = _
    rw [Matrix.traceCLM_apply]
    ring
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hF.fderiv, Matrix.det_one,
    Real.sqrt_one, mul_one, smul_eq_mul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 2)] at h
  -- View the scalar-valued derivative as a continuous linear map to evaluate it.
  change |Real.sqrt A.det - (1 + 1 * (((1 / 2 : ℝ) • Matrix.traceCLM ι ℝ ℝ) (A - 1)))| ≤ _ at h
  rw [htrace, one_mul, ← sub_sub] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem opNorm_matrix_le_of_entry_remainder {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    {t C K : ℝ} (ht₁ : t ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hQ : ∀ i j, |Q i j| ≤ K * t ^ 2) (herr : ∀ i j, |A i j + Q i j| ≤ C * t ^ 3) :
    ‖A‖ ≤ n * (C + K) * t ^ 2 := by
  calc
    _ ≤ Fintype.card (Fin n) * ((C + K) * t ^ 2) := by
      apply Matrix.linfty_opNorm_le_card_mul_of_norm_apply_le (by positivity)
      intro i j
      rw [Real.norm_eq_abs]
      calc
        |A i j| ≤ |A i j + Q i j| + |Q i j| := by
          simpa only [add_sub_cancel_right] using abs_sub (A i j + Q i j) (Q i j)
        _ ≤ C * t ^ 3 + K * t ^ 2 := add_le_add (herr i j) (hQ i j)
        _ ≤ _ := by
          rw [add_mul]
          apply add_le_add_left (mul_le_mul_of_nonneg_left ?_ hC)
          rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) ht₁
    _ = _ := by simp [mul_assoc]

omit [I.Boundaryless] in
private theorem abs_half_trace_add_ricci_le (p : M) (v : TangentSpace I p) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) (A : Matrix (Fin n) (Fin n) ℝ)
    {C₄ : ℝ} (hdiag : ∀ i,
      let cov := leviCivitaConnection I M
      |A i i + (1 / 3 : ℝ) * inner ℝ (cov.curvatureTensor p (b i) v v) (b i) +
        (1 / 6 : ℝ) * inner ℝ (cov.derivCurvatureTensor cov p v (b i) v v) (b i)| ≤
          C₄ * ‖v‖ ^ 4) :
    let cov := leviCivitaConnection I M
    |Matrix.trace A / 2 + cov.ricciTensor p v v / 6 + cov.derivRicciTensor p v v v / 12| ≤
      n * C₄ / 2 * ‖v‖ ^ 4 := by
  let cov := leviCivitaConnection I M
  -- Use the same connection in the trace and in the two curvature contractions.
  change |Matrix.trace A / 2 + cov.ricciTensor p v v / 6 +
    cov.derivRicciTensor p v v v / 12| ≤ _
  rw [show Matrix.trace A / 2 +
      cov.ricciTensor p v v / 6 + cov.derivRicciTensor p v v v / 12 =
      (∑ i : Fin n, (A i i +
        (1 / 3 : ℝ) * inner ℝ (cov.curvatureTensor p (b i) v v) (b i) +
        (1 / 6 : ℝ) * inner ℝ (cov.derivCurvatureTensor cov p v (b i) v v) (b i))) / 2 by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [cov.ricciTensor_eq_sum_inner p b, ← cov.sum_inner_derivCurvatureTensor_eq_derivRicciTensor
      p b v v v]
    simp only [real_inner_comm (b _)]; ring]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
  calc
    _ ≤ ∑ _i : Fin n, C₄ * ‖v‖ ^ 4 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hdiag i)
    _ = _ := by simp; ring

/-- In a sufficiently small tangent ball, the exponential volume density equals
`1 - Ric(v,v)/6 - (∇ᵥ Ric)(v,v)/12` with an error bounded by a constant times `‖v‖⁴`.
The radius and error constant depend on the centre but not the tangent vector. -/
theorem exists_abs_normDet_mfderiv_riemannianExp_sub_add_derivRicciTensor_le (p : M) :
    ∃ r > 0, ∃ C > 0, Metric.ball (0 : TangentSpace I p) r ⊆ expDomain I M p ∧
      ∀ v ∈ Metric.ball (0 : TangentSpace I p) r,
        |LinearMap.normDet
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v).toLinearMap - 1 +
          (leviCivitaConnection I M).ricciTensor p v v / 6 +
          (leviCivitaConnection I M).derivRicciTensor p v v v / 12| ≤ C * ‖v‖ ^ 4 := by
  classical
  let : NormedAddCommGroup (TangentSpace I p →L[ℝ] TangentSpace I p) := inferInstance
  let : NormedSpace ℝ (TangentSpace I p →L[ℝ] TangentSpace I p) := inferInstance
  let : NormedAddCommGroup
      (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p) := inferInstance
  let : NormedSpace ℝ
      (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p) := inferInstance
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  let cov := leviCivitaConnection I M
  let F (v : TangentSpace I p) : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  let G := fun v ↦ Matrix.gram ℝ (fun i ↦ F v (b i))
  let n := Module.finrank ℝ (TangentSpace I p)
  let R := cov.curvatureTensorCLM p
  obtain ⟨r₃, hr₃, C₃, hC₃, _, h₃⟩ := exists_abs_inner_mfderiv_riemannianExp_sub_le (I := I) p
  obtain ⟨r₄, hr₄, C₄, hC₄, hdom, h₄⟩ :=
    exists_abs_inner_mfderiv_riemannianExp_sub_add_derivCurvatureTensor_le (I := I) p
  obtain ⟨δ, hδ, B, hB, hdet⟩ := exists_abs_sqrt_det_sub_trace_le (Fin n)
  let K : ℝ := n * (C₃ + ‖R‖ / 3)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let r := min r₄ (min r₃ (min 1 (δ / (K + 1))))
  have hr₄' : r ≤ r₄ := min_le_left ..
  have hr₃' : r ≤ r₃ := (min_le_right ..).trans (min_le_left ..)
  have hr₁' : r ≤ 1 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hrδ' : r ≤ δ / (K + 1) :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨r, by dsimp [r]; positivity, B * K ^ 2 + n * C₄ / 2 + 1, by positivity,
    (Metric.ball_subset_ball hr₄').trans hdom, fun v hv ↦ ?_⟩
  have hvn := mem_ball_zero_iff.mp hv
  have hv₁ : ‖v‖ ≤ 1 := hvn.le.trans hr₁'
  have hv₃ := Metric.ball_subset_ball hr₃' hv
  have hv₄ := Metric.ball_subset_ball hr₄' hv
  have hGnorm : ‖G v - 1‖ ≤ K * ‖v‖ ^ 2 := by
    let Q : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ (1 / 3 : ℝ) * inner ℝ (R (b i) v v) (b j)
    apply opNorm_matrix_le_of_entry_remainder (G v - 1) Q hv₁ hC₃.le
      (show 0 ≤ ‖R‖ / 3 by positivity)
    · intro i j
      have hR₁ : ‖R (b i)‖ ≤ ‖R‖ := by
        simpa [b.orthonormal.norm_eq_one] using R.le_opNorm (b i)
      have hR₂ := (R (b i)).le_opNorm v
      have hR₃ := (R (b i) v).le_opNorm v
      have hentry : |inner ℝ (R (b i) v v) (b j)| ≤ ‖R‖ * ‖v‖ ^ 2 := calc
        _ ≤ ‖R (b i) v v‖ := by
          simpa [b.orthonormal.norm_eq_one] using abs_real_inner_le_norm (R (b i) v v) (b j)
        _ ≤ ‖R (b i) v‖ * ‖v‖ := hR₃
        _ ≤ ‖R‖ * ‖v‖ ^ 2 := by
          rw [pow_two, ← mul_assoc]
          gcongr
          exact hR₂.trans (mul_le_mul_of_nonneg_right hR₁ (norm_nonneg v))
      dsimp only [Q]
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left hentry (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    · intro i j
      have hcoef := h₃ v hv₃ (b i) (b j)
      rw [b.orthonormal.norm_eq_one, mul_one, b.orthonormal.norm_eq_one, mul_one,
        orthonormal_iff_ite.mp b.orthonormal] at hcoef
      simpa only [F, G, Q, Matrix.sub_apply, Matrix.gram_apply, Matrix.one_apply, R, cov,
        CovariantDerivative.curvatureTensorCLM_apply] using! hcoef
  have hnear : ‖G v - 1‖ < δ := by
    have hsq : ‖v‖ ^ 2 ≤ ‖v‖ := by
      rw [pow_two]
      exact mul_le_of_le_one_right (norm_nonneg v) hv₁
    refine (hGnorm.trans (mul_le_mul_of_nonneg_left hsq hK)).trans_lt ?_
    have h := (lt_div_iff₀ (by positivity : 0 < K + 1)).mp (hvn.trans_le hrδ')
    nlinarith [norm_nonneg v]
  have hJ : Real.sqrt (G v).det = (F v).toLinearMap.normDet := by
    exact (congrArg Real.sqrt ((F v).toLinearMap.normDet_sq_eq_det_gram b).symm).trans
      (Real.sqrt_sq (LinearMap.normDet_nonneg (F v).toLinearMap))
  have hnonlinear := (hdet (G v) hnear).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGnorm 2) hB.le)
  let Q : ℝ := cov.ricciTensor p v v / 6
  let S : ℝ := cov.derivRicciTensor p v v v / 12
  have htrace : |Matrix.trace (G v - 1) / 2 + Q + S| ≤ n * C₄ / 2 * ‖v‖ ^ 4 := by
    apply abs_half_trace_add_ricci_le p v b
    intro i
    have h := h₄ v hv₄ (b i) (b i)
    simpa [F, G, cov, Matrix.gram_apply, Matrix.one_apply, b.orthonormal.norm_eq_one,
      orthonormal_iff_ite.mp b.orthonormal] using! h
  rw [hJ] at hnonlinear
  -- Express the density error using the quadratic and cubic terms in the trace estimate.
  change |(F v).toLinearMap.normDet - 1 + Q + S| ≤ _
  calc
    _ ≤ |(F v).toLinearMap.normDet - 1 - Matrix.trace (G v - 1) / 2| +
        |Matrix.trace (G v - 1) / 2 + Q + S| := by
      have hsum : (F v).toLinearMap.normDet - 1 + Q + S =
          ((F v).toLinearMap.normDet - 1 - Matrix.trace (G v - 1) / 2) +
            (Matrix.trace (G v - 1) / 2 + Q + S) := by ring
      nth_rw 1 [hsum]
      exact abs_add_le _ _
    _ ≤ B * (K * ‖v‖ ^ 2) ^ 2 + n * C₄ / 2 * ‖v‖ ^ 4 := add_le_add hnonlinear htrace
    _ ≤ _ := by nlinarith [pow_nonneg (norm_nonneg v) 4]

end TauCeti.Manifold
