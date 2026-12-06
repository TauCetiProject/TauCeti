/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
public import TauCeti.Geometry.Manifold.Riemannian.Distance.Energy
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Comparison
import TauCeti.Geometry.Manifold.Riemannian.SecondVariation.Basic

/-!
# Ricci integrals along minimizing geodesics

The trace of the energy index form bounds the Ricci integral weighted by `φ²`
along a minimizing geodesic by the dimension times the integral of `(φ')²`.
A uniform upper Ricci bound gives a length-independent upper bound on the
unweighted Ricci integral along unit-speed minimizing geodesics.

## References

* P. Topping, *Lectures on the Ricci flow*, §5.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff Manifold Topology intervalIntegral

namespace TauCeti.Manifold

section

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M}

/-- Ricci curvature evaluated on the velocity of a geodesic is continuous. -/
theorem IsGeodesicCurve.continuous_ricciTensor_curveVelocity (hγ : IsGeodesicCurve I γ) :
    Continuous (fun t ↦ (leviCivitaConnection I M).ricciTensor (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t)) := by
  have hvel := (contMDiffOn_univ.mp
    (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn).contMDiff_curveVelocityLift
      (show (0 : ℕ∞ω) + 1 ≤ 2 by norm_num)
  refine ((leviCivitaConnection I M).continuous_ricciTensor_apply_self_tangentBundle.comp
    hvel.continuous).congr fun t ↦ ?_
  rw [Function.comp_apply, curveVelocityLift_apply]

end

open Real.smoothTransition

private theorem integral_plateau_error_le {R : ℝ → ℝ} {L n B D : ℝ} (hL : 2 ≤ L)
    (hn : 0 ≤ n) (hB : 0 ≤ B) (hR : Continuous R) (hle : ∀ t, R t ≤ B)
    (hD : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ D) :
    (∫ t in (0 : ℝ)..L, n * (deriv (plateau 0 L 1) t) ^ 2 +
      (1 - (plateau 0 L 1 t) ^ 2) * R t) ≤ 2 * (n * D ^ 2 + B) := by
  let q := plateau 0 L 1
  let error (t : ℝ) := n * (deriv q t) ^ 2 + (1 - (q t) ^ 2) * R t
  let C := n * D ^ 2 + B
  have hq : ContDiff ℝ ∞ q := contDiff_plateau
  have herror : Continuous error :=
    (continuous_const.mul ((hq.continuous_deriv (by simp)).pow 2)).add
      ((continuous_const.sub (hq.continuous.pow 2)).mul hR)
  have hleft (t : ℝ) (ht : t ∈ Ioo 0 1 ∨ t ∈ Ioo (L - 1) L) : error t ≤ C := by
    have hqd := abs_deriv_plateau_le (a := 0) (by simpa only [zero_add] using hL) hD
      (by simpa only [zero_add] using ht)
    have hdsq : (deriv q t) ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs (deriv q t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hqd 2
    have hq01 := plateau_mem_Icc 0 L 1 t
    have hqSq : (q t) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hq01.1 hq01.2 2
    have hterm := (mul_le_mul_of_nonneg_left (hle t) (sub_nonneg.mpr hqSq)).trans
      (mul_le_of_le_one_left hB (sub_le_self _ (sq_nonneg (q t))))
    exact add_le_add (mul_le_mul_of_nonneg_left hdsq hn) hterm
  have hmiddle (t : ℝ) (ht : t ∈ Ioo 1 (L - 1)) : error t = 0 := by
    have heq : q =ᶠ[𝓝 t] fun _ ↦ 1 :=
      plateau_eventuallyEq_one zero_lt_one (by simpa only [zero_add] using ht)
    simp [error, heq.deriv_eq, heq.eq_of_nhds]
  have h1 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1)
    (herror.intervalIntegrable 0 1) intervalIntegrable_const
    (fun t ht ↦ hleft t (Or.inl ht))
  have h2 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
    (by linarith : (1 : ℝ) ≤ L - 1)
    (herror.intervalIntegrable 1 (L - 1)) intervalIntegrable_const
    (fun t ht ↦ (hmiddle t ht).le)
  have h3 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
    (by linarith : L - 1 ≤ L)
    (herror.intervalIntegrable (L - 1) L) intervalIntegrable_const
    (fun t ht ↦ hleft t (Or.inr ht))
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, mul_zero]
    at h1 h2 h3
  calc
    _ = (∫ t in (0 : ℝ)..1, error t) + (∫ t in 1..(L - 1), error t) +
        ∫ t in (L - 1)..L, error t := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (herror.intervalIntegrable 0 1) (herror.intervalIntegrable 1 (L - 1)),
        intervalIntegral.integral_add_adjacent_intervals
          (herror.intervalIntegrable 0 (L - 1)) (herror.intervalIntegrable (L - 1) L)]
    _ ≤ 2 * C := by linarith

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {γ : ℝ → M} {a b : ℝ}

/-- Along a minimizing geodesic, the integral of `φ² Ric(γ', γ')` is at most the dimension
times the integral of `(φ')²` for smooth weights `φ` vanishing at both endpoints. -/
theorem IsGeodesicCurve.integral_sq_mul_ricci_le
    (hγ : IsGeodesicCurve I γ) (hab : a < b)
    (hmin : 2 * (b - a) * energy I γ a b = dist (γ a) (γ b) ^ 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (ha : φ a = 0) (hb : φ b = 0) :
    (∫ t in a..b, (φ t) ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t)) ≤
      (Module.finrank ℝ E : ℝ) * ∫ t in a..b, (deriv φ t) ^ 2 := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I (γ a))
  obtain ⟨P, _, hP, hbasis⟩ := hγ.exists_parallel_orthonormalBasis a e
  let W (i : Fin _) (t : ℝ) := φ t • P i t
  let F (i : Fin _) := indexFormIntegrand I γ (W i) (W i)
  have hW (i : Fin _) : ContMDiff 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (W i t)) :=
    hφ.contMDiff.smul_totalSpace fun t ↦ (hP i t).1
  have hindex (i : Fin _) : 0 ≤ indexForm I γ (W i) (W i) a b :=
    indexForm_nonneg_of_isLocalMin_energy_exponentialVariation
      ((hW i).of_le (by simp)).contMDiffOn
      (isLocalMin_energy_exponentialVariation_of_dist hab (hW i)
        (by simp [W, ha]) (by simp [W, hb]) hmin)
  have hint (i : Fin _) : IntervalIntegrable (F i) volume a b := by
    have hi := (hW i).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    exact intervalIntegrable_indexFormIntegrand hi.contMDiffOn hi.contMDiffOn
  let K (t : ℝ) := (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2
  let R (t : ℝ) := (φ t) ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
    (curveVelocity I γ t) (curveVelocity I γ t)
  have hsum (t : ℝ) : (∑ i, F i t) = K t - R t := by
    obtain ⟨d, hd⟩ := hbasis t
    calc
      _ = ∑ i, ((deriv φ t) ^ 2 - (φ t) ^ 2 * inner ℝ (d i)
          ((leviCivitaConnection I M).curvatureTensor (γ t) (d i)
            (curveVelocity I γ t) (curveVelocity I γ t))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hd i]
        have hnorm : ‖P i t‖ = 1 := by rw [← hd i]; exact d.orthonormal.1 i
        dsimp only [F, W]
        rw [indexFormIntegrand_smul_parallel (hφ.differentiable (by simp) t)
          ((hP i t).1.mdifferentiableAt (by simp)) (hP i t).2, hnorm, one_pow, mul_one,
          real_inner_comm (y := P i t)]
      _ = K t - R t := by
        simp only [K, R, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul, ← Finset.mul_sum,
          ricciTensor_eq_sum_inner _ _ d]
  have hsumInt : IntervalIntegrable (fun t ↦ K t - R t) volume a b := by
    have hFun : (∑ i, F i) = fun t ↦ K t - R t := by
      funext t
      rw [Finset.sum_apply, hsum]
    rw [← hFun]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint i
  have hK : IntervalIntegrable K volume a b := by
    exact (continuous_const.mul ((hφ.continuous_deriv (by simp)).pow 2)).intervalIntegrable _ _
  have hR : IntervalIntegrable R volume a b := by
    simpa only [sub_sub_cancel] using hK.sub hsumInt
  have hnonneg : 0 ≤ ∫ t in a..b, K t - R t := by
    simp_rw [← hsum]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
    exact Finset.sum_nonneg fun i _ ↦ by simpa only [F, indexForm_def] using hindex i
  rw [intervalIntegral.integral_sub hK hR, intervalIntegral.integral_const_mul] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- A uniform upper bound on Ricci curvature gives a length-independent upper bound on its
integral along every unit-speed minimizing geodesic. -/
theorem exists_integral_ricci_le_of_ricci_le {B : ℝ}
    (hRic : ∀ x (v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x v v ≤
      B * ‖v‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ → M) (L : ℝ), 0 < L → IsGeodesicCurve I γ →
      (∀ t, ‖curveVelocity I γ t‖ = 1) → dist (γ 0) (γ L) = L →
      (∫ t in (0 : ℝ)..L, (leviCivitaConnection I M).ricciTensor (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t)) ≤ C := by
  obtain ⟨D, hderiv⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  let n : ℝ := Module.finrank ℝ E
  let B₀ := max B 0
  have hB : 0 ≤ B₀ := le_max_right _ _
  let C := n * D ^ 2 + B₀
  have hC : 0 ≤ C := by dsimp [C, n]; positivity
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, fun γ L hL hγ hspeed hdist ↦ ?_⟩
  let R (t : ℝ) := (leviCivitaConnection I M).ricciTensor (γ t)
    (curveVelocity I γ t) (curveVelocity I γ t)
  have hR : Continuous R := hγ.continuous_ricciTensor_curveVelocity
  have hle (t : ℝ) : R t ≤ B₀ := by
    have ht : R t ≤ B := by simpa [R, hspeed] using hRic (γ t) (curveVelocity I γ t)
    exact ht.trans (le_max_left _ _)
  -- Long intervals use a cutoff equal to one away from the two unit endpoint intervals.
  by_cases hlong : 2 ≤ L
  · let q := plateau 0 L 1
    have hq : ContDiff ℝ ∞ q := contDiff_plateau
    have hmin : 2 * (L - 0) * energy I γ 0 L = dist (γ 0) (γ L) ^ 2 := by
      rw [hγ.energy_eq, hspeed, hdist]
      ring
    have hweighted := hγ.integral_sq_mul_ricci_le hL hmin hq
      (plateau_eq_zero zero_lt_one (by simp)) (plateau_eq_zero zero_lt_one (by simp))
    have hbound : (∫ t in (0 : ℝ)..L, n * (deriv q t) ^ 2 +
        (1 - (q t) ^ 2) * R t) ≤ 2 * C :=
      integral_plateau_error_le hlong (n := n) (by dsimp [n]; positivity)
        hB hR hle hderiv
    have hqD : Continuous (fun t ↦ (deriv q t) ^ 2) :=
      (hq.continuous_deriv (by simp)).pow 2
    have hqR : Continuous (fun t ↦ (q t) ^ 2 * R t) := (hq.continuous.pow 2).mul hR
    have hA : Continuous (fun t ↦ n * (deriv q t) ^ 2) := continuous_const.mul hqD
    have hB' : Continuous (fun t ↦ R t - (q t) ^ 2 * R t) := hR.sub hqR
    have heq : (fun t ↦ n * (deriv q t) ^ 2 + (1 - (q t) ^ 2) * R t) =
        fun t ↦ n * (deriv q t) ^ 2 + (R t - (q t) ^ 2 * R t) := by
      funext t
      ring
    rw [heq, intervalIntegral.integral_add (hA.intervalIntegrable 0 L)
      (hB'.intervalIntegrable 0 L),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hR.intervalIntegrable 0 L) (hqR.intervalIntegrable 0 L)]
      at hbound
    -- Read both inequalities with the same named Ricci integrand and dimension.
    change (∫ t in (0 : ℝ)..L, R t) ≤ 2 * C
    change (∫ t in (0 : ℝ)..L, (q t) ^ 2 * R t) ≤ n * ∫ t in (0 : ℝ)..L, (deriv q t) ^ 2
      at hweighted
    linarith only [hbound, hweighted]
  · -- On intervals of length at most two, integrate the Ricci bound directly.
    calc
      _ ≤ ∫ _ in (0 : ℝ)..L, B₀ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hL.le (hR.intervalIntegrable 0 L)
          intervalIntegrable_const (fun t _ ↦ hle t)
      _ ≤ 2 * C := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hb2 := mul_le_mul_of_nonneg_right (le_of_not_ge hlong) hB
        dsimp [C, n]
        nlinarith only [hb2, mul_nonneg (show 0 ≤ (Module.finrank ℝ E : ℝ) by positivity)
          (sq_nonneg D)]

end TauCeti.Manifold
