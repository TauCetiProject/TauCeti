/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance.Energy
public import TauCeti.Geometry.Manifold.Riemannian.SecondVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# Directional upper supports for squared distance

The energy of an exponential variation of a minimizing geodesic gives an
upper support for squared distance along the varied endpoint. Its first and
second derivatives are the boundary term and index form of the variation.
The endpoint may lie in the cut locus.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold intervalIntegral

namespace TauCeti.Manifold.IsGeodesicCurve

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]
  {γ : ℝ → M}

/-- Varying the terminal endpoint of a unit-speed minimizing geodesic gives a
directional upper support for squared distance, with derivatives measured by the
terminal velocity and the index form. -/
theorem exists_sq_dist_upperSupport (hγ : IsGeodesicCurve I γ)
    {a b : ℝ} (hab : a < b) (hspeed : ∀ t, ‖curveVelocity I γ t‖ = 1)
    (hdist : dist (γ a) (γ b) = b - a) {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3 (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hVa : V a = 0) :
    ∃ q : ℝ → ℝ, q 0 = dist (γ a) (γ b) ^ 2 ∧
      (∀ᶠ z in 𝓝 (0 : ℝ), dist (γ a) (riemannianExp I M (γ b) (z • V b)) ^ 2 ≤ q z) ∧
      (∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ q z) ∧
      HasDerivAt q (2 * (b - a) * inner ℝ (V b) (curveVelocity I γ b)) 0 ∧
      HasDerivAt (deriv q) (2 * (b - a) * indexForm I γ V V a b) 0 := by
  let F := exponentialVariation I γ V
  let e := fun z ↦ energy I (F z) a b
  let q := fun z ↦ 2 * (b - a) * e z
  have hγall := isGeodesicCurveOn_univ.mpr hγ
  have hcurve := contMDiffOn_univ.mp hγall.contMDiffOn
  have hacc (t : ℝ) : acceleration (leviCivitaConnection I M) γ t = 0 := by
    simpa only [accelerationWithin_univ] using hγall.accelerationWithin_eq_zero t (mem_univ t)
  have hvel : curveVelocityWithin I γ (uIcc a b) b = curveVelocity I γ b := by
    have huniq := (uniqueDiffOn_Icc hab _ (right_mem_Icc.mpr hab.le)).uniqueMDiffWithinAt
    rw [curveVelocityWithin_apply, curveVelocity_apply, uIcc_of_le hab.le,
      mfderivWithin_eq_mfderiv huniq ((hcurve.mdifferentiable (by simp)) b)]
  have hd : HasDerivAt e (inner ℝ (V b) (curveVelocity I γ b)) 0 := by
    simpa only [hvel, hVa, hacc, inner_zero_left, inner_zero_right,
      intervalIntegral.integral_zero, sub_zero] using
      hasDerivAt_energy_exponentialVariation (a := a) (b := b)
        ((hV.of_le (by norm_num)).contMDiffOn)
  have hd' : HasDerivAt (deriv e) (indexForm I γ V V a b) 0 :=
    hasDerivAt_deriv_energy_exponentialVariation hV.contMDiffOn
  refine ⟨q, ?_, ?_, ?_, hd.const_mul _, ?_⟩
  · dsimp only [q, e, F]
    rw [hdist, exponentialVariation_zero, energy_def]
    simp [hspeed]
    ring
  · have hF (t : ℝ) (_ht : t ∈ uIcc a b) :
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) := by
      exact (contMDiffAt_exponentialVariation_zero γ V (n := 2)
        (hV.contMDiffAt.of_le (by norm_num))).of_le (by norm_num)
    obtain ⟨U, W, hU, _, h0, hW, hsmooth⟩ :=
      TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (by simp) hF
    filter_upwards [hU.mem_nhds h0] with z hz
    have hzcurve : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (F z) W :=
      hsmooth.comp (contDiff_prodMk_right z).contMDiff.contMDiffOn fun t ht ↦ ⟨hz, ht⟩
    let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    have he := TauCeti.IsRiemannianManifold.dist_le_sqrt_two_mul_energy hzcurve hab.le
      (by simpa only [uIcc_of_le hab.le] using hW)
    have hq : 0 ≤ q z := mul_nonneg (by linarith) (energy_nonneg (I := I) (F z) hab.le)
    apply (Real.le_sqrt dist_nonneg hq).mp
    simpa only [q, e, F, exponentialVariation_apply, hVa, smul_zero, riemannianExp_zero] using he
  · exact (eventually_differentiableAt_energy_exponentialVariation
      (a := a) (b := b) (hV.of_le (by norm_num)).contMDiffOn).mono fun _ hz ↦ hz.const_mul _
  · have hEq : deriv q = fun z ↦ 2 * (b - a) * deriv e z := by
      funext z
      exact deriv_const_mul_field _
    rw [hEq]
    exact hd'.const_mul _

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem trace_indexForm_of_parallel {ι : Type*} [Fintype ι]
    {P : ι → ∀ t, TangentSpace I (γ t)} {a b : ℝ}
    (hP : ∀ i t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun s ↦ TotalSpace.mk' E (γ s) (P i s)) t ∧
        alongCurve (leviCivitaConnection I M) γ (P i) t = 0)
    (hbasis : ∀ t, ∃ d : OrthonormalBasis ι ℝ (TangentSpace I (γ t)), ∀ i, d i = P i t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∑ i, indexForm I γ (fun t ↦ φ t • P i t) (fun t ↦ φ t • P i t) a b) =
      ∫ t in a..b, (Fintype.card ι : ℝ) * deriv φ t ^ 2 -
        φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) := by
  classical
  have hV (i : ι) : ContMDiff 𝓘(ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (φ t • P i t)) :=
    (hφ.of_le (by simp)).contMDiff.smul_totalSpace fun t ↦ (hP i t).1.of_le (by simp)
  simp only [indexForm_def]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro t _
    obtain ⟨d, hd⟩ := hbasis t
    have hterm (i : ι) :
        indexFormIntegrand I γ (fun s ↦ φ s • P i s) (fun s ↦ φ s • P i s) t =
          deriv φ t ^ 2 - φ t ^ 2 * inner ℝ (P i t)
            ((leviCivitaConnection I M).curvatureTensor (γ t) (P i t)
              (curveVelocity I γ t) (curveVelocity I γ t)) := by
      have hnorm : ‖P i t‖ = 1 := hd i ▸ d.orthonormal.1 i
      rw [indexFormIntegrand_def, alongCurve_smul _ γ (P i) φ
        (hφ.differentiable (by simp) t),
        (hP i t).2, smul_zero, add_zero]
      · simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hnorm, mul_one, sq_abs]
        rw [real_inner_comm ((leviCivitaConnection I M).curvatureTensor _ _ _ _) (P i t)]
        ring
      · exact differentiableAt_sectionCoord γ (P i) ((hP i t).1.mdifferentiableAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ t) d]
    simp only [hd]
  · exact fun i _ ↦ intervalIntegrable_indexFormIntegrand (hV i).contMDiffOn (hV i).contMDiffOn

/-- A basis of terminal directions has squared-distance upper supports with a common velocity.
The trace of their second derivatives is the radial Ricci integral weighted by the square of
the field multiplier, subtracted from the quadratic energy of that multiplier. -/
theorem exists_sq_dist_upperSupport_basis {ι : Type*} [Fintype ι]
    (hγ : IsGeodesicCurve I γ) {a b : ℝ} (hab : a < b)
    (hspeed : ∀ t, ‖curveVelocity I γ t‖ = 1) (hdist : dist (γ a) (γ b) = b - a)
    (d : OrthonormalBasis ι ℝ (TangentSpace I (γ b))) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφa : φ a = 0) (hφb : φ b = 1) :
    ∃ (q : ι → ℝ → ℝ) (A : ι → ℝ),
      (∀ i, q i 0 = dist (γ a) (γ b) ^ 2 ∧
        (∀ᶠ z in 𝓝 (0 : ℝ), dist (γ a) (riemannianExp I M (γ b) (z • d i)) ^ 2 ≤ q i z) ∧
        (∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ (q i) z) ∧
        HasDerivAt (q i) (2 * (b - a) * inner ℝ (d i) (curveVelocity I γ b)) 0 ∧
        HasDerivAt (deriv (q i)) (A i) 0) ∧
      ∑ i, A i = 2 * (b - a) * (∫ t in a..b, (Fintype.card ι : ℝ) * deriv φ t ^ 2 -
        φ t ^ 2 * (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t)) := by
  obtain ⟨P, hPb, hP, hbasis⟩ := hγ.exists_parallel_orthonormalBasis b d
  let V (i : ι) (t : ℝ) := φ t • P i t
  have hV (i : ι) : ContMDiff 𝓘(ℝ) I.tangent 3 (fun t ↦ TotalSpace.mk' E (γ t) (V i t)) :=
    (hφ.of_le (by simp)).contMDiff.smul_totalSpace fun t ↦ (hP i t).1.of_le (by simp)
  have hsome (i : ι) := hγ.exists_sq_dist_upperSupport hab hspeed hdist (hV i)
    (by simp [V, hφa])
  choose q hq using hsome
  have hVb (i : ι) : V i b = d i := by simp [V, hφb, hPb]
  refine ⟨q, (fun i ↦ 2 * (b - a) * indexForm I γ (V i) (V i) a b), ?_, ?_⟩
  · intro i
    simpa only [hVb] using hq i
  · simp only [← Finset.mul_sum, V]
    rw [trace_indexForm_of_parallel hP hbasis hφ]

end TauCeti.Manifold.IsGeodesicCurve
