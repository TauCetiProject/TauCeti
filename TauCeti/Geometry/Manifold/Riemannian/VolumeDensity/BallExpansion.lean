/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Expansion
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Normal
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.Radial.Basic

/-!
# Scalar-curvature correction to small geodesic-ball volumes

In exponential coordinates, the even quadratic term in the volume density integrates to the
scalar-curvature correction and the odd cubic term integrates to zero. The fourth-order pointwise
remainder gives a volume error of order four relative to a Euclidean ball of the same radius.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Metric Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Integrating a pointwise fourth-order remainder preserves its order relative to the ball
volume. The odd correction has zero integral. -/
private theorem abs_setIntegral_sub_ball_quadratic_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ F) (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) {J q : F → ℝ} {r C : ℝ}
    (hJ : IntegrableOn J (ball 0 r)) (hq : IntegrableOn q (ball 0 r))
    (hodd : ∀ x, q (-x) = -q x) (hC : 0 ≤ C)
    (herr : ∀ x ∈ ball 0 r, |J x - 1 + B x x / 6 + q x| ≤ C * ‖x‖ ^ 4) :
    |(∫ x in ball (0 : F) r, J x) - (volume : Measure F).real (ball 0 r) *
      (1 - (∑ i, B (b i) (b i)) * r ^ 2 / (6 * ((Module.finrank ℝ F : ℝ) + 2)))| ≤
        C * (volume : Measure F).real (ball 0 r) * r ^ 4 := by
  have hB : Continuous fun x ↦ B x x / 6 := by
    simpa using (((continuous_const (y := B.toContinuousBilinearMap)).clm_apply
      continuous_id).clm_apply continuous_id).div_const 6
  have hBi : IntegrableOn (fun x ↦ B x x / 6) (ball 0 r) :=
    hB.continuousOn.integrableOn_ball
  have hOne : IntegrableOn (fun _ : F ↦ (1 : ℝ)) (ball 0 r) :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hQ : (∫ x in ball (0 : F) r, q x) = 0 := by
    apply setIntegral_eq_zero_of_odd _ (Filter.Eventually.of_forall hodd)
    simp
  have hPoly : (∫ x in ball (0 : F) r, B x x / 6) =
      (volume : Measure F).real (ball 0 r) *
      ((∑ i, B (b i) (b i)) * r ^ 2 / (6 * ((Module.finrank ℝ F : ℝ) + 2))) := by
    simp_rw [div_eq_mul_inv, integral_mul_const]
    rcases subsingleton_or_nontrivial F with hF | hF
    · have hzero (x : F) : x = 0 := Subsingleton.elim _ _
      simp only [hzero, map_zero, Finset.sum_const_zero, integral_zero,
        zero_mul, mul_zero]
    have hmoment := setIntegral_ball_bilinear_self_mul_radial (volume : Measure F) b
      B.toContinuousBilinearMap (0 : F) (w := fun _ ↦ 1) (R := r) continuous_const.continuousOn
    simp only [sub_zero, mul_one, LinearMap.toContinuousBilinearMap_apply] at hmoment
    have hsq := integral_norm_sub_sq_ball (mu := (volume : Measure F)) (R := r) (0 : F)
    simp only [sub_zero] at hsq
    rw [hmoment, hsq]
    have hd : (Module.finrank ℝ F : ℝ) ≠ 0 := by
      exact_mod_cast Module.finrank_pos.ne'
    field_simp
  have hEq : (∫ x in ball (0 : F) r, J x - 1 + B x x / 6 + q x) =
      (∫ x in ball (0 : F) r, J x) - (volume : Measure F).real (ball 0 r) *
        (1 - (∑ i, B (b i) (b i)) * r ^ 2 / (6 * ((Module.finrank ℝ F : ℝ) + 2))) := by
    have hsub : IntegrableOn (fun x ↦ J x - 1) (ball 0 r) := hJ.sub hOne
    have hadd : IntegrableOn (fun x ↦ J x - 1 + B x x / 6) (ball 0 r) := hsub.add hBi
    rw [integral_add hadd hq, integral_add hsub hBi,
      integral_sub hJ hOne, hQ, hPoly, setIntegral_const, smul_eq_mul, mul_one, add_zero]
    ring
  rw [← hEq, ← Real.norm_eq_abs, mul_right_comm C]
  apply norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
  intro x hx
  rw [Real.norm_eq_abs]
  exact (herr x hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hx).le 4) hC)

private theorem continuous_trilinear_diag {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) : Continuous (fun x ↦ T x x x) :=
  ((continuous_const.clm_apply continuous_id).clm_apply continuous_id).clm_apply continuous_id

private theorem trilinear_diag_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (x : V) : T (-x) (-x) (-x) = -T x x x := by
  let : NormedAddCommGroup (V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  rw [T.map_neg, neg_apply, (T x).map_neg, neg_neg, (T x x).map_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

private theorem integrableOn_normDet_and_riemannianVolume_ball_eq_integral
    {p : M} (A : F ≃ₗᵢ[ℝ] TangentSpace I p) {r R : ℝ} (hr : r < R)
    (hnormal : IsNormalDomain I M p (ball (0 : TangentSpace I p) R)) :
    let J : F → ℝ := fun x ↦ LinearMap.normDet (U := TangentSpace I p)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A x)).toLinearMap
    IntegrableOn J (ball 0 r) ∧ (riemannianVolume I M).real (ball p r) = ∫ x in ball 0 r, J x := by
  let D : TangentSpace I p → ℝ := fun v ↦ LinearMap.normDet (U := TangentSpace I p)
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v).toLinearMap
  have hD : ContinuousOn D (ball (0 : TangentSpace I p) R) := by
    have hc := continuousOn_riemannianJacobian (I := I)
      (stdOrthonormalBasis ℝ (TangentSpace I p)).toBasis
      ((contMDiffOn_riemannianExp (I := I) (M := M) p).of_le (by simp)) (isOpen_expDomain p)
    exact (hc.mono hnormal.subset_expDomain).congr fun x _ ↦
      (riemannianJacobian_eq_normDet _ _ _).symm
  have hmap : MapsTo A (closedBall (0 : F) r) (ball 0 R) := by
    intro x hx
    rw [mem_ball_zero_iff, A.norm_map]
    exact (mem_closedBall_zero_iff.mp hx).trans_lt hr
  have hJ : IntegrableOn (fun x ↦ D (A x)) (ball 0 r) :=
    (hD.comp A.continuous.continuousOn hmap).integrableOn_ball
  refine ⟨hJ, ?_⟩
  rw [measureReal_def, hnormal.riemannianVolume_ball_eq_setLIntegral_normDet A
    (ball_subset_ball hr.le)]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ LinearMap.normDet_nonneg _) hJ.aestronglyMeasurable).symm

/-- A sufficiently small geodesic ball has the Euclidean ball volume times
`1 - Scal(p) r² / (6 (n + 2))`, up to an absolute error bounded by a constant times the
Euclidean ball volume times `r⁴`. Here `F` is an isometric Euclidean model for `TₚM`. -/
theorem exists_abs_riemannianVolume_ball_sub_scalarCurvature_le
    (p : M) (A : F ≃ₗᵢ[ℝ] TangentSpace I p) :
    ∃ R > 0, ∃ C > 0, ∀ r ∈ Ioo 0 R,
      |(riemannianVolume I M).real (ball p r) - (volume : Measure F).real (ball 0 r) *
        (1 - (leviCivitaConnection I M).scalarCurvature p * r ^ 2 /
          (6 * ((Module.finrank ℝ E : ℝ) + 2)))| ≤
        C * (volume : Measure F).real (ball 0 r) * r ^ 4 := by
  obtain ⟨R₁, hR₁, C, hC, _, hexp⟩ :=
    exists_abs_normDet_mfderiv_riemannianExp_sub_add_derivRicciTensor_le (I := I) p
  obtain ⟨R₂, hR₂, hnormal⟩ := exists_isNormalDomain_ball (I := I) p
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, C, hC, fun r hr ↦ ?_⟩
  have hr₁ := hr.2.trans_le (min_le_left R₁ R₂)
  have hr₂ := hr.2.trans_le (min_le_right R₁ R₂)
  let cov := leviCivitaConnection I M
  let b := stdOrthonormalBasis ℝ F
  let B := (cov.ricciTensor p).compl₁₂ A.toLinearEquiv.toLinearMap A.toLinearEquiv.toLinearMap
  let q : F → ℝ := fun x ↦ cov.derivRicciTensor p (A x) (A x) (A x) / 12
  let J : F → ℝ := fun x ↦ LinearMap.normDet (U := TangentSpace I p)
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A x)).toLinearMap
  obtain ⟨hJ, hvol⟩ := integrableOn_normDet_and_riemannianVolume_ball_eq_integral A hr₂ hnormal
  have hq : IntegrableOn q (ball 0 r) := by
    have hc : Continuous q := ((continuous_trilinear_diag (cov.derivRicciTensor p)).comp
      A.continuous).div_const 12
    exact hc.continuousOn.integrableOn_ball
  have hodd (x : F) : q (-x) = -q x := by
    -- Negation acts on each of the three slots of the pulled back covariant derivative.
    change cov.derivRicciTensor p (A (-x)) (A (-x)) (A (-x)) / 12 = -q x
    rw [map_neg A, trilinear_diag_neg, neg_div]
  have herr (x : F) (hx : x ∈ ball 0 r) : |J x - 1 + B x x / 6 + q x| ≤ C * ‖x‖ ^ 4 := by
    have hx' : A x ∈ ball (0 : TangentSpace I p) R₁ := by
      rw [mem_ball_zero_iff, A.norm_map]
      exact (mem_ball_zero_iff.mp hx).trans hr₁
    rw [← A.norm_map x]
    exact hexp (A x) hx'
  have htr : (∑ i, B (b i) (b i)) = cov.scalarCurvature p := by
    rw [cov.scalarCurvature_eq_sum p (b.map A)]
    rfl
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E :=
    A.toLinearEquiv.finrank_eq.trans (finrank_tangentSpace (I := I) p)
  rw [hvol]
  simpa only [htr, hdim] using abs_setIntegral_sub_ball_quadratic_le b B hJ hq hodd hC.le herr

end TauCeti.Manifold
