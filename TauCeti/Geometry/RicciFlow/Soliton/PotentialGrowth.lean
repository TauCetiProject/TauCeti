/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.Riemannian.Distance.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.IndexForm.RicciIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Growth of gradient Ricci soliton potentials

Along a unit-speed geodesic, the second derivative of the soliton potential is
the soliton scale minus Ricci curvature on the velocity. On a complete manifold
a uniform upper Ricci bound gives a quadratic lower growth estimate, so the
shrinker potential is proper and attains its minimum.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications*, Part I.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Set TauCeti.IsRiemannianManifold
open TauCeti.Manifold
open scoped ContDiff ENNReal Manifold intervalIntegral

namespace TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {c : ℝ} {γ : ℝ → M}

/-- Along a geodesic, the derivative of the radial potential slope is the soliton scale
times the squared speed minus radial Ricci curvature. -/
theorem hasDerivAt_deriv_comp
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hγ : IsGeodesicCurve I γ) {t : ℝ} :
    HasDerivAt (deriv (f ∘ γ))
      (c * ‖curveVelocity I γ t‖ ^ 2 - (leviCivitaConnection I M).ricciTensor (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  have hcurve := isGeodesicCurveOn_univ.mpr hγ
  have hacc : acceleration (leviCivitaConnection I M) γ t = 0 := by
    simpa only [accelerationWithin_univ] using hcurve.accelerationWithin_eq_zero t (mem_univ t)
  have hd := hasDerivAt_deriv_comp_curve (t := t) hf.contMDiffAt
    (contMDiffOn_univ.mp hcurve.contMDiffOn).contMDiffAt
  have hess := satisfiesGradientRicciSolitonEquation_iff.mp hsol
    (γ t) (curveVelocity I γ t) (curveVelocity I γ t)
  rw [real_inner_self_eq_norm_sq] at hess
  rw [add_comm] at hess
  simpa only [hacc, map_zero, add_zero, eq_sub_of_add_eq hess] using hd

/-- Along a geodesic, the change of the radial potential slope is the soliton scale
times the squared-speed integral minus the radial Ricci integral. -/
theorem deriv_comp_sub_eq_sub_integral_ricciTensor
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hγ : IsGeodesicCurve I γ) {a b : ℝ} :
    deriv (f ∘ γ) b - deriv (f ∘ γ) a = c * (∫ t in a..b, ‖curveVelocity I γ t‖ ^ 2) -
      ∫ t in a..b, (leviCivitaConnection I M).ricciTensor (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t) := by
  let R (t : ℝ) := (leviCivitaConnection I M).ricciTensor (γ t)
    (curveVelocity I γ t) (curveVelocity I γ t)
  let S (t : ℝ) := ‖curveVelocity I γ t‖ ^ 2
  have hS : Continuous S := by
    refine (continuous_const : Continuous (fun _ : ℝ ↦ ‖curveVelocity I γ a‖ ^ 2)).congr ?_
    intro t
    dsimp only [S]
    rw [hγ.norm_curveVelocity_eq t a]
  have hd (t : ℝ) : HasDerivAt (deriv (f ∘ γ)) (c * S t - R t) t :=
    hsol.hasDerivAt_deriv_comp hf hγ
  have hcS := hS.const_mul c
  have hR : Continuous R := continuousOn_univ.mp <|
    (leviCivitaConnection I M).continuousOn_ricciTensor_curveVelocity
      ((isGeodesicCurveOn_univ.mpr hγ).contMDiffOn.of_le one_le_two) isOpen_univ
  have hint := hR.intervalIntegrable (μ := volume) a b
  have hSInt := hcS.intervalIntegrable (μ := volume) a b
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hSInt.sub hint), intervalIntegral.integral_sub hSInt hint,
    intervalIntegral.integral_const_mul]

end TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation

namespace TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {f : M → ℝ} {c B : ℝ} {γ : ℝ → M}

private theorem radial_slope_lower_bound
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hγ : IsGeodesicCurve I γ)
    (hspeed : ∀ t, ‖curveVelocity I γ t‖ = 1)
    {L C : ℝ} (hC : 0 ≤ C) (hmin : dist (γ 0) (γ L) = L)
    (hIntegral : ∀ t, 0 < t → dist (γ 0) (γ t) = t →
      (∫ s in (0 : ℝ)..t, (leviCivitaConnection I M).ricciTensor (γ s)
        (curveVelocity I γ s) (curveVelocity I γ s)) ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    c * t - (‖mgradient I f (γ 0)‖ + C) ≤ deriv (f ∘ γ) t := by
  have hγ₂ := contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn
  have hq0 : -‖mgradient I f (γ 0)‖ ≤ deriv (f ∘ γ) 0 := by
    have hder := hasDerivAt_comp_curve (t := 0)
      (hf.contMDiffAt.mdifferentiableAt (by norm_num))
      (hasMFDerivAt_curveVelocity (hγ₂.contMDiffAt.mdifferentiableAt (by norm_num)))
    rw [hder.deriv, ← inner_mgradient]
    simpa only [hspeed, mul_one] using
      neg_le_of_abs_le (abs_real_inner_le_norm (mgradient I f (γ 0)) (curveVelocity I γ 0))
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    nlinarith only [hq0, hC]
  have hdist := dist_eq_sub_of_norm_curveVelocity_eq_one
    ((hγ₂.of_le (by norm_num)).contMDiffOn) (fun s _ ↦ hspeed s)
    (by rwa [sub_zero]) le_rfl ht.1 ht.2
  rw [sub_zero] at hdist
  have hr := hIntegral t h hdist
  have hp := hsol.deriv_comp_sub_eq_sub_integral_ricciTensor hf hγ (a := 0) (b := t)
  simp only [hspeed, one_pow, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_one] at hp
  linarith

variable [I.Boundaryless] [CompleteSpace M]

/-- The potential of a complete gradient Ricci soliton with Ricci curvature bounded above
is bounded below by a quadratic in the distance with leading coefficient `c / 2`.
For a shrinker `0 < c`, this gives quadratic growth. -/
theorem exists_quadratic_lower_bound
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hRic : ∀ x (v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x v v ≤
      B * ‖v‖ ^ 2) (p : M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, f p + c * dist p x ^ 2 / 2 - K * dist p x ≤ f x := by
  let B₀ := max B 0
  let C : ℝ := 2 * (Module.finrank ℝ E : ℝ) + 4 * B₀
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let K := ‖mgradient I f p‖ + C
  refine ⟨K, add_nonneg (norm_nonneg _) hC, fun x ↦ ?_⟩
  by_cases hx : p = x
  · simp [hx]
  set L := dist p x with hLdef
  have hL : 0 < L := dist_pos.mpr hx
  obtain ⟨γ, hγ, hγ₂, h0, hLγ, hs⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := I) hL p x
  have hspeed (t : ℝ) : ‖curveVelocity I γ t‖ = 1 := by
    rw [hs, sub_zero, ← hLdef, div_self hL.ne']
  have hmin : dist (γ 0) (γ L) = L := by rw [h0, hLγ, hLdef]
  have hRic' (r : ℝ) : (leviCivitaConnection I M).ricciTensor (γ r)
      (curveVelocity I γ r) (curveVelocity I γ r) ≤ B₀ := by
    have h := hRic (γ r) (curveVelocity I γ r)
    rw [hspeed r, one_pow, mul_one] at h
    exact h.trans (le_max_left _ _)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 L) : c * t - K ≤ deriv (f ∘ γ) t := by
    dsimp only [K]
    rw [← h0]
    exact hsol.radial_slope_lower_bound hf hγ hspeed hC hmin
      (fun s hs hd ↦ by
        have hlen : Manifold.pathELength I γ 0 s = edist (γ 0) (γ s) := by
          rw [pathELength_eq_of_norm_curveVelocity_eq_one (fun r _ ↦ hspeed r),
            sub_zero, edist_dist, hd]
        simpa only [C, mul_one, div_one] using
          (isGeodesicCurveOn_univ.mpr hγ).integral_ricciTensor_le hs.le
            (by rw [interior_univ]; exact subset_univ _) hlen hB₀ zero_lt_one
            (fun r _ ↦ hRic' r)) ht
  let P (t : ℝ) := f (γ 0) + (c * t ^ 2 / 2 - K * t)
  have hP (t : ℝ) : HasDerivAt P (c * t - K) t := by
    convert (((hasDerivAt_id' t).pow 2 |>.const_mul c |>.div_const 2).sub
      ((hasDerivAt_id' t).const_mul K)).const_add (f (γ 0)) using 1
    ring
  have hF := contMDiff_iff_contDiff.mp (hf.comp hγ₂)
  have h := image_le_of_deriv_right_le_deriv_boundary
    (by fun_prop : ContinuousOn P (Icc 0 L))
    (fun t _ ↦ (hP t).hasDerivWithinAt) (by simp [P])
    hF.continuous.continuousOn
    (fun t _ ↦ ((hF.differentiable (by norm_num) t).hasDerivAt).hasDerivWithinAt)
    (fun t ht ↦ hbound t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hL.le)
  have hend : P L ≤ f (γ L) := h
  rw [hLγ] at hend
  simpa only [P, h0, hLdef, add_sub_assoc] using hend

/-- Every closed sublevel of a complete shrinking soliton potential is compact
under a uniform upper Ricci bound. -/
theorem isCompact_sublevel
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hc : 0 < c)
    (hRic : ∀ x (v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x v v ≤
      B * ‖v‖ ^ 2) (a : ℝ) :
    IsCompact {x : M | f x ≤ a} := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p⟩⟩
  · rw [Set.eq_empty_of_isEmpty {x : M | f x ≤ a}]
    exact isCompact_empty
  obtain ⟨K, _, hbound⟩ := hsol.exists_quadratic_lower_bound hf hRic p
  let : ProperSpace M := properSpace_of_completeSpace I
  let Q := 4 * (c * |a - f p| + K ^ 2) / c ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine (isCompact_closedBall p (Real.sqrt Q)).of_isClosed_subset
    (isClosed_le hf.continuous continuous_const) fun x hx ↦ ?_
  have hx' : f x ≤ a := hx
  have hlow := mul_le_mul_of_nonneg_left ((hbound x).trans hx') hc.le
  have hd := sq_nonneg (c * dist p x - 2 * K)
  have hA := mul_le_mul_of_nonneg_left (le_abs_self (a - f p)) hc.le
  apply Metric.mem_closedBall.mpr
  rw [dist_comm]
  apply (Real.le_sqrt dist_nonneg hQ).mpr
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  nlinarith only [hlow, hd, hA]

/-- A complete shrinking soliton potential is a proper map under a uniform upper
Ricci bound. -/
theorem isProperMap
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hc : 0 < c)
    (hRic : ∀ x (v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x v v ≤
      B * ‖v‖ ^ 2) : IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf.continuous, fun S hS ↦ ?_⟩
  obtain ⟨a, ha⟩ := hS.bddAbove
  exact (hsol.isCompact_sublevel hf hc hRic a).of_isClosed_subset
    (hS.isClosed.preimage hf.continuous) fun _ hx ↦ ha hx

/-- The potential attains a global minimum on a nonempty complete shrinking
soliton with a uniform upper Ricci bound. -/
theorem exists_isMinOn [Nonempty M]
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hc : 0 < c)
    (hRic : ∀ x (v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x v v ≤
      B * ‖v‖ ^ 2) :
    ∃ p : M, IsMinOn f univ p := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hcompact := hsol.isCompact_sublevel hf hc hRic (f x)
  obtain ⟨p, hp⟩ := hf.continuous.exists_forall_le' x (by
    filter_upwards [hcompact.compl_mem_cocompact] with y hy
    exact le_of_not_ge hy)
  exact ⟨p, fun y _ ↦ hp y⟩

end TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation
