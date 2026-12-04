/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance.DirectionalSupport
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Drifted distance comparison on a gradient Ricci soliton

For a minimizing radial geodesic of length `r ≥ 1`, directional upper supports
for squared distance have drifted second derivative sum at most `2r(C - cr)`.
The constant depends on the potential gradient near the starting point. The
directional formulation allows use at points of the cut locus.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold intervalIntegral

namespace TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation

universe v

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]
  {f : M → ℝ} {c : ℝ} {γ : ℝ → M}

local notation "∇" => leviCivitaConnection I M
local notation "θ" => Real.smoothTransition

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem radial_slope_derivative
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hγ : IsGeodesicCurve I γ)
    (hspeed : ∀ t, ‖curveVelocity I γ t‖ = 1) (t : ℝ) :
    HasDerivAt (deriv (f ∘ γ))
      (c - ∇.ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  have hγall := isGeodesicCurveOn_univ.mpr hγ
  have hacc : acceleration ∇ γ t = 0 := by
    simpa only [accelerationWithin_univ] using hγall.accelerationWithin_eq_zero t (mem_univ t)
  have hd := hasDerivAt_deriv_comp_curve (t := t) hf.contMDiffAt
    (contMDiffOn_univ.mp hγall.contMDiffOn).contMDiffAt
  have hs := satisfiesGradientRicciSolitonEquation_iff.mp hsol
    (γ t) (curveVelocity I γ t) (curveVelocity I γ t)
  rw [real_inner_self_eq_norm_sq, hspeed, one_pow, mul_one, add_comm] at hs
  simpa only [hacc, map_zero, add_zero, eq_sub_of_add_eq hs] using hd

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem radial_slope_eq
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    deriv (f ∘ γ) t = mvfderiv I f (γ t) (curveVelocity I γ t) := by
  have hγ₂ := (contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn :
    ContMDiff 𝓘(ℝ) I 2 γ)
  exact (hasDerivAt_comp_curve (hf.contMDiffAt.mdifferentiableAt (by norm_num))
    (hasMFDerivAt_curveVelocity (hγ₂.contMDiffAt.mdifferentiableAt (by norm_num)))).deriv

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem integral_weighted_ricci_le_slope
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hc : 0 ≤ c) (hγ : IsGeodesicCurve I γ)
    (hspeed : ∀ t, ‖curveVelocity I γ t‖ = 1) {L D K : ℝ} (hL : 1 ≤ L)
    (hK : 0 ≤ K)
    (hθ : ∀ t, |deriv θ t| ≤ D) (hinit : ∀ t ∈ Icc 0 1, |deriv (f ∘ γ) t| ≤ K) :
    (∫ t in 0..L, (Module.finrank ℝ E : ℝ) * deriv θ t ^ 2 -
      θ t ^ 2 * ∇.ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) -
      deriv (f ∘ γ) L ≤ (Module.finrank ℝ E : ℝ) * D ^ 2 + 2 * D * K + c - c * L := by
  let n : ℝ := Module.finrank ℝ E
  let g := deriv (f ∘ γ)
  let W (t : ℝ) := θ t ^ 2 * g t
  let Q (t : ℝ) := n * deriv θ t ^ 2 - 2 * θ t * deriv θ t * g t - c * θ t ^ 2
  let R (t : ℝ) := ∇.ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t)
  have hg : ContDiff ℝ 1 g := ContDiff.deriv' (by
    simpa only [one_add_one_eq_two] using contMDiff_iff_contDiff.mp
      (hf.comp (contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn)))
  have hd (t : ℝ) : HasDerivAt W
      (2 * θ t * deriv θ t * g t + θ t ^ 2 * (c - R t)) t := by
    have ht := ((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by norm_num) t).hasDerivAt
    convert (ht.pow 2).mul (hsol.radial_slope_derivative hf hγ hspeed t) using 1
    simp only [Pi.pow_apply, g, R]
    ring
  have hg' := hg.continuous_deriv le_rfl
  have hR : Continuous R :=
    (continuous_const.sub hg').congr fun t ↦ by
      rw [Pi.sub_apply, (hsol.radial_slope_derivative hf hγ hspeed t).deriv]
      ring
  have hθc : Continuous θ := (Real.smoothTransition.contDiff (n := 1)).continuous
  have hQ : Continuous Q := by dsimp only [Q]; fun_prop
  have hS : Continuous (fun t ↦ n * deriv θ t ^ 2 - θ t ^ 2 * R t) := by fun_prop
  have hW : Continuous W := (hθc.pow 2).mul hg.continuous
  have hSInt := hS.intervalIntegrable (μ := volume) 0 L
  have hQInt := hQ.intervalIntegrable (μ := volume) 0 L
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one.trans hL)
    hW.continuousOn (fun t _ ↦ (hd t).congr_deriv (by dsimp [Q]; ring))
    (hSInt.sub hQInt)
  rw [intervalIntegral.integral_sub hSInt hQInt] at hFTC
  simp only [W, Real.smoothTransition.one_of_one_le hL, Real.smoothTransition.zero,
    one_pow, one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, sub_zero] at hFTC
  have hshort : (∫ t in 0..1, Q t) ≤ n * D ^ 2 + 2 * D * K := by
    have hC : IntervalIntegrable (fun _ : ℝ ↦ n * D ^ 2 + 2 * D * K) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hbound := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hQ.intervalIntegrable _ _) hC (fun t ht ↦ by
        have hdabs := hθ t
        have hgabs := hinit t ht
        have hglo : -K ≤ g t := neg_le_of_abs_le hgabs
        have hθ0 := Real.smoothTransition.nonneg t
        have hθ1 := Real.smoothTransition.le_one t
        have hd0 := Real.smoothTransition.deriv_nonneg t
        have hd1 := le_of_abs_le hdabs
        have hsquare := pow_le_pow_left₀ hd0 hd1 2
        have habs : θ t * deriv θ t ≤ D := by
          exact (mul_le_mul_of_nonneg_right hθ1 hd0).trans (by simpa using hd1)
        have hgprod := mul_le_mul_of_nonneg_right hglo (mul_nonneg hθ0 hd0)
        have hkprod := mul_le_mul_of_nonneg_right habs hK
        have hnc := mul_nonneg hc (sq_nonneg (θ t))
        have hn : 0 ≤ n := Nat.cast_nonneg _
        dsimp only [Q]
        nlinarith only [mul_le_mul_of_nonneg_left hsquare hn, hgprod, hkprod, hnc])
    simpa using hbound
  have htail : (∫ t in 1..L, Q t) = -(L - 1) * c := by
    rw [intervalIntegral.integral_congr (f := Q) (g := fun _ ↦ -c)]
    · simp [smul_eq_mul]; ring
    · intro t ht
      have h₁ := (show t ∈ Icc 1 L by simpa only [uIcc_of_le hL] using ht).1
      simp only [Q, Real.smoothTransition.one_of_one_le h₁,
        Real.smoothTransition.deriv_of_one_le h₁, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        mul_zero, zero_mul, sub_zero, one_pow, mul_one, zero_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hQ.intervalIntegrable (μ := volume) 0 1) (hQ.intervalIntegrable (μ := volume) 1 L),
    htail] at hFTC
  dsimp only [R, g, n] at hFTC hshort ⊢
  linarith

/-- On a complete gradient soliton with nonnegative scale, squared distance
has directional upper supports whose traced drifted second derivatives are
bounded by `2r (C - c r)` for gradients of the potential as drift. -/
theorem exists_drifted_sq_dist_upperSupport_basis [CompleteSpace M]
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hc : 0 ≤ c) (p : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M), 1 ≤ dist p x →
      ∀ {ι : Type v} [Fintype ι]
        (b : OrthonormalBasis ι ℝ (TangentSpace I x)),
      ∃ (T : TangentSpace I x) (q : ι → ℝ → ℝ) (A : ι → ℝ), ‖T‖ = 1 ∧
        (∀ i, q i 0 = dist p x ^ 2 ∧
          (∀ᶠ z in 𝓝 (0 : ℝ), dist p (riemannianExp I M x (z • b i)) ^ 2 ≤ q i z) ∧
          (∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ (q i) z) ∧
          HasDerivAt (q i) (2 * dist p x * inner ℝ (b i) T) 0 ∧
          HasDerivAt (deriv (q i)) (A i) 0) ∧
        (∑ i, A i) - 2 * dist p x * mvfderiv I f x T ≤
          2 * dist p x * (C - c * dist p x) := by
  let : ProperSpace M := properSpace_of_completeSpace I
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall p 1).image (continuous_norm_mgradient (hf.of_le (by simp)))).bddAbove
  let K := max B 0
  have hK : 0 ≤ K := le_max_right _ _
  obtain ⟨D, hD⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hD₀ := (norm_nonneg _).trans (hD 0)
  let C := (Module.finrank ℝ E : ℝ) * D ^ 2 + 2 * D * K + c
  refine ⟨C, by dsimp only [C]; positivity, fun x hx ι _ b ↦ ?_⟩
  set L := dist p x with hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hx
  obtain ⟨γ, hγ, hγ₂, hp, hxb, hs⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := I) hL₀ p x
  have hspeed (t : ℝ) : ‖curveVelocity I γ t‖ = 1 := by
    rw [hs, sub_zero, ← hL, div_self hL₀.ne']
  clear_value L
  subst x
  have hdist : dist (γ 0) (γ L) = L := by rw [hp, ← hL]
  have hinit (t : ℝ) (ht : t ∈ Icc 0 1) : |deriv (f ∘ γ) t| ≤ K := by
    have hcurve := TauCeti.IsRiemannianManifold.dist_le_sqrt_two_mul_energy
      (s := Set.univ) ((hγ₂.of_le (by norm_num)).contMDiffOn) ht.1 (subset_univ _)
    have he : 2 * (t - 0) * energy I γ 0 t = t ^ 2 := by
      simp [energy_def, hspeed]
      ring
    rw [he, Real.sqrt_sq ht.1, hp] at hcurve
    have hball : γ t ∈ closedBall p 1 := by
      rw [mem_closedBall, dist_comm]
      exact hcurve.trans ht.2
    have hnorm : ‖mgradient I f (γ t)‖ ≤ K :=
      (hB ⟨γ t, hball, rfl⟩).trans (le_max_left _ _)
    rw [radial_slope_eq hf hγ, ← inner_mgradient]
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [hspeed, mul_one] using hnorm)
  have hbound := hsol.integral_weighted_ricci_le_slope hf hc hγ hspeed hx hK
    (fun t ↦ Real.norm_eq_abs _ ▸ hD t) hinit
  obtain ⟨q, A, hq, hA⟩ := hγ.exists_sq_dist_upperSupport_basis
    (by simpa using hL₀) hspeed (by simpa using hdist) b Real.smoothTransition.contDiff
    Real.smoothTransition.zero (Real.smoothTransition.one_of_one_le hx)
  have hcard : Fintype.card ι = Module.finrank ℝ E :=
    (Module.finrank_eq_card_basis b.toBasis).symm.trans (TauCeti.finrank_tangentSpace _)
  refine ⟨curveVelocity I γ L, q, A, hspeed L, ?_, ?_⟩
  · intro i
    simpa only [hp, sub_zero, ← hL] using hq i
  · rw [hA, hcard, sub_zero, ← radial_slope_eq hf hγ]
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)

end TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation
