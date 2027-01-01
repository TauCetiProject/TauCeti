/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.RicciFlow.Curve.Pairing
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curve
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.Real.Sqrt

/-!
# Speed bounds for reduced geodesics

In square time `s`, the kinetic energy `e(s) = g(T - s²)(α'(s), α'(s))` of a reduced
geodesic satisfies `e'(s) = 4s² dScal(α') - 4s Ric(α', α')`. Evaluating the intrinsic
Euler covector on the velocity determines the acceleration contribution to this identity.
The scalar differential inequality from curvature bounds controls `e + 1` by an exponential.
Comparison of metric slices then bounds the speed in the terminal metric `g(T)`.

The Euler equation is used only on the open parameter segment, and the estimates extend
to its endpoints by continuity. All curvature bounds are explicit hypotheses.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 7.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set TauCeti.WithMetric
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {γ : ℝ → M} {T L : ℝ}

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The kinetic energy of a square-time curve satisfying the intrinsic Euler equation has
derivative given by the scalar-curvature differential minus the Ricci quadratic term. -/
theorem hasDerivAt_regularizedReducedEnergy_of_regularizedReducedEulerCovector_eq_zero
    {S : Set ℝ} {s : ℝ}
    (hflow : IsRicciFlowOn g S) (hs : ∀ᶠ r in 𝓝 s, T - r ^ 2 ∈ S)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s)
    (hEL : regularizedReducedEulerCovector I g T γ s = 0) :
    HasDerivAt (regularizedReducedEnergy g T γ)
      (4 * s ^ 2 * mvfderiv I (g (T - s ^ 2)).scalarCurvature (γ s) (curveVelocity I γ s) -
        4 * s * (g (T - s ^ 2)).ricciTensor (γ s) (curveVelocity I γ s)
          (curveVelocity I γ s)) s := by
  let G := g (T - s ^ 2)
  let v := curveVelocity I γ s
  have hτ : HasDerivAt (fun r : ℝ ↦ T - r ^ 2) (-2 * s) s := by
    convert (hasDerivAt_pow 2 s).const_sub T using 1
    ring
  have hv := (hγ.contMDiffAt_curveVelocityLift (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  rw [funext (curveVelocityLift_apply (I := I) γ)] at hv
  have hd := hflow.hasDerivAt_inner_alongCurve hτ hs hv hv
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hELv := DFunLike.congr_fun hEL v
  rw [regularizedReducedEulerCovector_apply, LinearMap.zero_apply] at hELv
  have hELv' : inner ℝ v (acceleration (leviCivitaConnection I M) γ s) +
      4 * s * G.ricciTensor (γ s) v v -
      2 * s ^ 2 * mvfderiv I G.scalarCurvature (γ s) v = 0 := by
    simpa only [G.ricciTensor_def] using hELv
  rw [funext (regularizedReducedEnergy_def g T γ)]
  dsimp only at hd
  refine hd.congr_deriv ?_
  let c := G.leviCivitaConnection (by simp)
  have hc : c = leviCivitaConnection I M := G.leviCivitaConnection_def (by simp)
  have ha : alongCurve c γ (curveVelocity I γ) s =
      acceleration (leviCivitaConnection I M) γ s := by rw [hc, acceleration_def]
  -- Name the frozen connection and velocity before rewriting both covariant terms.
  change -2 * G.ricciTensor (γ s) v v * (-2 * s) +
    (G.inner (γ s) (alongCurve c γ (curveVelocity I γ) s) v +
      G.inner (γ s) v (alongCurve c γ (curveVelocity I γ) s)) = _
  simp only [ha, ← G.inner_riemannianBundle]
  rw [← real_inner_comm (acceleration (leviCivitaConnection I M) γ s) v]
  linear_combination 2 * hELv'

private theorem energy_derivative_le {s L K C e dR R : ℝ}
    (hs : 0 ≤ s) (hsL : s ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hdR : dR ≤ C * Real.sqrt e) (hRic : -(K * e) ≤ R) :
    4 * s ^ 2 * dR - 4 * s * R ≤ (2 * L ^ 2 * C + 4 * L * K) * (e + 1) := by
  have hsqrt : 2 * Real.sqrt e ≤ e + 1 := by
    simpa only [mul_one, Real.sq_sqrt he, one_pow] using two_mul_le_add_sq (Real.sqrt e) 1
  have hL := hs.trans hsL
  calc
    _ = 4 * s ^ 2 * dR + 4 * s * (-R) := by ring
    _ ≤ 4 * s ^ 2 * (C * Real.sqrt e) + 4 * s * (K * e) := by
      have hR : -R ≤ K * e := neg_le.mp hRic
      gcongr
    _ ≤ 4 * L ^ 2 * (C * Real.sqrt e) + 4 * L * (K * e) := by gcongr
    _ = (2 * L ^ 2 * C) * (2 * Real.sqrt e) + (4 * L * K) * e := by ring
    _ ≤ (2 * L ^ 2 * C) * (e + 1) + (4 * L * K) * (e + 1) := by
      have he' : e ≤ e + 1 := le_add_of_nonneg_right zero_le_one
      gcongr
    _ = _ := by ring

/-- Along a square-time reduced geodesic, a lower Ricci bound and an upper directional
scalar-curvature derivative bound control the energy from time zero. Neither curvature
bound nor the Euler equation needs to be supplied at the endpoints. -/
theorem regularizedReducedEnergy_add_one_le_mul_exp_of_regularizedReducedEulerCovector_eq_zero
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hflow : IsRicciFlowOn g (Icc (T - L ^ 2) T))
    (hγ : ∀ s ∈ Icc 0 L, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ s)
    (hγ₂ : ∀ s ∈ Ioo 0 L, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s)
    (hEL : ∀ s ∈ Ioo 0 L, regularizedReducedEulerCovector I g T γ s = 0)
    (hRic : ∀ s ∈ Ioo 0 L, -(K * regularizedReducedEnergy g T γ s) ≤
      (g (T - s ^ 2)).ricciTensor (γ s) (curveVelocity I γ s) (curveVelocity I γ s))
    (hScal : ∀ s ∈ Ioo 0 L, mvfderiv I (g (T - s ^ 2)).scalarCurvature (γ s)
      (curveVelocity I γ s) ≤ C * Real.sqrt (regularizedReducedEnergy g T γ s))
    {s : ℝ} (hs : s ∈ Icc 0 L) :
    regularizedReducedEnergy g T γ s + 1 ≤
      (regularizedReducedEnergy g T γ 0 + 1) * Real.exp ((2 * L ^ 2 * C + 4 * L * K) * s) := by
  let A := 2 * L ^ 2 * C + 4 * L * K
  have hc := (continuousOn_regularizedReducedEnergy
    hflow.isSmoothMetricFamilyOn.isContinuousMetricFamilyOn
    (Real.mapsTo_sub_sq_Icc (hs.1.trans hs.2)) hγ).add_const 1
  have h := TauCeti.le_mul_exp_integral_of_deriv_le_mul (q := fun _ ↦ A) hs.1
    (hc.mono (Icc_subset_Icc_right hs.2)) continuousOn_const intervalIntegrable_const
    (fun r hr ↦ by
      have hrL := Ioo_subset_Ioo_right hs.2 hr
      have ht : ∀ᶠ q in 𝓝 r, T - q ^ 2 ∈ Icc (T - L ^ 2) T := by
        filter_upwards [Ioo_mem_nhds hrL.1 hrL.2] with q hq
        exact Ioo_subset_Icc_self (Real.mapsTo_sub_sq_Ioo hq)
      exact (hasDerivAt_regularizedReducedEnergy_of_regularizedReducedEulerCovector_eq_zero
        hflow ht (hγ₂ r hrL) (hEL r hrL)).add_const 1)
    (fun r hr ↦ by
      have hrL := Ioo_subset_Ioo_right hs.2 hr
      exact energy_derivative_le hr.1.le hrL.2.le hK hC
        (regularizedReducedEnergy_nonneg g T γ r) (hScal r hrL) (hRic r hrL))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s A, A] using h

/-- A square-time reduced geodesic has a uniform velocity bound in the terminal metric.
The directional lower Ricci bound compares each current metric with the terminal slice. The
directional scalar-curvature bound is needed only along the open curve segment. -/
theorem norm_curveVelocity_le_of_regularizedReducedEulerCovector_eq_zero {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hflow : IsRicciFlowOn g (Icc (T - L ^ 2) T))
    (hγ : ∀ s ∈ Icc 0 L, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ s)
    (hγ₂ : ∀ s ∈ Ioo 0 L, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s)
    (hEL : ∀ s ∈ Ioo 0 L, regularizedReducedEulerCovector I g T γ s = 0)
    (hRic : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc (T - s ^ 2) T,
      -(K * (g t).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s)) ≤
        (g t).ricciTensor (γ s) (curveVelocity I γ s) (curveVelocity I γ s))
    (hScal : ∀ s ∈ Ioo 0 L, mvfderiv I (g (T - s ^ 2)).scalarCurvature (γ s)
      (curveVelocity I γ s) ≤ C * Real.sqrt (regularizedReducedEnergy g T γ s))
    {s : ℝ} (hs : s ∈ Icc 0 L) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
    ‖curveVelocity I γ s‖ ≤ Real.sqrt ((regularizedReducedEnergy g T γ 0 + 1) *
      Real.exp (2 * K * L ^ 2 + (2 * L ^ 2 * C + 4 * L * K) * L)) := by
  let v := curveVelocity I γ s
  let A := 2 * L ^ 2 * C + 4 * L * K
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
  have hL : 0 ≤ L := hs.1.trans hs.2
  have ht := Real.mapsTo_sub_sq_Icc (T := T) hL hs
  have hspan : T - s ^ 2 ≤ T := sub_le_self _ (sq_nonneg _)
  have hRicLower (r : ℝ) (hr : r ∈ Ioo 0 L) : -(K * regularizedReducedEnergy g T γ r) ≤
      (g (T - r ^ 2)).ricciTensor (γ r) (curveVelocity I γ r) (curveVelocity I γ r) := by
    rw [regularizedReducedEnergy_def]
    exact hRic r (Ioo_subset_Icc_self hr) _ (left_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))
  have henergy :=
    regularizedReducedEnergy_add_one_le_mul_exp_of_regularizedReducedEulerCovector_eq_zero
      hK hC hflow hγ hγ₂ hEL hRicLower hScal hs
  have hsub : Icc (T - s ^ 2) T ⊆ Icc (T - L ^ 2) T := Icc_subset_Icc_left ht.1
  have hpair t (h : t ∈ Icc (T - s ^ 2) T) :=
    (hflow.hasDerivWithinAt t (hsub h) (γ s) v v).mono hsub
  have hcompare := TauCeti.le_mul_exp_integral_of_deriv_le_mul hspan (q := fun _ ↦ 2 * K)
    (fun t ht ↦ (hpair t ht).continuousWithinAt) continuousOn_const intervalIntegrable_const
    (fun t ht ↦ (hpair t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht ↦ by linarith only [hRic s hs t (Ioo_subset_Icc_self ht)])
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul, mul_comm (s ^ 2),
    mul_comm ((g (T - s ^ 2)).inner (γ s) v v)] at hcompare
  apply Real.le_sqrt_of_sq_le
  calc
    ‖v‖ ^ 2 = (g T).inner (γ s) v v := (g T).norm_sq (γ s) v
    _ ≤ Real.exp (2 * K * s ^ 2) * regularizedReducedEnergy g T γ s := by
      rw [regularizedReducedEnergy_def]
      exact hcompare
    _ ≤ Real.exp (2 * K * s ^ 2) * (regularizedReducedEnergy g T γ s + 1) := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ ≤ Real.exp (2 * K * s ^ 2) *
        ((regularizedReducedEnergy g T γ 0 + 1) * Real.exp (A * s)) := by gcongr
    _ = (regularizedReducedEnergy g T γ 0 + 1) * Real.exp (2 * K * s ^ 2 + A * s) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      have hs₀ : 0 ≤ s := hs.1
      have hsL : s ≤ L := hs.2
      have he₀ := regularizedReducedEnergy_nonneg g T γ 0
      gcongr (regularizedReducedEnergy g T γ 0 + 1) * Real.exp (2 * K * ?_ ^ 2 + A * ?_)

/-- The reduced geodesic is Lipschitz on its closed parameter interval for the intrinsic
extended distance in the terminal metric. -/
theorem lipschitzOnWith_toWithMetric_of_regularizedReducedEulerCovector_eq_zero {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hflow : IsRicciFlowOn g (Icc (T - L ^ 2) T))
    (hγ : ∀ s ∈ Icc 0 L, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ s)
    (hγ₂ : ∀ s ∈ Ioo 0 L, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s)
    (hEL : ∀ s ∈ Ioo 0 L, regularizedReducedEulerCovector I g T γ s = 0)
    (hRic : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc (T - s ^ 2) T,
      -(K * (g t).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s)) ≤
        (g t).ricciTensor (γ s) (curveVelocity I γ s) (curveVelocity I γ s))
    (hScal : ∀ s ∈ Ioo 0 L, mvfderiv I (g (T - s ^ 2)).scalarCurvature (γ s)
      (curveVelocity I γ s) ≤ C * Real.sqrt (regularizedReducedEnergy g T γ s)) :
    letI : LocallyCompactSpace H := I.locallyCompactSpace
    letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    letI : PseudoEMetricSpace (WithMetric (g T)) := .ofRiemannianMetric I (WithMetric (g T))
    LipschitzOnWith (Real.toNNReal (Real.sqrt ((regularizedReducedEnergy g T γ 0 + 1) *
      Real.exp (2 * K * L ^ 2 + (2 * L ^ 2 * C + 4 * L * K) * L))))
      (toWithMetric (g T) ∘ γ) (Icc 0 L) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : PseudoEMetricSpace (WithMetric (g T)) := .ofRiemannianMetric I (WithMetric (g T))
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
  refine IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le (I := I)
    (convex_Icc 0 L).ordConnected (fun s hs ↦
      (contMDiff_toWithMetric (g := g T)).contMDiffAt.comp s (hγ s hs)) fun s hs ↦ ?_
  rw [ContMDiffRiemannianMetric.norm_curveVelocity_toWithMetric, ← (g T).inner_eq,
    ← norm_eq_sqrt_real_inner, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact norm_curveVelocity_le_of_regularizedReducedEulerCovector_eq_zero hK hC hflow hγ hγ₂ hEL
    hRic hScal hs

end TauCeti.Manifold
