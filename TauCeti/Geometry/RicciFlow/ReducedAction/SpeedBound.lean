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
import TauCeti.Geometry.Manifold.Riemannian.Curve.MetricVariation
import TauCeti.Geometry.Manifold.Riemannian.RicciFlow.MetricComparison
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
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

open Bundle CovariantDerivative Set TauCeti.WithMetric
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {γ : ℝ → M} {T L : ℝ}

variable (I g) in
/-- The squared speed of a square-time curve measured in its current metric slice. -/
def regularizedReducedEnergy (T : ℝ) (γ : ℝ → M) (s : ℝ) : ℝ :=
  (g (T - s ^ 2)).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s)

variable (g) in
/-- The squared speed in the metric at physical time `T - s²`. -/
theorem regularizedReducedEnergy_def (T : ℝ) (γ : ℝ → M) (s : ℝ) :
    regularizedReducedEnergy I g T γ s =
      (g (T - s ^ 2)).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s) := (rfl)

variable (g) in
/-- The regularized energy is nonnegative, including at a zero velocity. -/
theorem regularizedReducedEnergy_nonneg (T : ℝ) (γ : ℝ → M) (s : ℝ) :
    0 ≤ regularizedReducedEnergy I g T γ s :=
  (g (T - s ^ 2)).toRiemannianMetric.inner_self_nonneg (γ s) (curveVelocity I γ s)

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The kinetic energy of a square-time curve satisfying the intrinsic Euler equation has
derivative given by the scalar-curvature differential minus the Ricci quadratic term. -/
theorem hasDerivAt_regularizedReducedEnergy {S : Set ℝ} {s : ℝ}
    (hflow : IsRicciFlowOn g S) (hs : T - s ^ 2 ∈ interior S)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s)
    (hEL : regularizedReducedEulerCovector I g T γ s = 0) :
    HasDerivAt (regularizedReducedEnergy I g T γ)
      (4 * s ^ 2 * mvfderiv I (g (T - s ^ 2)).scalarCurvature (γ s) (curveVelocity I γ s) -
        4 * s * (g (T - s ^ 2)).ricciTensor (γ s) (curveVelocity I γ s)
          (curveVelocity I γ s)) s := by
  let G := g (T - s ^ 2)
  let v := curveVelocity I γ s
  have hone : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hg := (hflow.isSmoothMetricFamilyOn.contMDiffAt
    (mem_interior_iff_mem_nhds.mp hs) (γ s)).of_le hone
  have hmetric : HasDerivAt (fun r ↦ (g (T - r ^ 2)).inner (γ s) v v)
      (4 * s * G.ricciTensor (γ s) v v) s := by
    simpa only [G, ContMDiffRiemannianMetric.ricciTensor_def] using
      hasDerivAt_inner_comp_squareTime (g := g) (T := T) (s := s) v v
        (by simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using
          (hflow.isRicciFlowAt hs).hasDerivAt (γ s) v v)
  have hd := ContMDiffRiemannianMetric.hasDerivAt_inner_curveVelocity_self_movingMetric
    (g := g) (τ := fun r ↦ T - r ^ 2) (by simp) hγ
    (contDiffAt_const.sub (contDiffAt_id.pow 2)) hg hmetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hone
  have hELv := DFunLike.congr_fun hEL v
  rw [regularizedReducedEulerCovector_apply, LinearMap.zero_apply] at hELv
  have hELv' : inner ℝ v (acceleration (leviCivitaConnection I M) γ s) +
      4 * s * G.ricciTensor (γ s) v v -
      2 * s ^ 2 * mvfderiv I G.scalarCurvature (γ s) v = 0 := by
    simpa only [G.ricciTensor_def] using hELv
  have hsymm := real_inner_comm (acceleration (leviCivitaConnection I M) γ s) v
  unfold regularizedReducedEnergy
  refine hd.congr_deriv ?_
  -- The Euler pairing uses the inputs in the opposite order.
  rw [hsymm] at hELv'
  dsimp only [G, v] at hELv' ⊢
  linarith only [hELv']

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem continuousOn_regularizedReducedEnergy
    (hL : 0 ≤ L) (hg : IsSmoothMetricFamilyOn g (Icc (T - L ^ 2) T))
    (hγ : ∀ s ∈ Icc 0 L, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s) :
    ContinuousOn (regularizedReducedEnergy I g T γ) (Icc 0 L) := by
  have hv : ContMDiffOn 𝓘(ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) (Icc 0 L) := by
    rw [← funext (curveVelocityLift_apply (I := I) γ)]
    intro s hs
    exact ((hγ s hs).contMDiffAt_curveVelocityLift (m := 1) (by norm_num)).contMDiffWithinAt
  have ht : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun r : ℝ ↦ T - r ^ 2) :=
    contMDiff_const.sub (contMDiff_id.pow 2)
  exact (hg.contMDiffOn_inner_comp (by simp) ht.contMDiffOn
    (Real.mapsTo_sub_sq_Icc hL) hv hv).continuousOn

private theorem energy_derivative_le {s L K C e dR R : ℝ}
    (hs : 0 ≤ s) (hsL : s ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hdR : dR ≤ C * Real.sqrt e) (hRic : -(K * e) ≤ R) :
    4 * s ^ 2 * dR - 4 * s * R ≤ (2 * L ^ 2 * C + 4 * L * K) * (e + 1) := by
  have hsqrt : 2 * Real.sqrt e ≤ e + 1 := by
    nlinarith [sq_nonneg (Real.sqrt e - 1), Real.sq_sqrt he]
  have hL := hs.trans hsL
  calc
    _ = 4 * s ^ 2 * dR + 4 * s * (-R) := by ring
    _ ≤ 4 * s ^ 2 * (C * Real.sqrt e) + 4 * s * (K * e) := by
      have hR : -R ≤ K * e := by linarith only [hRic]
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
theorem regularizedReducedEnergy_add_one_le_exp {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hflow : IsRicciFlowOn g (Icc (T - L ^ 2) T))
    (hγ : ∀ s ∈ Icc 0 L, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s)
    (hEL : ∀ s ∈ Ioo 0 L, regularizedReducedEulerCovector I g T γ s = 0)
    (hRic : ∀ s ∈ Ioo 0 L, -(K * regularizedReducedEnergy I g T γ s) ≤
      (g (T - s ^ 2)).ricciTensor (γ s) (curveVelocity I γ s) (curveVelocity I γ s))
    (hScal : ∀ s ∈ Ioo 0 L, mvfderiv I (g (T - s ^ 2)).scalarCurvature (γ s)
      (curveVelocity I γ s) ≤ C * Real.sqrt (regularizedReducedEnergy I g T γ s))
    {s : ℝ} (hs : s ∈ Icc 0 L) :
    regularizedReducedEnergy I g T γ s + 1 ≤
      (regularizedReducedEnergy I g T γ 0 + 1) * Real.exp ((2 * L ^ 2 * C + 4 * L * K) * s) := by
  let A := 2 * L ^ 2 * C + 4 * L * K
  have hc := (continuousOn_regularizedReducedEnergy (hs.1.trans hs.2)
    hflow.isSmoothMetricFamilyOn hγ).add_const 1
  have h := TauCeti.le_mul_exp_integral_of_deriv_le_mul (q := fun _ ↦ A) hs.1
    (hc.mono (Icc_subset_Icc_right hs.2)) continuousOn_const intervalIntegrable_const
    (fun r hr ↦ by
      have hrL := Ioo_subset_Ioo_right hs.2 hr
      have ht : T - r ^ 2 ∈ interior (Icc (T - L ^ 2) T) := by
        rw [interior_Icc]
        exact Real.mapsTo_sub_sq_Ioo hrL
      exact (hasDerivAt_regularizedReducedEnergy hflow ht
        (hγ r (Ioo_subset_Icc_self hrL)) (hEL r hrL)).add_const 1)
    (fun r hr ↦ by
      have hrL := Ioo_subset_Ioo_right hs.2 hr
      exact energy_derivative_le hr.1.le hrL.2.le hK hC
        (regularizedReducedEnergy_nonneg g T γ r) (hScal r hrL) (hRic r hrL))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s A, A] using h

/-- A square-time reduced geodesic has a uniform velocity bound in the terminal metric.
The fixed-vector Ricci bound compares each current metric with the terminal slice. The
directional scalar-curvature bound is needed only along the open curve segment. -/
theorem norm_curveVelocity_le_of_regularizedReducedEulerCovector_eq_zero {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hflow : IsRicciFlowOn g (Icc (T - L ^ 2) T))
    (hγ : ∀ s ∈ Icc 0 L, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s)
    (hEL : ∀ s ∈ Ioo 0 L, regularizedReducedEulerCovector I g T γ s = 0)
    (hRic : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc (T - L ^ 2) T,
      |(g t).ricciTensor (γ s) (curveVelocity I γ s) (curveVelocity I γ s)| ≤
        K * (g t).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s))
    (hScal : ∀ s ∈ Ioo 0 L, mvfderiv I (g (T - s ^ 2)).scalarCurvature (γ s)
      (curveVelocity I γ s) ≤ C * Real.sqrt (regularizedReducedEnergy I g T γ s))
    {s : ℝ} (hs : s ∈ Icc 0 L) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
    ‖curveVelocity I γ s‖ ≤ Real.sqrt ((regularizedReducedEnergy I g T γ 0 + 1) *
      Real.exp (2 * K * L ^ 2 + (2 * L ^ 2 * C + 4 * L * K) * L)) := by
  let v := curveVelocity I γ s
  let A := 2 * L ^ 2 * C + 4 * L * K
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
  have hL : 0 ≤ L := hs.1.trans hs.2
  have ht := Real.mapsTo_sub_sq_Icc (T := T) hL hs
  have hT : T ∈ Icc (T - L ^ 2) T := ⟨sub_le_self _ (sq_nonneg _), le_rfl⟩
  have hRicLower (r : ℝ) (hr : r ∈ Ioo 0 L) : -(K * regularizedReducedEnergy I g T γ r) ≤
      (g (T - r ^ 2)).ricciTensor (γ r) (curveVelocity I γ r) (curveVelocity I γ r) :=
    (abs_le.mp (hRic r (Ioo_subset_Icc_self hr) _ (Real.mapsTo_sub_sq_Icc hL
      (Ioo_subset_Icc_self hr)))).1
  have henergy := regularizedReducedEnergy_add_one_le_exp hK hC hflow hγ hEL hRicLower hScal hs
  have hcompare := (inner_self_le_exp_mul_and_le_exp_mul_of_ricci_bound g (convex_Icc _ _)
    (γ s) v (fun t ht ↦ hflow.hasDerivWithinAt t ht (γ s) v v) K (hRic s hs) ht hT).1
  have htime : |T - (T - s ^ 2)| = s ^ 2 := by
    rw [sub_sub_cancel, abs_of_nonneg (sq_nonneg _)]
  rw [htime] at hcompare
  apply Real.le_sqrt_of_sq_le
  calc
    ‖v‖ ^ 2 = (g T).inner (γ s) v v := (real_inner_self_eq_norm_sq v).symm
    _ ≤ Real.exp (2 * K * s ^ 2) * regularizedReducedEnergy I g T γ s := hcompare
    _ ≤ Real.exp (2 * K * s ^ 2) * (regularizedReducedEnergy I g T γ s + 1) := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ ≤ Real.exp (2 * K * s ^ 2) *
        ((regularizedReducedEnergy I g T γ 0 + 1) * Real.exp (A * s)) := by gcongr
    _ = (regularizedReducedEnergy I g T γ 0 + 1) * Real.exp (2 * K * s ^ 2 + A * s) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      have hs₀ : 0 ≤ s := hs.1
      have hsL : s ≤ L := hs.2
      have he₀ := regularizedReducedEnergy_nonneg g T γ 0
      gcongr (regularizedReducedEnergy I g T γ 0 + 1) * Real.exp (2 * K * ?_ ^ 2 + A * ?_)

/-- The reduced geodesic is Lipschitz on its closed parameter interval for the intrinsic
extended distance in the terminal metric. -/
theorem lipschitzOnWith_toWithMetric_of_regularizedReducedEulerCovector_eq_zero {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hflow : IsRicciFlowOn g (Icc (T - L ^ 2) T))
    (hγ : ∀ s ∈ Icc 0 L, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s)
    (hEL : ∀ s ∈ Ioo 0 L, regularizedReducedEulerCovector I g T γ s = 0)
    (hRic : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc (T - L ^ 2) T,
      |(g t).ricciTensor (γ s) (curveVelocity I γ s) (curveVelocity I γ s)| ≤
        K * (g t).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s))
    (hScal : ∀ s ∈ Ioo 0 L, mvfderiv I (g (T - s ^ 2)).scalarCurvature (γ s)
      (curveVelocity I γ s) ≤ C * Real.sqrt (regularizedReducedEnergy I g T γ s)) :
    letI : LocallyCompactSpace H := I.locallyCompactSpace
    letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    letI : PseudoEMetricSpace (WithMetric (g T)) := .ofRiemannianMetric I (WithMetric (g T))
    LipschitzOnWith (Real.toNNReal (Real.sqrt ((regularizedReducedEnergy I g T γ 0 + 1) *
      Real.exp (2 * K * L ^ 2 + (2 * L ^ 2 * C + 4 * L * K) * L))))
      (toWithMetric (g T) ∘ γ) (Icc 0 L) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : PseudoEMetricSpace (WithMetric (g T)) := .ofRiemannianMetric I (WithMetric (g T))
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
  refine IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le (I := I)
    (convex_Icc 0 L).ordConnected (fun s hs ↦
      (contMDiff_toWithMetric (g := g T)).contMDiffAt.comp s
        ((hγ s hs).of_le (by norm_num))) fun s hs ↦ ?_
  rw [ContMDiffRiemannianMetric.norm_curveVelocity_toWithMetric, ← (g T).inner_eq,
    ← norm_eq_sqrt_real_inner, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact norm_curveVelocity_le_of_regularizedReducedEulerCovector_eq_zero hK hC hflow hγ hEL
    hRic hScal hs

end TauCeti.Manifold
