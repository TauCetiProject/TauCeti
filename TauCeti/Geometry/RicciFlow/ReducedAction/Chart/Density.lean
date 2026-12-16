/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ReducedPhase
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The regularized action density in a fixed chart

The density agrees with its chart expression, which is continuous on the backward slab.
On a compact part of a chart, the density has uniform quadratic bounds in the coordinate
velocity. In particular, bounded coordinate velocities give bounded density, and integrable
density gives square-integrable coordinate velocity.
The corresponding action bound and the local regularity of the coordinate curve are available
for individual finite-action pieces.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology intervalIntegral

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {T : ℝ}

variable (g T) in
/-- The square-time action integrand on time, chart position and coordinate velocity. -/
def regularizedReducedActionChartDensity (p : M) (z : ℝ × E × E) : ℝ :=
  squareTimeChartMetric g T p (z.1, z.2.1) z.2.2 z.2.2 / 2 +
    2 * z.1 ^ 2 * squareTimeChartScalar g T p (z.1, z.2.1)

variable (g T) in
omit [I.Boundaryless] in
/-- The chart density combines the square-time metric and scalar coefficients. -/
theorem regularizedReducedActionChartDensity_def (p : M) (z : ℝ × E × E) :
    regularizedReducedActionChartDensity g T p z =
      squareTimeChartMetric g T p (z.1, z.2.1) z.2.2 z.2.2 / 2 +
        2 * z.1 ^ 2 * squareTimeChartScalar g T p (z.1, z.2.1) :=
  (rfl)

/-- The chart integrand is continuous for positions in the chart target and times in the slab. -/
theorem continuousOn_regularizedReducedActionChartDensity {B : ℝ} (hB : 0 ≤ B) (p : M)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - B ^ 2) T)) :
    ContinuousOn (regularizedReducedActionChartDensity g T p)
      (Icc 0 B ×ˢ ((extChartAt I p).target ×ˢ univ)) := by
  have htime := Real.mapsTo_sub_sq_Icc (T := T) hB
  have ht : Continuous (fun z : ℝ × E × E ↦ T - z.1 ^ 2) := by fun_prop
  have hx : Continuous (fun z : ℝ × E × E ↦ z.2.1) := by fun_prop
  have hv : Continuous (fun z : ℝ × E × E ↦ z.2.2) := by fun_prop
  let U : Set (ℝ × E × E) := Icc 0 B ×ˢ ((extChartAt I p).target ×ˢ univ)
  have htx : MapsTo (fun z : ℝ × E × E ↦ (T - z.1 ^ 2, z.2.1))
      U (Icc (T - B ^ 2) T ×ˢ (extChartAt I p).target) := fun _ hz ↦ ⟨htime hz.1, hz.2.1⟩
  have hxt : MapsTo (fun z : ℝ × E × E ↦ z.2.1) U (extChartAt I p).target :=
    fun _ hz ↦ hz.2.1
  have hcoeff := (hg.contDiffOn_chartMetric p).continuousOn.comp
    (ht.prodMk hx).continuousOn htx
  have hpot := (continuousOn_scalarCurvature_Icc g hg).comp
    (ht.continuousOn.prodMk ((continuousOn_extChartAt_symm p).comp hx.continuousOn hxt))
    (fun _ hz ↦ ⟨htime hz.1, mem_univ _⟩)
  have hweight : Continuous (fun z : ℝ × E × E ↦ 2 * z.1 ^ 2) := by fun_prop
  refine ((((hcoeff.clm_apply hv.continuousOn).clm_apply hv.continuousOn).div_const 2).add
    (hweight.continuousOn.mul hpot)).congr ?_
  intro z _
  simp only [regularizedReducedActionChartDensity_def, squareTimeChartMetric_apply,
    squareTimeChartScalar_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]

omit [I.Boundaryless] [T2Space M] in
/-- On a compact part of the chart target, the moving square-time metric has uniform
lower and upper quadratic bounds throughout the backward slab. -/
private theorem exists_squareTimeChartMetric_bounds {b : ℝ} (hb : 0 ≤ b) (p : M)
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    ∃ c > (0 : ℝ), ∃ L : ℝ, ∀ s ∈ Icc 0 b, ∀ y ∈ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ squareTimeChartMetric g T p (s, y) v v ∧
        |squareTimeChartMetric g T p (s, y) v v| ≤ L * ‖v‖ ^ 2 := by
  have hc : ContinuousOn (squareTimeChartMetric g T p) (Icc 0 b ×ˢ K) := by
    have htime := Real.mapsTo_sub_sq_Icc (T := T) hb
    have hcont : Continuous (fun z : ℝ × E ↦ (T - z.1 ^ 2, z.2)) := by fun_prop
    have hmaps : MapsTo (fun z : ℝ × E ↦ (T - z.1 ^ 2, z.2)) (Icc 0 b ×ˢ K)
        (Icc (T - b ^ 2) T ×ˢ (extChartAt I p).target) :=
      fun z hz ↦ ⟨htime hz.1, hKt hz.2⟩
    exact ((hg.contDiffOn_chartMetric p).continuousOn.comp hcont.continuousOn
      hmaps).congr
      (fun z _ ↦ squareTimeChartMetric_apply g T p z)
  have hcompact : IsCompact (Icc 0 b ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨c, hcpos, hlo⟩ := hcompact.exists_pos_forall_mul_norm_sq_le hc
    (fun z hz v hv ↦ by
      rw [squareTimeChartMetric_apply]
      exact (g (T - z.1 ^ 2)).chartMetric_pos (hKt hz.2) hv)
  let : SeminormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toSeminormedAddCommGroup
  let : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  obtain ⟨L, hL⟩ := hcompact.exists_bound_of_continuousOn (E := E →L[ℝ] E →L[ℝ] ℝ) hc
  refine ⟨c, hcpos, L, fun s hs y hy v ↦ ⟨hlo (s, y) ⟨hs, hy⟩ v, ?_⟩⟩
  simpa only [Real.norm_eq_abs, pow_two, mul_assoc] using
    (squareTimeChartMetric g T p (s, y)).le_of_opNorm₂_le_of_le
      (hL (s, y) ⟨hs, hy⟩) (le_refl ‖v‖) (le_refl ‖v‖)

/-- On a compact part of a chart, the absolute square-time action density and the
squared coordinate velocity control each other up to a uniform constant. -/
theorem exists_regularizedReducedActionChartDensity_quadratic_bounds {b : ℝ} (hb : 0 ≤ b)
    (p : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    ∃ A > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc 0 b, ∀ y ∈ K, ∀ v : E,
      ‖v‖ ^ 2 ≤ A * (|regularizedReducedActionChartDensity g T p (s, y, v)| + C) ∧
        |regularizedReducedActionChartDensity g T p (s, y, v)| ≤ A * ‖v‖ ^ 2 + C := by
  obtain ⟨c, hc, L, hmetric⟩ := exists_squareTimeChartMetric_bounds hb p hK hKt hg
  let P : ℝ × E → ℝ := fun z ↦ regularizedReducedActionChartDensity g T p (z.1, z.2, 0)
  have hP : ContinuousOn P (Icc 0 b ×ˢ K) := by
    have hf : Continuous (fun z : ℝ × E ↦ (z.1, z.2, (0 : E))) := by fun_prop
    exact (continuousOn_regularizedReducedActionChartDensity hb p hg).comp hf.continuousOn
      (fun _ hz ↦ ⟨hz.1, hKt hz.2, mem_univ _⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hP
  refine ⟨max (2 / c) (L / 2), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    max C 0, le_max_right _ _, ?_⟩
  intro s hs y hy v
  have hp : |2 * s ^ 2 * squareTimeChartScalar g T p (s, y)| ≤ max C 0 := by
    have he := (hC (s, y) ⟨hs, hy⟩).trans (le_max_left C 0)
    simpa only [P, regularizedReducedActionChartDensity_def, Real.norm_eq_abs,
      map_zero, zero_apply, zero_div, zero_add] using he
  obtain ⟨hlo, hup⟩ := hmetric s hs y hy v
  let f := regularizedReducedActionChartDensity g T p (s, y, v)
  have he : f = squareTimeChartMetric g T p (s, y) v v / 2 +
      2 * s ^ 2 * squareTimeChartScalar g T p (s, y) :=
    regularizedReducedActionChartDensity_def _ _ _ _
  have hkin : c * ‖v‖ ^ 2 ≤ 2 * (|f| + max C 0) := by
    linarith only [hlo, le_abs_self f,
      neg_abs_le (2 * s ^ 2 * squareTimeChartScalar g T p (s, y)), hp, he]
  refine ⟨?_, ?_⟩
  · have hs' : ‖v‖ ^ 2 ≤ (2 / c) * (|f| + max C 0) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith only [hkin]
    exact hs'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [regularizedReducedActionChartDensity_def]
    calc
      |squareTimeChartMetric g T p (s, y) v v / 2 +
          2 * s ^ 2 * squareTimeChartScalar g T p (s, y)| ≤
          |squareTimeChartMetric g T p (s, y) v v / 2| +
            |2 * s ^ 2 * squareTimeChartScalar g T p (s, y)| := abs_add_le _ _
      _ ≤ max (2 / c) (L / 2) * ‖v‖ ^ 2 + max C 0 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hup' := mul_le_mul_of_nonneg_right (le_max_right (2 / c) (L / 2)) (sq_nonneg ‖v‖)
        linarith only [hup, hup', hp]

/-- An extended-chart representative and its derivative give the same reduced action density
as the original curve. -/
theorem _root_.HasDerivAt.regularizedReducedActionDensity_eq_regularizedReducedActionChartDensity
    {γ : ℝ → M} {k : ℝ → E} {s : ℝ} {p : M} (hk : HasDerivAt k (deriv k s) s)
    (hkt : k s ∈ (extChartAt I p).target)
    (heq : γ =ᶠ[𝓝 s] (extChartAt I p).symm ∘ k) :
    regularizedReducedActionDensity g T γ s =
      regularizedReducedActionChartDensity g T p (s, k s, deriv k s) := by
  let e := extChartAt I p
  have hinv := ((contMDiffOn_extChartAt_symm (I := I) (n := 1) p).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hkt)).mdifferentiableAt one_ne_zero
  have hγ := (hinv.comp s hk.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq heq
  have he : γ s = (extChartAt I p).symm (k s) := heq.eq_of_nhds
  have hsrc : γ s ∈ e.source := he ▸ e.map_target hkt
  have hkγ : e ∘ γ =ᶠ[𝓝 s] k := by
    filter_upwards [heq, hk.continuousAt.eventually_mem
      ((isOpen_extChartAt_target p).mem_nhds hkt)] with t ht ht'
    exact (congrArg e ht).trans (e.right_inv ht')
  have hx : extChartAt I p (γ s) = k s := hkγ.eq_of_nhds
  have hsrc' : γ s ∈ (chartAt H p).source := by simpa only [e, extChartAt_source] using hsrc
  have hcoord : (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ
      (γ s) (curveVelocity I γ s) = deriv k s := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) hsrc']
    exact ((hasMFDerivAt_curveVelocity hγ).hasDerivAt_extChartAt_comp hsrc).unique
      (hk.congr_of_eventuallyEq hkγ)
  have hmetric := ((g (T - s ^ 2)).toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt
    (x₀ := p) hsrc (curveVelocity I γ s) (curveVelocity I γ s))
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    hx, hcoord] at hmetric
  simp only [regularizedReducedActionDensity_def, regularizedReducedActionChartDensity_def,
    squareTimeChartMetric_apply, squareTimeChartScalar_apply]
  rw [hmetric]
  rw [he]

/-- The square of the coordinate velocity of a finite-action piece is integrable
when the chart positions stay in a compact part of the chart target. -/
theorem intervalIntegrable_sq_norm_deriv_of_chart {b a d : ℝ} (hb : 0 ≤ b)
    (had : a ≤ d) (hslab : Ioo a d ⊆ Icc 0 b) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - b ^ 2) T))
    {γ : ℝ → M} {k : ℝ → E} (hreg : ContDiffOn ℝ 1 k (Ioo a d))
    (hpos : MapsTo k (Ioo a d) K)
    (hgerm : ∀ s ∈ Ioo a d, γ =ᶠ[𝓝 s] (extChartAt I p).symm ∘ k)
    (hL : IntervalIntegrable (regularizedReducedActionDensity g T γ) volume a d) :
    IntervalIntegrable (fun s ↦ ‖deriv k s‖ ^ 2) volume a d := by
  obtain ⟨A, _, C, _, hbound⟩ :=
    exists_regularizedReducedActionChartDensity_quadratic_bounds hb p hK hKt hg
  have hmajor : IntervalIntegrable (fun s ↦ A * (|regularizedReducedActionDensity g T γ s| + C))
      volume a d := (hL.abs.add intervalIntegrable_const).const_mul _
  have hmeas : AEStronglyMeasurable (fun s ↦ ‖deriv k s‖ ^ 2) (volume.restrict (uIoc a d)) := by
    rw [uIoc_of_le had, ← restrict_Ioo_eq_restrict_Ioc]
    have hcont := (hreg.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).norm.fun_pow 2
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  apply hmajor.mono_fun' hmeas
  rw [uIoc_of_le had, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hk := ((hreg.differentiableOn one_ne_zero).differentiableAt
    (isOpen_Ioo.mem_nhds hs)).hasDerivAt
  have heq := hk.regularizedReducedActionDensity_eq_regularizedReducedActionChartDensity
    (g := g) (T := T) (hKt (hpos hs)) (hgerm s hs)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), heq]
  exact (hbound s (hslab hs) (k s) (hpos hs) (deriv k s)).1

/-- The chart energy and the length of its parameter interval control the absolute action. -/
theorem abs_integral_regularizedReducedActionDensity_le_of_chart
    {γ : ℝ → M} {k : ℝ → E} {a d b A C : ℝ} (had : a ≤ d)
    (hslab : Icc a d ⊆ Icc 0 b) (p : M) {K : Set E}
    (hKt : K ⊆ (extChartAt I p).target)
    (hkd : ∀ s ∈ Icc a d, ContDiffAt ℝ 1 k s) (hpos : MapsTo k (Icc a d) K)
    (hgerm : ∀ s ∈ Ioo a d, γ =ᶠ[𝓝 s] (extChartAt I p).symm ∘ k)
    (hi : IntervalIntegrable (regularizedReducedActionDensity g T γ) volume a d)
    (hbound : ∀ s ∈ Icc 0 b, ∀ y ∈ K, ∀ v : E,
      |regularizedReducedActionChartDensity g T p (s, y, v)| ≤ A * ‖v‖ ^ 2 + C) :
    |∫ s in a..d, regularizedReducedActionDensity g T γ s| ≤
      A * (∫ s in a..d, ‖deriv k s‖ ^ 2) + C * (d - a) := by
  have hki : IntervalIntegrable (fun s ↦ ‖deriv k s‖ ^ 2) volume a d := by
    refine ContinuousOn.intervalIntegrable_of_Icc had ((ContinuousOn.norm ?_).pow 2)
    intro s hs
    have hderiv : deriv k = (fun x ↦ fderiv ℝ k x 1) :=
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm
    rw [hderiv]
    exact (((hkd s hs).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hmajor := intervalIntegral.integral_mono_on_of_le_Ioo had hi.abs
    ((hki.const_mul A).add intervalIntegrable_const) (fun s hs ↦ by
      have hs' := Ioo_subset_Icc_self hs
      have hdk := (hkd s hs').differentiableAt one_ne_zero |>.hasDerivAt
      rw [hdk.regularizedReducedActionDensity_eq_regularizedReducedActionChartDensity
        (hKt (hpos hs')) (hgerm s hs)]
      exact hbound s (hslab hs') (k s) (hpos hs') _)
  rw [intervalIntegral.integral_add (hki.const_mul A) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm (d - a) C] at hmajor
  have hnew := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := regularizedReducedActionDensity g T γ) had
  simp only [Real.norm_eq_abs] at hnew
  exact hnew.trans hmajor

/-- Local chart regularity and square-integrable coordinate velocity for a finite-action piece. -/
theorem continuousOn_and_contDiffOn_and_intervalIntegrable_sq_norm_deriv_extChartAt_comp
    {α : ℝ → M} {a c b : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (p : M)
    (hαcont : ContinuousOn α (Icc a c)) (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo a c))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume a c)
    (hg : IsSmoothMetricFamilyOn g (Icc (T - b ^ 2) T)) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (hsrc : MapsTo α (Icc a c) (extChartAt I p).source)
    (hpos : MapsTo (extChartAt I p ∘ α) (Icc a c) K) :
    ContinuousOn (extChartAt I p ∘ α) (Icc a c) ∧
      ContDiffOn ℝ 1 (extChartAt I p ∘ α) (Ioo a c) ∧
      IntervalIntegrable (fun s ↦ ‖deriv (extChartAt I p ∘ α) s‖ ^ 2) volume a c := by
  let e := extChartAt I p
  let f := e ∘ α
  have hf : ContinuousOn f (Icc a c) := (continuousOn_extChartAt p).comp hαcont hsrc
  have hreg : ContDiffOn ℝ 1 f (Ioo a c) :=
    hα.contDiffOn_extChartAt_comp (hsrc.mono_left Ioo_subset_Icc_self)
  have hgerm : ∀ s ∈ Ioo a c, α =ᶠ[𝓝 s] e.symm ∘ f := fun s hs ↦
    eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2) fun t ht ↦ (e.left_inv (hsrc ht)).symm
  exact ⟨hf, hreg, intervalIntegrable_sq_norm_deriv_of_chart (ha.trans (hac.trans hcb)) hac
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hcb)) p
      hK hKt hg hreg (hpos.mono_left Ioo_subset_Icc_self) hgerm hαint⟩

end TauCeti.Manifold
