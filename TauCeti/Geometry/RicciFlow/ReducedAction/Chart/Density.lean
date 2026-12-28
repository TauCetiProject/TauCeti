/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ReducedPhase.SquareTime
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.ChartAction
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Variation

/-!
# The regularized action density in a fixed chart

Joint continuity of the metric and scalar curvature on `[T - B², T]` gives continuity of the
chart density
for square times in `[-B, B]` and uniform quadratic bounds in the coordinate velocity
on compact chart regions. In particular, bounded coordinate velocities give bounded density,
and integrable density gives square-integrable coordinate velocity there.
The corresponding action and energy bounds apply to individual curve pieces.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology intervalIntegral

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {T : ℝ}

variable (g T) in
/-- The square-time action integrand on time, chart position and coordinate velocity. -/
def regularizedReducedActionChartDensity (p : M) (z : ℝ × E × E) : ℝ :=
  squareTimeChartMetric g T p (z.1, z.2.1) z.2.2 z.2.2 / 2 +
    2 * z.1 ^ 2 * squareTimeChartScalar g T p (z.1, z.2.1)

variable (g T) in
/-- The chart density combines the square-time metric and scalar coefficients. -/
theorem regularizedReducedActionChartDensity_def (p : M) (z : ℝ × E × E) :
    regularizedReducedActionChartDensity g T p z =
      squareTimeChartMetric g T p (z.1, z.2.1) z.2.2 z.2.2 / 2 +
        2 * z.1 ^ 2 * squareTimeChartScalar g T p (z.1, z.2.1) :=
  (rfl)

variable (g T) in
/-- At zero square time the chart density is the kinetic term. -/
@[simp] theorem regularizedReducedActionChartDensity_zero_time (p : M) (y v : E) :
    regularizedReducedActionChartDensity g T p (0, y, v) =
      squareTimeChartMetric g T p (0, y) v v / 2 := by
  simp [regularizedReducedActionChartDensity_def]

variable (g T) in
/-- At zero velocity the chart density is the scalar potential. -/
@[simp] theorem regularizedReducedActionChartDensity_zero_velocity (p : M) (s : ℝ) (y : E) :
    regularizedReducedActionChartDensity g T p (s, y, 0) =
      2 * s ^ 2 * squareTimeChartScalar g T p (s, y) := by
  simp [regularizedReducedActionChartDensity_def]

/-- The chart density is unchanged when square time is replaced by its absolute value. -/
@[simp] theorem regularizedReducedActionChartDensity_abs_time (p : M) (s : ℝ) (y v : E) :
    regularizedReducedActionChartDensity g T p (|s|, y, v) =
      regularizedReducedActionChartDensity g T p (s, y, v) := by
  simp only [regularizedReducedActionChartDensity_def, squareTimeChartMetric_apply,
    squareTimeChartScalar_apply, sq_abs]

/-- Reversing square time leaves the chart density unchanged. -/
@[simp] theorem regularizedReducedActionChartDensity_neg_time (p : M) (s : ℝ) (y v : E) :
    regularizedReducedActionChartDensity g T p (-s, y, v) =
      regularizedReducedActionChartDensity g T p (s, y, v) := by
  simp only [regularizedReducedActionChartDensity_def, squareTimeChartMetric_apply,
    squareTimeChartScalar_apply, neg_sq]

/-- Reversing coordinate velocity leaves the chart density unchanged. -/
@[simp] theorem regularizedReducedActionChartDensity_neg_velocity (p : M) (s : ℝ) (y v : E) :
    regularizedReducedActionChartDensity g T p (s, y, -v) =
      regularizedReducedActionChartDensity g T p (s, y, v) := by
  simp only [regularizedReducedActionChartDensity_def, map_neg, neg_apply, neg_neg]

/-- Jointly `C^n` chart coefficients give a `C^n` density on the product with velocity space. -/
theorem contDiffOn_regularizedReducedActionChartDensity {n : ℕ∞ω} (p : M) {U : Set (ℝ × E)}
    (hG : ContDiffOn ℝ n (squareTimeChartMetric g T p) U)
    (hR : ContDiffOn ℝ n (squareTimeChartScalar g T p) U) :
    ContDiffOn ℝ n (regularizedReducedActionChartDensity g T p)
      ((fun z : ℝ × E × E ↦ (z.1, z.2.1)) ⁻¹' U) := by
  have hP : ContDiff ℝ n (fun z : ℝ × E × E ↦ (z.1, z.2.1)) := by fun_prop
  have hV : ContDiff ℝ n (fun z : ℝ × E × E ↦ z.2.2) := by fun_prop
  have hweight : ContDiff ℝ n (fun z : ℝ × E × E ↦ 2 * z.1 ^ 2) := by fun_prop
  have hmaps : MapsTo (fun z : ℝ × E × E ↦ (z.1, z.2.1))
      ((fun z : ℝ × E × E ↦ (z.1, z.2.1)) ⁻¹' U) U := fun _ hz ↦ hz
  have hG' := hG.comp hP.contDiffOn hmaps
  have hR' := hR.comp hP.contDiffOn hmaps
  have heq : regularizedReducedActionChartDensity g T p =
      (fun z ↦ squareTimeChartMetric g T p (z.1, z.2.1) z.2.2 z.2.2 / 2 +
        2 * z.1 ^ 2 * squareTimeChartScalar g T p (z.1, z.2.1)) :=
    funext (regularizedReducedActionChartDensity_def g T p)
  rw [heq]
  exact (((hG'.clm_apply hV.contDiffOn).clm_apply hV.contDiffOn).div_const 2).add
    (hweight.contDiffOn.mul hR')

/-- The chart integrand is continuous for positions in the chart target and times in the slab. -/
theorem continuousOn_regularizedReducedActionChartDensity
    {B : ℝ} (p : M)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - B ^ 2) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - B ^ 2) T ×ˢ univ)) :
    ContinuousOn (regularizedReducedActionChartDensity g T p)
      (Icc (-B) B ×ˢ ((extChartAt I p).target ×ˢ univ)) :=
  (contDiffOn_regularizedReducedActionChartDensity (n := 0) p
    (contDiffOn_zero.mpr (continuousOn_squareTimeChartMetric p hg))
    (contDiffOn_zero.mpr (continuousOn_squareTimeChartScalar p hR))).continuousOn.mono
      fun _ hz ↦ ⟨hz.1, hz.2.1⟩

/-- On a compact chart region, the absolute square-time action density is bounded from
above and below by quadratic estimates in coordinate velocity, with an additive offset
for the scalar-curvature potential. -/
theorem exists_regularizedReducedActionChartDensity_quadratic_bounds
    {b : ℝ}
    (p : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ)) :
    ∃ A > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-b) b, ∀ y ∈ K, ∀ v : E,
      ‖v‖ ^ 2 ≤ A * (|regularizedReducedActionChartDensity g T p (s, y, v)| + C) ∧
        |regularizedReducedActionChartDensity g T p (s, y, v)| ≤ A * ‖v‖ ^ 2 + C := by
  obtain ⟨c, hc, L, hmetric⟩ := exists_squareTimeChartMetric_bounds p hK hKt hg
  let P : ℝ × E → ℝ := fun z ↦ regularizedReducedActionChartDensity g T p (z.1, z.2, 0)
  have hP : ContinuousOn P (Icc (-b) b ×ˢ K) := by
    have hf : Continuous (fun z : ℝ × E ↦ (z.1, z.2, (0 : E))) := by fun_prop
    exact (continuousOn_regularizedReducedActionChartDensity p hg hR).comp hf.continuousOn
      (fun _ hz ↦ ⟨hz.1, hKt hz.2, mem_univ _⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hP
  refine ⟨max (2 / c) (L / 2), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    max C 0, le_max_right _ _, ?_⟩
  intro s hs y hy v
  have hp : |2 * s ^ 2 * squareTimeChartScalar g T p (s, y)| ≤ max C 0 := by
    have he := (hC (s, y) ⟨hs, hy⟩).trans (le_max_left C 0)
    simpa only [P, regularizedReducedActionChartDensity_zero_velocity, Real.norm_eq_abs] using he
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

/-- A representative eventually in the extended-chart target gives the same reduced action
density as the original curve. At a point of nondifferentiability both velocities are zero. -/
theorem regularizedReducedActionDensity_eq_regularizedReducedActionChartDensity
    {γ : ℝ → M} {k : ℝ → E} {s : ℝ} {p : M}
    (hkt : ∀ᶠ t in 𝓝 s, k t ∈ (extChartAt I p).target)
    (heq : γ =ᶠ[𝓝 s] (extChartAt I p).symm ∘ k) :
    regularizedReducedActionDensity g T γ s =
      regularizedReducedActionChartDensity g T p (s, k s, deriv k s) := by
  let e := extChartAt I p
  have he : γ s = (extChartAt I p).symm (k s) := heq.eq_of_nhds
  have hks : k s ∈ e.target := hkt.self_of_nhds
  have hsrc : γ s ∈ e.source := he ▸ e.map_target hks
  have hkγ : e ∘ γ =ᶠ[𝓝 s] k := by
    filter_upwards [heq, hkt] with t ht ht'
    exact (congrArg e ht).trans (e.right_inv ht')
  simp only [regularizedReducedActionDensity_def, regularizedReducedActionChartDensity_def,
    squareTimeChartMetric_apply, squareTimeChartScalar_apply]
  by_cases hdk : DifferentiableAt ℝ k s
  · have hrange : ∀ᶠ t in 𝓝 s, k t ∈ range I :=
      hkt.mono fun _ ht ↦ extChartAt_target_subset_range p ht
    rw [heq.curveVelocity_eq, hdk.hasDerivAt.curveVelocity_extChartAt_symm_comp hks hrange,
      (g (T - s ^ 2)).toNondegenerateMetric.chartMetric_apply hks,
      ContMDiffRiemannianMetric.toNondegenerateMetric_apply, he]
  · have hγ : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := by
      intro hγ
      apply hdk
      have h := (hasMFDerivAt_curveVelocity hγ).hasDerivAt_extChartAt_comp hsrc
      exact (h.congr_of_eventuallyEq hkγ.symm).differentiableAt
    have hzero : curveVelocity I γ s = 0 := by
      rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hγ]
      exact zero_apply _
    simp only [hzero, deriv_zero_of_not_differentiableAt hdk, map_zero, zero_div,
      zero_add, he]

/-- In a chart, jointly regular square-time coefficients give a `C²` intrinsic density
for a `C³` curve variation. -/
theorem _root_.IsOpen.contDiffOn_regularizedReducedActionDensity_variation
    {F : ℝ → ℝ → M} {x : M} {V : Set (ℝ × ℝ)} {S : Set ℝ} (hV : IsOpen V)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun p : ℝ × ℝ ↦ F p.1 p.2) V)
    (hx : MapsTo (fun p : ℝ × ℝ ↦ F p.1 p.2) V (extChartAt I x).source)
    (ht : MapsTo Prod.snd V S)
    (hG : ContDiffOn ℝ 2 (squareTimeChartMetric g T x) (S ×ˢ (extChartAt I x).target))
    (hR : ContDiffOn ℝ 2 (squareTimeChartScalar g T x) (S ×ˢ (extChartAt I x).target)) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ regularizedReducedActionDensity g T (F p.1) p.2) V := by
  let q := fun p : ℝ × ℝ ↦ extChartAt I x (F p.1 p.2)
  let u := fun p : ℝ × ℝ ↦ fderiv ℝ q p (0, 1)
  have hq : ContDiffOn ℝ 3 q V := hF.contDiffOn_extChartAt_comp hx
  have hu : ContDiffOn ℝ 2 u V :=
    (hq.fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const
  have hD := (contDiffOn_regularizedReducedActionChartDensity x hG hR).comp
    (contDiffOn_snd.prodMk ((hq.of_le (by norm_num)).prodMk hu))
    (fun p hp ↦ show (p.2, q p) ∈ S ×ˢ (extChartAt I x).target from
      ⟨ht hp, (extChartAt I x).map_source (hx hp)⟩)
  refine hD.congr fun p hp ↦ ?_
  have ht : ∀ᶠ t in 𝓝 p.2, (p.1, t) ∈ V :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hV.mem_nhds hp)
  have hk : ∀ᶠ t in 𝓝 p.2, q (p.1, t) ∈ (extChartAt I x).target :=
    ht.mono fun _ ht' ↦ (extChartAt I x).map_source (hx ht')
  have he : F p.1 =ᶠ[𝓝 p.2] (extChartAt I x).symm ∘ fun t ↦ q (p.1, t) :=
    ht.mono fun _ ht' ↦ ((extChartAt I x).left_inv (hx ht')).symm
  have hu' := (hasDerivAt_slice_right
    (((hq p hp).contDiffAt (hV.mem_nhds hp)).differentiableAt (by norm_num))).deriv
  rw [regularizedReducedActionDensity_eq_regularizedReducedActionChartDensity hk he,
    hu']
  rfl

/-- The intrinsic action density is `C²` at a `C³` variation point when the corresponding
physical time is interior to the smooth metric family's domain. -/
theorem variation_regularizedReducedActionDensity_contDiffAt [I.Boundaryless]
    {F : ℝ → ℝ → M} {r s : ℝ} {J : Set ℝ}
    (hJ : IsSmoothMetricFamilyOn g J) (ht : T - s ^ 2 ∈ interior J)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun p : ℝ × ℝ ↦ F p.1 p.2) (r, s)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ regularizedReducedActionDensity g T (F p.1) p.2) (r, s) := by
  obtain ⟨V, hV, hrs, hFV, hx⟩ := hF.exists_variation_chart (by norm_num)
  let S := (fun q : ℝ ↦ T - q ^ 2) ⁻¹' interior J
  have hS : IsOpen S := isOpen_interior.preimage (by fun_prop)
  have htime : MapsTo (fun q : ℝ ↦ T - q ^ 2) S J := fun _ hq ↦ interior_subset hq
  have hV' := hV.inter (hS.preimage continuous_snd)
  have hrs' : (r, s) ∈ V ∩ Prod.snd ⁻¹' S := ⟨hrs, ht⟩
  have hG := contDiffOn_squareTimeChartMetric hJ htime (F r s)
  have hR := contDiffOn_squareTimeChartScalar hJ hS htime (F r s)
  have hD := hV'.contDiffOn_regularizedReducedActionDensity_variation
    (hFV.mono inter_subset_left) (hx.mono_left inter_subset_left) (fun _ hp ↦ hp.2)
    (hG.of_le (by simp)) (hR.of_le (by simp))
  exact hD.contDiffAt (hV'.mem_nhds hrs')

/-- A quadratic lower bound for the chart density along a curve makes the squared
coordinate velocity interval integrable whenever the action density is. -/
theorem intervalIntegrable_norm_deriv_sq_of_chart
    {a d A C : ℝ} (p : M) {γ : ℝ → M} {k : ℝ → E}
    (hpos : MapsTo k (uIoo a d) (extChartAt I p).target)
    (hgerm : ∀ s ∈ uIoo a d, γ =ᶠ[𝓝 s] (extChartAt I p).symm ∘ k)
    (hbound : ∀ s ∈ uIoo a d,
      ‖deriv k s‖ ^ 2 ≤ A * (|regularizedReducedActionChartDensity g T p (s, k s, deriv k s)| + C))
    (hL : IntervalIntegrable (regularizedReducedActionDensity g T γ) volume a d) :
    IntervalIntegrable (fun s ↦ ‖deriv k s‖ ^ 2) volume a d := by
  have hmajor : IntervalIntegrable (fun s ↦ A * (|regularizedReducedActionDensity g T γ s| + C))
      volume a d := (hL.abs.add intervalIntegrable_const).const_mul _
  have hmeas : AEStronglyMeasurable (fun s ↦ ‖deriv k s‖ ^ 2) (volume.restrict (uIoc a d)) :=
    (aestronglyMeasurable_deriv k _).norm.pow 2
  apply hmajor.mono_fun' hmeas
  rw [uIoc, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [regularizedReducedActionDensity_eq_regularizedReducedActionChartDensity
    (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hpos) (hgerm s hs)]
  exact hbound s hs

/-- Square-integrable coordinate velocity and measurability of the intrinsic density give
interval integrability of the latter under a quadratic upper bound. -/
theorem intervalIntegrable_regularizedReducedActionDensity_of_chart
    {γ : ℝ → M} {k : ℝ → E} {a d A C : ℝ} (p : M)
    (hki : IntervalIntegrable (fun s ↦ ‖deriv k s‖ ^ 2) volume a d)
    (hmeas : AEStronglyMeasurable (regularizedReducedActionDensity g T γ)
      (volume.restrict (uIoc a d)))
    (hpos : MapsTo k (uIoo a d) (extChartAt I p).target)
    (hgerm : ∀ s ∈ uIoo a d, γ =ᶠ[𝓝 s] (extChartAt I p).symm ∘ k)
    (hbound : ∀ s ∈ uIoo a d,
      |regularizedReducedActionChartDensity g T p (s, k s, deriv k s)| ≤
        A * ‖deriv k s‖ ^ 2 + C) :
    IntervalIntegrable (regularizedReducedActionDensity g T γ) volume a d := by
  have hmajor : IntervalIntegrable (fun s ↦ A * ‖deriv k s‖ ^ 2 + C) volume a d :=
    (hki.const_mul A).add intervalIntegrable_const
  apply hmajor.mono_fun' hmeas
  rw [uIoc, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, regularizedReducedActionDensity_eq_regularizedReducedActionChartDensity
    (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hpos) (hgerm s hs)]
  exact hbound s hs

/-- Interval integrability of the chart density implies that of the intrinsic reduced-action
density along a curve in the chart if the coordinate velocity lifts almost everywhere. -/
theorem intervalIntegrable_regularizedReducedActionDensity_of_chart_density {a b : ℝ}
    (hab : a ≤ b) (x : M) {γ : ℝ → M} (hγ : MapsTo γ (Icc a b) (extChartAt I x).source)
    {v : ℝ → E}
    (hv : ∀ᵐ s ∂volume.restrict (Icc a b),
      (trivializationAt E (TangentSpace I) x).symm (γ s) (v s) = curveVelocity I γ s)
    (hd : IntervalIntegrable
      (fun s ↦ regularizedReducedActionChartDensity g T x (s, extChartAt I x (γ s), v s))
      volume a b) : IntervalIntegrable (regularizedReducedActionDensity g T γ) volume a b := by
  have heq := ae_chartMetricDensity_eq_movingMetricDensity_of_ae_lift
    (g := fun s ↦ g (T - s ^ 2)) hab x (fun s y ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature y)
    hγ v hv
  apply hd.congr_ae
  filter_upwards [heq] with s hs
  simpa only [regularizedReducedActionChartDensity_def, squareTimeChartMetric_apply,
    squareTimeChartScalar_apply, regularizedReducedActionDensity_def] using hs

/-- The chart energy and interval length control the absolute action under a pointwise
quadratic upper bound on the density along the coordinate representative. The coordinate
curve lies in the chart target in the interior and has integrable squared velocity;
integrability of the action density itself is not assumed. -/
theorem abs_integral_regularizedReducedActionDensity_le_of_chart
    {γ : ℝ → M} {k : ℝ → E} {a d A C : ℝ} (had : a ≤ d) (p : M)
    (hki : IntervalIntegrable (fun s ↦ ‖deriv k s‖ ^ 2) volume a d)
    (hpos : MapsTo k (Ioo a d) (extChartAt I p).target)
    (hgerm : ∀ s ∈ Ioo a d, γ =ᶠ[𝓝 s] (extChartAt I p).symm ∘ k)
    (hbound : ∀ s ∈ Ioo a d,
      |regularizedReducedActionChartDensity g T p (s, k s, deriv k s)| ≤
        A * ‖deriv k s‖ ^ 2 + C) :
    |∫ s in a..d, regularizedReducedActionDensity g T γ s| ≤
      A * (∫ s in a..d, ‖deriv k s‖ ^ 2) + C * (d - a) := by
  have hmajor := intervalIntegral.norm_integral_le_of_norm_le
    (f := regularizedReducedActionDensity g T γ) had
    (g := fun s ↦ A * ‖deriv k s‖ ^ 2 + C) (by
      filter_upwards [volume.ae_ne d] with s hsd hs
      have hs' : s ∈ Ioo a d := ⟨hs.1, lt_of_le_of_ne hs.2 hsd⟩
      rw [Real.norm_eq_abs,
        regularizedReducedActionDensity_eq_regularizedReducedActionChartDensity
        (mem_of_superset (Ioo_mem_nhds hs'.1 hs'.2) hpos) (hgerm s hs')]
      exact hbound s hs')
    ((hki.const_mul A).add intervalIntegrable_const)
  rw [intervalIntegral.integral_add (hki.const_mul A) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm (d - a) C] at hmajor
  simpa only [Real.norm_eq_abs] using hmajor

/-- A continuous curve confined to a chart has square-integrable coordinate velocity when
its square-time action density is interval integrable and the metric and scalar curvature
are jointly continuous on the corresponding backward time slab. -/
theorem intervalIntegrable_norm_deriv_sq_extChartAt_comp
    {α : ℝ → M} {a c b : ℝ} (hslab : uIcc a c ⊆ Icc (-b) b) (p : M)
    (hαcont : ContinuousOn α (uIcc a c))
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume a c)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T))
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ))
    (hsrc : MapsTo α (uIcc a c) (extChartAt I p).source) :
    IntervalIntegrable (fun s ↦ ‖deriv (extChartAt I p ∘ α) s‖ ^ 2) volume a c := by
  let e := extChartAt I p
  let f := e ∘ α
  have hf : ContinuousOn f (uIcc a c) := (continuousOn_extChartAt p).comp hαcont hsrc
  have hKt : f '' uIcc a c ⊆ e.target := by
    rintro _ ⟨s, hs, rfl⟩
    exact e.map_source (hsrc hs)
  have hinv : EqOn (e.symm ∘ e) id e.source := e.leftInvOn
  have hgerm : ∀ s ∈ uIoo a c, α =ᶠ[𝓝 s] e.symm ∘ f := fun s hs ↦
    (hinv.comp_right hsrc).symm.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨A, _, C, _, hbound⟩ := exists_regularizedReducedActionChartDensity_quadratic_bounds
    p (isCompact_uIcc.image_of_continuousOn hf) hKt hg hR
  exact intervalIntegrable_norm_deriv_sq_of_chart (A := A) (C := C) p
    (fun s hs ↦ hKt (mem_image_of_mem f (uIoo_subset_uIcc_self hs))) hgerm
    (fun s hs ↦ (hbound s (hslab (uIoo_subset_uIcc_self hs)) (f s)
      (mem_image_of_mem f (uIoo_subset_uIcc_self hs)) (deriv f s)).1) hαint

end TauCeti.Manifold
