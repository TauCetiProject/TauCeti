/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.ChartAction
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates
public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.Minimizer
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Weak action minimizers in a Riemannian chart

In a finite-dimensional chart, assume the metric family and the potential are jointly smooth
in time and space on the closed time interval and the chart. A weak minimizer of the
moving-metric action among inverse-chart H¹ competitors with fixed endpoints is then smooth
within the closed interval.

## Main results

* `isQuadraticActionMinimizerOn_chartMetric` transports moving-metric minimality to a
  quadratic action in chart coordinates, giving access to its first variation and momentum.
* `contMDiffOn_of_minimizing_movingMetricAction_in_chart` proves smoothness on the closed
  interval under jointly smooth metric and potential coefficients.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 7.2.
* The reduced-action development in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open Bundle Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

open Bundle Set Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- Native action minimality transports to the quadratic integral for exactly the same
weak chart competitors. -/
theorem isQuadraticActionMinimizerOn_chartMetric
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (x₀ : M) (U : ℝ → M → ℝ)
    (hsrc : MapsTo γ (Icc a b) (extChartAt I x₀).source)
    (w : ℝ → E) (hw : MemLp w 2 (volume.restrict (Icc a b)))
    (hprimitive : ∀ s ∈ Icc a b, extChartAt I x₀ (γ s) =
      extChartAt I x₀ (γ a) + ∫ r in a..s, w r)
    (hG : ContinuousOn
      (fun z : ℝ × E ↦ (g z.1).toNondegenerateMetric.chartMetric x₀ z.2)
      (Icc a b ×ˢ (extChartAt I x₀).target))
    (hV : ContinuousOn (fun z : ℝ × E ↦ U z.1 ((extChartAt I x₀).symm z.2))
      (Icc a b ×ˢ (extChartAt I x₀).target))
    (hmin : ∀ v z : ℝ → E, MemLp z 2 (volume.restrict (Icc a b)) →
      MapsTo v (Icc a b) (extChartAt I x₀).target →
      v a = extChartAt I x₀ (γ a) → v b = extChartAt I x₀ (γ b) →
      (∀ s ∈ Icc a b, v s = v a + ∫ r in a..s, z r) →
      movingMetricAction I (fun t ↦ (g t).ofLE (m := 1) (by norm_num)) U γ a b ≤
        movingMetricAction I (fun t ↦ (g t).ofLE (m := 1) (by norm_num)) U
          ((extChartAt I x₀).symm ∘ v) a b) :
    IsQuadraticActionMinimizerOn
      (fun z : ℝ × E ↦ (g z.1).toNondegenerateMetric.chartMetric x₀ z.2)
      (fun z : ℝ × E ↦ U z.1 ((extChartAt I x₀).symm z.2))
      (extChartAt I x₀).target (extChartAt I x₀ ∘ γ) w a b := by
  let e := extChartAt I x₀
  let G := fun z : ℝ × E ↦ (g z.1).toNondegenerateMetric.chartMetric x₀ z.2
  let V := fun z : ℝ × E ↦ U z.1 (e.symm z.2)
  have hwint : IntervalIntegrable w volume a b :=
    hw.intervalIntegrable_of_Icc (by norm_num) hab
  have hu : ContinuousOn (e ∘ γ) (Icc a b) :=
    intervalIntegral.continuousOn_of_forall_eq_add_integral hab (e ∘ γ) hwint hprimitive
  have htarget : MapsTo (e ∘ γ) (Icc a b) e.target := fun s hs ↦ e.map_source (hsrc hs)
  have hpair := continuousOn_id.prodMk hu
  have hdom : MapsTo (fun s ↦ (s, (e ∘ γ) s)) (Icc a b) (Icc a b ×ˢ e.target) :=
    fun s hs ↦ ⟨hs, htarget hs⟩
  have hint := intervalIntegrable_quadraticDensity hab (hG.comp hpair hdom)
    (hV.comp hpair hdom) hw
  apply (isQuadraticActionMinimizerOn_iff _ _ _ _ _ _ _).mpr
  refine ⟨hab, htarget, hw, hprimitive, hint, ?_⟩
  intro v z hz hvtarget hva hvb hprimv _
  have hξsrc : MapsTo (e.symm ∘ v) (Icc a b) e.source :=
    fun s hs ↦ e.map_target (hvtarget hs)
  have hprimξ : ∀ s ∈ Icc a b, e ((e.symm ∘ v) s) =
      e ((e.symm ∘ v) a) + ∫ r in a..s, z r := by
    intro s hs
    simp only [Function.comp_def, e.right_inv (hvtarget hs),
      e.right_inv (hvtarget (left_mem_Icc.mpr hab))]
    exact hprimv s hs
  have hcentral := quadraticAction_chartMetric_eq_movingMetricAction (g := g)
    hab x₀ U hsrc w hwint hprimitive
  have hcompetitor := quadraticAction_chartMetric_eq_movingMetricAction (g := g)
    hab x₀ U hξsrc z
      (hz.intervalIntegrable_of_Icc (by norm_num) hab)
      hprimξ
  have hcoords : EqOn (e ∘ (e.symm ∘ v)) v (Icc a b) :=
    fun s hs ↦ e.right_inv (hvtarget hs)
  have haction : quadraticAction G V v z a b =
      quadraticAction G V (e ∘ (e.symm ∘ v)) z a b := by
    exact quadraticAction_congr_position fun s hs ↦
      (hcoords (by rwa [uIcc_of_le hab] at hs)).symm
  rw [hcentral, haction, hcompetitor]
  exact hmin v z hz hvtarget hva hvb hprimv

/-- For a smooth metric family and a smooth potential on the chart, a weak path that minimizes
the moving-metric action among endpoint-fixed H¹ chart competitors is smooth on the closed
segment. -/
theorem contMDiffOn_of_minimizing_movingMetricAction_in_chart
    {γ : ℝ → M} {a b : ℝ} (x₀ : M) (U : ℝ → M → ℝ)
    (hg : IsSmoothMetricFamilyOn g (Icc a b))
    (hU : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun z : ℝ × M ↦ U z.1 z.2)
      (Icc a b ×ˢ (extChartAt I x₀).source))
    (hsrc : MapsTo γ (Icc a b) (extChartAt I x₀).source)
    (w : ℝ → E) (hw : MemLp w 2 (volume.restrict (Icc a b)))
    (hprimitive : ∀ s ∈ Icc a b, extChartAt I x₀ (γ s) =
      extChartAt I x₀ (γ a) + ∫ r in a..s, w r)
    (hmin : ∀ v z : ℝ → E, MemLp z 2 (volume.restrict (Icc a b)) →
      MapsTo v (Icc a b) (extChartAt I x₀).target →
      v a = extChartAt I x₀ (γ a) → v b = extChartAt I x₀ (γ b) →
      (∀ s ∈ Icc a b, v s = v a + ∫ r in a..s, z r) →
      movingMetricAction I (fun t ↦ (g t).ofLE (m := 1) (by norm_num)) U γ a b ≤
        movingMetricAction I (fun t ↦ (g t).ofLE (m := 1) (by norm_num)) U
          ((extChartAt I x₀).symm ∘ v) a b) :
    ContMDiffOn 𝓘(ℝ) I ∞ γ (Icc a b) := by
  by_cases hab : a < b
  swap
  · by_cases hba : b < a
    · rw [Icc_eq_empty_of_lt hba]
      exact contMDiffOn_empty
    exact (contMDiffOn_const (c := γ a)).congr fun s hs ↦
      congrArg γ (subsingleton_Icc_of_ge (le_of_not_gt hab) hs
        (left_mem_Icc.mpr (le_of_not_gt hba)))
  let e := extChartAt I x₀
  let G := fun z : ℝ × E ↦ (g z.1).toNondegenerateMetric.chartMetric x₀ z.2
  let V := fun z : ℝ × E ↦ U z.1 (e.symm z.2)
  let u := e ∘ γ
  have htarget : MapsTo u (Icc a b) e.target := fun s hs ↦ e.map_source (hsrc hs)
  have hpoint : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞
      (fun z : ℝ × E ↦ e.symm z.2) (Icc a b ×ˢ e.target) :=
    (contMDiffOn_extChartAt_symm x₀).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  have hV : ContDiffOn ℝ ∞ V (Icc a b ×ˢ e.target) :=
    (hU.comp (contDiff_fst.contMDiff.contMDiffOn.prodMk hpoint)
      (fun z hz ↦ ⟨hz.1, e.map_target hz.2⟩)).contDiffOn
  have hG : ContDiffOn ℝ ∞ G (Icc a b ×ˢ e.target) := hg.contDiffOn_chartMetric x₀
  have hsym : ∀ z ∈ Icc a b ×ˢ e.target, ∀ v v' : E, G z v v' = G z v' v := by
    intro z hz v v'
    exact (g z.1).toNondegenerateMetric.isSymm_chartMetric hz.2 |>.eq v v'
  have hunit : ∀ z ∈ Icc a b ×ˢ e.target,
      IsUnit (InnerProductSpace.continuousLinearMapOfBilin (G z)) :=
    fun z hz ↦ InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_pos
      (fun _ hv ↦ (g z.1).chartMetric_pos hz.2 hv)
  have hmin' : IsQuadraticActionMinimizerOn G V e.target u w a b :=
    isQuadraticActionMinimizerOn_chartMetric hab.le x₀ U hsrc w hw hprimitive
      hG.continuousOn hV.continuousOn hmin
  have hregular := hmin'.contDiffOn (n := ⊤) (isOpen_extChartAt_target x₀)
    (by simpa using hG) (by simpa using hV) hsym hunit
  exact ((contMDiffOn_extChartAt_symm x₀).comp hregular.contMDiffOn htarget).congr
    (fun s hs ↦ (e.left_inv (hsrc hs)).symm)

end TauCeti.Manifold
