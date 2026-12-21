/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ReducedPhase
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

/-!
# Short-time action of the local reduced Euler family

The square-time action of the local reduced Euler family, divided by twice the signed square
time, extends smoothly across zero. Its value there is the squared initial metric norm of the
initial parameter `Z`, whose corresponding curve has initial velocity `2Z`. At positive time
the same curves give local competitors for reduced distance.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (T : ℝ) (x : M)

private theorem contDiffOn_reducedEulerFamily_density
    {Γ : E → ℝ → M} {β : E → ℝ → E × E} {W : Set E} {a b : ℝ} {U : Set (ℝ × E)}
    (hchart : ∀ z ∈ U, z.2 ∈ (extChartAt I x).target)
    (hG : ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) U)
    (hR : ContDiffOn ℝ ∞ (squareTimeChartScalar g T x) U)
    (hβ : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ β z.1 z.2) (W ×ˢ Ioo a b))
    (hΓβ : ∀ Z t, Γ Z t = (extChartAt I x).symm (β Z t).1)
    (hphase : ∀ Z ∈ W, ∀ s ∈ Ioo a b, (s, (β Z s).1) ∈ U ∧
      HasDerivAt (β Z) (reducedPhase (squareTimeChartMetric g T x)
        (squareTimeChartScalar g T x) (s, β Z s)) s) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ regularizedReducedActionDensity g T (Γ z.1) z.2)
      (W ×ˢ Ioo a b) := by
  let P (z : E × ℝ) : ℝ × E := (z.2, (β z.1 z.2).1)
  let V (z : E × ℝ) : E := (β z.1 z.2).2
  have hP : MapsTo P (W ×ˢ Ioo a b) U := fun z hz ↦ (hphase _ hz.1 _ hz.2).1
  have hcP : ContDiffOn ℝ ∞ P (W ×ˢ Ioo a b) := contDiffOn_snd.prodMk hβ.fst
  have hcV : ContDiffOn ℝ ∞ V (W ×ˢ Ioo a b) := hβ.snd
  have hp : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ 2 * z.2 ^ 2) (W ×ˢ Ioo a b) :=
    contDiffOn_const.mul (contDiffOn_snd.pow 2)
  refine (((((hG.comp hcP hP).clm_apply hcV).clm_apply hcV).div_const 2).add
    (hp.mul (hR.comp hcP hP))).congr ?_
  intro z hz
  have hcoord : HasDerivAt (fun r ↦ (β z.1 r).1) (β z.1 z.2).2 z.2 := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', reducedPhase_fst] using
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt z.2 (hphase _ hz.1 _ hz.2).2
  have hrange : ∀ᶠ r in 𝓝 z.2, (β z.1 r).1 ∈ range I :=
    mem_of_superset (Ioo_mem_nhds hz.2.1 hz.2.2) fun r hr ↦
      extChartAt_target_subset_range x (hchart _ (hphase _ hz.1 r hr).1)
  have hv := hcoord.curveVelocity_extChartAt_symm_comp (hchart _ (hP hz)) hrange
  have heq : Γ z.1 = (extChartAt I x).symm ∘ fun r ↦ (β z.1 r).1 := funext (hΓβ z.1)
  dsimp only [P, V, Function.comp_apply]
  simp only [heq, regularizedReducedActionDensity_def]
  rw [hv, squareTimeChartMetric_apply, squareTimeChartScalar_apply,
    (g (T - z.2 ^ 2)).toNondegenerateMetric.chartMetric_apply (hchart _ (hP hz)),
    ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
  -- The remaining equality is the definition of applying the metric pairing twice.
  rfl

/-- The actual local reduced Euler family has a smooth action normalized by twice the signed
square time. At zero the normalization gives the kinetic form on the initial parameter. The
curves are admissible competitors at positive square time, so the normalized action bounds
reduced distance on every permitted positive slab. The coefficient domain need only be a
neighbourhood of the initial chart point; the chart target must also be a neighbourhood of
that point, allowing interior basepoints on manifolds with boundary. -/
theorem exists_reducedEulerFamily_normalizedAction
    (Z₀ : E) (U : Set (ℝ × E)) (hU : U ∈ 𝓝 (0, extChartAt I x x))
    (hchart : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x))
    (hG : ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) U)
    (hR : ContDiffOn ℝ ∞ (squareTimeChartScalar g T x) U) :
    ∃ (Γ : E → ℝ → M) (β : E → ℝ → E × E) (A : E → ℝ → ℝ) (W : Set E) (a b : ℝ),
      IsOpen W ∧ Z₀ ∈ W ∧ 0 ∈ Ioo a b ∧
      ContMDiffOn 𝓘(ℝ, E × ℝ) I ∞ (fun z : E × ℝ ↦ Γ z.1 z.2) (W ×ˢ Ioo a b) ∧
      ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ β z.1 z.2) (W ×ˢ Ioo a b) ∧
      ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ A z.1 z.2) (W ×ˢ Ioo a b) ∧
      (∀ Z ∈ W, Γ Z 0 = x ∧ β Z 0 = (extChartAt I x x, (2 : ℝ) • Z) ∧
        curveVelocity I (Γ Z) 0 = (2 : ℝ) • Z ∧
        A Z 0 = (g T).inner x Z Z) ∧
      (∀ Z ∈ W, ∀ s ∈ Ioo a b, Γ Z s = (extChartAt I x).symm (β Z s).1 ∧
        (β Z s).1 ∈ (extChartAt I x).target ∧ (s, (β Z s).1) ∈ U ∧ HasDerivAt (β Z)
          (reducedPhase (squareTimeChartMetric g T x) (squareTimeChartScalar g T x) (s, β Z s)) s) ∧
      (∀ Z ∈ W, ∀ s ∈ Ioo a b,
        regularizedReducedAction I g T (Γ Z) 0 s = 2 * s * A Z s) ∧
      (∀ Z ∈ W, ∀ s ∈ Ioo a b, 0 ≤ s → IsReducedActionPath I g T s x (Γ Z s) (Γ Z)) ∧
      (∀ Z ∈ W, ∀ s ∈ Ioo a b, 0 < s → ∀ S : Set ℝ, Icc (T - s ^ 2) T ⊆ S →
        reducedDistance I g S T x (Γ Z s) (s ^ 2) ≤ (A Z s : EReal)) := by
  let V := interior U ∩ Prod.snd ⁻¹' interior (extChartAt I x).target
  have hV : IsOpen V := isOpen_interior.inter (isOpen_interior.preimage continuous_snd)
  have hVsub : V ⊆ U := fun _ hz ↦ interior_subset hz.1
  have hVchart : ∀ z ∈ V, z.2 ∈ (extChartAt I x).target := fun _ hz ↦ interior_subset hz.2
  obtain ⟨Γ, β, W, hW, hWo, a, b, hab, hΓ, hβ, hstart, hΓβ, hphase⟩ :=
    exists_contMDiffOn_reducedEulerFamily g T x Z₀ V hV hVchart
      ⟨mem_interior_iff_mem_nhds.mpr hU, mem_interior_iff_mem_nhds.mpr hchart⟩
      (hG.mono hVsub) (hR.mono hVsub)
  let D (z : E × ℝ) : ℝ := regularizedReducedActionDensity g T (Γ z.1) z.2
  have hD : ContDiffOn ℝ ∞ D (W ×ˢ Ioo a b) :=
    contDiffOn_reducedEulerFamily_density g T x (U := V) hVchart (hG.mono hVsub)
      (hR.mono hVsub) hβ hΓβ (fun Z hZ ↦ (hphase Z hZ).2.1)
  let A (Z : E) (s : ℝ) : ℝ := (∫ t in (0 : ℝ)..1, D (Z, t * s)) / 2
  have hA : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ A z.1 z.2) (W ×ˢ Ioo a b) :=
    (hD.parametric_intervalIntegral_comp_mul_right hWo isOpen_Ioo (convex_Ioo a b) hab).div_const 2
  have hzero (Z : E) (hZ : Z ∈ W) :
      A Z 0 = (g T).inner x Z Z := by
    have hA0 : A Z 0 = D (Z, 0) / 2 := by simp [A]
    let v : TangentSpace I (Γ Z 0) := Z
    have hv : curveVelocity I (Γ Z) 0 = (2 : ℝ) • v := (hphase Z hZ).1
    have hbase := congrArg (fun y : M ↦ (g T).inner y (Z : TangentSpace I y) Z) (hstart Z).1
    refine Eq.trans ?_ hbase
    simp only [hA0, D, regularizedReducedActionDensity_zero, hv, map_smul, smul_apply, smul_eq_mul]
    ring
  have hact (Z : E) (s : ℝ) : regularizedReducedAction I g T (Γ Z) 0 s = 2 * s * A Z s := by
    have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun t ↦ D (Z, t)) s
    rw [zero_mul, one_mul, smul_eq_mul] at h
    rw [regularizedReducedAction_def, ← h]
    dsimp only [A, D]
    ring
  have hadm (Z : E) (hZ : Z ∈ W) (s : ℝ) (hs : s ∈ Ioo a b) (hn : 0 ≤ s) :
      IsReducedActionPath I g T s x (Γ Z s) (Γ Z) := by
    have hmaps : MapsTo (fun t : ℝ ↦ (Z, t)) (Icc 0 s) (W ×ˢ Ioo a b) :=
      fun _ ht ↦ ⟨hZ, Icc_subset_Ioo hab.1 hs.2 ht⟩
    have hγ := hΓ.comp (contDiff_prodMk_right Z).contMDiff.contMDiffOn hmaps
    refine ⟨hn, (hstart Z).1, rfl, hγ.continuousOn, (hγ.mono Ioo_subset_Icc_self).of_le (by simp),
      ?_⟩
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hn]
    exact hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
  refine ⟨Γ, β, A, W, a, b, hWo, mem_of_mem_nhds hW, hab, hΓ, hβ, hA,
    fun Z hZ ↦ ⟨(hstart Z).1, (hstart Z).2, (hphase Z hZ).1, hzero Z hZ⟩,
    fun Z hZ s hs ↦ let h := (hphase Z hZ).2.1 s hs
      ⟨hΓβ Z s, hVchart _ h.1, hVsub h.1, h.2⟩, fun Z _ s _ ↦ hact Z s, hadm, ?_⟩
  intro Z hZ s hs hpos S hS
  have heq : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hpos.le
  have hc : IsReducedActionPath I g T (Real.sqrt (s ^ 2)) x (Γ Z s) (Γ Z) := by
    simpa only [heq] using hadm Z hZ s hs hpos.le
  refine (hc.reducedDistance_le (pow_pos hpos _) hS).trans_eq ?_
  rw [heq, hact, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hpos.ne')]

/-- On a small closed ball of initial parameters, the smooth local Euler family and its
normalized action have a common signed square-time interval. The normalized action is
uniformly bounded there. At positive square time, this bounds the action of these same
curves in absolute value and bounds reduced distance at their endpoints. -/
theorem exists_reducedEulerFamily_uniform_action_bound
    (Z₀ : E) (U : Set (ℝ × E)) (hU : U ∈ 𝓝 (0, extChartAt I x x))
    (hchart : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x))
    (hG : ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) U)
    (hR : ContDiffOn ℝ ∞ (squareTimeChartScalar g T x) U) :
    ∃ (Γ : E → ℝ → M) (β : E → ℝ → E × E) (A : E → ℝ → ℝ) (r a b C : ℝ),
      0 < r ∧ 0 ∈ Ioo a b ∧ 0 ≤ C ∧
      ContMDiffOn 𝓘(ℝ, E × ℝ) I ∞ (fun z : E × ℝ ↦ Γ z.1 z.2)
        (Metric.closedBall Z₀ r ×ˢ Icc a b) ∧
      ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ β z.1 z.2) (Metric.closedBall Z₀ r ×ˢ Icc a b) ∧
      ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ A z.1 z.2) (Metric.closedBall Z₀ r ×ˢ Icc a b) ∧
      (∀ Z ∈ Metric.closedBall Z₀ r, Γ Z 0 = x ∧ β Z 0 = (extChartAt I x x, (2 : ℝ) • Z) ∧
        curveVelocity I (Γ Z) 0 = (2 : ℝ) • Z ∧
        A Z 0 = (g T).inner x Z Z) ∧
      (∀ Z ∈ Metric.closedBall Z₀ r, ∀ s ∈ Icc a b,
        Γ Z s = (extChartAt I x).symm (β Z s).1 ∧ (β Z s).1 ∈ (extChartAt I x).target ∧
        (s, (β Z s).1) ∈ U ∧ HasDerivAt (β Z)
          (reducedPhase (squareTimeChartMetric g T x) (squareTimeChartScalar g T x) (s, β Z s)) s ∧
        regularizedReducedAction I g T (Γ Z) 0 s = 2 * s * A Z s ∧ |A Z s| ≤ C) ∧
      ∀ Z ∈ Metric.closedBall Z₀ r, ∀ s ∈ Ioc 0 b,
        IsReducedActionPath I g T s x (Γ Z s) (Γ Z) ∧
        |regularizedReducedAction I g T (Γ Z) 0 s| ≤ 2 * s * C ∧
        ∀ S : Set ℝ, Icc (T - s ^ 2) T ⊆ S →
          reducedDistance I g S T x (Γ Z s) (s ^ 2) ≤ (C : EReal) := by
  obtain ⟨Γ, β, A, W, a, b, hW, hZ₀, hab, hΓ, hβ, hA, hzero, hphase, hact, hadm, hdist⟩ :=
    exists_reducedEulerFamily_normalizedAction g T x Z₀ U hU hchart hG hR
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW Z₀ hZ₀
  let K := Metric.closedBall Z₀ (r / 2) ×ˢ Icc (a / 2) (b / 2)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hhalf : r / 2 < r := by linarith
  have hball := (Metric.closedBall_subset_ball hhalf).trans hrW
  have hsub : K ⊆ W ×ˢ Ioo a b :=
    prod_mono hball (Icc_subset_Ioo (by linarith [hab.1]) (by linarith [hab.2]))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hsub)
  have hAabs (Z : E) (s : ℝ) (hz : (Z, s) ∈ K) : |A Z s| ≤ max 0 C :=
    (Real.norm_eq_abs _ ▸ hC (Z, s) hz).trans (le_max_right _ _)
  refine ⟨Γ, β, A, r / 2, a / 2, b / 2, max 0 C, by positivity,
    ⟨by linarith [hab.1], by linarith [hab.2]⟩, le_max_left _ _, hΓ.mono hsub,
    hβ.mono hsub, hA.mono hsub, fun Z hZ ↦ hzero Z (hball hZ), ?_, ?_⟩
  · intro Z hZ s hs
    have hzK : (Z, s) ∈ K := ⟨hZ, hs⟩
    have hz := hsub hzK
    obtain ⟨hΓβ, htarget, hdomain, hderiv⟩ := hphase Z hz.1 s hz.2
    exact ⟨hΓβ, htarget, hdomain, hderiv, hact Z hz.1 s hz.2, hAabs Z s hzK⟩
  intro Z hZ s hs
  have ha : a / 2 ≤ 0 := by linarith [hab.1]
  have hzK : (Z, s) ∈ K := ⟨hZ, ha.trans hs.1.le, hs.2⟩
  have hz := hsub hzK
  refine ⟨hadm Z hz.1 s hz.2 hs.1.le, ?_, ?_⟩
  · have hnonneg : 0 ≤ 2 * s := mul_nonneg (by norm_num) hs.1.le
    rw [hact Z hz.1 s hz.2, abs_mul, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left (hAabs Z s hzK) hnonneg
  · intro S hS
    exact (hdist Z hz.1 s hz.2 hs.1 S hS).trans
      (EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans (hAabs Z s hzK)))

end TauCeti.Manifold
