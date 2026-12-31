/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Complex.Pompeiu.Holder.Lp
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# A quasilinear Beltrami equation on a disc

Let `E` be a finite-dimensional complex inner product space and `D : E → (E →L[ℝ] E)` a continuous
field of real-linear endomorphisms with `‖D y‖ ≤ a < 1`. The equation `∂bar Z = D(Z) ∂Z` for a curve
`Z : ℂ → E` is a Beltrami equation whose coefficient depends on the unknown. In the coordinates of
the target it describes the curves which are holomorphic for a varying almost complex structure.

This file solves the equation cut off to a disc. Let `T` be the Cauchy transform and `B` the
Beurling transform. The curve is sought in the form `Z(z) = q + z • e + (T h(z) - T h(0))` with
`h ∈ Lᵖ`, `p > 2`, vanishing outside the disc, so that `∂Z = e + B h` and `∂bar Z = h`. For a fixed
coefficient the equation for `h` is linear and is solved by a Neumann series when
`a ‖B‖_{Lᵖ → Lᵖ} < 1`. By the Hölder estimate for `T` the resulting curves are equicontinuous on
the disc, and Schauder's fixed point theorem produces a curve which is its own coefficient curve
(`TauCeti.exists_ae_eq_indicator_apply_add_beurlingLp`).

## Main results

* `TauCeti.exists_ae_eq_indicator_apply_add_beurlingLp`: solutions of the cut-off equation.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, second edition, Chapter V, §B (the
  linear equation).
* A. Sukhov and A. Tumanov, *Gromov's non-squeezing theorem and Beltrami type equation*,
  arXiv:1306.5489 (the quasilinear equation and Schauder's theorem).
-/

public noncomputable section

open MeasureTheory Complex Metric Filter Topology Function Set
open scoped ENNReal NNReal

namespace TauCeti

section Linear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The solution `h` of the linear equation `h = A (e + S h)` for `‖A‖ ‖S‖ < 1`. -/
private def linearSolution (S : X →L[ℝ] X) (e : X) (A : X →L[ℝ] X) : X :=
  Ring.inverse (1 - A ∘L S) (A e)

private theorem linearSolution_eq {S A : X →L[ℝ] X} (e : X) (h : ‖A ∘L S‖ < 1) :
    linearSolution S e A = A (e + S (linearSolution S e A)) := by
  have h1 : (1 - A ∘L S) (linearSolution S e A) = A e :=
    ContinuousLinearMap.apply_ringInverse_apply (isUnit_one_sub_of_norm_lt_one h) (A e)
  rwa [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, sub_eq_iff_eq_add,
    ← map_add] at h1

private theorem continuousAt_linearSolution {S A : X →L[ℝ] X} (e : X) (h : ‖A ∘L S‖ < 1) :
    ContinuousAt (linearSolution S e) A :=
  (ContinuousAt.ringInverse (f := fun A : X →L[ℝ] X ↦ 1 - A ∘L S) (by fun_prop)
    (isUnit_one_sub_of_norm_lt_one h)).clm_apply (by fun_prop)

end Linear

section Curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Cauchy transform of the part of `u` in the disc, normalized to vanish at the
origin. -/
private def discCauchy (ρ : ℝ) (u : ℂ → E) (z : ℂ) : E :=
  cauchyTransform ((closedBall 0 ρ).indicator u) z -
    cauchyTransform ((closedBall 0 ρ).indicator u) 0

private theorem discCauchy_apply (ρ : ℝ) (u : ℂ → E) (z : ℂ) :
    discCauchy ρ u z = cauchyTransform ((closedBall 0 ρ).indicator u) z -
      cauchyTransform ((closedBall 0 ρ).indicator u) 0 := rfl

private theorem discCauchy_congr {ρ : ℝ} {u v : ℂ → E} (h : u =ᵐ[volume] v) :
    discCauchy ρ u = discCauchy ρ v := by
  have h1 : (closedBall 0 ρ).indicator u =ᵐ[volume] (closedBall 0 ρ).indicator v := by
    filter_upwards [h] with z hz
    simp only [indicator, hz]
  ext z
  rw [discCauchy, discCauchy, cauchyTransform_congr_ae h1]

private theorem exists_norm_discCauchy_sub_le {p : ℝ} (hp : 2 < p) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ), ∀ z w,
      ‖discCauchy ρ u z - discCauchy ρ u w‖ ≤ C * ‖u‖ * ‖z - w‖ ^ (1 - 2 / p) := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_norm_cauchyTransform_sub_le hp
  refine ⟨C, hC0, fun u z w ↦ ?_⟩
  have hu := (Lp.memLp u).indicator (isClosed_closedBall (x := (0 : ℂ)) (ε := ρ)).nullMeasurableSet
  rw [discCauchy, discCauchy, sub_sub_sub_cancel_right]
  refine (hC hu z w).trans ?_
  gcongr
  rw [← toReal_eLpNorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_indicator_le _
    measurableSet_closedBall.nullMeasurableSet)

private theorem discCauchy_sub {p : ℝ} (hp : 2 < p) (ρ : ℝ)
    (u v : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (z : ℂ) :
    discCauchy ρ (u - v) z = discCauchy ρ u z - discCauchy ρ v z := by
  have h (w : ℂ) := congrFun (cauchyTransform_sub_of_memLp_of_two_lt
    (ENNReal.ofNat_lt_ofReal.2 hp)
    ((Lp.memLp u).indicator (isClosed_closedBall (x := (0 : ℂ)) (ε := ρ)).nullMeasurableSet)
    support_indicator_subset
    ((Lp.memLp v).indicator (isClosed_closedBall (x := (0 : ℂ)) (ε := ρ)).nullMeasurableSet)
    support_indicator_subset) w
  rw [discCauchy_congr (Lp.coeFn_sub u v)]
  simp only [discCauchy, indicator_sub', h, Pi.sub_apply]
  abel

private theorem discCauchy_zero (ρ : ℝ) (u : ℂ → E) : discCauchy ρ u 0 = 0 := sub_self _

/-- The curve `z ↦ q + z • e + (T u z - T u 0)` on the disc, where `T` is
`discCauchy`. -/
private def discCurve {p : ℝ} (hp : 2 < p) (ρ : ℝ) (e q : E)
    (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) : C(closedBall (0 : ℂ) ρ, E) where
  toFun z := q + (z : ℂ) • e + discCauchy ρ u z
  continuous_toFun := by
    have : Continuous (discCauchy ρ u) :=
      (continuous_cauchyTransform_of_memLp_of_two_lt (ENNReal.ofNat_lt_ofReal.2 hp)
        ((Lp.memLp u).indicator measurableSet_closedBall.nullMeasurableSet)
        support_indicator_subset).sub continuous_const
    fun_prop

private theorem discCurve_apply {p : ℝ} (hp : 2 < p) (ρ : ℝ) (e q : E)
    (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (z : closedBall (0 : ℂ) ρ) :
    discCurve hp ρ e q u z = q + (z : ℂ) • e + discCauchy ρ u z := rfl

private theorem continuous_discCurve {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 < p) (ρ : ℝ)
    (e q : E) : Continuous (discCurve hp ρ e q) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_discCauchy_sub_le (E := E) hp ρ
  have hα : 0 ≤ 1 - 2 / p := by rw [sub_nonneg, div_le_one (by linarith)]; exact hp.le
  refine (LipschitzWith.of_dist_le_mul (K := (C * |ρ| ^ (1 - 2 / p)).toNNReal)
    fun u v ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), ContinuousMap.dist_le (by positivity)]
  intro z
  rw [dist_eq_norm, discCurve_apply, discCurve_apply, add_sub_add_left_eq_sub,
    ← discCauchy_sub hp, dist_eq_norm]
  have h := hC (u - v) z 0
  rw [discCauchy_zero, sub_zero, sub_zero] at h
  refine h.trans ?_
  rw [mul_right_comm]
  gcongr
  exact (mem_closedBall_zero_iff.1 z.property).trans (le_abs_self ρ)

/-- By the Hölder estimate for the Cauchy transform and the Arzelà–Ascoli theorem, the curves with
data in a bounded set of `Lᵖ` form a relatively compact set. -/
private theorem isCompact_closure_range_discCurve [FiniteDimensional ℂ E] {ι : Type*} {p : ℝ}
    (hp : 2 < p) (ρ : ℝ) (e q : E)
    {u : ι → Lp E (ENNReal.ofReal p) (volume : Measure ℂ)} {H : ℝ} (hu : ∀ i, ‖u i‖ ≤ H) :
    IsCompact (closure (range fun i ↦ discCurve hp ρ e q (u i))) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_discCauchy_sub_le (E := E) hp ρ
  have hα : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one (by linarith)]; exact hp
  have := FiniteDimensional.proper ℂ E
  have hbound (i : ι) (z w : closedBall (0 : ℂ) ρ) :
      dist (discCurve hp ρ e q (u i) z) (discCurve hp ρ e q (u i) w) ≤
        ‖(z : ℂ) - w‖ * ‖e‖ + C * H * ‖(z : ℂ) - w‖ ^ (1 - 2 / p) := by
    rw [dist_eq_norm, discCurve_apply, discCurve_apply]
    calc _ = ‖((z : ℂ) - w) • e + (discCauchy ρ (u i) z - discCauchy ρ (u i) w)‖ := by
          congr 1; rw [sub_smul]; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) ((hC (u i) z w).trans
          (by gcongr; exact hu i)))
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous ?_ fun z ↦ ?_
  · refine Metric.equicontinuous_of_continuity_modulus
      (fun t ↦ t * ‖e‖ + C * H * t ^ (1 - 2 / p)) ?_ _ fun z w i ↦ ?_
    · have h : ContinuousAt (fun t : ℝ ↦ t * ‖e‖ + C * H * t ^ (1 - 2 / p)) 0 :=
        (continuousAt_id.mul continuousAt_const).add (continuousAt_const.mul
          (Real.continuousAt_rpow_const _ _ (.inr hα.le)))
      simpa [Real.zero_rpow hα.ne'] using h.tendsto
    · rw [Subtype.dist_eq, dist_eq_norm (z : ℂ)]
      exact hbound i z w
  · refine ⟨closedBall (q + (z : ℂ) • e) (C * H * ‖(z : ℂ)‖ ^ (1 - 2 / p)),
      isCompact_closedBall _ _, fun i ↦ ?_⟩
    have h := hC (u i) z 0
    rw [discCauchy_zero, sub_zero, sub_zero] at h
    rw [mem_closedBall, dist_eq_norm, discCurve_apply, add_sub_cancel_left]
    exact h.trans (by gcongr; exact hu i)

variable [FiniteDimensional ℂ E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- **The fixed point.** There are `u ∈ Lᵖ` and a curve `ψ` on the disc such that `ψ` is the curve
with data `u` and `u` solves the linear equation with coefficient `D ∘ ψ`. This is Schauder's
theorem for the map sending `ψ` to the curve of the solution of its linear equation. -/
private theorem exists_discCurve_eq (hp : 2 < p) (hp1 : 1 < ENNReal.ofReal p)
    {D : E → E →L[ℝ] E} (hD : Continuous D) {a : ℝ} (hDa : ∀ y, ‖D y‖ ≤ a)
    (ha : a * ‖beurlingLp (F := E) (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top‖ < 1)
    (e q : E) (ρ : ℝ) :
    ∃ (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (ψ : C(closedBall (0 : ℂ) ρ, E)),
      discCurve hp ρ e q u = ψ ∧
      u = (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).extendZeroHolderL
        measurableSet_closedBall.nullMeasurableSet (ENNReal.ofReal p)
        ((⟨D, hD⟩ : C(E, E →L[ℝ] E)).comp ψ)
        (indicatorConstLp (ENNReal.ofReal p) (measurableSet_closedBall (x := (0 : ℂ)) (ε := ρ))
          measure_closedBall_lt_top.ne e + beurlingLp _ hp1 ENNReal.ofReal_ne_top u) := by
  have := FiniteDimensional.completeSpace ℂ E
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hDa 0)
  let S := (beurlingLp (F := E) (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top).restrictScalars ℝ
  have hS : ‖S‖ = ‖beurlingLp (F := E) (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top‖ :=
    ContinuousLinearMap.norm_restrictScalars _
  let A : C(closedBall (0 : ℂ) ρ, E) → Lp E (ENNReal.ofReal p) (volume : Measure ℂ) →L[ℝ]
      Lp E (ENNReal.ofReal p) (volume : Measure ℂ) :=
    fun ψ ↦ (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).extendZeroHolderL
      measurableSet_closedBall.nullMeasurableSet (ENNReal.ofReal p)
      ((⟨D, hD⟩ : C(E, E →L[ℝ] E)).comp ψ)
  have hAc : Continuous A :=
    (ContinuousLinearMap.continuous _).comp (ContinuousMap.continuous_postcomp _)
  have hA (ψ) : ‖A ψ‖ ≤ a :=
    (ContinuousLinearMap.norm_extendZeroHolderL_apply_le _ _ _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans <|
        (ContinuousMap.norm_le _ ha0).2 fun z ↦ hDa _
  have hAS (ψ) : ‖A ψ ∘L S‖ < 1 :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hA ψ) (norm_nonneg _))).trans_lt (by rwa [hS])
  let ε : Lp E (ENNReal.ofReal p) (volume : Measure ℂ) := indicatorConstLp (ENNReal.ofReal p)
    (measurableSet_closedBall (x := (0 : ℂ)) (ε := ρ)) measure_closedBall_lt_top.ne e
  let u := fun ψ ↦ linearSolution S ε (A ψ)
  have huc : Continuous u := continuous_iff_continuousAt.2 fun ψ ↦
    (continuousAt_linearSolution ε (hAS ψ)).comp hAc.continuousAt
  have hu (ψ) : u ψ = A ψ (ε + S (u ψ)) := linearSolution_eq ε (hAS ψ)
  have hub (ψ) : ‖u ψ‖ ≤ a * ‖ε‖ / (1 - a * ‖S‖) := by
    have h1 : ‖u ψ‖ ≤ a * (‖ε‖ + ‖S‖ * ‖u ψ‖) := by
      conv_lhs => rw [hu ψ]
      refine (ContinuousLinearMap.le_of_opNorm_le _ (hA ψ) _).trans ?_
      gcongr
      exact (norm_add_le _ _).trans (by gcongr; exact S.le_opNorm _)
    rw [le_div_iff₀ (by rw [hS]; linarith)]
    linarith
  obtain ⟨ψ, -, hψ⟩ := schauderFixedPoint_closedConvex_continuousOn isClosed_univ convex_univ
    univ_nonempty ((continuous_discCurve hp ρ e q).comp huc).continuousOn (mapsTo_univ _ _)
    (by rw [image_univ]; exact isCompact_closure_range_discCurve hp ρ e q hub)
  exact ⟨u ψ, ψ, hψ, hu ψ⟩

/-- **A quasilinear Beltrami equation cut off to a disc.** Let `D` be a continuous field of
real-linear endomorphisms of `E` with `‖D y‖ ≤ a`, and let `p > 2` satisfy `a ‖B‖ < 1` for the
Beurling transform `B` on `Lᵖ(ℂ, E)`. For every `e`, `q` and radius `ρ` there is `h ∈ Lᵖ`
vanishing outside the disc of radius `ρ` such that the curve
`Z(z) = q + z • e + (T h(z) - T h(0))`, which has the parts `∂Z = e + B h` and `∂bar Z = h`, solves
`∂bar Z = D(Z) ∂Z` almost everywhere on that disc. -/
theorem exists_ae_eq_indicator_apply_add_beurlingLp (hp : 2 < p)
    (hp1 : 1 < ENNReal.ofReal p) {D : E → E →L[ℝ] E} (hD : Continuous D) {a : ℝ}
    (hDa : ∀ y, ‖D y‖ ≤ a)
    (ha : a * ‖beurlingLp (F := E) (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top‖ < 1)
    (e q : E) (ρ : ℝ) :
    ∃ (h : ℂ → E) (hh : MemLp h (ENNReal.ofReal p) volume), support h ⊆ closedBall 0 ρ ∧
      h =ᵐ[volume] (closedBall 0 ρ).indicator fun z ↦
        D (q + z • e + (cauchyTransform h z - cauchyTransform h 0))
          (e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z) := by
  have := FiniteDimensional.completeSpace ℂ E
  obtain ⟨u, ψ, hψ, hu⟩ := exists_discCurve_eq hp hp1 hD hDa ha e q ρ
  have hK : MeasurableSet (closedBall (0 : ℂ) ρ) := measurableSet_closedBall
  have hfix : u =ᵐ[volume] (closedBall 0 ρ).indicator fun z ↦
      D (q + z • e + discCauchy ρ u z) (e + beurlingLp _ hp1 ENNReal.ofReal_ne_top u z) := by
    have h1 := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_extendZeroHolderL
      hK.nullMeasurableSet (ENNReal.ofReal p) ((⟨D, hD⟩ : C(E, E →L[ℝ] E)).comp ψ)
      (indicatorConstLp (ENNReal.ofReal p) hK measure_closedBall_lt_top.ne e +
        beurlingLp _ hp1 ENNReal.ofReal_ne_top u)
    rw [← hu] at h1
    filter_upwards [h1, Lp.coeFn_add (indicatorConstLp (ENNReal.ofReal p) hK
      measure_closedBall_lt_top.ne e) (beurlingLp _ hp1 ENNReal.ofReal_ne_top u),
      indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hK)
        (hμs := measure_closedBall_lt_top.ne) (c := e)] with z h1 h2 h3
    rw [h1, h2, Pi.add_apply, h3, ContinuousLinearMap.id_apply]
    by_cases hz : z ∈ closedBall 0 ρ
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have h4 : ψ ⟨z, hz⟩ = q + z • e + discCauchy ρ u z := by rw [← hψ, discCurve_apply]
      rw [ContinuousMap.extendZero_of_mem _ hz, ← h4, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz,
        ContinuousMap.extendZero_of_notMem _ hz, zero_apply]
  have hind : (closedBall 0 ρ).indicator u =ᵐ[volume] u := by
    filter_upwards [hfix] with z hz
    by_cases h : z ∈ closedBall 0 ρ
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hz, indicator_of_notMem h]
  have hh := (Lp.memLp u).indicator hK.nullMeasurableSet
  have hhu : hh.toLp _ = u := Lp.ext (hh.coeFn_toLp.trans hind)
  refine ⟨(closedBall 0 ρ).indicator u, hh, support_indicator_subset, ?_⟩
  rw [hhu]
  simpa only [discCauchy_apply] using hind.trans hfix

end Curve

end TauCeti
