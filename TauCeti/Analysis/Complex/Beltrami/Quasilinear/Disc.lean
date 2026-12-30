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
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Complex.Pompeiu.Holder.Compact
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp

/-!
# A quasilinear Beltrami equation on a disc

Let `E` be a finite-dimensional complex inner product space and `D : E → (E →L[ℝ] E)` a continuous
field of real-linear endomorphisms with `‖D y‖ ≤ a < 1`. The equation `∂bar Z = D(Z) ∂Z` for a curve
`Z : ℂ → E` is a Beltrami equation whose coefficient depends on the unknown. When every `D y` is
complex-antilinear, its solutions are the curves which are holomorphic for an almost complex
structure on `E` that varies with the point and is determined by `D`. The results of this file do
not use antilinearity, and hold for every field of real-linear endomorphisms.

This file solves the equation cut off to a disc. Let `T` be the Cauchy transform and `B` the
Beurling transform. The curve is sought in the form `Z(z) = q + z • e + (T h(z) - T h(0))` with
`h ∈ Lᵖ`, `p > 2`, vanishing outside the disc, so that `∂Z = e + B h` and `∂bar Z = h`. For a fixed
coefficient the equation for `h` is linear and is solved by a Neumann series when
`a ‖B‖_{Lᵖ → Lᵖ} < 1`, which also bounds `h`. The Cauchy transform is a compact operator from `Lᵖ`
to the continuous functions on the disc (`TauCeti.isCompactOperator_discCauchyTransformL`), so the
resulting curves form a relatively compact set, and Schauder's fixed point theorem produces a curve
which is its own coefficient curve (`TauCeti.exists_ae_eq_indicator_apply_add_beurlingLp`).

## Main results

* `TauCeti.exists_ae_eq_indicator_apply_add_beurlingLp`: solutions of the cut-off equation,
  with a bound for their data in `Lᵖ`.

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- The curve `z ↦ q + z • e + (T u z - T u 0)` on the disc, where `T` is the Cauchy transform of
the part of `u` in the disc. -/
private def discCurve (hp : 2 < p) (ρ : ℝ) (e q : E)
    (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) : C(closedBall (0 : ℂ) ρ, E) :=
  ⟨fun z ↦ q + (z : ℂ) • e, by fun_prop⟩ + discCauchyTransformL hp 0 ρ u

omit [FiniteDimensional ℂ E] in
private theorem discCurve_apply (hp : 2 < p) (ρ : ℝ) (e q : E)
    (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (z : closedBall (0 : ℂ) ρ) :
    discCurve hp ρ e q u z = q + (z : ℂ) • e +
      (cauchyTransform ((closedBall 0 ρ).indicator u) z -
        cauchyTransform ((closedBall 0 ρ).indicator u) 0) := by
  rw [discCurve, add_apply, discCauchyTransformL_apply, ContinuousMap.coe_mk]

omit [FiniteDimensional ℂ E] in
private theorem continuous_discCurve (hp : 2 < p) (ρ : ℝ) (e q : E) :
    Continuous (discCurve hp ρ e q) :=
  continuous_const.add (discCauchyTransformL hp 0 ρ).continuous

/-- The curves with data in a bounded set of `Lᵖ` form a relatively compact set, since the Cauchy
transform is a compact operator into the continuous functions on the disc. -/
private theorem isCompact_closure_range_discCurve {ι : Type*} (hp : 2 < p) (ρ : ℝ) (e q : E)
    {u : ι → Lp E (ENNReal.ofReal p) (volume : Measure ℂ)} {H : ℝ} (hu : ∀ i, ‖u i‖ ≤ H) :
    IsCompact (closure (range fun i ↦ discCurve hp ρ e q (u i))) := by
  have hT : IsCompactOperator (discCauchyTransformL (E := E) hp 0 ρ).toLinearMap :=
    isCompactOperator_discCauchyTransformL hp 0 ρ
  obtain ⟨K, hK, hKu⟩ := hT.image_closedBall_subset_compact H
  let g : C(closedBall (0 : ℂ) ρ, E) := ⟨fun z ↦ q + (z : ℂ) • e, by fun_prop⟩
  exact (hK.image (continuous_const_add g)).closure_of_subset <| range_subset_iff.2 fun i ↦
    mem_image_of_mem _ (hKu (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hu i))))

/-- **The fixed point.** There are `u ∈ Lᵖ` and a curve `ψ` on the disc such that `ψ` is the curve
with data `u` and `u` solves the linear equation with coefficient `D ∘ ψ`. This is Schauder's
theorem for the map sending `ψ` to the curve of the solution of its linear equation. The linear
equation also bounds the norm of `u`. -/
private theorem exists_discCurve_eq (hp : 2 < p) {D : E → E →L[ℝ] E} (hD : Continuous D) {a : ℝ}
    (hDa : ∀ y, ‖D y‖ ≤ a)
    (ha : a * ‖beurlingLp (F := E) (ENNReal.ofReal p)
      (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp)) ENNReal.ofReal_ne_top‖ < 1)
    (e q : E) (ρ : ℝ) :
    ∃ (u : Lp E (ENNReal.ofReal p) (volume : Measure ℂ)) (ψ : C(closedBall (0 : ℂ) ρ, E)),
      discCurve hp ρ e q u = ψ ∧
      u = (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).extendZeroHolderL
        measurableSet_closedBall.nullMeasurableSet (ENNReal.ofReal p)
        ((⟨D, hD⟩ : C(E, E →L[ℝ] E)).comp ψ)
        (indicatorConstLp (ENNReal.ofReal p) (measurableSet_closedBall (x := (0 : ℂ)) (ε := ρ))
          measure_closedBall_lt_top.ne e +
            beurlingLp _ (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp)) ENNReal.ofReal_ne_top u) ∧
      ‖u‖ ≤ a * ‖indicatorConstLp (μ := volume) (ENNReal.ofReal p)
          (measurableSet_closedBall (x := (0 : ℂ)) (ε := ρ)) measure_closedBall_lt_top.ne e‖ /
        (1 - a * ‖beurlingLp (F := E) (ENNReal.ofReal p)
          (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp)) ENNReal.ofReal_ne_top‖) := by
  have := FiniteDimensional.completeSpace ℂ E
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hDa 0)
  let S := (beurlingLp (F := E) (ENNReal.ofReal p) (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp))
    ENNReal.ofReal_ne_top).restrictScalars ℝ
  have hS : ‖S‖ = ‖beurlingLp (F := E) (ENNReal.ofReal p)
      (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp)) ENNReal.ofReal_ne_top‖ :=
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
  have hAS (ψ) : IsUnit (1 - A ψ ∘L S) := isUnit_one_sub_of_norm_lt_one <|
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hA ψ) (norm_nonneg _))).trans_lt (by rwa [hS])
  let ε : Lp E (ENNReal.ofReal p) (volume : Measure ℂ) := indicatorConstLp (ENNReal.ofReal p)
    (measurableSet_closedBall (x := (0 : ℂ)) (ε := ρ)) measure_closedBall_lt_top.ne e
  let u := fun ψ ↦ Ring.inverse (1 - A ψ ∘L S) (A ψ ε)
  have huc : Continuous u := continuous_iff_continuousAt.2 fun ψ ↦
    ((A ψ).continuousAt_ringInverse_one_sub_comp_apply S ε (hAS ψ)).comp hAc.continuousAt
  have hu (ψ) : u ψ = A ψ (ε + S (u ψ)) := (A ψ).ringInverse_one_sub_comp_apply_eq S ε (hAS ψ)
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
  exact ⟨u ψ, ψ, hψ, hu ψ, hS ▸ hub ψ⟩

/-- **A quasilinear Beltrami equation cut off to a disc.** Let `D` be a continuous field of
real-linear endomorphisms of `E` with `‖D y‖ ≤ a`, and let `p > 2` satisfy `a ‖B‖ < 1` for the
Beurling transform `B` on `Lᵖ(ℂ, E)`. For every `e`, `q` and radius `ρ` there is `h ∈ Lᵖ`
vanishing outside the disc of radius `ρ` such that the curve
`Z(z) = q + z • e + (T h(z) - T h(0))`, which has the parts `∂Z = e + B h` and `∂bar Z = h`, solves
`∂bar Z = D(Z) ∂Z` almost everywhere on that disc. Moreover `‖h‖_p ≤ a ‖1_ρ e‖_p / (1 - a ‖B‖)`,
where `1_ρ` is the indicator function of the disc. -/
theorem exists_ae_eq_indicator_apply_add_beurlingLp (hp : 2 < p) {D : E → E →L[ℝ] E}
    (hD : Continuous D) {a : ℝ} (hDa : ∀ y, ‖D y‖ ≤ a)
    (ha : a * ‖beurlingLp (F := E) (ENNReal.ofReal p)
      (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp)) ENNReal.ofReal_ne_top‖ < 1)
    (e q : E) (ρ : ℝ) :
    ∃ (h : ℂ → E) (hh : MemLp h (ENNReal.ofReal p) volume), support h ⊆ closedBall 0 ρ ∧
      (h =ᵐ[volume] (closedBall 0 ρ).indicator fun z ↦
        D (q + z • e + (cauchyTransform h z - cauchyTransform h 0))
          (e + beurlingLp _ (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp)) ENNReal.ofReal_ne_top
            (hh.toLp h) z)) ∧
      ‖hh.toLp h‖ ≤ a * ‖indicatorConstLp (μ := volume) (ENNReal.ofReal p)
          (measurableSet_closedBall (x := (0 : ℂ)) (ε := ρ)) measure_closedBall_lt_top.ne e‖ /
        (1 - a * ‖beurlingLp (F := E) (ENNReal.ofReal p)
          (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp)) ENNReal.ofReal_ne_top‖) := by
  have := FiniteDimensional.completeSpace ℂ E
  obtain ⟨u, ψ, hψ, hu, hun⟩ := exists_discCurve_eq hp hD hDa ha e q ρ
  set B := beurlingLp (F := E) (ENNReal.ofReal p) (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp))
    ENNReal.ofReal_ne_top
  set v := (closedBall 0 ρ).indicator u with hv
  have hK : MeasurableSet (closedBall (0 : ℂ) ρ) := measurableSet_closedBall
  have hfix : u =ᵐ[volume] (closedBall 0 ρ).indicator fun z ↦
      D (q + z • e + (cauchyTransform v z - cauchyTransform v 0)) (e + B u z) := by
    have h1 := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_extendZeroHolderL
      hK.nullMeasurableSet (ENNReal.ofReal p) ((⟨D, hD⟩ : C(E, E →L[ℝ] E)).comp ψ)
      (indicatorConstLp (ENNReal.ofReal p) hK measure_closedBall_lt_top.ne e + B u)
    rw [← hu] at h1
    filter_upwards [h1, Lp.coeFn_add (indicatorConstLp (ENNReal.ofReal p) hK
      measure_closedBall_lt_top.ne e) (B u),
      indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hK)
        (hμs := measure_closedBall_lt_top.ne) (c := e)] with z h1 h2 h3
    rw [h1, h2, Pi.add_apply, h3, ContinuousLinearMap.id_apply]
    by_cases hz : z ∈ closedBall 0 ρ
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have h4 : ψ ⟨z, hz⟩ = q + z • e + (cauchyTransform v z - cauchyTransform v 0) := by
        rw [← hψ, discCurve_apply]
      rw [ContinuousMap.extendZero_of_mem _ hz, ← h4, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz,
        ContinuousMap.extendZero_of_notMem _ hz, zero_apply]
  have hind : v =ᵐ[volume] u := by
    filter_upwards [hfix] with z hz
    by_cases h : z ∈ closedBall 0 ρ
    · rw [hv, indicator_of_mem h]
    · rw [hv, indicator_of_notMem h, hz, indicator_of_notMem h]
  have hh : MemLp v (ENNReal.ofReal p) volume := (Lp.memLp u).indicator hK.nullMeasurableSet
  have hhu : hh.toLp v = u := Lp.ext (hh.coeFn_toLp.trans hind)
  refine ⟨v, hh, support_indicator_subset, ?_, ?_⟩ <;> rw [hhu]
  exacts [hind.trans hfix, hun]

end TauCeti
