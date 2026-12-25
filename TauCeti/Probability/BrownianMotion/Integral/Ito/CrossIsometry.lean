/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
public import TauCeti.Probability.BrownianMotion.Vector.Filtered
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Process.ElementaryDensity

/-!
# The cross-isometry of Itô integrals against the coordinates of a vector Brownian motion

Let `B` be a coordinate vector pre-Brownian motion relative to a filtration `ℱ`, with an
arbitrary index type. Itô integrals against two different coordinates are orthogonal in `L²(P)`:
for `i ≠ j`, Brownian-integrable `H`, `K` and Itô integrals `I` of `H` against `B i` and `J` of
`K` against `B j`, `E[I_T J_T] = 0`. Together with the polarized Itô isometry against one
coordinate this is the cross-isometry `E[I_T J_T] = δ_ij E ∫_(0,T] H K`.

The proof first treats elementary integrands on two arbitrary intervals, using that the vector
increment after a time `u` is independent of `ℱ u` and that distinct coordinates are independent.
The finite-horizon L² integrals then extend this by continuity, since predictable rectangles span
a dense subspace of predictable L².

## Main results

* `TauCeti.Probability.IsFilteredPreBrownianVector.integral_mul_sub_mul_mul_sub_of_ne`: for
  `i ≠ j`, square-integrable heights `ξ`, `η` known at the left endpoints of `(s, t]` and
  `(u, v]` satisfy `E[ξ (B_i t - B_i s) · η (B_j v - B_j u)] = 0`, whatever the relative
  position of the two intervals.
* `TauCeti.Probability.IsFilteredPreBrownianVector.inner_l2Integral`: the finite-horizon L²
  integrals against `B i` and `B j` satisfy `⟪∫ f dB_i, ∫ g dB_j⟫ = δ_ij ⟪f, g⟫`.
* `TauCeti.Probability.IsFilteredPreBrownianVector.integral_mul_of_ne` and
  `TauCeti.Probability.IsFilteredPreBrownianVector.integral_mul`: the cross-isometry for Itô
  integrals, `E[I_T J_T] = δ_ij E ∫_(0,T] H K`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace

namespace TauCeti.Probability.IsFilteredPreBrownianVector

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ} {i j : ι} {ξ η : Ω → ℝ} {s t u v : ℝ≥0}

/-- The product of increments of two distinct coordinates on intervals with a common start is
centred. -/
private theorem integral_sub_mul_sub_of_ne (hB : IsFilteredPreBrownianVector ℱ B P)
    (hij : i ≠ j) (u t v : ℝ≥0) :
    ∫ ω, (B i t ω - B i u ω) * (B j v ω - B j u ω) ∂P = 0 := by
  have hi := (hB.toIsPreBrownianVector.isPreBrownianReal i)
  have hj := (hB.toIsPreBrownianVector.isPreBrownianReal j)
  have hind : IndepFun (fun ω ↦ B i t ω - B i u ω) (fun ω ↦ B j v ω - B j u ω) P :=
    (hB.toIsPreBrownianVector.iIndepFun.indepFun hij).comp
      ((measurable_pi_apply t).sub (measurable_pi_apply u))
      ((measurable_pi_apply v).sub (measurable_pi_apply u))
  rw [hind.integral_fun_mul_eq_mul_integral
    ((hi.integrable_eval t).sub (hi.integrable_eval u)).aestronglyMeasurable
    ((hj.integrable_eval v).sub (hj.integrable_eval u)).aestronglyMeasurable,
    integral_sub (hi.integrable_eval t) (hi.integrable_eval u), hi.integral_eval,
    hi.integral_eval, sub_self, zero_mul]

/-- The vector increments after `u` are independent of `ℱ u`, so every variable known at `u` is
independent of the product of two later coordinate increments started at `u`. -/
private theorem indepFun_sub_mul_sub (hB : IsFilteredPreBrownianVector ℱ B P)
    (hut : u ≤ t) (huv : u ≤ v) {ζ : Ω → ℝ} (hζ : StronglyMeasurable[ℱ u] ζ) :
    IndepFun ζ (fun ω ↦ (B i t ω - B i u ω) * (B j v ω - B j u ω)) P := by
  let := hB.toIsPreBrownianVector.isProbabilityMeasure
  let X : ℝ≥0 → Ω → ι → ℝ := fun r ω k ↦ B k r ω
  have hX : Adapted ℱ X := fun r ↦ by
    let : MeasurableSpace Ω := ℱ r
    exact Measurable.of_eval fun k ↦ hB.adapted k r
  have hi : IndepFun (fun ω (r : Set.Ici u) ↦ X r ω - X u ω) ζ P :=
    indep_of_indep_of_le_right (hX.indep_comap_sub_Ici (fun _ _ hst ↦ hB.indep_sub hst) u)
      hζ.measurable.comap_le
  have hg : Measurable fun x : Set.Ici u → ι → ℝ ↦ x ⟨t, hut⟩ i * x ⟨v, huv⟩ j := by
    fun_prop
  exact (hi.comp hg measurable_id).symm

/-- The first interval ends before the second begins. -/
private theorem integral_mul_sub_mul_mul_sub_of_ne_of_le_of_le
    (hB : IsFilteredPreBrownianVector ℱ B P) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v)
    (hξ : StronglyMeasurable[ℱ s] ξ) (hη : StronglyMeasurable[ℱ u] η) :
    ∫ ω, (ξ ω * (B i t ω - B i s ω)) * (η ω * (B j v ω - B j u ω)) ∂P = 0 := by
  have hW := hB.isFilteredPreBrownianReal i
  have hknown : StronglyMeasurable[ℱ u] (fun ω ↦ (ξ ω * (B i t ω - B i s ω)) * η ω) :=
    ((hξ.mono (ℱ.mono (hst.trans htu))).mul
      ((hW.adapted.stronglyAdapted.stronglyMeasurable_le htu).sub
        (hW.adapted.stronglyAdapted.stronglyMeasurable_le (hst.trans htu)))).mul hη
  simpa only [mul_assoc] using
    (hB.isFilteredPreBrownianReal j).integral_mul_sub_eq_zero huv hknown

/-- The first interval starts no later than the second. Its increment splits at `u` into a part
known at `u` and a part after `u`, which is independent of `ℱ u`. -/
private theorem integral_mul_sub_mul_mul_sub_of_ne_of_le
    (hB : IsFilteredPreBrownianVector ℱ B P) (hij : i ≠ j) (hst : s ≤ t) (huv : u ≤ v)
    (hsu : s ≤ u) (hξ : StronglyMeasurable[ℱ s] ξ) (hη : StronglyMeasurable[ℱ u] η)
    (hξ₂ : MemLp ξ 2 P) (hη₂ : MemLp η 2 P) :
    ∫ ω, (ξ ω * (B i t ω - B i s ω)) * (η ω * (B j v ω - B j u ω)) ∂P = 0 := by
  by_cases htu : t ≤ u
  · exact hB.integral_mul_sub_mul_mul_sub_of_ne_of_le_of_le hst htu huv hξ hη
  have hut : u ≤ t := (lt_of_not_ge htu).le
  have hWi := hB.isFilteredPreBrownianReal i
  have hWj := hB.isFilteredPreBrownianReal j
  have hξu := hξ.mono (ℱ.mono hsu)
  have hi₁ : Integrable (fun ω ↦
      (ξ ω * (B i u ω - B i s ω)) * (η ω * (B j v ω - B j u ω))) P :=
    (hWi.memLp_mul_sub hsu hξ hξ₂).integrable_mul (hWj.memLp_mul_sub huv hη hη₂)
  have hi₂ : Integrable (fun ω ↦
      (ξ ω * (B i t ω - B i u ω)) * (η ω * (B j v ω - B j u ω))) P :=
    (hWi.memLp_mul_sub hut hξu hξ₂).integrable_mul (hWj.memLp_mul_sub huv hη hη₂)
  have hexpand (ω : Ω) : (ξ ω * (B i t ω - B i s ω)) * (η ω * (B j v ω - B j u ω)) =
      (ξ ω * (B i u ω - B i s ω)) * (η ω * (B j v ω - B j u ω)) +
        (ξ ω * η ω) * ((B i t ω - B i u ω) * (B j v ω - B j u ω)) := by ring
  have hlate : ∫ ω, (ξ ω * η ω) * ((B i t ω - B i u ω) * (B j v ω - B j u ω)) ∂P = 0 := by
    have hζ : StronglyMeasurable[ℱ u] fun ω ↦ ξ ω * η ω := hξu.mul hη
    refine ((hB.indepFun_sub_mul_sub (i := i) (j := j) hut huv hζ).integral_fun_mul_eq_mul_integral
      (hζ.mono (ℱ.le u)).aestronglyMeasurable
      (((hWi.adapted.measurable.sub hWi.adapted.measurable).mul
        (hWj.adapted.measurable.sub hWj.adapted.measurable))).aestronglyMeasurable).trans ?_
    rw [hB.integral_sub_mul_sub_of_ne hij u t v, mul_zero]
  have hi₂' : Integrable (fun ω ↦
      (ξ ω * η ω) * ((B i t ω - B i u ω) * (B j v ω - B j u ω))) P :=
    hi₂.congr (Filter.Eventually.of_forall fun ω ↦ by ring)
  simp_rw [hexpand]
  rw [integral_add hi₁ hi₂', hlate, add_zero]
  exact hB.integral_mul_sub_mul_mul_sub_of_ne_of_le_of_le hsu le_rfl huv hξ hη

/-- **Orthogonality of elementary integrals against distinct coordinates.** For `i ≠ j`, heights
`ξ` and `η` that are square integrable and known at the left endpoints of `(s, t]` and `(u, v]`
satisfy `E[ξ (B_i t - B_i s) · η (B_j v - B_j u)] = 0`. The intervals may overlap, be nested or
be disjoint. -/
theorem integral_mul_sub_mul_mul_sub_of_ne (hB : IsFilteredPreBrownianVector ℱ B P)
    (hij : i ≠ j) (hst : s ≤ t) (huv : u ≤ v)
    (hξ : StronglyMeasurable[ℱ s] ξ) (hη : StronglyMeasurable[ℱ u] η)
    (hξ₂ : MemLp ξ 2 P) (hη₂ : MemLp η 2 P) :
    ∫ ω, (ξ ω * (B i t ω - B i s ω)) * (η ω * (B j v ω - B j u ω)) ∂P = 0 := by
  rcases le_total s u with hsu | hus
  · exact hB.integral_mul_sub_mul_mul_sub_of_ne_of_le hij hst huv hsu hξ hη hξ₂ hη₂
  · simpa only [mul_comm] using
      hB.integral_mul_sub_mul_mul_sub_of_ne_of_le hij.symm huv hst hus hη hξ hη₂ hξ₂

/-- The finite-horizon L² integrals against two distinct coordinates are orthogonal on predictable
rectangles. -/
private theorem inner_l2Integral_indicatorConstLp_of_ne (hB : IsFilteredPreBrownianVector ℱ B P)
    (hij : i ≠ j) {T s t u v : ℝ≥0} (hst : s < t) (htT : t ≤ T) (huv : u < v) (hvT : v ≤ T)
    {A A' : Set Ω} (hA : MeasurableSet[ℱ s] A) (hA' : MeasurableSet[ℱ u] A') :
    letI := hB.toIsPreBrownianVector.isProbabilityMeasure
    ⟪(hB.isFilteredPreBrownianReal i).l2Integral T
        (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod s t hA) (measure_ne_top _ _) 1),
      (hB.isFilteredPreBrownianReal j).l2Integral T
        (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod u v hA') (measure_ne_top _ _) 1)⟫_ℝ
      = 0 := by
  let := hB.toIsPreBrownianVector.isProbabilityMeasure
  have hξ : StronglyMeasurable[ℱ s] (A.indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hA
  have hη : StronglyMeasurable[ℱ u] (A'.indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hA'
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae (g := fun ω ↦ (A.indicator (fun _ ↦ (1 : ℝ)) ω * (B i t ω - B i s ω)) *
    (A'.indicator (fun _ ↦ (1 : ℝ)) ω * (B j v ω - B j u ω))) ?_]
  · exact hB.integral_mul_sub_mul_mul_sub_of_ne hij hst.le huv.le hξ hη
      ((memLp_const 1).indicator (ℱ.le _ _ hA).nullMeasurableSet)
      ((memLp_const 1).indicator (ℱ.le _ _ hA').nullMeasurableSet)
  filter_upwards [(hB.isFilteredPreBrownianReal i).coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le
      hst.le htT hA 1,
    (hB.isFilteredPreBrownianReal j).coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le
      huv.le hvT hA' 1] with ω h₁ h₂
  rw [h₁, h₂]
  ring

/-- **Orthogonality of L² integrals against distinct coordinates.** For `i ≠ j` and predictable
L² integrands `f`, `g` on the horizon `T`, `⟪∫ f dB_i, ∫ g dB_j⟫ = 0` in `L²(P)`. -/
theorem inner_l2Integral_of_ne (hB : IsFilteredPreBrownianVector ℱ B P) (hij : i ≠ j)
    (T : ℝ≥0) (f g : Lp ℝ 2 (ℱ.predictableMeasure P T)) :
    ⟪(hB.isFilteredPreBrownianReal i).l2Integral T f,
      (hB.isFilteredPreBrownianReal j).l2Integral T g⟫_ℝ = 0 := by
  let := hB.toIsPreBrownianVector.isProbabilityMeasure
  set Ii := (hB.isFilteredPreBrownianReal i).l2Integral T
  set Ij := (hB.isFilteredPreBrownianReal j).l2Integral T
  -- First for a rectangle `f` and every `g`, by density in `g`.
  have hrect : ∀ ⦃s t : ℝ≥0⦄, s < t → t ≤ T → ∀ ⦃A : Set Ω⦄ (hA : MeasurableSet[ℱ s] A)
      (g : Lp ℝ 2 (ℱ.predictableMeasure P T)),
      ⟪Ii (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod s t hA)
        (measure_ne_top _ _) 1), Ij g⟫_ℝ = 0 := by
    intro s t hst htT A hA g
    have hext := ContinuousLinearMap.ext_indicatorConstLp_Ioc_prod_predictableMeasure T
      (J := (innerSL ℝ (Ii (indicatorConstLp 2 (measurableSet_predictable_Ioc_prod s t hA)
        (measure_ne_top _ _) 1))).comp Ij.toContinuousLinearMap) (K := 0)
      fun u v huv hvT A' hA' ↦ by
        simpa using hB.inner_l2Integral_indicatorConstLp_of_ne hij hst htT huv hvT hA hA'
    simpa using congrArg (fun L ↦ L g) hext
  -- Then for every `f`, by density in `f`.
  have hext := ContinuousLinearMap.ext_indicatorConstLp_Ioc_prod_predictableMeasure T
    (J := (innerSL ℝ (Ij g)).comp Ii.toContinuousLinearMap) (K := 0)
    fun s t hst htT A hA ↦ by
      simpa [real_inner_comm] using hrect hst htT hA g
  simpa [real_inner_comm] using congrArg (fun L ↦ L f) hext

/-- **The L² cross-isometry.** For predictable L² integrands `f`, `g` on the horizon `T`,
`⟪∫ f dB_i, ∫ g dB_j⟫ = δ_ij ⟪f, g⟫`. -/
theorem inner_l2Integral [DecidableEq ι] (hB : IsFilteredPreBrownianVector ℱ B P) (i j : ι)
    (T : ℝ≥0) (f g : Lp ℝ 2 (ℱ.predictableMeasure P T)) :
    ⟪(hB.isFilteredPreBrownianReal i).l2Integral T f,
      (hB.isFilteredPreBrownianReal j).l2Integral T g⟫_ℝ = if i = j then ⟪f, g⟫_ℝ else 0 := by
  split_ifs with hij
  · subst hij
    exact ((hB.isFilteredPreBrownianReal i).l2Integral T).inner_map_map f g
  · exact hB.inner_l2Integral_of_ne hij T f g

/-- **Orthogonality of Itô integrals against distinct coordinates.** For `i ≠ j`,
Brownian-integrable `H` and `K`, an Itô integral `I` of `H` against `B i` and an Itô integral
`J` of `K` against `B j` satisfy `E[I_T J_T] = 0` at every horizon `T`. Path continuity of `B` is
not needed. -/
theorem integral_mul_of_ne (hB : IsFilteredPreBrownianVector ℱ B P) (hij : i ≠ j)
    {H K I J : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P (B i) H I) (hJ : IsItoIntegral ℱ P (B j) K J) (T : ℝ≥0) :
    ∫ ω, I T ω * J T ω ∂P = 0 := by
  have hWi := hB.isFilteredPreBrownianReal i
  have hWj := hB.isFilteredPreBrownianReal j
  have h := hB.inner_l2Integral_of_ne hij T ((hH.memLp_predictableMeasure T).toLp _)
    ((hK.memLp_predictableMeasure T).toLp _)
  rw [← hI.toLp_eq_l2Integral hWi hH T, ← hJ.toLp_eq_l2Integral hWj hK T, L2.inner_def] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [(hI.memLp hWi hH T).coeFn_toLp, (hJ.memLp hWj hK T).coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂]
  ring

/-- **The cross-isometry of Itô integrals.** For Brownian-integrable `H` and `K`, an Itô
integral `I` of `H` against `B i` and an Itô integral `J` of `K` against `B j` satisfy
`E[I_T J_T] = δ_ij E ∫_(0,T] H K` at every horizon `T`. -/
theorem integral_mul [DecidableEq ι] (hB : IsFilteredPreBrownianVector ℱ B P) (i j : ι)
    {H K I J : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P (B i) H I) (hJ : IsItoIntegral ℱ P (B j) K J) (T : ℝ≥0) :
    ∫ ω, I T ω * J T ω ∂P =
      if i = j then ∫ p, H p.1 p.2 * K p.1 p.2 ∂(timeMeasure T).prod P else 0 := by
  split_ifs with hij
  · subst hij
    exact IsItoIntegral.integral_mul (hB.isFilteredPreBrownianReal i) hH hK hI hJ T
  · exact hB.integral_mul_of_ne hij hH hK hI hJ T

end TauCeti.Probability.IsFilteredPreBrownianVector
