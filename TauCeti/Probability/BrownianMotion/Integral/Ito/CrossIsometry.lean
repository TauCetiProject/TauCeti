/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
public import TauCeti.Probability.BrownianMotion.Vector.Filtered
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Integral.Ito.L2
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Martingale.IncrementCriterion
import TauCeti.Probability.Process.ElementaryDensity

/-!
# The cross-isometry of Itô integrals against the coordinates of a vector Brownian motion

Let `B` be a coordinate vector pre-Brownian motion relative to a filtration `ℱ`, with an
arbitrary index type. Itô integrals against two different coordinates are orthogonal in `L²(P)`:
for `i ≠ j`, Brownian-integrable `H`, `K` and Itô integrals `I` of `H` against `B i` and `J` of
`K` against `B j`, `E[I_T J_T] = 0`. Together with the polarized Itô isometry against one
coordinate this is the cross-isometry `E[I_T J_T] = δ_ij E ∫_(0,T] H K`.

The identity also holds conditionally: `E[(I_t - I_s) (J_t - J_s) | ℱ s]` is
`δ_ij E[∫_(s,t] H K | ℱ s]`, and if `I` and `J` are strongly adapted, then
`I J - δ_ij ∫_(0,·] H K` is a martingale. For `i ≠ j` this follows from the unconditional identity,
applied to the integrands `1_A 1_(s,∞) H` and `1_(s,∞) K` for an event `A` known at time `s`.

The proof first treats elementary integrands on two arbitrary intervals, using that the vector
increment after a time `u` is independent of `ℱ u` and that distinct coordinates are independent.
The finite-horizon L² integrals then extend this by continuity, since predictable rectangles span
a dense subspace of predictable L².

## Main results

* `TauCeti.Probability.IsFilteredPreBrownianVector.integral_mul_sub_mul_mul_sub_of_ne`: for
  `i ≠ j`, heights `ξ`, `η` known at the left endpoints of `(s, t]` and `(u, v]` satisfy
  `E[ξ (B_i t - B_i s) · η (B_j v - B_j u)] = 0`, whatever the relative position of the two
  intervals and without integrability of the heights.
* `TauCeti.Probability.IsFilteredPreBrownianVector.inner_l2Integral`: the finite-horizon L²
  integrals against `B i` and `B j` satisfy `⟪∫ f dB_i, ∫ g dB_j⟫ = δ_ij ⟪f, g⟫`.
* `TauCeti.Probability.IsFilteredPreBrownianVector.integral_mul_of_ne_of_isItoIntegral` and
  `TauCeti.Probability.IsFilteredPreBrownianVector.integral_mul_of_isItoIntegral`: the
  cross-isometry for Itô integrals, `E[I_T J_T] = δ_ij E ∫_(0,T] H K`.
* `TauCeti.Probability.IsFilteredPreBrownianVector.setIntegral_sub_mul_sub` and
  `TauCeti.Probability.IsFilteredPreBrownianVector.condExp_sub_mul_sub`: the cross-isometry for the
  increments over `(s, t]`, on an event known at time `s` and conditionally on `ℱ s`.
* `TauCeti.Probability.IsFilteredPreBrownianVector.martingale_mul_sub`: the process
  `I J - δ_ij ∫_(0,·] H K` is a martingale.

For `i ≠ j`, `setIntegral_sub_mul_sub_of_ne`, `condExp_sub_mul_sub_of_ne` and
`martingale_mul_of_ne` state the last three results without decidable equality on the index type.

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

/-- For `i ≠ j`, the increment of `B j` after `u` is independent of the information at `u`
together with an increment of `B i` after `u`: the vector increments after `u` are independent
of `ℱ u`, and distinct coordinates are independent. -/
private theorem indep_sup_comap_sub (hB : IsFilteredPreBrownianVector ℱ B P) (hij : i ≠ j)
    (hut : u ≤ t) (huv : u ≤ v) :
    Indep (ℱ u ⊔ .comap (fun ω ↦ B i t ω - B i u ω) inferInstance)
      (.comap (fun ω ↦ B j v ω - B j u ω) inferInstance) P := by
  let := hB.toIsPreBrownianVector.isProbabilityMeasure
  have hWi := hB.isFilteredPreBrownianReal i
  have hWj := hB.isFilteredPreBrownianReal j
  let X : ℝ≥0 → Ω → ι → ℝ := fun r ω k ↦ B k r ω
  have hX : Adapted ℱ X := fun r ↦ by
    let : MeasurableSpace Ω := ℱ r
    exact Measurable.of_eval fun k ↦ hB.adapted k r
  -- The increments of the vector process after `u` are independent of `ℱ u`.
  have hfut := hX.indep_comap_sub_Ici (fun _ _ hst ↦ hB.indep_sub hst) u
  have hle (r : Set.Ici u) (k : ι) :
      MeasurableSpace.comap (fun ω ↦ B k r ω - B k u ω) inferInstance ≤
        .comap (fun ω (r : Set.Ici u) ↦ X r ω - X u ω) inferInstance := by
    have hΔ := comap_measurable (m := inferInstance) fun ω (r : Set.Ici u) ↦ X r ω - X u ω
    exact (((measurable_pi_apply k).comp (measurable_pi_apply r)).comp hΔ).comap_le
  have hpast : Indep (ℱ u) (.comap (fun ω ↦ B i t ω - B i u ω) inferInstance ⊔
      .comap (fun ω ↦ B j v ω - B j u ω) inferInstance) P :=
    indep_of_indep_of_le_right hfut.symm (sup_le (hle ⟨t, hut⟩ i) (hle ⟨v, huv⟩ j))
  -- The two coordinate increments are independent.
  have hcoord : Indep (.comap (fun ω ↦ B i t ω - B i u ω) inferInstance)
      (.comap (fun ω ↦ B j v ω - B j u ω) inferInstance) P :=
    (IndepFun_iff_Indep _ _ _).1 <| (hB.toIsPreBrownianVector.iIndepFun.indepFun hij).comp
      ((measurable_pi_apply t).sub (measurable_pi_apply u))
      ((measurable_pi_apply v).sub (measurable_pi_apply u))
  rw [sup_comm]
  exact hcoord.sup_left hpast (hWi.adapted.measurable.sub hWi.adapted.measurable).comap_le
    (ℱ.le u) (hWj.adapted.measurable.sub hWj.adapted.measurable).comap_le

/-- The case where the first interval starts no later than the second. If it ends by `u`, the
first factor is known at `u`, and the later increment of `B j` is centered and independent of it.
Otherwise the increment of `B j` after `u` is independent of the information at `u` together with
the increment of `B i` after `u`, and these determine the first factor. -/
private theorem integral_mul_sub_mul_mul_sub_of_ne_of_le
    (hB : IsFilteredPreBrownianVector ℱ B P) (hij : i ≠ j) (hst : s ≤ t) (huv : u ≤ v)
    (hsu : s ≤ u) (hξ : StronglyMeasurable[ℱ s] ξ) (hη : StronglyMeasurable[ℱ u] η) :
    ∫ ω, (ξ ω * (B i t ω - B i s ω)) * (η ω * (B j v ω - B j u ω)) ∂P = 0 := by
  have hWi := hB.isFilteredPreBrownianReal i
  have hWj := hB.isFilteredPreBrownianReal j
  rcases le_total t u with htu | hut
  · exact hWj.integral_mul_sub_mul_mul_sub_eq_zero_of_adapted hWi.adapted hst htu huv hξ hη
  set m := ℱ u ⊔ .comap (fun ω ↦ B i t ω - B i u ω) inferInstance
  have hum : ℱ u ≤ m := le_sup_left
  have hF : Measurable[m] fun ω ↦ ξ ω * (B i t ω - B i s ω) * η ω := by
    have hsplit : (fun ω ↦ ξ ω * (B i t ω - B i s ω) * η ω) =
        fun ω ↦ ξ ω * ((B i t ω - B i u ω) + (B i u ω - B i s ω)) * η ω := by
      ext ω
      ring
    rw [hsplit]
    exact ((hξ.measurable.mono ((ℱ.mono hsu).trans hum) le_rfl).mul
      (((comap_measurable _).mono le_sup_right le_rfl).add
        (((hWi.adapted u).sub (hWi.adapted.measurable_le hsu)).mono hum le_rfl))).mul
      (hη.measurable.mono hum le_rfl)
  have hind : IndepFun (fun ω ↦ ξ ω * (B i t ω - B i s ω) * η ω)
      (fun ω ↦ B j v ω - B j u ω) P :=
    (IndepFun_iff_Indep _ _ _).2
      (indep_of_indep_of_le_left (hB.indep_sup_comap_sub hij hut huv) hF.comap_le)
  have hmean : ∫ ω, B j v ω - B j u ω ∂P = 0 := by
    simpa using hWj.integral_mul_sub_eq_zero huv (stronglyMeasurable_const (b := (1 : ℝ)))
  calc ∫ ω, (ξ ω * (B i t ω - B i s ω)) * (η ω * (B j v ω - B j u ω)) ∂P
      = ∫ ω, (ξ ω * (B i t ω - B i s ω) * η ω) * (B j v ω - B j u ω) ∂P := by
        simp only [mul_assoc]
    _ = 0 := by
        rw [hind.integral_fun_mul_eq_mul_integral
          (hF.mono (sup_le (ℱ.le u) (hWi.adapted.measurable.sub
            hWi.adapted.measurable).comap_le) le_rfl).aestronglyMeasurable
          (hWj.adapted.measurable.sub hWj.adapted.measurable).aestronglyMeasurable, hmean,
          mul_zero]

/-- **Orthogonality of elementary integrals against distinct coordinates.** For `i ≠ j`, heights
`ξ` and `η` known at the left endpoints of `(s, t]` and `(u, v]` satisfy
`E[ξ (B_i t - B_i s) · η (B_j v - B_j u)] = 0`. The intervals may overlap, be nested or be
disjoint, and no integrability of the heights is needed. -/
theorem integral_mul_sub_mul_mul_sub_of_ne (hB : IsFilteredPreBrownianVector ℱ B P)
    (hij : i ≠ j) (hst : s ≤ t) (huv : u ≤ v)
    (hξ : StronglyMeasurable[ℱ s] ξ) (hη : StronglyMeasurable[ℱ u] η) :
    ∫ ω, (ξ ω * (B i t ω - B i s ω)) * (η ω * (B j v ω - B j u ω)) ∂P = 0 := by
  rcases le_total s u with hsu | hus
  · exact hB.integral_mul_sub_mul_mul_sub_of_ne_of_le hij hst huv hsu hξ hη
  · simpa only [mul_comm] using
      hB.integral_mul_sub_mul_mul_sub_of_ne_of_le hij.symm huv hst hus hη hξ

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
theorem integral_mul_of_ne_of_isItoIntegral (hB : IsFilteredPreBrownianVector ℱ B P)
    (hij : i ≠ j) {H K I J : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hK : BrownianIntegrable ℱ P K) (hI : IsItoIntegral ℱ P (B i) H I)
    (hJ : IsItoIntegral ℱ P (B j) K J) (T : ℝ≥0) :
    ∫ ω, I T ω * J T ω ∂P = 0 := by
  rw [hI.integral_mul_eq_inner_l2Integral (hB.isFilteredPreBrownianReal i)
    (hB.isFilteredPreBrownianReal j) hH hK hJ T]
  exact hB.inner_l2Integral_of_ne hij T _ _

/-- **The cross-isometry of Itô integrals.** For Brownian-integrable `H` and `K`, an Itô
integral `I` of `H` against `B i` and an Itô integral `J` of `K` against `B j` satisfy
`E[I_T J_T] = δ_ij E ∫_(0,T] H K` at every horizon `T`. -/
theorem integral_mul_of_isItoIntegral [DecidableEq ι] (hB : IsFilteredPreBrownianVector ℱ B P)
    (i j : ι) {H K I J : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hK : BrownianIntegrable ℱ P K) (hI : IsItoIntegral ℱ P (B i) H I)
    (hJ : IsItoIntegral ℱ P (B j) K J) (T : ℝ≥0) :
    ∫ ω, I T ω * J T ω ∂P =
      if i = j then ∫ p, H p.1 p.2 * K p.1 p.2 ∂(timeMeasure T).prod P else 0 := by
  split_ifs with hij
  · subst hij
    exact IsItoIntegral.integral_mul (hB.isFilteredPreBrownianReal i) (hH.memLp_timeMeasure T)
      (hK.memLp_timeMeasure T) hI hJ
  · exact hB.integral_mul_of_ne_of_isItoIntegral hij hH hK hI hJ T

/-! ### Conditional forms -/

section Conditional

variable {H K I J : ℝ≥0 → Ω → ℝ}

/-- **Orthogonality of increments against distinct coordinates, on a past event.** For `i ≠ j`,
Itô integrals `I` against `B i` and `J` against `B j` of Brownian-integrable integrands, `s ≤ t`
and an event `A` known at time `s`, the integral of `(I t - I s) (J t - J s)` over `A` vanishes. -/
theorem setIntegral_sub_mul_sub_of_ne (hB : IsFilteredPreBrownianVector ℱ B P) (hij : i ≠ j)
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P (B i) H I) (hJ : IsItoIntegral ℱ P (B j) K J) (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (I t ω - I s ω) * (J t ω - J s ω) ∂P = 0 := by
  -- `1_A (I t - I s)` and `J t - J s` are the values at `t` of the Itô integrals of
  -- `1_A 1_(s,∞) H` and `1_(s,∞) K`.
  have hIA := hI.indicator_Ioi_bdd_mul (hB.isFilteredPreBrownianReal i)
    (ξ := A.indicator fun _ ↦ 1) (stronglyMeasurable_const.indicator hA)
    ⟨1, fun ω ↦ (norm_indicator_le_norm_self _ ω).trans (by simp)⟩
  have hHA : BrownianIntegrable ℱ P fun r ω ↦
      (Ioi s).indicator (fun r ↦ A.indicator (fun _ ↦ 1) ω * H r ω) r := by
    convert hH.indicator (measurableSet_predictable_Ioi_prod hA) using 3 with r ω
    by_cases hr : s < r <;> by_cases hω : ω ∈ A <;> simp [hr, hω]
  have h := hB.integral_mul_of_ne_of_isItoIntegral hij hHA (hK.indicator_Ioi s) hIA
    (hJ.indicator_Ioi (hB.isFilteredPreBrownianReal j) s) t
  rw [← integral_indicator (ℱ.le s A hA), ← h]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ A <;> simp [hω, min_eq_left hst]

/-- **Conditional orthogonality against distinct coordinates.** For `i ≠ j`, Itô integrals `I`
against `B i` and `J` against `B j` of Brownian-integrable integrands and `s ≤ t`,
`E[(I t - I s) (J t - J s) | ℱ s] = 0` almost surely. -/
theorem condExp_sub_mul_sub_of_ne (hB : IsFilteredPreBrownianVector ℱ B P) (hij : i ≠ j)
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P (B i) H I) (hJ : IsItoIntegral ℱ P (B j) K J) (hst : s ≤ t) :
    P[fun ω ↦ (I t ω - I s ω) * (J t ω - J s ω) | ℱ s] =ᵐ[P] 0 := by
  have := hB.toIsPreBrownianVector.isProbabilityMeasure
  have hWi := hB.isFilteredPreBrownianReal i
  have hWj := hB.isFilteredPreBrownianReal j
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    (((hI.memLp hWi hH t).sub (hI.memLp hWi hH s)).integrable_mul
      ((hJ.memLp hWj hK t).sub (hJ.memLp hWj hK s)))
    (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_) aestronglyMeasurable_zero).symm
  simpa using (hB.setIntegral_sub_mul_sub_of_ne hij hH hK hI hJ hst hA).symm

/-- **The product of Itô integrals against distinct coordinates is a martingale.** For `i ≠ j` and
strongly adapted Itô integrals `I` against `B i` and `J` against `B j` of Brownian-integrable
integrands, `I J` is a martingale. Neither path continuity of `B` nor usual conditions on the
filtration are needed. -/
theorem martingale_mul_of_ne (hB : IsFilteredPreBrownianVector ℱ B P) (hij : i ≠ j)
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P (B i) H I) (hJ : IsItoIntegral ℱ P (B j) K J)
    (hIa : StronglyAdapted ℱ I) (hJa : StronglyAdapted ℱ J) :
    Martingale (fun t ω ↦ I t ω * J t ω) ℱ P := by
  have := hB.toIsPreBrownianVector.isProbabilityMeasure
  have hWi := hB.isFilteredPreBrownianReal i
  have hWj := hB.isFilteredPreBrownianReal j
  simpa using (hI.martingale hWi hH hIa).bilin_sub_of_condExp_bilin_sub_sub
    (hJ.martingale hWj hK hJa) (.mul ℝ ℝ) (hI.memLp hWi hH) (hJ.memLp hWj hK) (A := fun _ _ ↦ 0)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ integrable_zero _ _ _) fun s t hst ↦ by
      simp only [sub_self, ← Pi.zero_def, condExp_zero]
      exact hB.condExp_sub_mul_sub_of_ne hij hH hK hI hJ hst

/-- **The cross-isometry for increments, on a past event.** For Itô integrals `I` of `H` against
`B i` and `J` of `K` against `B j`, `s ≤ t` and an event `A` known at time `s`, the integral of
`(I t - I s) (J t - J s)` over `A` is `δ_ij` times the integral of `∫_(s,t] H K` over `A`. -/
theorem setIntegral_sub_mul_sub [DecidableEq ι] (hB : IsFilteredPreBrownianVector ℱ B P)
    (i j : ι) (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P (B i) H I) (hJ : IsItoIntegral ℱ P (B j) K J) (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (I t ω - I s ω) * (J t ω - J s ω) ∂P =
      if i = j then ∫ ω in A, ((∫ r, H r ω * K r ω ∂timeMeasure t) -
        ∫ r, H r ω * K r ω ∂timeMeasure s) ∂P else 0 := by
  split_ifs with hij
  · subst hij
    exact hI.setIntegral_sub_mul_sub hJ (hB.isFilteredPreBrownianReal i) hH hK hst hA
  · exact hB.setIntegral_sub_mul_sub_of_ne hij hH hK hI hJ hst hA

/-- **The conditional cross-isometry of Itô integrals.** For Itô integrals `I` of `H` against `B i`
and `J` of `K` against `B j` and `s ≤ t`,
`E[(I t - I s) (J t - J s) | ℱ s] = δ_ij E[∫_(s,t] H K | ℱ s]` almost surely. -/
theorem condExp_sub_mul_sub [DecidableEq ι] (hB : IsFilteredPreBrownianVector ℱ B P)
    (i j : ι) (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P (B i) H I) (hJ : IsItoIntegral ℱ P (B j) K J) (hst : s ≤ t) :
    P[fun ω ↦ (I t ω - I s ω) * (J t ω - J s ω) | ℱ s] =ᵐ[P]
      if i = j then P[fun ω ↦ (∫ r, H r ω * K r ω ∂timeMeasure t) -
        ∫ r, H r ω * K r ω ∂timeMeasure s | ℱ s] else 0 := by
  split_ifs with hij
  · subst hij
    exact hI.condExp_sub_mul_sub hJ (hB.isFilteredPreBrownianReal i) hH hK hst
  · exact hB.condExp_sub_mul_sub_of_ne hij hH hK hI hJ hst

/-- **The compensated product of Itô integrals.** For strongly adapted Itô integrals `I` of `H`
against `B i` and `J` of `K` against `B j`, the process `I J - δ_ij ∫_(0,·] H K` is a martingale.
Neither path continuity of `B` nor usual conditions on the filtration are needed. -/
theorem martingale_mul_sub [DecidableEq ι] (hB : IsFilteredPreBrownianVector ℱ B P)
    (i j : ι) (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P (B i) H I) (hJ : IsItoIntegral ℱ P (B j) K J)
    (hIa : StronglyAdapted ℱ I) (hJa : StronglyAdapted ℱ J) :
    Martingale (fun t ω ↦ I t ω * J t ω -
      if i = j then ∫ r, H r ω * K r ω ∂timeMeasure t else 0) ℱ P := by
  split_ifs with hij
  · subst hij
    exact hI.martingale_mul_sub hJ (hB.isFilteredPreBrownianReal i) hH hK hIa hJa
  · simpa only [sub_zero] using hB.martingale_mul_of_ne hij hH hK hI hJ hIa hJa

end Conditional

end TauCeti.Probability.IsFilteredPreBrownianVector
