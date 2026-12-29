/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DirectedLandscape.AirySheet
public import TauCeti.Topology.MetricSpace.DirectedMetric.ForwardPair

/-!
# The directed landscape and its one-point law

The directed landscape is a random continuous function `ℒ(x, s; y, t)` on the pairs of space-time
points with `s < t`, characterised by three conditions (Dauvergne, Ortmann and Virág,
Definition 1.4):

* over a time interval of length `σ³` it has the law of an Airy sheet of scale `σ`;
* over time intervals with pairwise disjoint interiors it is independent;
* almost surely `ℒ(x, r; y, t) = max_z (ℒ(x, r; z, s) + ℒ(z, s; y, t))` for all `r < s < t`.

This file states the conditions as a property of a random continuous cost on forward pairs; the
existence and uniqueness of the directed landscape are theorems of Dauvergne, Ortmann and Virág and
are not proved here.

The one-point law of the Airy sheet gives that of the directed landscape: `ℒ(x, s; y, t)` has the
law of `(t - s)^{1/3} T - (y - x)² / (t - s)`, with `T` of GUE Tracy–Widom law. By the third
condition the landscape almost surely satisfies the reverse triangle inequality, so its extension to
all pairs of space-time points is a random directed metric of negative sign.

## Main definitions

* `TauCeti.costSlice`: the continuous function `(x, y) ↦ e(x, s; y, t)` for fixed times `s < t`.
* `TauCeti.IsDirectedLandscape`: the defining property of a directed landscape.

## Main results

* `TauCeti.IsDirectedLandscape.exists_hasLaw_costSlice_of_lt`: between any two times `s < t` the
  directed landscape has the law of an Airy sheet of scale `(t - s)^{1/3}`.
* `TauCeti.IsDirectedLandscape.hasLaw`, `TauCeti.IsDirectedLandscape.measure_le`: the one-point law.
* `TauCeti.IsDirectedLandscape.hasLaw_skew`: the one-point law of the skew transformation, which
  fixes the sign of its parabolic correction.
* `TauCeti.IsDirectedLandscape.ae_isNegativeDirectedMetric`: almost surely the directed landscape
  extends to a directed metric of negative sign.
* `TauCeti.IsDirectedLandscape.kpzRescale`: the `1:2:3` rescalings of a directed landscape are
  directed landscapes.

## References

* D. Dauvergne, J. Ortmann and B. Virág, *The directed landscape*, Acta Math. 229 (2022), 201–285,
  arXiv:1812.00309v7, Definition 1.4, Definition 10.1 and Lemma 10.2.
* S. Das, D. Dauvergne and B. Virág, *Upper tail large deviations of the directed landscape*,
  equation (1.1) and Definition 3.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TauCeti

/-! ### Time slices -/

section TimeSlice

variable {s t s' t' : ℝ}

/-- The slice `(x, y) ↦ e(x, s; y, t)` of a continuous cost between two times `s < t`. -/
def costSlice (h : s < t) (e : C(ForwardPair ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  e.comp ⟨fun p ↦ ⟨((p.1, s), (p.2, t)), h⟩, by fun_prop⟩

@[simp]
theorem costSlice_apply (h : s < t) (e : C(ForwardPair ℝ, ℝ)) (p : ℝ × ℝ) :
    costSlice h e p = e ⟨((p.1, s), (p.2, t)), h⟩ := (rfl)

/-- Slices are continuous in the cost, for the compact-open topology. In particular, the slices of
a random cost are random. -/
@[fun_prop]
theorem continuous_costSlice (h : s < t) : Continuous (costSlice h) :=
  ContinuousMap.continuous_precomp _

/-- The slices of the `1:2:3` rescaling by `q` are slices of the cost, scaled by `q`. -/
theorem costSlice_kpzRescale {q : ℝ} (hq : 0 < q) (h : s < t) (h' : s' < t')
    (hs : s' = q⁻¹ ^ 3 * s) (ht : t' = q⁻¹ ^ 3 * t) (e : C(ForwardPair ℝ, ℝ)) :
    costSlice h (kpzRescale hq e) = scaleSheet q (costSlice h' e) := by
  subst hs ht
  ext p
  simp [div_eq_inv_mul]

end TimeSlice

/-! ### The directed landscape -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Ω → C(ForwardPair ℝ, ℝ)}

/-- A directed landscape: a random continuous function `ℒ(x, s; y, t)` on the pairs of space-time
points with `s < t`, whose slices between two times are Airy sheets of scale the cube root of the
elapsed time, are independent over disjoint open time intervals, and almost surely compose by
`ℒ(x, r; y, t) = max_z (ℒ(x, r; z, s) + ℒ(z, s; y, t))`. -/
structure IsDirectedLandscape (P : Measure Ω) (L : Ω → C(ForwardPair ℝ, ℝ)) : Prop where
  /-- The landscape is a random variable for the Borel structure of the compact-open topology. -/
  measurable : Measurable L
  /-- Between the times `t` and `t + σ³` the landscape has the law of an Airy sheet of scale `σ`. -/
  exists_hasLaw_costSlice (t : ℝ) {σ : ℝ} (hσ : 0 < σ) : ∃ μ, IsAirySheetLaw μ ∧
    HasLaw (fun ω ↦ costSlice (lt_add_of_pos_right t (pow_pos hσ 3)) (L ω)) (μ.map (scaleSheet σ)) P
  /-- Over time intervals with pairwise disjoint interiors the landscape is independent. -/
  iIndepFun_costSlice {n : ℕ} (s t : Fin n → ℝ) (hst : ∀ i, s i < t i)
    (hd : Pairwise (Disjoint on fun i ↦ Ioo (s i) (t i))) :
    iIndepFun (fun i ω ↦ costSlice (hst i) (L ω)) P
  /-- Almost surely the landscape satisfies the metric composition law. -/
  ae_isGreatest : ∀ᵐ ω ∂P, ∀ (r s t : ℝ) (hrs : r < s) (hst : s < t) (x y : ℝ),
    IsGreatest (range fun z ↦ costSlice hrs (L ω) (x, z) + costSlice hst (L ω) (z, y))
      (costSlice (hrs.trans hst) (L ω) (x, y))

namespace IsDirectedLandscape

/-- A directed landscape lives on a probability space. -/
theorem isProbabilityMeasure (hL : IsDirectedLandscape P L) : IsProbabilityMeasure P :=
  (hL.iIndepFun_costSlice (n := 0) finZeroElim finZeroElim finZeroElim
    Subsingleton.pairwise).isProbabilityMeasure

/-- Between any two times `s < t` the directed landscape has the law of an Airy sheet of scale
`(t - s)^{1/3}`. -/
theorem exists_hasLaw_costSlice_of_lt (hL : IsDirectedLandscape P L) {s t : ℝ} (hst : s < t) :
    ∃ μ, IsAirySheetLaw μ ∧
      HasLaw (fun ω ↦ costSlice hst (L ω)) (μ.map (scaleSheet ((t - s) ^ (1 / 3 : ℝ)))) P := by
  have h : ((t - s) ^ (1 / 3 : ℝ)) ^ 3 = t - s := by
    simpa using Real.rpow_inv_natCast_pow (sub_pos.2 hst).le three_ne_zero
  simpa only [h, add_sub_cancel] using
    hL.exists_hasLaw_costSlice s (Real.rpow_pos_of_pos (sub_pos.2 hst) (1 / 3))

/-- Slice independence extends from the finite families in the definition to arbitrary
families of time intervals with pairwise disjoint interiors. -/
theorem iIndepFun_costSlice_of_pairwise {ι : Type*} {s t : ι → ℝ}
    (hL : IsDirectedLandscape P L)
    (hst : ∀ i, s i < t i) (hd : Pairwise (Disjoint on fun i ↦ Ioo (s i) (t i))) :
    iIndepFun (fun i ω ↦ costSlice (hst i) (L ω)) P := by
  refine iIndepFun_iff_finset.mpr fun u ↦ ?_
  let e := (Fintype.equivFin ↥u).symm
  have he : Injective (fun j ↦ (e j : ι)) := Subtype.val_injective.comp e.injective
  exact iIndepFun.of_precomp e.surjective
    (hL.iIndepFun_costSlice (fun j ↦ s (e j)) (fun j ↦ t (e j)) (fun j ↦ hst (e j))
      fun _ _ hij ↦ hd (he.ne hij))

/-- Over a time interval of length one the directed landscape has an Airy sheet law. -/
theorem isAirySheetLaw_map_costSlice (hL : IsDirectedLandscape P L) (t : ℝ) :
    IsAirySheetLaw (P.map fun ω ↦ costSlice (lt_add_one t) (L ω)) := by
  obtain ⟨μ, hμ, hP⟩ := hL.exists_hasLaw_costSlice_of_lt (lt_add_one t)
  simp only [add_sub_cancel_left, Real.one_rpow, scaleSheet_one, Measure.map_id] at hP
  rwa [hP.map_eq]

/-- **The one-point law of the directed landscape.** For `s < t`, the value `ℒ(x, s; y, t)` has the
law of `(t - s)^{1/3} T - (y - x)² / (t - s)`, with `T` of GUE Tracy–Widom law. -/
theorem hasLaw (hL : IsDirectedLandscape P L) (x y : ℝ) {s t : ℝ} (hst : s < t) :
    HasLaw (fun ω ↦ L ω ⟨((x, s), (y, t)), hst⟩)
      (tracyWidomTwoMeasure.map fun T ↦ (t - s) ^ (1 / 3 : ℝ) * T - (y - x) ^ 2 / (t - s)) P := by
  obtain ⟨μ, hμ, hP⟩ := hL.exists_hasLaw_costSlice_of_lt hst
  have hscale := hasLaw_map (P := μ)
    (continuous_scaleSheet ((t - s) ^ (1 / 3 : ℝ))).measurable.aemeasurable
  have hcube : ((t - s) ^ (1 / 3 : ℝ)) ^ 3 = t - s := by
    simpa using Real.rpow_inv_natCast_pow (sub_pos.2 hst).le three_ne_zero
  simpa only [hcube, costSlice_apply] using
    hscale.comp_of_hasLaw_comp (ContinuousMap.measurable_eval (x, y)).aemeasurable hP
      (hμ.hasLaw_scaleSheet _ x y)

/-- **The one-point distribution function of the directed landscape**: for `s < t`,
`P(ℒ(x, s; y, t) ≤ a) = F₂((a + (y - x)² / (t - s)) / (t - s)^{1/3})`. -/
theorem measure_le (hL : IsDirectedLandscape P L) (x y : ℝ) {s t : ℝ} (hst : s < t) (a : ℝ) :
    P {ω | L ω ⟨((x, s), (y, t)), hst⟩ ≤ a} =
      ENNReal.ofReal (tracyWidomTwo ((a + (y - x) ^ 2 / (t - s)) / (t - s) ^ (1 / 3 : ℝ))) := by
  have hpos : 0 < (t - s) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (sub_pos.2 hst) _
  rw [(hL.hasLaw x y hst).measure_eq (p := (· ≤ a)) measurableSet_Iic, Iic_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic, ← cdf_tracyWidomTwoMeasure, ofReal_cdf]
  congr 1 with T
  simp only [mem_preimage, mem_Iic, le_div_iff₀' hpos, sub_le_iff_le_add]

/-- **The one-point law of the skew transformation.** For `s < t` and a slope `c`, the value of the
directed landscape along the skewed pair of points `(x + c s, s)` and `(y + c t, t)`, corrected by
the difference `((y - x + c (t - s))² - (y - x)²) / (t - s)` of the parabolas, has the law of
`ℒ(x, s; y, t)`. -/
theorem hasLaw_skew (hL : IsDirectedLandscape P L) (c x y : ℝ) {s t : ℝ} (hst : s < t) :
    HasLaw (fun ω ↦ L ω ⟨((x + c * s, s), (y + c * t, t)), hst⟩ +
        ((y - x + c * (t - s)) ^ 2 - (y - x) ^ 2) / (t - s))
      (tracyWidomTwoMeasure.map fun T ↦ (t - s) ^ (1 / 3 : ℝ) * T - (y - x) ^ 2 / (t - s)) P := by
  refine .fun_comp (Y := (· + ((y - x + c * (t - s)) ^ 2 - (y - x) ^ 2) / (t - s)))
    ⟨by fun_prop, ?_⟩ (hL.hasLaw (x + c * s) (y + c * t) hst)
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1 with T
  simp only [comp_apply]
  ring

/-- Almost surely the directed landscape satisfies the reverse triangle inequality. -/
theorem ae_add_le (hL : IsDirectedLandscape P L) :
    ∀ᵐ ω ∂P, ∀ (p q r : ℝ × ℝ) (hpq : p.2 < q.2) (hqr : q.2 < r.2),
      L ω ⟨(p, q), hpq⟩ + L ω ⟨(q, r), hqr⟩ ≤ L ω ⟨(p, r), hpq.trans hqr⟩ := by
  filter_upwards [hL.ae_isGreatest] with ω hω p q r hpq hqr
  exact (hω p.2 q.2 r.2 hpq hqr p.1 r.1).2 (mem_range_self q.1)

/-- **The directed landscape as a random metric.** Almost surely, the extension of the directed
landscape by `0` on the diagonal and `⊥` on the other pairs whose time does not increase is a
directed metric of negative sign. -/
theorem ae_isNegativeDirectedMetric (hL : IsDirectedLandscape P L) :
    ∀ᵐ ω ∂P, IsNegativeDirectedMetric (forwardExtension (L ω)) :=
  hL.ae_add_le.mono fun _ h ↦ isNegativeDirectedMetric_forwardExtension_iff.2 h

/-- **The `1:2:3` rescalings of a directed landscape are directed landscapes**: for `q > 0`, the
random function `q ℒ(q⁻² x, q⁻³ s; q⁻² y, q⁻³ t)` satisfies the defining conditions as well. -/
protected theorem kpzRescale (hL : IsDirectedLandscape P L) {q : ℝ} (hq : 0 < q) :
    IsDirectedLandscape P fun ω ↦ kpzRescale hq (L ω) := by
  have hb : 0 < q⁻¹ ^ 3 := by positivity
  have hlt {s t : ℝ} (h : s < t) : q⁻¹ ^ 3 * s < q⁻¹ ^ 3 * t := mul_lt_mul_of_pos_left h hb
  have hσ (σ : ℝ) : Measurable (scaleSheet σ) := (continuous_scaleSheet σ).measurable
  have hslice {s t : ℝ} (h : s < t) (e : C(ForwardPair ℝ, ℝ)) :
      costSlice h (kpzRescale hq e) = scaleSheet q (costSlice (hlt h) e) :=
    costSlice_kpzRescale hq h (hlt h) rfl rfl e
  refine ⟨(continuous_kpzRescale hq).measurable.comp hL.measurable, fun t σ hσ0 ↦ ?_,
    fun s t hst hd ↦ ?_, ?_⟩
  · obtain ⟨μ, hμ, hP⟩ := hL.exists_hasLaw_costSlice (q⁻¹ ^ 3 * t) (mul_pos (inv_pos.2 hq) hσ0)
    refine ⟨μ, hμ, ?_⟩
    -- The slice of the rescaling is the scaling of a slice, and scales multiply.
    have hσq : scaleSheet σ = scaleSheet q ∘ scaleSheet (q⁻¹ * σ) := by
      ext S : 1
      simp [hq.ne']
    rw [hσq, ← Measure.map_map (hσ _) (hσ _)]
    refine ((hasLaw_map (hσ q).aemeasurable).comp hP).congr (ae_of_all _ fun ω ↦ ?_)
    exact costSlice_kpzRescale hq _ _ rfl (by ring) _
  · simp only [hslice]
    refine (hL.iIndepFun_costSlice _ _ (fun i ↦ hlt (hst i)) fun i j hij ↦ ?_).comp
      (fun _ ↦ scaleSheet q) fun _ ↦ hσ q
    have h := (hd hij).preimage (q ^ 3 * ·)
    rw [preimage_const_mul_Ioo₀ _ _ (pow_pos hq 3), preimage_const_mul_Ioo₀ _ _ (pow_pos hq 3)] at h
    simpa only [onFun, div_eq_inv_mul, inv_pow] using h
  · filter_upwards [hL.ae_isGreatest] with ω hω r s t hrs hst x y
    simp only [hslice, scaleSheet_apply, ← mul_add]
    obtain ⟨⟨z, hz⟩, hub⟩ := hω _ _ _ (hlt hrs) (hlt hst) (x / q ^ 2) (y / q ^ 2)
    refine ⟨⟨q ^ 2 * z, ?_⟩, forall_mem_range.2 fun z ↦
      mul_le_mul_of_nonneg_left (hub (mem_range_self (z / q ^ 2))) hq.le⟩
    simpa only [mul_div_cancel_left₀ z (pow_ne_zero 2 hq.ne')] using congrArg (q * ·) hz

end IsDirectedLandscape

end TauCeti
