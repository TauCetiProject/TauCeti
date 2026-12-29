/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.MeasureTheory.Function.Lp.VanishingOn
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Topology.Connected.OverlapChain

/-!
# Splitting mean-zero functions over an open cover

Local right inverses of divergence with zero boundary data take inputs of integral zero.
Cutting the data into pieces subordinate to a cover need not preserve this condition.
For a finite open cover of a connected set of finite measure, bounded linear operators
on the ambient Lᵖ space correct the integrals on overlaps. We assume that every nonempty
open set has positive measure so that each overlap used for a correction has positive measure.

We use `MeasureTheory.Lp.vanishingOn` on the complement of each patch, so the pieces
already live in one space and can be added without transporting representatives.
`IsConnected.exists_sum_extendByZeroLpₗᵢ_of_integral_eq_zero` then restricts the pieces
to the patches and bounds the sum of their local norms.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer (2011), Lemma III.3.2. We use the overlap correction from the
  localization of Bogovskii's construction for a general finite open cover.
-/

public section

open Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If `s ∩ t` has nonzero measure, there is a bounded linear map `T` such that `T f`
vanishes almost everywhere off `s` and has integral zero for every `f`. If `f` vanishes
almost everywhere off `s ∪ t`, then `f - T f` vanishes almost everywhere off `t`.
If `f` has integral zero, so does `f - T f`. -/
theorem _root_.MeasurableSet.exists_mem_vanishingOn_compl_integral_eq_zero_of_measure_inter_ne_zero
    [IsFiniteMeasure μ] {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : μ (s ∩ t) ≠ 0) :
    ∃ T : Lp E p μ →L[ℝ] Lp E p μ, ∀ f,
      T f ∈ vanishingOn ℝ E p μ sᶜ ∧ (∫ x, T f x ∂μ) = 0 ∧
      (f ∈ vanishingOn ℝ E p μ (s ∪ t)ᶜ → f - T f ∈ vanishingOn ℝ E p μ tᶜ) ∧
      ((∫ x, f x ∂μ) = 0 → (∫ x, (f - T f) x ∂μ) = 0) := by
  let I : Lp E p μ →L[ℝ] E := univ.setIntegralLp (measure_lt_top μ _)
  have hI (f : Lp E p μ) : I f = ∫ x, f x ∂μ := by simp [I]
  let A : Lp E p μ →L[ℝ] Lp E p μ := indicatorMultiplication ℝ p hs
  let B : E →L[ℝ] Lp E p μ := indicatorConstLpL ℝ p (hs.inter ht) (measure_ne_top μ _)
  -- Spread the integral of the cut-off uniformly over the overlap.
  let C := B.comp ((μ.real (s ∩ t))⁻¹ • (I.comp A))
  have hC (f : Lp E p μ) : I (C f) = I (A f) := by
    rw [hI]
    simp only [C, B, ContinuousLinearMap.comp_apply, smul_apply,
      indicatorConstLpL_apply, integral_indicatorConstLp]
    exact smul_inv_smul₀ ((measureReal_ne_zero_iff (measure_ne_top μ _)).2 hst) _
  refine ⟨A - C, fun f ↦ ?_⟩
  have hzero : C f ∈ vanishingOn ℝ E p μ (s ∩ t)ᶜ := by
    simp only [C, B, ContinuousLinearMap.comp_apply, indicatorConstLpL_apply, mem_vanishingOn_iff]
    exact indicatorConstLp_coeFn_notMem
  have hA := indicatorMultiplication_ae (𝕜 := ℝ) hs f
  have hint : I (A f - C f) = 0 := by rw [map_sub, hC, sub_self]
  rw [sub_apply]
  refine ⟨Submodule.sub_mem _ ?_ (vanishingOn_anti (compl_subset_compl.mpr
    inter_subset_left) hzero), (hI _).symm.trans hint, fun hf ↦ ?_, fun hf ↦ ?_⟩
  · simpa only [compl_compl] using
      indicatorMultiplication_compl_mem_vanishingOn (𝕜 := ℝ) hs.compl f
  · rw [sub_sub_eq_add_sub, add_sub_right_comm]
    refine Submodule.add_mem _ ?_ (vanishingOn_anti (compl_subset_compl.mpr
      inter_subset_right) hzero)
    rw [mem_vanishingOn_iff]
    filter_upwards [mem_vanishingOn_iff.mp hf, hA, coeFn_sub f (A f)] with x hx ha he hxt
    rw [he, Pi.sub_apply, ha, sub_eq_zero]
    exact (indicator_apply_eq_self.mpr fun hxs ↦ hx (not_or.mpr ⟨hxs, hxt⟩)).symm
  · rw [← hI, map_sub, hint, sub_zero]
    exact (hI f).trans hf

variable [TopologicalSpace α] [OpensMeasurableSpace α] [μ.IsOpenPosMeasure]
  {ι : Type*} [Fintype ι] {Ω : Set α} {U : ι → Set α}

/-- **Mean-zero decomposition on a finite open cover.** On a connected set of finite
measure, data of integral zero split linearly and continuously into pieces of integral
zero, each supported almost everywhere on the corresponding member of the cover.
The measure must be positive on nonempty open sets. The exponent may be any `1 ≤ p ≤ ∞`. -/
theorem _root_.IsConnected.exists_sum_eq_of_integral_eq_zero (hc : IsConnected Ω)
    (hμ : μ Ω ≠ ∞) (ho : ∀ i, IsOpen (U i)) (hU : (⋃ i, U i) = Ω) :
    ∃ T : ι → Lp E p (μ.restrict Ω) →L[ℝ] Lp E p (μ.restrict Ω),
      ∀ f, (∫ x in Ω, f x ∂μ) = 0 → (∑ i, T i f) = f ∧
        ∀ i, T i f ∈ vanishingOn ℝ E p (μ.restrict Ω) (U i)ᶜ ∧
          (∫ x in Ω, T i f x ∂μ) = 0 := by
  classical
  let ν := μ.restrict Ω
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hμ
  let I : Lp E p ν →L[ℝ] E := univ.setIntegralLp (measure_lt_top ν _)
  let N (s : Set α) := vanishingOn ℝ E p ν sᶜ ⊓ LinearMap.ker I.toLinearMap
  have mem (s : Set α) (f : Lp E p ν) :
      f ∈ N s ↔ f ∈ vanishingOn ℝ E p ν sᶜ ∧ (∫ x, f x ∂ν) = 0 := by
    simp only [N, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, I,
      setIntegralLp_apply, setIntegral_univ]
  -- Keep all indices available, even if a patch has already been used.
  let P (s : Set α) := ∃ T : ι → Lp E p ν →L[ℝ] Lp E p ν,
    ∀ f ∈ N s, (∑ i, T i f) = f ∧ ∀ i, T i f ∈ N (U i)
  suffices P Ω by
    obtain ⟨T, hT⟩ := this
    refine ⟨T, fun f hf ↦ ?_⟩
    have hΩ : IsOpen Ω := hU ▸ isOpen_iUnion ho
    have hfΩ : f ∈ vanishingOn ℝ E p ν Ωᶜ := mem_vanishingOn_iff.mpr <|
      (ae_restrict_mem hΩ.measurableSet).mono fun _ hx hn ↦ (hn hx).elim
    obtain ⟨he, h⟩ := hT f ((mem Ω f).mpr ⟨hfΩ, hf⟩)
    exact ⟨he, fun i ↦ (mem _ _).mp (h i)⟩
  rw [← hU]
  apply IsConnected.induction_on_finite_iUnion (hU.symm ▸ hc) ho
  · intro i
    refine ⟨fun j ↦ if j = i then ContinuousLinearMap.id ℝ _ else 0, fun f hf ↦ ?_⟩
    constructor
    · simp [apply_ite (fun T : Lp E p ν →L[ℝ] Lp E p ν ↦ T f)]
    · intro j
      by_cases h : j = i <;> simp [h, hf]
  · rintro V hV hsub ⟨T, hT⟩ i hi
    have hpos : ν (V ∩ U i) ≠ 0 := by
      rw [Measure.restrict_eq_self μ (inter_subset_left.trans (hsub.trans hU.subset))]
      exact (hV.inter (ho i)).measure_ne_zero μ hi
    obtain ⟨A, hA⟩ :=
      hV.measurableSet.exists_mem_vanishingOn_compl_integral_eq_zero_of_measure_inter_ne_zero
        (E := E) (p := p) (ho i).measurableSet hpos
    refine ⟨fun j ↦ (T j).comp A + if j = i then ContinuousLinearMap.id ℝ _ - A else 0,
      fun f hf ↦ ?_⟩
    obtain ⟨ha, hb, hd, he⟩ := hA f
    obtain ⟨hs, ht⟩ := hT _ ((mem _ _).mpr ⟨ha, hb⟩)
    obtain ⟨hv, hz⟩ := (mem _ _).mp hf
    constructor
    · simp [add_apply, apply_ite (fun T : Lp E p ν →L[ℝ] Lp E p ν ↦ T f), sub_apply,
        Finset.sum_add_distrib, hs]
    · intro j
      refine (N _).add_mem (ht j) ?_
      split
      · subst j
        exact (mem _ _).mpr ⟨hd hv, he hz⟩
      · exact (N _).zero_mem

/-- Assume every nonempty open set has positive measure.
On a finite open cover of a connected set of finite measure, bounded linear maps
split mean-zero data into local Lᵖ functions of integral zero. Their zero extensions
sum to the original data, and the sum of their norms is bounded by a fixed multiple
of the original norm. -/
theorem _root_.IsConnected.exists_sum_extendByZeroLpₗᵢ_of_integral_eq_zero (hc : IsConnected Ω)
    (hμ : μ Ω ≠ ∞) (ho : ∀ i, IsOpen (U i)) (hU : (⋃ i, U i) = Ω) :
    ∃ C > (0 : ℝ), ∃ T : ∀ i, Lp E p (μ.restrict Ω) →L[ℝ] Lp E p (μ.restrict (U i)),
      ∀ f, (∫ x in Ω, f x ∂μ) = 0 →
        (∀ i, (∫ x in U i, T i f x ∂μ) = 0) ∧
        (∑ i, extendByZeroLpₗᵢ ℝ μ (ho i).nullMeasurableSet
          ((subset_iUnion U i).trans hU.subset) (T i f)) = f ∧
        (∑ i, ‖T i f‖) ≤ C * ‖f‖ := by
  have hsub (i) := (subset_iUnion U i).trans hU.subset
  obtain ⟨A, hA⟩ := hc.exists_sum_eq_of_integral_eq_zero (E := E) (p := p) hμ ho hU
  let T (i) := (restrictOfSubsetL (hsub i)).comp (A i)
  refine ⟨(∑ i, ‖T i‖) + 1, by positivity, T, fun f hf ↦ ?_⟩
  obtain ⟨hsum, hloc⟩ := hA f hf
  have he (i) : extendByZeroLpₗᵢ ℝ μ (ho i).nullMeasurableSet (hsub i) (T i f) = A i f := by
    simp only [T, ContinuousLinearMap.comp_apply]
    exact extendByZeroLpₗᵢ_restrictOfSubsetL_of_ae_compl_eq_zero ℝ _ _
      (mem_vanishingOn_iff.mp (hloc i).1)
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have h := setIntegral_extendByZeroLpₗᵢ ℝ (ho i).nullMeasurableSet (hsub i)
      (fun _ x ↦ x) (fun _ ↦ rfl) (T i f)
    rw [he] at h
    exact h.symm.trans (hloc i).2
  · exact (Finset.sum_congr rfl fun i _ ↦ he i).trans hsum
  · exact (Finset.sum_le_sum fun i _ ↦ (T i).le_opNorm f).trans (by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end MeasureTheory.Lp
