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
For a finite open cover of a connected set, one can correct the integrals on overlaps
by bounded linear operators on the ambient Lᵖ space.

We use `MeasureTheory.Lp.vanishingOn` on the complement of each patch, so the pieces
already live in one space and can be added without transporting representatives.
-/

public section

open Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Split data of integral zero on a union into two pieces of integral zero by a
bounded linear operator. The construction transfers mass on the positive-measure overlap.
The first piece has integral zero even for input of nonzero integral. -/
theorem exists_integral_eq_zero_of_union [IsFiniteMeasure μ] {s t : Set α}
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
  rw [sub_apply, ← hI, map_sub, hC, sub_self]
  refine ⟨Submodule.sub_mem _ ?_ (vanishingOn_anti (compl_subset_compl.mpr
    inter_subset_left) hzero), rfl, fun hf ↦ ?_, fun hf ↦ ?_⟩
  · simpa only [compl_compl] using
      indicatorMultiplication_compl_mem_vanishingOn (𝕜 := ℝ) hs.compl f
  · rw [sub_sub_eq_add_sub, add_sub_right_comm]
    refine Submodule.add_mem _ ?_ (vanishingOn_anti (compl_subset_compl.mpr
      inter_subset_right) hzero)
    rw [mem_vanishingOn_iff]
    filter_upwards [mem_vanishingOn_iff.mp hf, hA, coeFn_sub f (A f)] with x hx ha he hxt
    rw [he, Pi.sub_apply, ha]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, sub_self]
    · rw [indicator_of_notMem hxs, sub_zero]
      exact hx (not_or.mpr ⟨hxs, hxt⟩)
  · rw [← hI, map_sub, map_sub, hC, sub_self, sub_zero, hI, hf]

variable [TopologicalSpace α] [OpensMeasurableSpace α] [μ.IsOpenPosMeasure]
  {ι : Type*} [Fintype ι] {Ω : Set α} {U : ι → Set α}

/-- **Mean-zero decomposition on a finite open cover.** On a connected set of finite
measure, data of integral zero split linearly and continuously into pieces of integral
zero, each supported almost everywhere on the corresponding member of the cover.
The exponent may be any `1 ≤ p ≤ ∞`. -/
theorem _root_.IsConnected.exists_sum_integral_eq_zero (hc : IsConnected Ω)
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
      rw [Measure.restrict_apply (hV.inter (ho i)).measurableSet,
        inter_eq_self_of_subset_left (inter_subset_left.trans (hsub.trans hU.subset))]
      exact (hV.inter (ho i)).measure_ne_zero μ hi
    obtain ⟨A, hA⟩ := exists_integral_eq_zero_of_union (E := E) (p := p)
      hV.measurableSet (ho i).measurableSet hpos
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

end MeasureTheory.Lp
