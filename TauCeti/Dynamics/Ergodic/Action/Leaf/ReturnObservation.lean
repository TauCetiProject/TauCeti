/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.StableGrid
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Future
import TauCeti.Algebra.Order.Floor.Ring

/-!
# Observing a recurrent box at the return-time scale

Record the return depth together with a finite grid at that depth.
Outside the box all coordinates are zero. The observation has finite
entropy and all future observations are stable on a leaf neighborhood.
Its precision at a visit increases with the time to the next visit.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

variable {X V ι : Type*} [MeasurableSpace X] [Group V] [TopologicalSpace V]
  [MulAction V X] {μ : Measure X} (A : ExpandingAction μ V)
  {a : ℝ} {B : Set X} {q : ℕ} [Finite ι] {f : ι → X → ℝ}

private theorem stableCoordinateOn_indicator {g : X → ℝ} (h : StableCoordinateOn A a B g) :
    StableCoordinateOn A a B (B.indicator g) := by
  rw [stableCoordinateOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with v hv
  intro j x hx hy
  simpa only [indicator_of_mem hx, indicator_of_mem hy] using hv j x hx hy

/-- The return label construction at a variable mesh. -/
theorem exists_return_observation [IsProbabilityMeasure μ]
    (hq : 1 < q) (ha : 0 < a) (ha1 : a < 1)
    (hB : MeasurableSet B)
    (hstay : ∀ᵐ x ∂μ, ∀ᶠ v : V in 𝓝 1, ∀ j : ℕ,
      A.T.symm^[j] (v • x) ∈ B ↔ A.T.symm^[j] x ∈ B)
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i x, f i x ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ i, StableCoordinateOn A a B (f i)) :
    ∃ p : X → MeshLabel q ι, Measurable p ∧
      TauCeti.countablePartitionEntropy μ p ≠ ∞ ∧
      (∀ x y, p y = p x → (y ∈ B ↔ x ∈ B) ∧
        (x ∈ B → ∀ i, |f i y - f i x| < ((q : ℝ) ^ returnDepth A.T.symm B x)⁻¹)) ∧
      ∀ᵐ x ∂μ, leafSet V (futureLabel A.T.symm p) x ∈ 𝓝 1 := by
  let d := returnDepth A.T.symm B
  have hd := A.T.symm.measurable.returnDepth hB
  have hfin := A.preserving_symm.lintegral_returnDepth_ne_top hB
  let g (i : ι) := B.indicator (f i)
  have hgm (i : ι) : Measurable (g i) := (hm i).indicator hB
  have hg (i : ι) (x : X) : g i x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : x ∈ B
    · simpa [g, h] using hf i x
    · simp [g, h]
  choose t ht hts using fun i ↦
    exists_stable_floor_shift A hq ha ha1 (hgm i) (hg i)
      (stableCoordinateOn_indicator A (hreg i)) hd hfin
  have hg' (i : ι) (x : X) : g i x ≤ 1 := (hg i x).2
  have ht' (i : ι) : t i < 1 := (ht i).2
  refine ⟨meshLabel hq hg' ht' d, measurable_meshLabel hq hg' ht' d hgm hd,
    countablePartitionEntropy_meshLabel_ne_top hq hg' ht' d hgm hd hfin, ?_, ?_⟩
  · intro x y he
    obtain ⟨hdxy, heq⟩ := (meshLabel_eq_iff hq hg' ht' d).mp he
    unfold d at hdxy
    have hxy : y ∈ B ↔ x ∈ B := by
      rw [← returnDepth_pos_iff (T := A.T.symm), ← returnDepth_pos_iff (T := A.T.symm), hdxy]
    refine ⟨hxy, fun hx i ↦ ?_⟩
    have h := TauCeti.abs_sub_lt_one_div_of_natFloor_mul_eq (by positivity)
      (add_nonneg (hg i y).1 (ht i).1.le) (add_nonneg (hg i x).1 (ht i).1.le) (heq i)
    simpa only [add_sub_add_right_eq_sub, one_div, g, indicator_of_mem hx,
      indicator_of_mem (hxy.mpr hx)] using h
  · filter_upwards [hstay, ae_all_iff.mpr hts] with x hx htx
    change ∀ᶠ v : V in 𝓝 1, v ∈ leafSet V (futureLabel A.T.symm (meshLabel hq hg' ht' d)) x
    filter_upwards [hx, eventually_all.mpr htx] with v hv htv
    apply mem_leafSet.mpr
    funext n
    rw [futureLabel_apply, futureLabel_apply]
    apply (meshLabel_eq_iff hq hg' ht' d).mpr
    constructor
    · apply returnDepth_eq_of_iff
      intro j
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      exact hv _
    · intro i
      by_cases h : A.T.symm^[n + 1] x ∈ B
      · exact htv i _ h ((hv _).mpr h)
      · simp only [g, indicator_of_notMem h, indicator_of_notMem (mt (hv _).mp h)]

end TauCeti
