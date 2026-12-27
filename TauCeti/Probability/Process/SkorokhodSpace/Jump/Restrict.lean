/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
public import TauCeti.Probability.Process.SkorokhodSpace.Jump.PointMeasure
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.LeftRightLim

/-!
# Restricting the jump point measure of a càdlàg path

Let `x` be a càdlàg path with values in a topological group `E`, with jumps `Δx_s = x s - x (s-)`. A
path whose jumps are those jumps of `x` for which `(s, Δx_s)` lies in a set `S`, and which has no
other jump, has as jump point measure that of `x` restricted to `S`
(`TauCeti.Cadlag.jumpPointMeasure_eq_restrict`). Stopping `x` at a time `t` keeps the jumps up to
time `t`, and shifting `x` by `t` keeps the jumps after `t`, moved to the left by `t`.

If `E` is a normed group and `U ⊆ E` stays at a positive distance from `0`, then `x` has finitely
many jumps in `U` up to any time, so every function is integrable against the jump point measure
over `(0,t] × U`. When `E` is a real Banach space, the integral `∫_{(0,t] × U} r` is therefore the
sum `∑_{0 < s ≤ t, Δx_s ∈ U} Δx_s`, and as a function of `t` it is a càdlàg path whose jumps are
exactly the jumps of `x` in `U`. Subtracting it from `x` leaves the jumps off `U`.

## Main results

* `TauCeti.Cadlag.jumpPointMeasure_eq_restrict`: paths carrying a part of the jumps.
* `TauCeti.Cadlag.jumpPointMeasure_stop`, `TauCeti.Cadlag.jumpPointMeasure_shift`: the jumps of
  the stopped and of the shifted path.
* `TauCeti.Cadlag.integrableOn_jumpPointMeasure`: up to a fixed time, every function is integrable
  over the jumps in a set at positive distance from `0`.
* `TauCeti.Cadlag.setIntegral_jumpPointMeasure_sub_leftLim`: the jumps of an integral of a function
  of the jumps.
* `TauCeti.Cadlag.stronglyMeasurable_setIntegral_jumpPointMeasure`: such an integral is a measurable
  function of the path.

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Springer, 2003, Chapter II, §1.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*} [MeasurableSpace E]

section Topological

variable [TopologicalSpace E]

section AddGroup

variable [AddGroup E]

/-- If the jumps of `y` are the jumps `Δx_s` of `x` with `(s, Δx_s) ∈ S`, then the jump point
measure of `y` is that of `x` restricted to `S`. -/
theorem jumpPointMeasure_eq_restrict {x y : Cadlag E} {S : Set (ℝ≥0 × E)} (hS : MeasurableSet S)
    (hmem : ∀ s, (s, x s - leftLim x s) ∈ S → y s - leftLim y s = x s - leftLim x s)
    (hnotMem : ∀ s, (s, x s - leftLim x s) ∉ S → y s - leftLim y s = 0) :
    y.jumpPointMeasure = x.jumpPointMeasure.restrict S := by
  ext A hA
  rw [Measure.restrict_apply hA, jumpPointMeasure_apply _ hA,
    jumpPointMeasure_apply _ (hA.inter hS)]
  congr 2
  ext s
  simp only [mem_ofPred_eq, mem_inter_iff, ne_comm (a := leftLim _ s), ← sub_ne_zero (a := x s),
    ← sub_ne_zero (a := y s)]
  by_cases h : (s, x s - leftLim x s) ∈ S
  · rw [hmem s h]
    tauto
  · simp [hnotMem s h, h]

/-- The jump point measure depends only on the jumps of the path. -/
theorem jumpPointMeasure_congr {x y : Cadlag E}
    (h : ∀ s, y s - leftLim y s = x s - leftLim x s) :
    y.jumpPointMeasure = x.jumpPointMeasure := by
  rw [jumpPointMeasure_eq_restrict .univ (fun s _ ↦ h s) fun _ hs ↦ (hs (mem_univ _)).elim,
    Measure.restrict_univ]

/-- Subtracting a constant from a path does not change its jumps. -/
theorem jumpPointMeasure_of_forall_eq_sub_const [T2Space E] [ContinuousSub E] {x y : Cadlag E}
    {c : E} (h : ∀ s, y s = x s - c) : y.jumpPointMeasure = x.jumpPointMeasure := by
  refine jumpPointMeasure_congr fun s ↦ ?_
  have hy : ⇑y = fun s ↦ x s - c := funext h
  rw [hy, x.isCadlag.leftLim_continuous_comp₂ (g := fun _ ↦ c) .const (φ := (· - ·)) (by fun_prop),
    (continuous_const.continuousWithinAt (s := Iic s)).leftLim_eq, sub_sub_sub_cancel_right]

/-- The jumps of the path stopped at time `t` are the jumps up to time `t`. -/
@[simp] theorem jumpPointMeasure_stop [T2Space E] (t : ℝ≥0) (x : Cadlag E) :
    (stop t x).jumpPointMeasure = x.jumpPointMeasure.restrict (Iic t ×ˢ univ) := by
  refine jumpPointMeasure_eq_restrict (measurableSet_Iic.prod .univ) (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have hst : s ≤ t := (mem_prod.1 hs).1
    rw [leftLim_congr (g := x) fun u (hu : u ≤ s) ↦ by simp [hu.trans hst], stop_apply,
      min_eq_left hst]
  · -- After time `t` the stopped path is constant.
    have hts : t < s := not_le.1 fun h ↦ hs ⟨h, mem_univ _⟩
    refine sub_eq_zero.2 (ContinuousAt.continuousWithinAt ?_).leftLim_eq.symm
    refine (continuousAt_const (y := x t)).congr ?_
    filter_upwards [Ioi_mem_nhds hts] with u (hu : t < u)
    simp [hu.le]

end AddGroup

/-- The jumps of the path shifted by `t` are the jumps after time `t`, moved to the left by `t`. -/
@[simp] theorem jumpPointMeasure_shift [T2Space E] [Sub E] (t : ℝ≥0) (x : Cadlag E) :
    (shift t x).jumpPointMeasure =
      (x.jumpPointMeasure.restrict (Ioi t ×ˢ univ)).map (Prod.map (· - t) id) := by
  have hσ : Measurable (Prod.map (· - t) id : ℝ≥0 × E → ℝ≥0 × E) :=
    (by fun_prop : Measurable fun u : ℝ≥0 ↦ u - t).prodMap measurable_id
  ext A hA
  rw [Measure.map_apply hσ hA, Measure.restrict_apply (hσ hA), jumpPointMeasure_apply _ hA,
    jumpPointMeasure_apply _ ((hσ hA).inter (measurableSet_Ioi.prod .univ)),
    ← (add_right_injective t).encard_image]
  congr 2
  ext s
  simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_preimage, Prod.map_apply, id_eq, mem_prod,
    mem_Ioi, mem_univ, and_true]
  constructor
  · rintro ⟨u, ⟨hu, huA⟩, rfl⟩
    -- A path has no jump at time `0`.
    have hu0 : 0 < u := pos_iff_ne_zero.2 fun h ↦ hu (h ▸ leftLim_eq_of_isBot isBot_zero)
    rw [leftLim_shift t x hu0, shift_apply] at hu huA
    exact ⟨hu, by simpa using huA, by simpa using hu0⟩
  · rintro ⟨hs, hsA, hts⟩
    refine ⟨s - t, ?_, add_tsub_cancel_of_le hts.le⟩
    rw [leftLim_shift t x (tsub_pos_of_lt hts), shift_apply, add_tsub_cancel_of_le hts.le]
    exact ⟨hs, hsA⟩

section Integral

variable [T2Space E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}

/-- The integral of a function `f` of the jump against the jump point measure of the shifted path
`shift a x` over `(0, t] × U` is the integral against that of `x` over `(a, a + t] × U`. -/
theorem setIntegral_jumpPointMeasure_shift [Sub E] (x : Cadlag E) (hU : MeasurableSet U)
    (hf : StronglyMeasurable f) (a t : ℝ≥0) :
    ∫ p in Ioc 0 t ×ˢ U, f p.2 ∂(shift a x).jumpPointMeasure =
      ∫ p in Ioc a (a + t) ×ˢ U, f p.2 ∂x.jumpPointMeasure := by
  have hσ : Measurable (Prod.map (· - a) id : ℝ≥0 × E → ℝ≥0 × E) :=
    (by fun_prop : Measurable fun u : ℝ≥0 ↦ u - a).prodMap measurable_id
  have hS : MeasurableSet (Ioc 0 t ×ˢ U) := measurableSet_Ioc.prod hU
  have hpre : Prod.map (· - a) id ⁻¹' (Ioc 0 t ×ˢ U) ∩ Ioi a ×ˢ univ = Ioc a (a + t) ×ˢ U := by
    ext ⟨u, r⟩
    simp only [mem_inter_iff, mem_preimage, Prod.map_apply, mem_prod, mem_Ioc, mem_Ioi, mem_univ,
      and_true, id_eq, tsub_pos_iff_lt, tsub_le_iff_left]
    tauto
  rw [jumpPointMeasure_shift, setIntegral_map hS
    (f := fun p ↦ f p.2) (hf.comp_measurable measurable_snd).aestronglyMeasurable hσ.aemeasurable,
    Measure.restrict_restrict (hσ hS), hpre]
  simp only [Prod.map_snd, id_eq]

/-- Integrals over `(a, b] × U` against the jump point measures of a path and of the path stopped at
a time `c ≥ b` agree. -/
theorem setIntegral_jumpPointMeasure_stop [AddGroup E] (x : Cadlag E) (hU : MeasurableSet U)
    (g : ℝ≥0 × E → F) (a : ℝ≥0) {b c : ℝ≥0} (hbc : b ≤ c) :
    ∫ p in Ioc a b ×ˢ U, g p ∂(stop c x).jumpPointMeasure =
      ∫ p in Ioc a b ×ˢ U, g p ∂x.jumpPointMeasure := by
  rw [jumpPointMeasure_stop, Measure.restrict_restrict (measurableSet_Ioc.prod hU),
    inter_eq_left.2 (prod_mono (Ioc_subset_Iic_self.trans (Iic_subset_Iic.2 hbc))
      (subset_univ U))]

end Integral

section Slice

variable [AddGroup E] {U : Set E}

/-- On the slice at time `s` over a set `U` that does not contain `0`, the jump point measure is the
Dirac mass at `(s, Δx_s)` if `Δx_s ∈ U`, and vanishes otherwise. -/
theorem jumpPointMeasure_restrict_singleton_prod (x : Cadlag E) (hU : MeasurableSet U)
    (h0 : (0 : E) ∉ U) (s : ℝ≥0) [Decidable (x s - leftLim x s ∈ U)] :
    x.jumpPointMeasure.restrict ({s} ×ˢ U) =
      if x s - leftLim x s ∈ U then Measure.dirac (s, x s - leftLim x s) else 0 := by
  classical
  have hS : MeasurableSet ({s} ×ˢ U : Set (ℝ≥0 × E)) := (measurableSet_singleton s).prod hU
  ext A hA
  rw [Measure.restrict_apply hA, jumpPointMeasure_apply _ (hA.inter hS)]
  split_ifs with h
  · have hne : leftLim x s ≠ x s := fun h' ↦ h0 (by rwa [h', sub_self] at h)
    rw [Measure.dirac_apply' _ hA]
    by_cases hsA : (s, x s - leftLim x s) ∈ A
    · rw [indicator_of_mem hsA, Pi.one_apply, show {u | leftLim x u ≠ x u ∧
          (u, x u - leftLim x u) ∈ A ∩ {s} ×ˢ U} = {s} from ?_, encard_singleton,
        ENat.toENNReal_one]
      exact eq_singleton_iff_unique_mem.2 ⟨⟨hne, hsA, rfl, h⟩, fun u hu ↦ hu.2.2.1⟩
    · rw [indicator_of_notMem hsA, ENat.toENNReal_eq_zero, encard_eq_zero]
      refine eq_empty_iff_forall_notMem.2 fun u hu ↦ hsA ?_
      obtain rfl : u = s := hu.2.2.1
      exact hu.2.1
  · rw [FunLike.coe_zero, Pi.zero_apply, ENat.toENNReal_eq_zero, encard_eq_zero]
    refine eq_empty_iff_forall_notMem.2 fun u hu ↦ h ?_
    obtain rfl : u = s := hu.2.2.1
    exact hu.2.2.2

/-- Let `U` be a measurable set not containing `0`, and `g` a function with values in a real Banach
space, integrable against the jump point measure of `x` over `(0, s] × U`. The jump at time `s` of
`t ↦ ∫_{(0,t] × U} g` is `g (s, Δx_s)` if `Δx_s ∈ U`, and `0` otherwise. -/
theorem setIntegral_jumpPointMeasure_sub_leftLim [MeasurableSingletonClass E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (x : Cadlag E)
    (hU : MeasurableSet U) (h0 : (0 : E) ∉ U) {g : ℝ≥0 × E → F} {s : ℝ≥0}
    (hg : IntegrableOn g (Ioc 0 s ×ˢ U) x.jumpPointMeasure) :
    ∫ p in Ioc 0 s ×ˢ U, g p ∂x.jumpPointMeasure -
        leftLim (fun t ↦ ∫ p in Ioc 0 t ×ˢ U, g p ∂x.jumpPointMeasure) s =
      U.indicator (fun r ↦ g (s, r)) (x s - leftLim x s) := by
  classical
  rcases eq_zero_or_pos s with rfl | hs
  · simp only [leftLim_eq_of_isBot isBot_zero, sub_self, indicator_of_notMem h0]
  · rw [setIntegral_Ioc_prod_sub_leftLim hU hs hg,
      x.jumpPointMeasure_restrict_singleton_prod hU h0 s]
    split_ifs with h
    · rw [integral_dirac, indicator_of_mem h]
    · rw [integral_zero_measure, indicator_of_notMem h]

end Slice

end Topological

section Normed

variable {F : Type*} [NormedAddCommGroup F]

/-- Up to time `t`, a càdlàg path has finitely many jumps in a set at positive distance from `0`, so
every function is integrable over them. -/
theorem integrableOn_jumpPointMeasure [SeminormedAddCommGroup E] [MeasurableSingletonClass E]
    (x : Cadlag E) {U : Set E} (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) (t : ℝ≥0)
    (g : ℝ≥0 × E → F) : IntegrableOn g (Ioc 0 t ×ˢ U) x.jumpPointMeasure := by
  classical
  obtain ⟨ε, hε, hU0⟩ := hU0
  have h0 : (0 : E) ∉ U := fun h ↦ (hU0 0 h).not_gt (by simpa using hε)
  set T : Set ℝ≥0 := {s | s ≤ t ∧ ε / 2 < dist (leftLim x s) (x s)}
  have hT : T.Finite := x.isCadlag.finite_setOf_dist_leftLim_gt (half_pos hε) t
  -- The jumps in `U` up to time `t` occur at the times of `T`.
  have hnull : x.jumpPointMeasure ((Ioc 0 t \ T) ×ˢ U) = 0 := by
    rw [jumpPointMeasure_apply _ ((measurableSet_Ioc.diff hT.measurableSet).prod hU),
      ENat.toENNReal_eq_zero, encard_eq_zero]
    refine eq_empty_iff_forall_notMem.2 fun s ⟨_, ⟨hs, hsT⟩, hsU⟩ ↦ hsT ⟨hs.2, ?_⟩
    rw [dist_eq_norm']
    exact (half_lt_self hε).trans_le (hU0 _ hsU)
  -- On the slice at each of them, the jump point measure is a Dirac mass or vanishes.
  have hslice : IntegrableOn g (⋃ s ∈ T, {s} ×ˢ U) x.jumpPointMeasure := by
    refine (integrableOn_finite_biUnion hT).2 fun s _ ↦ ?_
    rw [IntegrableOn, x.jumpPointMeasure_restrict_singleton_prod hU h0 s]
    split_ifs
    · exact integrable_dirac eNorm_lt_top
    · exact integrable_zero_measure
  refine (hslice.union (.of_measure_zero hnull)).mono_set fun p hp ↦ ?_
  by_cases hpT : p.1 ∈ T
  · exact .inl (mem_biUnion hpT ⟨rfl, hp.2⟩)
  · exact .inr ⟨⟨hp.1, hpT⟩, hp.2⟩

/-- The integral of a strongly measurable function over a measurable set against the jump point
measure is a strongly measurable function of the path. -/
theorem stronglyMeasurable_setIntegral_jumpPointMeasure [NormedAddCommGroup E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ F] {g : ℝ≥0 × E → F} (hg : StronglyMeasurable g)
    {S : Set (ℝ≥0 × E)} (hS : MeasurableSet S) :
    StronglyMeasurable fun x : Cadlag E ↦ ∫ p in S, g p ∂x.jumpPointMeasure :=
  hg.setIntegral_measure measurable_jumpPointMeasure hS

end Normed

end TauCeti.Cadlag
