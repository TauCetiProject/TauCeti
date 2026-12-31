/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Measure.Count.Enumeration
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Process.SkorokhodSpace.Filtration
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# The jump point measure of a càdlàg path

For a càdlàg path `x` on the half-line with values in a normed group `E`, the jump point measure
`TauCeti.Cadlag.jumpPointMeasure x` is the counting measure `∑ δ_{(s, x s - x (s-))}` on
`ℝ≥0 × E` of the points formed by the jump times `s` of `x` and the jumps `x s - x (s-)` there.
It is the random measure through which the jumps of a Lévy process are studied: the jumps of a
Lévy process form a Poisson random measure, and the compensation formula integrates functions of
the jumps against it.

The measure of a measurable set `A` counts the jump times `s` with `(s, x s - x (s-)) ∈ A`
(`TauCeti.Cadlag.jumpPointMeasure_apply`), and the measure vanishes exactly at the continuous
paths (`TauCeti.Cadlag.jumpPointMeasure_eq_zero_iff`). If `A` contains no point `(s, 0)`, its
measure is `0` exactly when `(s, x s - x (s-)) ∉ A` for every time `s`
(`TauCeti.Cadlag.jumpPointMeasure_apply_eq_zero_iff`). Integrals against the measure are sums over
the jumps (`TauCeti.Cadlag.lintegral_jumpPointMeasure`). Over a window `(a, b]` of times, the sum of
a function vanishing near `0` is a finite sum
(`TauCeti.Cadlag.setLIntegral_jumpPointMeasure_Ioc_prod` and, for functions with values in a Banach
space, `TauCeti.Cadlag.setIntegral_jumpPointMeasure_Ioc_prod`), so a window holds only finitely many
jumps with size in a set bounded away from `0`
(`TauCeti.Cadlag.jumpPointMeasure_Ioc_prod_lt_top`).

The main result is that the jump point measure is a Borel function of the path, for the Giry
σ-algebra on measures and the Borel σ-algebra of the Skorokhod J1 topology, when the values lie
in a second-countable normed group (`TauCeti.Cadlag.measurable_jumpPointMeasure`). This makes
the jump measure of a process with measurable coordinates and càdlàg paths a random measure.
Bundled as a kernel from paths to points (`TauCeti.Cadlag.jumpPointKernel`), it is s-finite,
although the jump point measure of a path need not be finite. So for a measurable random path, the
integral against its jump point measure of a function measurable jointly in the outcome and the
point is measurable in the outcome (`TauCeti.Cadlag.measurable_lintegral_jumpPointMeasure`). This
turns mean identities for sums over the jumps, such as the compensation formula, into almost sure
statements.

## Implementation notes

The jumps are enumerated measurably. A jump of size at least `2ε` occurs at one of the iterated
`ε`-oscillation exit times `TauCeti.oscillationExit x ε n`, which are measurable in the path,
being stopping times. Sorting the jumps into the disjoint bands of sizes
`2 / (m + 1) ≤ ‖r‖ < 2 / m` (and `2 ≤ ‖r‖` for `m = 0`) and reading the band `m` off the exits at
level `1 / (m + 1)` counts each jump exactly once, so the jump point measure is a countable sum of
measurable Dirac masses.

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Springer, 2003, Chapter II, Proposition 1.16.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*}

section Def

variable [TopologicalSpace E] [Sub E] [MeasurableSpace E]

/-- The jump point measure `∑ δ_{(s, x s - x (s-))}` of a càdlàg path `x`, the sum of the Dirac
masses at the points `(s, x s - x (s-))` over the times `s` at which `x` jumps. -/
noncomputable def jumpPointMeasure (x : Cadlag E) : Measure (ℝ≥0 × E) :=
  Measure.sum fun s : {s : ℝ≥0 // Function.leftLim x s ≠ x s} ↦
    Measure.dirac ((s : ℝ≥0), x s - Function.leftLim x s)

/-- The jump point measure is the sum of the Dirac masses at the points `(s, x s - x (s-))` over
the jump times `s` of `x`. -/
theorem jumpPointMeasure_def (x : Cadlag E) :
    x.jumpPointMeasure = Measure.sum fun s : {s : ℝ≥0 // Function.leftLim x s ≠ x s} ↦
      Measure.dirac ((s : ℝ≥0), x s - Function.leftLim x s) :=
  (rfl)

/-- The jump point measure of a measurable set `A` counts the jump times `s` of `x` with
`(s, x s - x (s-)) ∈ A`. -/
theorem jumpPointMeasure_apply (x : Cadlag E) {A : Set (ℝ≥0 × E)} (hA : MeasurableSet A) :
    x.jumpPointMeasure A =
      {s | Function.leftLim x s ≠ x s ∧ (s, x s - Function.leftLim x s) ∈ A}.encard := by
  rw [jumpPointMeasure, sum_dirac_apply _ hA, ← Subtype.val_injective.encard_image]
  congr 2
  ext s
  simp [and_comm]

/-- A càdlàg path has no jumps, that is, its jump point measure vanishes, exactly when it is
continuous. -/
@[simp] theorem jumpPointMeasure_eq_zero_iff [T2Space E] (x : Cadlag E) :
    x.jumpPointMeasure = 0 ↔ Continuous x := by
  rw [continuous_iff_continuousAt, ← Measure.measure_univ_eq_zero,
    jumpPointMeasure_apply x MeasurableSet.univ]
  simp only [mem_univ, and_true, ENat.toENNReal_eq_zero, encard_eq_zero, eq_empty_iff_forall_notMem,
    mem_ofPred_eq, not_not]
  refine forall_congr' fun t ↦ ⟨fun h ↦ ?_, fun h ↦ h.continuousWithinAt.leftLim_eq⟩
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, x.isCadlag.isRightContinuous t⟩
  rw [ContinuousWithinAt, ← h]
  exact x.isCadlag.tendsto_nhdsLT_leftLim t

/-- The jump point measure of a constant path is zero. -/
@[simp] theorem jumpPointMeasure_const [T2Space E] (e : E) : (const e).jumpPointMeasure = 0 :=
  (jumpPointMeasure_eq_zero_iff _).2 (continuous_const.congr fun t ↦ (const_apply e t).symm)

end Def

section Integral

/-- **Integrals against the jump point measure are sums over the jumps.** The integral of a
measurable `f ≥ 0` which vanishes at the points `(s, 0)` is the sum of `f (s, x s - x (s-))` over
all times `s`. -/
theorem lintegral_jumpPointMeasure [TopologicalSpace E] [AddGroup E] [MeasurableSpace E]
    (x : Cadlag E) {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f) (hf0 : ∀ s, f (s, 0) = 0) :
    ∫⁻ p, f p ∂x.jumpPointMeasure = ∑' s, f (s, x s - leftLim x s) := by
  rw [jumpPointMeasure_def, lintegral_sum_measure]
  simp only [lintegral_dirac' _ hf]
  refine tsum_subtype_eq_of_support_subset (f := fun s ↦ f (s, x s - leftLim x s))
    (s := {s | leftLim x s ≠ x s}) fun s hs h ↦ hs ?_
  simp only [h, sub_self, hf0]

/-- The jump point measure does not charge a measurable set `A` which contains no point `(s, 0)` if
and only if `(s, x s - x (s-)) ∉ A` for every time `s`. -/
theorem jumpPointMeasure_apply_eq_zero_iff [TopologicalSpace E] [AddGroup E] [MeasurableSpace E]
    (x : Cadlag E) {A : Set (ℝ≥0 × E)} (hA : MeasurableSet A) (hA0 : ∀ s, (s, 0) ∉ A) :
    x.jumpPointMeasure A = 0 ↔ ∀ s, (s, x s - leftLim x s) ∉ A := by
  rw [jumpPointMeasure_apply x hA, ENat.toENNReal_eq_zero, encard_eq_zero,
    eq_empty_iff_forall_notMem]
  refine forall_congr' fun s ↦ ⟨fun h hs ↦ h ⟨fun h0 ↦ hA0 s ?_, hs⟩, fun h hs ↦ h hs.2⟩
  simpa [h0] using hs

/-- A càdlàg path has no jump at time `0`. -/
@[simp]
theorem jumpPointMeasure_singleton_zero_prod_univ [TopologicalSpace E] [Sub E] [MeasurableSpace E]
    (x : Cadlag E) : x.jumpPointMeasure ({0} ×ˢ univ) = 0 := by
  rw [jumpPointMeasure_apply _ ((measurableSet_singleton 0).prod .univ), ENat.toENNReal_eq_zero,
    encard_eq_zero]
  refine eq_empty_of_forall_notMem ?_
  rintro s ⟨hs, h⟩
  obtain rfl : s = 0 := h.1
  exact hs (leftLim_eq_of_eq_bot _ (by simp))

/-- A càdlàg path has no jump of size `0`. -/
@[simp]
theorem jumpPointMeasure_univ_prod_singleton_zero [TopologicalSpace E] [AddGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x : Cadlag E) :
    x.jumpPointMeasure (univ ×ˢ {0}) = 0 := by
  rw [jumpPointMeasure_apply _ (MeasurableSet.univ.prod (measurableSet_singleton 0)),
    ENat.toENNReal_eq_zero, encard_eq_zero]
  refine eq_empty_of_forall_notMem ?_
  rintro s ⟨hs, h⟩
  exact hs (sub_eq_zero.1 h.2).symm

variable [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- The integral over a window of a function of the jump size which vanishes near `0` is the finite
sum of its values at the jumps in the window. -/
theorem setLIntegral_jumpPointMeasure_Ioc_prod (x : Cadlag E) {h : E → ℝ≥0} (hh : Measurable h)
    (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (a b : ℝ≥0) :
    ∫⁻ p in Ioc a b ×ˢ univ, h p.2 ∂x.jumpPointMeasure =
      ENNReal.ofReal (∑ᶠ s ∈ Ioc a b, (h (x s - leftLim x s) : ℝ)) := by
  obtain ⟨ε, hε, hhε⟩ := Metric.eventually_nhds_iff.1 h0
  have hfin := x.isCadlag.finite_Ioc_inter_support_jump hε
    (fun y hy ↦ hhε (by rwa [dist_zero_right])) a b
  have hf : Measurable fun p : ℝ≥0 × E ↦ (h p.2 : ℝ≥0∞) := by fun_prop
  rw [← lintegral_indicator (measurableSet_Ioc.prod .univ),
    x.lintegral_jumpPointMeasure (hf.indicator (measurableSet_Ioc.prod .univ))
      fun s ↦ indicator_apply_eq_zero.2 fun _ ↦ by simp [h0.self_of_nhds]]
  have hcoe : ∑ᶠ s ∈ Ioc a b, (h (x s - leftLim x s) : ℝ) =
      ((∑ᶠ s ∈ Ioc a b, h (x s - leftLim x s) : ℝ≥0) : ℝ) :=
    (NNReal.toRealHom.toAddMonoidHom.map_finsum_mem' hfin).symm
  have hcoe' : ((∑ᶠ s ∈ Ioc a b, h (x s - leftLim x s) : ℝ≥0) : ℝ≥0∞) =
      ∑ᶠ s ∈ Ioc a b, (h (x s - leftLim x s) : ℝ≥0∞) :=
    ENNReal.ofNNRealHom.toAddMonoidHom.map_finsum_mem' hfin
  rw [hcoe, ENNReal.ofReal_coe_nnreal, hcoe', finsum_mem_def,
    ← tsum_eq_finsum (L := .unconditional _)]
  · refine tsum_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioc a b <;> simp [indicator, hs]
  · refine hfin.subset fun s hs ↦ ?_
    rw [support_indicator] at hs
    exact ⟨hs.1, fun h ↦ hs.2 (ENNReal.coe_eq_zero.2 h)⟩

/-- A strongly measurable function of the jump size which vanishes near `0` is integrable over the
jumps in a window. -/
theorem integrableOn_jumpPointMeasure_Ioc_prod {F : Type*} [SeminormedAddCommGroup F]
    (x : Cadlag E) {h : E → F} (hh : StronglyMeasurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0)
    (a b : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × E ↦ h p.2) (Ioc a b ×ˢ univ) x.jumpPointMeasure := by
  have hlt := (x.setLIntegral_jumpPointMeasure_Ioc_prod hh.nnNorm.measurable
    (h0.mono fun r hr ↦ by simp [hr]) a b).trans_lt ENNReal.ofReal_lt_top
  refine ⟨(hh.comp_measurable measurable_snd).aestronglyMeasurable, ?_⟩
  simpa only [hasFiniteIntegral_iff_eNorm, eNorm_eq_nnNorm] using hlt

/-- The integral over a window of a Banach space valued function of the jump size which vanishes
near `0` is the finite sum of its values at the jumps in the window. -/
theorem setIntegral_jumpPointMeasure_Ioc_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (x : Cadlag E) {h : E → F} (hh : StronglyMeasurable h)
    (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (a b : ℝ≥0) :
    ∫ p in Ioc a b ×ˢ univ, h p.2 ∂x.jumpPointMeasure =
      ∑ᶠ s ∈ Ioc a b, h (x s - leftLim x s) := by
  obtain ⟨ε, hε, hhε⟩ := Metric.eventually_nhds_iff.1 h0
  have hS : MeasurableSet (Ioc a b ×ˢ (univ : Set E)) := measurableSet_Ioc.prod .univ
  have hm : StronglyMeasurable ((Ioc a b ×ˢ univ).indicator fun p : ℝ≥0 × E ↦ h p.2) :=
    (hh.comp_measurable measurable_snd).indicator hS
  have hint : Integrable ((Ioc a b ×ˢ univ).indicator fun p : ℝ≥0 × E ↦ h p.2)
      x.jumpPointMeasure :=
    (integrable_indicator_iff hS).2 (x.integrableOn_jumpPointMeasure_Ioc_prod hh h0 a b)
  have hval (s : ℝ≥0) : (Ioc a b ×ˢ univ).indicator (fun p : ℝ≥0 × E ↦ h p.2)
      (s, x s - leftLim x s) = (Ioc a b).indicator (fun s ↦ h (x s - leftLim x s)) s := by
    by_cases hs : s ∈ Ioc a b <;> simp [indicator, hs]
  rw [← integral_indicator hS, jumpPointMeasure_def, integral_sum_measure
    (by rwa [jumpPointMeasure_def] at hint)]
  simp only [integral_dirac' _ _ hm, hval]
  rw [finsum_mem_def, ← tsum_eq_finsum (L := .unconditional _)]
  · refine tsum_subtype_eq_of_support_subset
      (f := (Ioc a b).indicator fun s ↦ h (x s - leftLim x s)) (s := {s | leftLim x s ≠ x s})
      fun s hs hx ↦ hs ?_
    simp [indicator, hx, h0.self_of_nhds]
  · exact (x.isCadlag.finite_Ioc_inter_support_jump hε
      (fun y hy ↦ hhε (by rwa [dist_zero_right])) a b).subset support_indicator.subset

/-- The number of jumps in a window with size in a set bounded away from `0` is the sum of the
indicator of the set over the jumps in the window. -/
theorem jumpPointMeasure_Ioc_prod (x : Cadlag E) {B : Set E} (hB : MeasurableSet B)
    (hB0 : ∀ᶠ r in 𝓝 0, r ∉ B) (a b : ℝ≥0) :
    x.jumpPointMeasure (Ioc a b ×ˢ B) =
      ENNReal.ofReal (∑ᶠ s ∈ Ioc a b, B.indicator (1 : E → ℝ) (x s - leftLim x s)) := by
  have hm : Measurable (B.indicator (1 : E → ℝ≥0)) := measurable_one.indicator hB
  have h := x.setLIntegral_jumpPointMeasure_Ioc_prod hm
    (hB0.mono fun r hr ↦ indicator_of_notMem hr _) a b
  have hi (r : E) : ((B.indicator (1 : E → ℝ≥0) r : ℝ≥0) : ℝ) = B.indicator (1 : E → ℝ) r := by
    by_cases hr : r ∈ B <;> simp [hr]
  have hi' (p : ℝ≥0 × E) : ((B.indicator (1 : E → ℝ≥0) p.2 : ℝ≥0) : ℝ≥0∞) =
      (univ ×ˢ B).indicator (1 : ℝ≥0 × E → ℝ≥0∞) p := by
    by_cases hr : p.2 ∈ B <;> simp [indicator, hr]
  simp only [hi, hi'] at h
  rw [← h, lintegral_indicator_one (MeasurableSet.univ.prod hB),
    Measure.restrict_apply (MeasurableSet.univ.prod hB), prod_inter_prod, univ_inter, inter_univ]

/-- A window holds only finitely many jumps with size in a set bounded away from `0`. -/
theorem jumpPointMeasure_Ioc_prod_lt_top (x : Cadlag E) {B : Set E} (hB : MeasurableSet B)
    (hB0 : ∀ᶠ r in 𝓝 0, r ∉ B) (a b : ℝ≥0) : x.jumpPointMeasure (Ioc a b ×ˢ B) < ∞ :=
  (x.jumpPointMeasure_Ioc_prod hB hB0 a b).trans_lt ENNReal.ofReal_lt_top

end Integral

section Bands

variable [NormedAddCommGroup E]

/-- The band of jump sizes read off at level `1 / (m + 1)`: the vectors `r` with
`2 / (m + 1) ≤ ‖r‖`, without those of an earlier band. -/
private def jumpBand (m : ℕ) : Set E :=
  disjointed (fun k : ℕ ↦ {r : E | 2 * (1 / (k + 1 : ℝ)) ≤ ‖r‖}) m

private theorem two_mul_le_norm_of_mem_jumpBand {m : ℕ} {r : E} (hr : r ∈ jumpBand m) :
    2 * (1 / (m + 1 : ℝ)) ≤ ‖r‖ :=
  disjointed_subset _ m hr

private theorem ne_zero_of_mem_jumpBand {m : ℕ} {r : E} (hr : r ∈ jumpBand m) : r ≠ 0 := by
  rw [← norm_pos_iff]
  exact lt_of_lt_of_le (by positivity) (two_mul_le_norm_of_mem_jumpBand hr)

private theorem exists_mem_jumpBand {r : E} (hr : r ≠ 0) : ∃ m, r ∈ jumpBand m := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos (norm_pos_iff.2 hr))
  have hr' : r ∈ ⋃ k : ℕ, {r : E | 2 * (1 / (k + 1 : ℝ)) ≤ ‖r‖} :=
    mem_iUnion.2 ⟨m, by simp only [mem_ofPred_eq]; linarith⟩
  rw [← iUnion_disjointed] at hr'
  exact mem_iUnion.1 hr'

private theorem measurableSet_jumpBand [MeasurableSpace E] [OpensMeasurableSpace E] (m : ℕ) :
    MeasurableSet (jumpBand (E := E) m) :=
  MeasurableSet.disjointed (fun _ ↦ measurableSet_le measurable_const measurable_norm) m

/-- The `n`-th exit time at level `1 / (m + 1)`, at which the jumps of the band `m` are found. -/
private noncomputable def bandExit (m n : ℕ) (x : Cadlag E) : WithTop ℝ≥0 :=
  TauCeti.oscillationExit (⇑x) (1 / (m + 1 : ℝ)) n

/-- The set of paths whose `n`-th exit at level `1 / (m + 1)` is finite and carries a jump of the
band `m`. -/
private def bandExitSet (m n : ℕ) : Set (Cadlag E) :=
  {x | bandExit m n x ≠ ⊤ ∧
    x (bandExit m n x).untopA - Function.leftLim x (bandExit m n x).untopA ∈ jumpBand m}

/-- The Dirac mass at the jump found at the `n`-th exit at level `1 / (m + 1)`, or zero when
that exit carries no jump of the band `m`. -/
private noncomputable def bandJumpMeasure [MeasurableSpace E] (m n : ℕ) (x : Cadlag E) :
    Measure (ℝ≥0 × E) :=
  (bandExitSet m n).indicator (fun y : Cadlag E ↦ Measure.dirac
    ((bandExit m n y).untopA, y (bandExit m n y).untopA -
      Function.leftLim y (bandExit m n y).untopA)) x

/-- The jump point measure is the sum of the Dirac masses found at the oscillation exits, band
by band: every jump of the band `m` is the jump at exactly one exit at level `1 / (m + 1)`. -/
private theorem jumpPointMeasure_eq_sum_bandJumpMeasure [MeasurableSpace E] (x : Cadlag E) :
    x.jumpPointMeasure = Measure.sum fun p : ℕ × ℕ ↦ bandJumpMeasure p.1 p.2 x := by
  set K : Set (ℕ × ℕ) := {p | x ∈ bandExitSet p.1 p.2}
  have hjump (p : K) :
      Function.leftLim x (bandExit p.val.1 p.val.2 x).untopA ≠
        x (bandExit p.val.1 p.val.2 x).untopA :=
    fun h ↦ ne_zero_of_mem_jumpBand p.property.2 (by rw [h, sub_self])
  let e : K → {s : ℝ≥0 // Function.leftLim x s ≠ x s} :=
    fun p ↦ ⟨(bandExit p.val.1 p.val.2 x).untopA, hjump p⟩
  have he : Bijective e := by
    constructor
    · rintro ⟨⟨m, n⟩, hp⟩ ⟨⟨m', n'⟩, hp'⟩ h
      have hs : (bandExit m n x).untopA = (bandExit m' n' x).untopA := congrArg Subtype.val h
      have hm : m = m' := by
        by_contra hne
        refine (disjoint_disjointed _ hne).ne_of_mem hp.2 ?_ rfl
        rw [hs]
        exact hp'.2
      subst hm
      have htop : bandExit m n x = bandExit m n' x := by
        rw [← WithTop.coe_untop _ hp.1, ← WithTop.coe_untop _ hp'.1]
        simpa only [WithTop.untopA_eq_untop hp.1, WithTop.untopA_eq_untop hp'.1] using
          congrArg WithTop.some hs
      obtain rfl : n = n' :=
        (x.isCadlag.strictMonoOn_oscillationExit (by positivity)).injOn hp.1 hp'.1 htop
      rfl
    · rintro ⟨s, hs⟩
      obtain ⟨m, hm⟩ := exists_mem_jumpBand (sub_ne_zero.2 (Ne.symm hs))
      have hdist : 2 * (1 / (m + 1 : ℝ)) ≤ dist (Function.leftLim x s) (x s) := by
        rw [dist_eq_norm, norm_sub_rev]
        exact two_mul_le_norm_of_mem_jumpBand hm
      obtain ⟨n, hn⟩ :=
        x.isCadlag.exists_oscillationExit_eq_of_two_mul_le_dist_leftLim (by positivity) hdist
      have hex : bandExit m n x = s := hn
      have hs' : (bandExit m n x).untopA = s := by
        rw [hex, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      refine ⟨⟨(m, n), hex ▸ WithTop.coe_ne_top, ?_⟩, Subtype.ext hs'⟩
      rw [hs']
      exact hm
  rw [jumpPointMeasure, ← Measure.sum_comp_equiv (Equiv.ofBijective e he),
    ← Measure.sum_extend_zero (Subtype.val_injective (p := (· ∈ K)))]
  congr 1
  ext1 p
  by_cases hp : p ∈ K
  · exact (Subtype.val_injective.extend_apply _ _ ⟨p, hp⟩).trans (by
      simp [bandJumpMeasure, e, show x ∈ bandExitSet p.1 p.2 from hp])
  · rw [extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hp (hq ▸ q.property)]
    simp [bandJumpMeasure, show x ∉ bandExitSet p.1 p.2 from hp]

end Bands

section Measurable

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The point of times and jumps read off at the `n`-th exit at level `1 / (m + 1)` is a Borel
function of the path. -/
private theorem measurable_bandJumpPoint (m n : ℕ) :
    Measurable fun y : Cadlag E ↦ ((bandExit m n y).untopA,
      y (bandExit m n y).untopA - Function.leftLim y (bandExit m n y).untopA) :=
  have hτ : Measurable (bandExit (E := E) m n) := measurable_oscillationExit (by positivity) n
  hτ.untopA.prodMk
    ((measurable_eval₂.sub measurable_leftLim₂).comp (measurable_id.prodMk hτ.untopA))

private theorem measurableSet_bandExitSet (m n : ℕ) : MeasurableSet (bandExitSet (E := E) m n) :=
  ((measurable_oscillationExit (by positivity) n) (measurableSet_singleton ⊤).compl).inter
    ((measurable_snd.comp (measurable_bandJumpPoint m n)) (measurableSet_jumpBand m))

/-- The jump point measure of a càdlàg path in a second-countable normed group is a Borel
function of the path, for the Giry σ-algebra on measures. -/
@[fun_prop]
theorem measurable_jumpPointMeasure :
    Measurable (jumpPointMeasure : Cadlag E → Measure (ℝ≥0 × E)) := by
  have hterm (m n : ℕ) : Measurable (bandJumpMeasure (E := E) m n) :=
    (Measure.measurable_dirac.comp (measurable_bandJumpPoint m n)).indicator
      (measurableSet_bandExitSet m n)
  rw [show (jumpPointMeasure : Cadlag E → Measure (ℝ≥0 × E)) =
      fun x ↦ Measure.sum fun p : ℕ × ℕ ↦ bandJumpMeasure p.1 p.2 x from
    funext jumpPointMeasure_eq_sum_bandJumpMeasure]
  exact Measure.measurable_sum.comp (measurable_pi_iff.2 fun p ↦ hterm p.1 p.2)

/-- The jump point measure as a kernel from càdlàg paths to points of times and jumps, measurable
by `TauCeti.Cadlag.measurable_jumpPointMeasure`. -/
@[expose] noncomputable def jumpPointKernel : ProbabilityTheory.Kernel (Cadlag E) (ℝ≥0 × E) where
  toFun := jumpPointMeasure
  measurable' := measurable_jumpPointMeasure

@[simp]
theorem jumpPointKernel_apply (x : Cadlag E) : jumpPointKernel x = x.jumpPointMeasure :=
  rfl

/-- **The jump point measure is an s-finite kernel.** Band by band, it is a countable sum of Dirac
masses at measurable points, restricted to measurable sets of paths, although the jump point measure
of a path need not be finite. -/
instance : ProbabilityTheory.IsSFiniteKernel (jumpPointKernel (E := E)) := by
  classical
  open ProbabilityTheory in
  rw [show jumpPointKernel (E := E) = Kernel.sum fun p : ℕ × ℕ ↦
      Kernel.piecewise (measurableSet_bandExitSet p.1 p.2)
        (Kernel.deterministic _ (measurable_bandJumpPoint p.1 p.2)) 0 by
    ext1 x
    rw [jumpPointKernel_apply, jumpPointMeasure_eq_sum_bandJumpMeasure, Kernel.sum_apply]
    refine congrArg Measure.sum (funext fun p ↦ ?_)
    by_cases hx : x ∈ bandExitSet p.1 p.2 <;>
      simp [bandJumpMeasure, Kernel.piecewise_apply, Kernel.deterministic_apply, hx]]
  infer_instance

/-- **Integrals against the jump point measure of a random path are measurable.** For a measurable
random càdlàg path `X` and a function `f a p ≥ 0` measurable jointly in the outcome `a` and the
point `p` of times and jumps, the integral of `f a` against the jump point measure of `X a` is a
measurable function of `a`. The integrand may depend on `a` beyond the path, for instance through
the path before the jump time. -/
theorem measurable_lintegral_jumpPointMeasure {α : Type*} [MeasurableSpace α] {X : α → Cadlag E}
    (hX : Measurable X) {f : α → ℝ≥0 × E → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    Measurable fun a ↦ ∫⁻ p, f a p ∂(X a).jumpPointMeasure :=
  hf.lintegral_kernel_prod_right (κ := jumpPointKernel.comap X hX)

end Measurable

end TauCeti.Cadlag
