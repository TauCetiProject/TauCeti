/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.QuadraticSums.Jumps
import TauCeti.Probability.Process.OscillationExit
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Stopping.TimeSum
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.FineGrid

/-!
# Sums of the jumps of a process

Let `X` be a process with values in a pseudo-emetric space, indexed by a second countable linear
order, with right-continuous paths which have a left value `X' s ω` at each time `s` of a set `S`.
If the expected sums of the `p`-th powers of the increments of `X` along finite grids starting at
`r` are all bounded by `C`, then the expected sum of the `p`-th powers of the jumps of `X` at the
times of `S` after `r` is at most `C` (`IsLeast.lintegral_tsum_edist_rpow_le`). In particular that
sum is almost surely finite when `C` is (`IsLeast.ae_tsum_edist_rpow_lt_top`).

The sum over the jumps runs over uncountably many times, and it is not assumed to be measurable in
`ω`: the proof bounds it, almost everywhere, by the lower limit of sums along a sequence of grids,
which is almost everywhere measurable.

When the paths are càdlàg and the process is adapted to a filtration, such sums are adapted. More
generally, if `φ` is a continuous function with `φ (w, x, x) = 0` and `W` is a strongly progressive
process, then the process `t ↦ ∑_{r < s ≤ t} φ (W s, X' s, X s)` is adapted as soon as the sums
converge (`MeasureTheory.StronglyAdapted.stronglyAdapted_tsum_comp_prodMk_prodMk`). Examples are the
sums of the powers of the jumps (`MeasureTheory.StronglyAdapted.adapted_tsum_edist_rpow`) and of the
squares of their norms (`MeasureTheory.StronglyAdapted.adapted_tsum_eNorm_sub_sq`). Neither
completeness nor right-continuity of the filtration is needed: every jump occurs at an oscillation
exit time of level `1 / (k + 1)` for some `k`, and these are countably many stopping times.

The left value of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when `s` is
not isolated on the left, and the value at the predecessor of `s` when there is one. A process with
almost surely càdlàg paths has left values
(`TauCeti.exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag`).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

/-- A process with almost surely càdlàg paths has left values: a process `X'` such that almost
surely `X' s ω` is the limit of the path along `atTop` on `Iio s`, at every time `s`. The left limit
of the path at `s` is then `X s ω`, when `s` is isolated on the left, or `X' s ω`. This is the
version for processes of `IsCadlag.exists_forall_tendsto_coe_Iio_atTop`. -/
theorem exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag {ι Ω E : Type*}
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} (hX : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    ∃ X' : ι → Ω → E, ∀ᵐ ω ∂P,
      (∀ s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω))) ∧
        ∀ s, leftLim (X · ω) s = X s ω ∨ leftLim (X · ω) s = X' s ω := by
  classical
  have h (ω : Ω) : ∃ f' : ι → E, IsCadlag (X · ω) →
      (∀ s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (f' s))) ∧
        ∀ s, leftLim (X · ω) s = X s ω ∨ leftLim (X · ω) s = f' s := by
    by_cases hω : IsCadlag (X · ω)
    · exact hω.exists_forall_tendsto_coe_Iio_atTop.imp fun _ hf' _ ↦ hf'
    · exact ⟨(X · ω), fun h ↦ (hω h).elim⟩
  choose f' hf' using h
  exact ⟨fun s ω ↦ f' ω s, hX.mono hf'⟩

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [PseudoEMetricSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X X' : ι → Ω → E} {J S : Set ι} [J.OrdConnected] {r : ι} {p : ℝ} {C : ℝ≥0∞}

/-- The sum of the powers of the jumps has an almost everywhere measurable upper bound whose
integral is at most the bound along grids. -/
private theorem exists_aemeasurable_tsum_edist_rpow_le (hr : IsLeast J r) (hSJ : S ⊆ J ∩ Ioi r)
    (hX : ∀ t ∈ J, AEStronglyMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, ∀ s ∈ S, ContinuousWithinAt (X · ω) (J ∩ Ici s) s)
    (hX' : ∀ᵐ ω ∂P, ∀ s ∈ S, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hC : ∀ (N : ℕ) (u : ℕ → ι), Monotone u → (∀ i, u i ∈ J) → u 0 = r →
      ∫⁻ ω, ∑ i ∈ Finset.range N, edist (X (u i) ω) (X (u (i + 1)) ω) ^ p ∂P ≤ C) :
    ∃ g : Ω → ℝ≥0∞, AEMeasurable g P ∧
      (∀ᵐ ω ∂P, ∑' s : S, edist (X' s ω) (X s ω) ^ p ≤ g ω) ∧ ∫⁻ ω, g ω ∂P ≤ C := by
  obtain ⟨N, u, hu, huJ, hu0, hfine⟩ := hr.exists_seq_monotone_grid
  have hmeas (k : ℕ) : AEMeasurable
      (fun ω ↦ ∑ i ∈ Finset.range (N k), edist (X (u k i) ω) (X (u k (i + 1)) ω) ^ p) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ ((hX _ (huJ k i)).edist (hX _ (huJ k _))).pow_const p
  refine ⟨_, .liminf hmeas, ?_, (lintegral_liminf_le' hmeas).trans ?_⟩
  · filter_upwards [hcont, hX'] with ω h h'
    have hφ : Continuous (uncurry fun x y : E ↦ edist x y ^ p) :=
      ENNReal.continuous_rpow_const.comp continuous_edist
    exact hφ.lowerSemicontinuous.tsum_le_liminf_sum_range hr.1 hSJ h h'
      (fun k ↦ (hu k).monotoneOn _) (fun k i _ ↦ huJ k i) hfine
  · exact (liminf_le_liminf (Eventually.of_forall fun k ↦ hC _ _ (hu k) (huJ k) (hu0 k))).trans
      (liminf_const C).le

/-- **The expected sum of the powers of the jumps is bounded by the sums along grids.** Let `J` be
an interval with least element `r` and let `S` be a set of times of `J` after `r`. If the paths of
`X` are right-continuous in `J` at the times of `S` with left values `X' s ω`, and the expected sums
of the `p`-th powers of the increments of `X` along the grids of `J` starting at `r` are at most
`C`, then so is the expected sum of the `p`-th powers of the jumps of `X` at the times of `S`. -/
theorem _root_.IsLeast.lintegral_tsum_edist_rpow_le (hr : IsLeast J r) (hSJ : S ⊆ J ∩ Ioi r)
    (hX : ∀ t ∈ J, AEStronglyMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, ∀ s ∈ S, ContinuousWithinAt (X · ω) (J ∩ Ici s) s)
    (hX' : ∀ᵐ ω ∂P, ∀ s ∈ S, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hC : ∀ (N : ℕ) (u : ℕ → ι), Monotone u → (∀ i, u i ∈ J) → u 0 = r →
      ∫⁻ ω, ∑ i ∈ Finset.range N, edist (X (u i) ω) (X (u (i + 1)) ω) ^ p ∂P ≤ C) :
    ∫⁻ ω, ∑' s : S, edist (X' s ω) (X s ω) ^ p ∂P ≤ C := by
  obtain ⟨g, -, hle, hg⟩ := exists_aemeasurable_tsum_edist_rpow_le hr hSJ hX hcont hX' hC
  exact (lintegral_mono_ae hle).trans hg

/-- If the expected sums of the `p`-th powers of the increments of `X` along grids are bounded by a
finite constant, then the sum of the `p`-th powers of the jumps of `X` is almost surely finite. See
`IsLeast.lintegral_tsum_edist_rpow_le` for the bound on its expectation. -/
theorem _root_.IsLeast.ae_tsum_edist_rpow_lt_top (hr : IsLeast J r) (hSJ : S ⊆ J ∩ Ioi r)
    (hX : ∀ t ∈ J, AEStronglyMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, ∀ s ∈ S, ContinuousWithinAt (X · ω) (J ∩ Ici s) s)
    (hX' : ∀ᵐ ω ∂P, ∀ s ∈ S, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hC : ∀ (N : ℕ) (u : ℕ → ι), Monotone u → (∀ i, u i ∈ J) → u 0 = r →
      ∫⁻ ω, ∑ i ∈ Finset.range N, edist (X (u i) ω) (X (u (i + 1)) ω) ^ p ∂P ≤ C) (hC_top : C ≠ ∞) :
    ∀ᵐ ω ∂P, ∑' s : S, edist (X' s ω) (X s ω) ^ p < ∞ := by
  obtain ⟨g, hgm, hle, hg⟩ := exists_aemeasurable_tsum_edist_rpow_le hr hSJ hX hcont hX' hC
  filter_upwards [hle, ae_lt_top' hgm (hg.trans_lt hC_top.lt_top).ne] with ω h h'
  exact h.trans_lt h'

end TauCeti

/-! ### Sums over the jumps of an adapted process -/

namespace MeasureTheory.StronglyAdapted

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace E] [PseudoMetrizableSpace E]
  {m : MeasurableSpace Ω} {ℱ : Filtration ι m} {X X' : ι → Ω → E}

/-- **Sums over the jumps of an adapted càdlàg process are adapted.** Let `X` be a strongly adapted
process with càdlàg paths, and let `Y` be a strongly progressive process with `Y s ω = 0` whenever
the path of `X` does not jump at `s`, that is whenever it converges to `X s ω` along the times
strictly before `s`. If the values `Y s ω`, `s ≤ t`, are always summable, then the process
`t ↦ ∑_{s ≤ t} Y s` is adapted. The filtration is arbitrary. -/
theorem stronglyAdapted_tsum_of_forall_tendsto_eq_zero [MeasurableSpace ι] [BorelSpace ι]
    [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G] [PseudoMetrizableSpace G]
    {Y : ι → Ω → G} (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω))
    (hY : IsStronglyProgressive ℱ Y)
    (hXY : ∀ s ω, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X s ω)) → Y s ω = 0)
    (hs : ∀ (t : ι) ω, Summable fun s : Iic t ↦ Y s ω) :
    StronglyAdapted ℱ fun t ω ↦ ∑' s : Iic t, Y s ω := by
  let := pseudoMetrizableSpacePseudoMetric E
  -- The jumps occur at the oscillation exit times of levels `1 / (k + 1)`.
  refine hY.stronglyAdapted_tsum_Iic
    (T := fun (p : ℕ × ℕ) ω ↦ TauCeti.oscillationExit (X · ω) (1 / (p.1 + 1)) p.2)
    (fun p ↦ hX.isStoppingTime_oscillationExit hc Nat.one_div_pos_of_nat p.2)
    (fun s ω hsω ↦ hXY s ω (not_not.1 fun h ↦ hsω ?_)) hs
  obtain ⟨k, n, hkn⟩ := (hc ω).exists_oscillationExit_eq_of_not_tendsto h
  exact mem_iUnion.2 ⟨(k, n), mem_stochGraph.2 hkn.symm⟩

/-- **Weighted sums over the jumps of an adapted càdlàg process are adapted.** Let `X` be a strongly
adapted process with càdlàg paths which have left values `X' s ω` at the times `s` after `r`, let
`W` be a strongly progressive process, and let `φ` be a continuous function with `φ (w, x, x) = 0`.
If the values `φ (W s ω, X' s ω, X s ω)`, `r < s ≤ t`, are always summable, then the process
`t ↦ ∑_{r < s ≤ t} φ (W s, X' s, X s)` is adapted. The filtration is arbitrary. -/
theorem stronglyAdapted_tsum_comp_prodMk_prodMk [MeasurableSpace ι] [BorelSpace ι]
    [TopologicalSpace F] [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G]
    [MetrizableSpace G]
    {φ : F × E × E → G} {W : ι → Ω → F} {r : ι} (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, IsCadlag (X · ω)) (hW : IsStronglyProgressive ℱ W) (hφ : Continuous φ)
    (hφ₀ : ∀ w x, φ (w, x, x) = 0)
    (hX' : ∀ ω, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hs : ∀ t ω, Summable fun s : Ioc r t ↦ φ (W s ω, X' s ω, X s ω)) :
    StronglyAdapted ℱ fun t ω ↦ ∑' s : Ioc r t, φ (W s ω, X' s ω, X s ω) := by
  classical
  -- Extend the left values after `r` to a predictable process `Z` of left values at all times.
  choose f' hf' using fun ω ↦ (hc ω).exists_forall_tendsto_coe_Iio_atTop
  let Z (s : ι) (ω : Ω) : E := if s = ⊥ then X ⊥ ω else f' ω s
  have hZ : IsStronglyPredictable ℱ Z :=
    hX.isStronglyPredictable_of_tendsto_coe_Iio (by simpa [Z] using hX ⊥)
      fun ω s hs ↦ by simpa [Z, hs] using (hf' ω).1 s
  have hZ_eq {s : ι} (hrs : r < s) {ω : Ω} {y : E}
      (hy : Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 y)) :
      φ (W s ω, Z s ω, X s ω) = φ (W s ω, y, X s ω) := by
    have : Nonempty (Iio s) := ⟨r, hrs⟩
    have hins : Inseparable (Z s ω) y := by
      refine tendsto_nhds_unique_inseparable ?_ hy
      simpa [Z, (bot_le.trans_lt hrs).ne'] using (hf' ω).1 s
    exact ((Inseparable.refl (W s ω)).prod (hins.prod .rfl)).map hφ |>.eq
  let Y (s : ι) (ω : Ω) : G := (Ioi r).indicator (fun s ↦ φ (W s ω, Z s ω, X s ω)) s
  have hY : IsStronglyProgressive ℱ Y := fun t ↦
    (hφ.comp_stronglyMeasurable ((hW t).prodMk ((hZ.isStronglyProgressive t).prodMk
      (hX.isStronglyProgressive_of_isRightContinuous (fun ω ↦ (hc ω).isRightContinuous) t)))
      ).indicator (measurable_subtypeVal.comp measurable_fst measurableSet_Ioi)
  have hY_eq (t : ι) (ω : Ω) : (Iic t).indicator (Y · ω) =
      (Ioc r t).indicator fun s ↦ φ (W s ω, X' s ω, X s ω) := by
    ext s
    by_cases hrs : r < s
    · simp [Y, indicator_apply, hrs, hZ_eq hrs (hX' ω s hrs)]
    · simp [Y, indicator_apply, hrs]
  convert hX.stronglyAdapted_tsum_of_forall_tendsto_eq_zero hc hY (fun s ω h ↦ ?_)
    (fun t ω ↦ ?_) using 3 with t ω
  · rw [tsum_subtype (Ioc r t) fun s ↦ φ (W s ω, X' s ω, X s ω), tsum_subtype (Iic t) (Y · ω),
      hY_eq]
  · by_cases hrs : r < s
    · simp [Y, hrs, hZ_eq hrs h, hφ₀]
    · simp [Y, hrs]
  · refine summable_subtype_iff_indicator (f := (Y · ω)).2 ?_
    rw [hY_eq]
    exact summable_subtype_iff_indicator.1 (hs t ω)

/-- **Sums of a function of the jumps of an adapted càdlàg process are adapted.** Let `X` be a
strongly adapted process with càdlàg paths which have left values `X' s ω` at the times `s` after
`r`, and let `φ` be a continuous function which vanishes on the diagonal. If the values
`φ (X' s ω, X s ω)`, `r < s ≤ t`, are always summable, then the process
`t ↦ ∑_{r < s ≤ t} φ (X' s, X s)` is adapted. The filtration is arbitrary. -/
theorem stronglyAdapted_tsum_comp_prodMk [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G]
    [MetrizableSpace G] {φ : E × E → G} {r : ι} (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, IsCadlag (X · ω)) (hφ : Continuous φ) (hφ₀ : ∀ x, φ (x, x) = 0)
    (hX' : ∀ ω, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hs : ∀ t ω, Summable fun s : Ioc r t ↦ φ (X' s ω, X s ω)) :
    StronglyAdapted ℱ fun t ω ↦ ∑' s : Ioc r t, φ (X' s ω, X s ω) := by
  borelize ι
  exact hX.stronglyAdapted_tsum_comp_prodMk_prodMk (φ := fun q : Unit × E × E ↦ φ q.2) hc
    (isStronglyProgressive_const ℱ ()) (hφ.comp continuous_snd) (fun _ ↦ hφ₀) hX' hs

/-- The sum of the `p`-th powers of the jumps of an adapted càdlàg process `X` after a time `r`,
for `p > 0`, is an adapted process with values in `[0, ∞]`. The jump at `s` is measured from the
left value `X' s ω` of the path. The filtration is arbitrary. -/
theorem adapted_tsum_edist_rpow {E : Type*} [PseudoEMetricSpace E] {X X' : ι → Ω → E} {r : ι}
    {p : ℝ} (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω)) (hp : 0 < p)
    (hX' : ∀ ω, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω))) :
    Adapted ℱ fun t ω ↦ ∑' s : Ioc r t, edist (X' s ω) (X s ω) ^ p :=
  StronglyAdapted.adapted <| hX.stronglyAdapted_tsum_comp_prodMk (φ := fun q ↦ edist q.1 q.2 ^ p) hc
    (ENNReal.continuous_rpow_const.comp continuous_edist) (by simp [hp]) hX'
    fun _ _ ↦ CompleteLattice.summable

/-- **The sum of the squared jumps of an adapted càdlàg process is adapted.** Let `X` be a strongly
adapted process with values in a normed group, whose paths are càdlàg and have left values `X' s ω`
at the times `s` after `r`. Then `t ↦ ∑_{r < s ≤ t} ‖X s - X' s‖²` is an adapted process with values
in `[0, ∞]`. The filtration is arbitrary. -/
theorem adapted_tsum_eNorm_sub_sq {E : Type*} [SeminormedAddCommGroup E] {X X' : ι → Ω → E} {r : ι}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω))
    (hX' : ∀ ω, ∀ s ∈ Ioi r, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω))) :
    Adapted ℱ fun t ω ↦ ∑' s : Ioc r t, ‖X s ω - X' s ω‖ₑ ^ 2 := by
  simpa only [ENNReal.rpow_two, edist_comm, eDist_eq_eNorm_sub] using
    hX.adapted_tsum_edist_rpow hc two_pos hX'

end MeasureTheory.StronglyAdapted
