/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.Instances.ENNReal

/-!
# Continuity sets, compact sets and open sets under vague convergence

Locally finite measures `μs i` converge vaguely to `μ` if `∫ f ∂μs i → ∫ f ∂μ` for every
continuous compactly supported real function `f`. Unlike weak convergence of finite measures,
this allows measures with infinite total mass. This file proves the two parts of the
portmanteau theorem that survive localization:

* the masses converge on relatively compact measurable sets whose boundary has zero limit mass
  (`MeasureTheory.Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported`);
* the mass of a compact set is upper semicontinuous, `limsup μs i K ≤ μ K`
  (`MeasureTheory.Measure.limsup_measure_le_of_tendsto_integral_compactlySupported`).

Both reduce to the portmanteau theorem for finite measures: weighting by a nonnegative compactly
supported continuous function `χ` turns vague convergence into weak convergence of the finite
measures `χ μs i`
(`MeasureTheory.Measure.tendsto_withDensity_ofReal_of_tendsto_integral_compactlySupported`), and
these agree with `μs i` on the set when `χ` is a cutoff equal to one there
(`MeasureTheory.withDensity_apply_eq_self_of_eqOn_one`).

In the other direction, a mass bound on an open neighbourhood `V` of a compact set `K` passes to
the limit measure of `K` (`IsCompact.measure_le_of_tendsto_integral`). This holds on a locally
compact space with measurable open sets, with `R1Space` in place of Hausdorffness, for a limit
measure that is finite on compact sets; nothing is required of the approximating measures. It
tests against a compactly supported cutoff whose integral lies between the masses of `K` and of
`V` (`IsCompact.exists_compactlySupported_measure_le_integral_le`).

Conversely, the open-set half of the portmanteau theorem proves convergence of integrals
(`MeasureTheory.Measure.tendsto_integral_of_forall_isOpen_le_liminf_of_limsup_measure_univ_le`):
for a finite limit measure `μ`, if `μ G ≤ liminf μs i G` for every open `G` and the total masses
satisfy `limsup μs i univ ≤ μ univ`, then `∫ f ∂μs i → ∫ f ∂μ` for every bounded continuous `f`.
Unlike `MeasureTheory.tendsto_of_forall_isOpen_le_liminf`, the measures need not be probability
measures. Restricting to an open set `U` of finite measure gives the local form
(`MeasureTheory.Measure.tendsto_integral_of_forall_isOpen_le_liminf_of_support_subset`), which
needs the lower bound only for open subsets of `U` and the upper bound only for `U`, and proves
vague convergence of locally finite measures one compactly supported function at a time. Its
lower bound for integrals is Fatou's lemma in the layer-cake form, along a countably generated
filter (`MeasureTheory.Measure.lintegral_le_liminf_lintegral_of_forall_isOpen_le_liminf`).

## References

* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Chapter 1 (weak convergence
  of Radon measures).
-/

public section

open Filter Set Topology
open scoped ENNReal CompactlySupported

namespace MeasureTheory.Measure

variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [HasOuterApproxClosed X]
  {l : Filter ι} {μs : ι → Measure X} {μ : Measure X}
  [∀ i, IsLocallyFiniteMeasure (μs i)] [IsLocallyFiniteMeasure μ]

omit [T2Space X] [LocallyCompactSpace X] [HasOuterApproxClosed X] in
/-- **Localization of vague convergence.** Weighting by a nonnegative compactly supported
continuous function `χ` turns vague convergence of locally finite measures into weak convergence
of the finite measures `χ μs i`. -/
theorem tendsto_withDensity_ofReal_of_tendsto_integral_compactlySupported
    (h : ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)))
    (χ : C(X, ℝ)) (hχc : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) :
    Tendsto (β := FiniteMeasure X) (fun i ↦ ⟨(μs i).withDensity fun x ↦ ENNReal.ofReal (χ x),
        isFiniteMeasure_withDensity_ofReal
          (χ.continuous.integrable_of_hasCompactSupport hχc).hasFiniteIntegral⟩) l
      (𝓝 ⟨μ.withDensity fun x ↦ ENNReal.ofReal (χ x), isFiniteMeasure_withDensity_ofReal
        (χ.continuous.integrable_of_hasCompactSupport hχc).hasFiniteIntegral⟩) := by
  have hint (ρ : Measure X) (f : X → ℝ) :
      ∫ x, f x ∂ρ.withDensity (fun x ↦ ENNReal.ofReal (χ x)) = ∫ x, χ x * f x ∂ρ := by
    rw [integral_withDensity_eq_integral_toReal_smul χ.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hχ0 _), smul_eq_mul]
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  let g : C_c(X, ℝ) := ⟨χ * f.toContinuousMap, HasCompactSupport.mul_right hχc⟩
  simpa only [FiniteMeasure.toMeasure_mk, hint, g, CompactlySupportedContinuousMap.coe_mk,
    mul_apply, BoundedContinuousFunction.coe_toContinuousMap] using h g

/-- Vague convergence implies convergence on relatively compact measurable sets whose
boundary has zero limit mass. The measures need not have finite total mass. -/
theorem tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported
    (h : ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)))
    {s : Set X} (hs : MeasurableSet s) (hsc : IsCompact (closure s))
    (hboundary : μ (frontier s) = 0) :
    Tendsto (fun i ↦ μs i s) l (𝓝 (μ s)) := by
  obtain ⟨χ, hχone, hχcomp, -, hχrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hsc isOpen_univ (subset_univ _)
  have hχs : EqOn (fun x ↦ ENNReal.ofReal (χ x)) 1 s := fun x hx ↦ by
    simp [hχone (subset_closure hx)]
  simpa only [FiniteMeasure.toMeasure_mk, withDensity_apply_eq_self_of_eqOn_one hs hχs] using
    FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto
      (tendsto_withDensity_ofReal_of_tendsto_integral_compactlySupported h χ hχcomp
        fun x ↦ (hχrange x).1)
      ((withDensity_absolutelyContinuous μ _) hboundary)

/-- **Portmanteau theorem for compact sets under vague convergence.** The limit superior of the
masses of a compact set is at most its mass for the limit measure. The measures need not have
finite total mass. -/
theorem limsup_measure_le_of_tendsto_integral_compactlySupported
    (h : ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)))
    {K : Set X} (hK : IsCompact K) :
    limsup (fun i ↦ μs i K) l ≤ μ K := by
  obtain ⟨χ, hχone, hχcomp, -, hχrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ _)
  have hχK : EqOn (fun x ↦ ENNReal.ofReal (χ x)) 1 K := fun x hx ↦ by simp [hχone hx]
  simpa only [FiniteMeasure.toMeasure_mk,
    withDensity_apply_eq_self_of_eqOn_one hK.isClosed.measurableSet hχK] using
    FiniteMeasure.limsup_measure_closed_le_of_tendsto
      (tendsto_withDensity_ofReal_of_tendsto_integral_compactlySupported h χ hχcomp
        fun x ↦ (hχrange x).1) hK.isClosed

end MeasureTheory.Measure

section CompactMassBound

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [R1Space X] [LocallyCompactSpace X]
  [OpensMeasurableSpace X]

/-- Under convergence against compactly supported continuous functions, a mass bound on an
open neighbourhood passes to the measure of a compact subset for the limiting measure. -/
theorem IsCompact.measure_le_of_tendsto_integral {ι : Type*} {l : Filter ι} [NeBot l]
    {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {σ : ι → Measure X} {C : ℝ≥0∞}
    (hbound : ∀ᶠ i in l, σ i V ≤ C)
    (hlim : ∀ f : C_c(X, ℝ), Tendsto (fun i => ∫ x, f x ∂σ i) l
      (𝓝 (∫ x, f x ∂μ))) : μ K ≤ C := by
  obtain ⟨f, hfK, hfV⟩ := hK.exists_compactlySupported_measure_le_integral_le hV hKV
  exact (hfK μ).trans (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (hlim f))
    (hbound.mono fun i hi ↦ (hfV (σ i)).trans hi))

end CompactMassBound

namespace MeasureTheory.Measure

open scoped BoundedContinuousFunction

section OpenLowerBound

variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {l : Filter ι} {μs : ι → Measure X} {μ : Measure X}

/-- **Fatou's lemma for the portmanteau criterion, along a countably generated filter.** If
`μ G ≤ liminf μs i G` for every open set `G`, then the same lower bound holds for the integrals of
the positive part of every continuous real function. -/
theorem lintegral_le_liminf_lintegral_of_forall_isOpen_le_liminf [l.IsCountablyGenerated]
    (h_open : ∀ G, IsOpen G → μ G ≤ liminf (fun i ↦ μs i G) l) {f : X → ℝ}
    (hf : Continuous f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μs i) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  obtain ⟨u, hu, hul⟩ : ∃ u : ℕ → ι, Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μs (u n))
      atTop (𝓝 (liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μs i) l)) ∧ Tendsto u atTop l :=
    exists_seq_tendsto_liminf
  rw [← hu.liminf_eq]
  -- Mathlib's sequential version applies to the positive part `max f 0`.
  have hpos (x : X) : ENNReal.ofReal (max (f x) 0) = ENNReal.ofReal (f x) := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero]
  simpa only [hpos] using lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (hf.max continuous_const) (fun x ↦ le_max_right (f x) 0)
    fun G hG ↦ (h_open G hG).trans (liminf_le_liminf_of_le hul)

/-- For a finite measure, the integral of a bounded continuous function `f` is the integral of the
nonnegative function `f + ‖f‖`, computed as a lower Lebesgue integral, minus `‖f‖` times the total
mass. -/
private theorem integral_eq_toReal_lintegral_add_norm_sub (ν : Measure X) [IsFiniteMeasure ν]
    (f : X →ᵇ ℝ) :
    ∫ x, f x ∂ν = (∫⁻ x, ENNReal.ofReal (f x + ‖f‖) ∂ν).toReal - ‖f‖ * ν.real univ := by
  have hnn : ∀ x, 0 ≤ f x + ‖f‖ := fun x ↦ by
    linarith [neg_abs_le (f x), (Real.norm_eq_abs (f x)).symm.trans_le (f.norm_coe_le_norm x)]
  rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      (f.continuous.add continuous_const).aestronglyMeasurable,
    integral_add (f.integrable ν) (integrable_const _), integral_const, smul_eq_mul, mul_comm,
    add_sub_cancel_right]

/-- **The open-set portmanteau criterion for finite measures.** Let `μ` be a finite measure and
let `μs i` be measures along a countably generated filter. If `μ G ≤ liminf μs i G` for every open
set `G` and `limsup μs i univ ≤ μ univ`, then `∫ f ∂μs i → ∫ f ∂μ` for every bounded continuous
real function `f`. For probability measures this is
`MeasureTheory.tendsto_of_forall_isOpen_le_liminf`; here the total masses need not be fixed in
advance. -/
theorem tendsto_integral_of_forall_isOpen_le_liminf_of_limsup_measure_univ_le
    [l.IsCountablyGenerated] [IsFiniteMeasure μ]
    (h_open : ∀ G, IsOpen G → μ G ≤ liminf (fun i ↦ μs i G) l)
    (h_univ : limsup (fun i ↦ μs i univ) l ≤ μ univ) (f : X →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := by
  set C := ‖f‖
  -- The total masses converge, and are eventually finite.
  have hmass : Tendsto (fun i ↦ μs i univ) l (𝓝 (μ univ)) :=
    tendsto_of_le_liminf_of_limsup_le (h_open univ isOpen_univ) h_univ
  have hfin : ∀ᶠ i in l, μs i univ < ∞ := hmass.eventually_lt_const (measure_lt_top μ univ)
  -- Split the constant `2 C` as `(f + C) + (C - f)`, two nonnegative continuous functions whose
  -- integrals satisfy the lower bound, and whose sum has converging integrals.
  have hle : ∀ x, |f x| ≤ C := fun x ↦ (Real.norm_eq_abs (f x)).symm.trans_le
    (f.norm_coe_le_norm x)
  have h₁ : 0 ≤ fun x ↦ f x + C := fun x ↦ by
    simp only [Pi.zero_apply]
    linarith [neg_abs_le (f x), hle x]
  have h₂ : 0 ≤ fun x ↦ C - f x := fun x ↦ by
    simp only [Pi.zero_apply]
    linarith [le_abs_self (f x), hle x]
  have hm : Measurable fun x ↦ ENNReal.ofReal (f x + C) :=
    (f.continuous.add continuous_const).measurable.ennreal_ofReal
  have hsum (ν : Measure X) : ∫⁻ x, ENNReal.ofReal (f x + C) ∂ν +
      ∫⁻ x, ENNReal.ofReal (C - f x) ∂ν = ENNReal.ofReal (2 * C) * ν univ := by
    rw [← lintegral_add_left hm, ← lintegral_const]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_add (h₁ x) (h₂ x)]
    ring_nf
  have ha := ENNReal.tendsto_of_le_liminf_of_le_liminf_of_add_eq (fun i ↦ hsum (μs i))
    (by rw [hsum μ]; exact ENNReal.Tendsto.const_mul hmass (.inr ENNReal.ofReal_ne_top))
    (by rw [hsum μ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ))
    (lintegral_le_liminf_lintegral_of_forall_isOpen_le_liminf h_open
      (f.continuous.add continuous_const))
    (lintegral_le_liminf_lintegral_of_forall_isOpen_le_liminf h_open
      (continuous_const.sub f.continuous))
  have hfinμ : (∫⁻ x, ENNReal.ofReal (f x + C) ∂μ) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (le_self_add (b := ∫⁻ x, ENNReal.ofReal (C - f x) ∂μ))
    rw [hsum μ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)
  rw [integral_eq_toReal_lintegral_add_norm_sub μ f]
  refine (((ENNReal.tendsto_toReal hfinμ).comp ha).sub
    (((ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp hmass).const_mul C)).congr' ?_
  filter_upwards [hfin] with i hi
  have : IsFiniteMeasure (μs i) := ⟨hi⟩
  rw [integral_eq_toReal_lintegral_add_norm_sub (μs i) f, measureReal_def, Function.comp_apply,
    Function.comp_apply]

/-- **The open-set portmanteau criterion near the support of a function.** Let `U` be an open set
of finite `μ`-measure. If `μ G ≤ liminf μs i G` for every open `G ⊆ U` and
`limsup μs i U ≤ μ U`, then `∫ f ∂μs i → ∫ f ∂μ` along a countably generated filter, for every
bounded continuous real function `f` vanishing outside `U`. The measures need not be finite, so
this proves vague convergence of locally finite measures one compactly supported function at a
time. -/
theorem tendsto_integral_of_forall_isOpen_le_liminf_of_support_subset [l.IsCountablyGenerated]
    {U : Set X} (hU : IsOpen U) (hμU : μ U ≠ ∞)
    (h_open : ∀ G, IsOpen G → G ⊆ U → μ G ≤ liminf (fun i ↦ μs i G) l)
    (h_U : limsup (fun i ↦ μs i U) l ≤ μ U) (f : X →ᵇ ℝ) (hf : Function.support f ⊆ U) :
    Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := by
  have hint (ν : Measure X) : ∫ x, f x ∂ν = ∫ x, f x ∂ν.restrict U :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Function.notMem_support.1 fun h ↦ hx (hf h)).symm
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2 hμU
  rw [hint μ]
  refine Tendsto.congr (fun i ↦ (hint (μs i)).symm) ?_
  refine tendsto_integral_of_forall_isOpen_le_liminf_of_limsup_measure_univ_le (fun G hG ↦ ?_) ?_ f
  · simp only [Measure.restrict_apply hG.measurableSet]
    exact h_open _ (hG.inter hU) inter_subset_right
  · simpa only [Measure.restrict_apply_univ] using h_U

end OpenLowerBound

end MeasureTheory.Measure
