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
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Continuity sets and compact sets under vague convergence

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
(`MeasureTheory.withDensity_apply_eq_self_of_eqOn_one`). The same localization, followed by
exhaustion by closures of a compact covering, proves Fatou's lemma for a lower semicontinuous
kernel with a converging parameter
(`TauCeti.le_liminf_lintegral_prodMk_of_tendsto_integral_compactlySupported`).

In the other direction, a mass bound on an open neighbourhood `V` of a compact set `K` passes to
the limit measure of `K` (`IsCompact.measure_le_of_tendsto_integral`). This holds on a locally
compact space with measurable open sets, with `R1Space` in place of Hausdorffness, for a limit
measure that is finite on compact sets; nothing is required of the approximating measures. It
tests against a compactly supported cutoff whose integral lies between the masses of `K` and of
`V` (`IsCompact.exists_compactlySupported_measure_le_integral_le`).

Conversely, the open-set half of the portmanteau theorem proves vague convergence of locally
finite measures one compactly supported function at a time
(`MeasureTheory.Measure.tendsto_integral_of_forall_isOpen_le_liminf_of_support_subset`): for an
open set `U` of finite limit measure, it needs the lower bound `μ G ≤ liminf μs i G` only for open
subsets `G` of `U` and the upper bound only for `U`. It restricts to `U` and applies the open-set
criterion for finite measures
(`MeasureTheory.Measure.tendsto_integral_of_forall_isOpen_le_liminf_of_limsup_measure_univ_le`).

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

namespace TauCeti

open _root_.MeasureTheory

/-- **Fatou's lemma for vague convergence with a varying parameter.** On a locally compact
σ-compact metric space, if locally finite measures `μs i` converge vaguely to `μ`, `xs i` tends
to `x`, and `F` is lower semicontinuous on the product, then the integral of `F (x, ·)` against
`μ` is at most the lower limit of the integrals of `F (xs i, ·)` against `μs i`. -/
theorem le_liminf_lintegral_prodMk_of_tendsto_integral_compactlySupported {X Ω ι : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Ω] [LocallyCompactSpace Ω] [SigmaCompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {l : Filter ι} {μs : ι → Measure Ω} {μ : Measure Ω}
    [∀ i, IsLocallyFiniteMeasure (μs i)] [IsLocallyFiniteMeasure μ] {F : X × Ω → ℝ≥0∞}
    (hF : LowerSemicontinuous F)
    (hμ : ∀ f : C_c(Ω, ℝ), Tendsto (fun i ↦ ∫ y, f y ∂μs i) l (𝓝 (∫ y, f y ∂μ)))
    {xs : ι → X} {x : X} (hx : Tendsto xs l (𝓝 x)) :
    ∫⁻ y, F (x, y) ∂μ ≤ liminf (fun i ↦ ∫⁻ y, F (xs i, y) ∂μs i) l := by
  classical
  have hcut (χ : C(Ω, ℝ)) (hχcomp : HasCompactSupport χ) (hχ0 : ∀ y, 0 ≤ χ y)
      (hχ1 : ∀ y, χ y ≤ 1) :
      ∫⁻ y, ENNReal.ofReal (χ y) * F (x, y) ∂μ ≤
        liminf (fun i ↦ ∫⁻ y, F (xs i, y) ∂μs i) l := by
    have hlim := Measure.tendsto_withDensity_ofReal_of_tendsto_integral_compactlySupported
      hμ χ hχcomp hχ0
    have h := le_liminf_lintegral_prodMk_of_tendsto_finiteMeasure hF hlim hx
    have hdens (z : X) (ρ : Measure Ω) :
        ∫⁻ y, F (z, y) ∂ρ.withDensity (fun y ↦ ENNReal.ofReal (χ y)) =
          ∫⁻ y, ENNReal.ofReal (χ y) * F (z, y) ∂ρ :=
      lintegral_withDensity_eq_lintegral_mul _ χ.continuous.measurable.ennreal_ofReal
        (hF.comp (continuous_const.prodMk continuous_id)).measurable
    simp only [FiniteMeasure.toMeasure_mk, hdens] at h
    refine h.trans (liminf_le_liminf (.of_forall fun i ↦ lintegral_mono fun y ↦ ?_))
    exact (mul_le_mul_left (ENNReal.ofReal_le_one.2 (hχ1 y)) _).trans_eq (one_mul _)
  rw [← setLIntegral_univ, ← iUnion_closure_compactCovering Ω,
    setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun m n hmn ↦
      closure_mono (compactCovering_subset Ω hmn))]
  refine iSup_le fun n ↦ ?_
  obtain ⟨χ, hχone, hχcomp, -, hχrange⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_compactCovering Ω n).closure isOpen_univ (Set.subset_univ _)
  calc
    ∫⁻ y in closure (compactCovering Ω n), F (x, y) ∂μ
        = ∫⁻ y in closure (compactCovering Ω n), ENNReal.ofReal (χ y) * F (x, y) ∂μ := by
      refine setLIntegral_congr_fun isClosed_closure.measurableSet fun y hy ↦ ?_
      simp [hχone hy]
    _ ≤ ∫⁻ y, ENNReal.ofReal (χ y) * F (x, y) ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ _ := hcut χ hχcomp (fun y ↦ (hχrange y).1) (fun y ↦ (hχrange y).2)

end TauCeti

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
