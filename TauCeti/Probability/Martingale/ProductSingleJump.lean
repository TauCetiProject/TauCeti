/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Predictable.StrictPast
public import TauCeti.Probability.Process.SingleJump.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.SingleJump
import TauCeti.Probability.Process.StoppedValue

/-!
# The product of a martingale with a single jump

Let `L` be a right-continuous martingale, `S` a stopping time and `ξ` a random variable known at
time `S`, and let `B` be a continuous bilinear map. This file studies the product of `L` with the
single-jump process `ξ 1_{[[S, ∞[[}` (`MeasureTheory.singleJump S ξ`), under Hölder integrability:
`L t ∈ L^p` and `ξ 1_{S < ∞} ∈ L^q` with `1/p + 1/q = 1`.

After time `S` the product grows only through the increments of `L`, so subtracting the product at
time `S` always leaves a martingale: `B (L - L^S, ξ 1_{[[S, ∞[[})` is a martingale
(`MeasureTheory.Martingale.bilin_sub_stoppedProcess_singleJump`), without any centering of `ξ`.

What happens at time `S` itself is controlled by the strict past `𝓕_{S−}`. Suppose that
`ξ 1_{S < ∞}` is centered given `𝓕_{S−}`, and let `η` be a random variable known strictly before
`S`, such as the left value `L_{S−}`. Then

`B (L, ξ 1_{[[S, ∞[[}) - B (L_S - η, ξ) 1_{[[S, ∞[[}`

is a martingale (`MeasureTheory.Martingale.bilin_singleJump_sub`), and
`E[B (L_t, ξ 1_{S ≤ t})] = E[B (L_S - η, ξ) 1_{S ≤ t}]`
(`MeasureTheory.Martingale.integral_bilin_singleJump`). In particular the product
`B (L, ξ 1_{[[S, ∞[[})` is itself a martingale when `L_S` is known strictly before `S`
(`MeasureTheory.Martingale.bilin_singleJump`).

The time set is any second-countable linear order with a least element and its order topology.
On `ℕ` the strict past of the time `n + 1` is `𝓕 n`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.21.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 17.5.

## Provenance

The use of the strict past to remove the part of the product known before the jump follows
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/PredictableJump.lean` by Rémy Degenne, declarations
`IsSquareIntegrable.integral_inner_limitProcess_singleJump` and
`IsSquareIntegrable.isStronglyOrthogonal_singleJump`. No code was copied: the statements here are
about the product process of a martingale in `L^p`, and are proved by conditioning on the past of
`max (min S t) s`.
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {𝓕 : Filtration ι mΩ} {L : ι → Ω → E} {S : Ω → WithTop ι} {ξ : Ω → F} {p q : ℝ≥0∞}

omit [NormedSpace ℝ F] in
/-- The value at time `t` of a single-jump process at a stopping time `S`, whose size is known at
time `S`, is already known at time `min S t`. -/
private theorem IsStoppingTime.stronglyMeasurable_singleJump_min_const (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ) (t : ι) :
    StronglyMeasurable[(hS.min_const t).measurableSpace] (singleJump S ξ t) := by
  borelize F
  have h1 : StronglyMeasurable[hS.measurableSpace] (singleJump S ξ t) :=
    singleJump_eq_indicator S ξ t ▸ hξ.indicator (hS.measurableSet_le' t)
  have h2 : StronglyMeasurable[𝓕 t] (singleJump S ξ t) := stronglyAdapted_singleJump hS hξ t
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨fun A hA ↦ ?_, h1.isSeparable_range⟩
  rw [hS.measurableSpace_min_const]
  exact MeasurableSpace.measurableSet_inf.2 ⟨h1.measurable hA, h2.measurable hA⟩

section Product

variable [IsFiniteMeasure μ] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [CompleteSpace E] [CompleteSpace G]

omit [IsFiniteMeasure μ] [CompleteSpace E] [NormedSpace ℝ E] in
/-- The value at time `t` of a progressive process stopped at `S` is known at time `min S t`. -/
private theorem stronglyMeasurable_stoppedProcess_min_const [Nonempty ι]
    (hprog : IsStronglyProgressive 𝓕 L) (hS : IsStoppingTime 𝓕 S) (t : ι) :
    StronglyMeasurable[(hS.min_const t).measurableSpace] (stoppedProcess L S t) := by
  rw [stoppedProcess_eq_stoppedValue]
  simpa only [min_comm] using hprog.stronglyMeasurable_stoppedValue (hS.min_const t)

/-- For `s ≤ t`, the conditional expectation of `B (L_t - L_S, ξ) 1_{S ≤ t}` given the past of
`max (min S t) s` is `B (L_s - L_S, ξ) 1_{S ≤ s}`. -/
private theorem Martingale.condExp_bilin_sub_stoppedProcess_singleJump [Nonempty ι]
    (B : E →L[ℝ] F →L[ℝ] G) (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω))
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ) {s t : ι}
    (hst : s ≤ t) (hstop : Integrable (stoppedProcess L S t) μ)
    (hint : Integrable (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) μ) :
    μ[fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω) |
      ((hS.min_const t).max_const s).measurableSpace] =ᵐ[μ]
        fun ω ↦ B (L s ω - stoppedProcess L S s ω) (singleJump S ξ s ω) := by
  have hρ := (hS.min_const t).max_const s
  have hst' : (s : WithTop ι) ≤ t := WithTop.coe_le_coe.2 hst
  have hle : (hS.min_const t).measurableSpace ≤ hρ.measurableSpace :=
    (hS.min_const t).measurableSpace_mono hρ fun _ ↦ le_max_left _ _
  filter_upwards [condExp_bilin_of_stronglyMeasurable_right B
      ((hS.stronglyMeasurable_singleJump_min_const hξ t).mono hle) hint
      ((hL.integrable t).sub hstop),
    condExp_sub (hL.integrable t) hstop hρ.measurableSpace,
    hL.stoppedValue_ae_eq_condExp_of_le_const' hprog hcont hρ
      fun _ ↦ max_le (min_le_right _ _) hst'] with ω h1 h2 h3
  rw [h1]
  change B (μ[L t - stoppedProcess L S t | hρ.measurableSpace] ω) _ = _
  rw [h2, Pi.sub_apply, ← h3, condExp_of_stronglyMeasurable hρ.measurableSpace_le
    ((stronglyMeasurable_stoppedProcess_min_const hprog hS t).mono hle) hstop]
  rcases le_or_gt (S ω) s with hSs | hsS
  · have h4 : max (min (S ω) t) (s : WithTop ι) = s := max_eq_right ((min_le_left _ _).trans hSs)
    rw [stoppedValue_of_eq (τ := fun ω ↦ max (min (S ω) t) s) h4, singleJump_of_le hSs,
      singleJump_of_le (hSs.trans hst'),
      stoppedProcess_eq_of_ge hSs, stoppedProcess_eq_of_ge (hSs.trans hst')]
  · have h4 : max (min (S ω) t) (s : WithTop ι) = min (S ω) t := max_eq_left (le_min hsS.le hst')
    rw [singleJump_of_lt hsS, stoppedProcess, stoppedValue, h4, min_comm]
    simp

/-- **After the jump time, only the increments of the martingale matter.** For a right-continuous
martingale `L` in `L^p`, a stopping time `S` and `ξ` known at time `S`, with the values of
`ξ 1_{[[S, ∞[[}` in the dual `L^q`, the process `B (L - L^S, ξ 1_{[[S, ∞[[})`, whose value at `t` is
`B (L_t - L_S, ξ) 1_{S ≤ t}`, is a martingale. No centering of `ξ` is required. -/
theorem Martingale.bilin_sub_stoppedProcess_singleJump [Nonempty ι] [p.HolderConjugate q]
    (B : E →L[ℝ] F →L[ℝ] G) (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hLp : ∀ t, MemLp (L t) p μ)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξq : ∀ t, MemLp (singleJump S ξ t) q μ) :
    Martingale (fun t ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) 𝓕 μ := by
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hstop (t : ι) : MemLp (stoppedProcess L S t) p μ := by
    rw [stoppedProcess_eq_stoppedValue]
    exact hL.memLp_stoppedValue hcont ((isStoppingTime_const 𝓕 t).min hS)
      (fun _ ↦ min_le_left _ _) hp (hLp t)
  have hint (t : ι) :
      Integrable (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 ((hLp t).sub (hstop t)) (hξq t))
  have hadp : StronglyAdapted 𝓕
      fun t ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω) := fun t ↦
    B.continuous₂.comp_stronglyMeasurable <| ((hL.stronglyAdapted t).sub
      ((stronglyMeasurable_stoppedProcess_min_const hprog hS t).mono
        ((hS.min_const t).measurableSpace_le_of_le_const fun _ ↦ min_le_right _ _))).prodMk
      (stronglyAdapted_singleJump hS hξ t)
  refine ⟨hadp, fun {s t} hst ↦ ?_⟩
  -- Condition first on the past of `max (min S t) s`, which contains `𝓕 s`.
  have hρ := (hS.min_const t).max_const s
  exact (condExp_condExp_of_le (hρ.le_measurableSpace_of_const_le fun _ ↦ le_max_right _ _)
    hρ.measurableSpace_le).symm.trans <| (condExp_congr_ae
      (hL.condExp_bilin_sub_stoppedProcess_singleJump B hprog hcont hS hξ hst
        ((hstop t).integrable hp) (hint t))).trans <|
      .of_eq (condExp_of_stronglyMeasurable (𝓕.le s) (hadp s) (hint s))

end Product

/-- Hölder's inequality for a bilinear map, on an event. -/
private theorem integrable_indicator_bilin [p.HolderConjugate q] (B : E →L[ℝ] F →L[ℝ] G)
    {η : Ω → E} {A : Set Ω} (hη : MemLp (A.indicator η) p μ) (hξ : MemLp (A.indicator ξ) q μ) :
    Integrable (A.indicator fun ω ↦ B (η ω) (ξ ω)) μ := by
  refine (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hη hξ)).congr (.of_forall fun ω ↦ ?_)
  by_cases h : ω ∈ A <;> simp [h]

/-- The jump at `S` of `B (L, ξ 1_{[[S, ∞[[})`, split at an arbitrary value `η`. -/
private theorem bilin_singleJump_sub_eq [Nonempty ι] (B : E →L[ℝ] F →L[ℝ] G) (L : ι → Ω → E)
    (S : Ω → WithTop ι) (ξ : Ω → F) (η : Ω → E) :
    (fun t ω ↦ B (L t ω) (singleJump S ξ t ω) -
        singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω) =
      (fun t ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) +
        singleJump S fun ω ↦ B (η ω) (ξ ω) := by
  ext t ω
  rcases le_or_gt (S ω) t with h | h
  · simp only [Pi.add_apply, singleJump_of_le h, stoppedProcess_eq_of_ge h, stoppedValue, map_sub,
      sub_apply]
    abel
  · simp [h]

section StrictPast

variable [OrderBot ι] [CompleteSpace F] [CompleteSpace G] {η : Ω → E}

/-- A known factor keeps a conditional expectation equal to zero, on an event. -/
private theorem condExp_indicator_bilin_eq_zero {m : MeasurableSpace Ω} (B : E →L[ℝ] F →L[ℝ] G)
    {A : Set Ω} (hη : StronglyMeasurable[m] (A.indicator η)) (hξint : Integrable (A.indicator ξ) μ)
    (hint : Integrable (A.indicator fun ω ↦ B (η ω) (ξ ω)) μ)
    (hcond : μ[A.indicator ξ | m] =ᵐ[μ] 0) :
    μ[A.indicator fun ω ↦ B (η ω) (ξ ω) | m] =ᵐ[μ] 0 := by
  have he : (A.indicator fun ω ↦ B (η ω) (ξ ω)) =
      fun ω ↦ B (A.indicator η ω) (A.indicator ξ ω) := by
    ext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [he] at hint ⊢
  filter_upwards [condExp_bilin_of_stronglyMeasurable_left B hη hint hξint, hcond] with ω h1 h2
  simp [h1, h2]

/-- **Transform of a centered jump.** If the jump `ξ 1_{S < ∞}` is centered given the strict past of
the stopping time `S`, and `η 1_{S < ∞}` is known strictly before `S`, then
`B (η, ξ) 1_{[[S, ∞[[}` is a martingale, provided its terminal value is integrable. For example `η`
can be the value at `S` of a predictable process
(`MeasureTheory.IsStronglyPredictable.stronglyMeasurable_indicator_stoppedValue_left`). -/
theorem martingale_singleJump_bilin [IsFiniteMeasure μ] (B : E →L[ℝ] F →L[ℝ] G)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hη : StronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω < ⊤}.indicator η))
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (hint : Integrable ({ω | S ω < ⊤}.indicator fun ω ↦ B (η ω) (ξ ω)) μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0) :
    Martingale (singleJump S fun ω ↦ B (η ω) (ξ ω)) 𝓕 μ := by
  have he : (singleJump S fun ω ↦ B (η ω) (ξ ω) : ι → Ω → G) =
      singleJump S fun ω ↦ B ({ω | S ω < ⊤}.indicator η ω) (ξ ω) :=
    singleJump_congr fun ω hω ↦ by
      rw [indicator_of_mem (show ω ∈ {ω | S ω < ⊤} from lt_top_iff_ne_top.2 hω)]
  have hc := condExp_indicator_bilin_eq_zero B hη hξint hint hcond
  have hi : ({ω | S ω < ⊤}.indicator fun ω ↦ B ({ω | S ω < ⊤}.indicator η ω) (ξ ω)) =
      {ω | S ω < ⊤}.indicator fun ω ↦ B (η ω) (ξ ω) :=
    indicator_congr fun ω hω ↦ by rw [indicator_of_mem hω]
  rw [he]
  exact martingale_singleJump_of_condExp_eq_zero hS.leftMeasurableSpace_le_ambient hS
    (B.continuous₂.comp_stronglyMeasurable ((hη.mono hS.leftMeasurableSpace_le).prodMk hξ))
    (hi ▸ hint) (fun s A hA ↦ Filtration.measurableSet_leftMeasurableSpace_inter_const_lt hA)
    (hi ▸ hc)

variable [IsFiniteMeasure μ] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [CompleteSpace E] [p.HolderConjugate q]

/-- **Product of a martingale with a centered jump.** Let `L` be a right-continuous martingale in
`L^p`, `S` a stopping time, and `ξ` known at time `S` with `ξ 1_{S < ∞}` in the dual `L^q` and
centered given the strict past of `S`. For every `η` known strictly before `S`, with `η 1_{S < ∞}`
in `L^p`, the process `B (L, ξ 1_{[[S, ∞[[}) - B (L_S - η, ξ) 1_{[[S, ∞[[}` is a martingale. With
`η = L_{S−}` the correction is the product of the jump of `L` at `S` with `ξ`. -/
theorem Martingale.bilin_singleJump_sub (B : E →L[ℝ] F →L[ℝ] G)
    (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hLp : ∀ t, MemLp (L t) p μ)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξq : MemLp ({ω | S ω < ⊤}.indicator ξ) q μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hη : StronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω < ⊤}.indicator η))
    (hηp : MemLp ({ω | S ω < ⊤}.indicator η) p μ) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω) -
      singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω) 𝓕 μ := by
  have h1 := hL.bilin_sub_stoppedProcess_singleJump B hprog hcont hLp hS hξ fun t ↦ by
    simpa only [singleJump_indicator_lt_top] using hS.memLp_singleJump hξq t
  have h2 := martingale_singleJump_bilin B hS hξ hη
    (hξq.integrable (ENNReal.HolderConjugate.one_le q p))
    (integrable_indicator_bilin B hηp hξq) hcond
  rw [bilin_singleJump_sub_eq]
  exact h1.add h2

/-- **A martingale whose value at `S` is known strictly before `S` is orthogonal to the centered
jumps at `S`**: the product `B (L, ξ 1_{[[S, ∞[[})` is a martingale if `ξ 1_{S < ∞}` is centered
given the strict past of `S` and `L_S 1_{S < ∞}` is almost surely equal to a random variable of the
strict past. -/
theorem Martingale.bilin_singleJump (B : E →L[ℝ] F →L[ℝ] G)
    (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hLp : ∀ t, MemLp (L t) p μ)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξq : MemLp ({ω | S ω < ⊤}.indicator ξ) q μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hLS : AEStronglyMeasurable[𝓕.leftMeasurableSpace S]
      ({ω | S ω < ⊤}.indicator (stoppedValue L S)) μ)
    (hLSp : MemLp ({ω | S ω < ⊤}.indicator (stoppedValue L S)) p μ) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω)) 𝓕 μ := by
  have hm : MeasurableSet[𝓕.leftMeasurableSpace S] {ω | S ω < ⊤} :=
    𝓕.measurable_leftMeasurableSpace S measurableSet_Iio
  have hae : {ω | S ω < ⊤}.indicator (hLS.mk _) =ᵐ[μ]
      {ω | S ω < ⊤}.indicator (stoppedValue L S) := by
    filter_upwards [hLS.ae_eq_mk] with ω hω
    by_cases h : ω ∈ {ω | S ω < ⊤}
    · rw [indicator_of_mem h, ← hω]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  refine (hL.bilin_singleJump_sub B hprog hcont hLp hS hξ hξq hcond
    (hLS.stronglyMeasurable_mk.indicator hm) (hLSp.ae_eq hae.symm)).congr
      (fun t ↦ B.continuous₂.comp_stronglyMeasurable
        ((hL.stronglyAdapted t).prodMk (stronglyAdapted_singleJump hS hξ t))) fun t ↦ ?_
  filter_upwards [hae] with ω hω
  rcases le_or_gt (S ω) t with h | h
  · have h' : ω ∈ {ω | S ω < ⊤} := h.trans_lt (WithTop.coe_lt_top t)
    rw [indicator_of_mem h', indicator_of_mem h'] at hω
    simp [h, hω]
  · simp [h]

/-- **Expected product of a martingale with a centered jump**: under the assumptions of
`MeasureTheory.Martingale.bilin_singleJump_sub`,
`E[B (L_t, ξ 1_{S ≤ t})] = E[B (L_S - η, ξ) 1_{S ≤ t}]` at every time `t`. -/
theorem Martingale.integral_bilin_singleJump (B : E →L[ℝ] F →L[ℝ] G)
    (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hLp : ∀ t, MemLp (L t) p μ)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξq : MemLp ({ω | S ω < ⊤}.indicator ξ) q μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hη : StronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω < ⊤}.indicator η))
    (hηp : MemLp ({ω | S ω < ⊤}.indicator η) p μ) (t : ι) :
    ∫ ω, B (L t ω) (singleJump S ξ t ω) ∂μ =
      ∫ ω, singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω ∂μ := by
  have h1 := hL.bilin_sub_stoppedProcess_singleJump B hprog hcont hLp hS hξ fun t ↦ by
    simpa only [singleJump_indicator_lt_top] using hS.memLp_singleJump hξq t
  have hξint := hξq.integrable (ENNReal.HolderConjugate.one_le q p)
  have hint := integrable_indicator_bilin B hηp hξq
  have h2 := martingale_singleJump_bilin B hS hξ hη hξint hint hcond
  have hN := hL.bilin_singleJump_sub B hprog hcont hLp hS hξ hξq hcond hη hηp
  have hBint : Integrable (fun ω ↦ B (L t ω) (singleJump S ξ t ω)) μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hLp t)
      (by simpa only [singleJump_indicator_lt_top] using hS.memLp_singleJump hξq t))
  -- The first martingale vanishes at time `⊥`.
  have h1zero : ∫ ω, B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω) ∂μ = 0 := by
    have h := h1.setIntegral_eq (bot_le : ⊥ ≤ t) (@MeasurableSet.univ Ω (𝓕 ⊥))
    have hbot (ω : Ω) : stoppedProcess L S ⊥ ω = L ⊥ ω := stoppedProcess_eq_of_le bot_le
    simpa [hbot] using h.symm
  -- The second one is closed by a variable which is centered given the strict past.
  have h2zero : ∫ ω, singleJump S (fun ω ↦ B (η ω) (ξ ω)) t ω ∂μ = 0 := by
    rw [integral_congr_ae (h2.singleJump_ae_eq_condExp hint t), integral_condExp (𝓕.le t),
      ← integral_condExp hS.leftMeasurableSpace_le_ambient,
      integral_congr_ae (condExp_indicator_bilin_eq_zero B hη hξint hint hcond)]
    simp
  have hsum : ∫ ω, (B (L t ω) (singleJump S ξ t ω) -
      singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω) ∂μ = 0 := by
    rw [integral_congr_ae (.of_forall
      (congrFun (congrFun (bilin_singleJump_sub_eq B L S ξ η) t)))]
    exact (integral_add (h1.integrable t) (h2.integrable t)).trans
      (by rw [h1zero, h2zero, zero_add])
  have hjump : Integrable
      (singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t) μ := by
    refine (hBint.sub (hN.integrable t)).congr (.of_forall fun ω ↦ ?_)
    simp
  exact sub_eq_zero.1 ((integral_sub hBint hjump).symm.trans hsum)

end StrictPast

end MeasureTheory
