/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.Predictable.StrictPast
public import TauCeti.Probability.Process.SingleJump.Basic
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.SingleJump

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
`S`, such as the left value `L_{S−}`, for which `B (η, ξ) 1_{S ≤ t}` is integrable for every time
`t`. By Hölder's inequality this holds in particular when `η 1_{S ≤ t} ∈ L^p` for every `t`. Then

`B (L, ξ 1_{[[S, ∞[[}) - B (L_S - η, ξ) 1_{[[S, ∞[[}`

is a martingale (`MeasureTheory.Martingale.bilin_singleJump_sub`), and
`E[B (L_t, ξ 1_{S ≤ t})] = E[B (L_S - η, ξ) 1_{S ≤ t}]`
(`MeasureTheory.Martingale.integral_bilin_singleJump`). In particular the product
`B (L, ξ 1_{[[S, ∞[[})` is itself a martingale when `L_S 1_{S < ∞}` is known strictly before `S`
(`MeasureTheory.Martingale.bilin_singleJump`). Nothing is asked of the integrability of `L_S` or of
the products on the whole event `{S < ∞}`.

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

section Product

variable [IsFiniteMeasure μ] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [CompleteSpace E] [CompleteSpace G]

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
  have hsub : μ[fun ω ↦ L t ω - stoppedProcess L S t ω | hρ.measurableSpace] =ᵐ[μ]
      μ[L t | hρ.measurableSpace] - μ[stoppedProcess L S t | hρ.measurableSpace] :=
    condExp_sub (hL.integrable t) hstop hρ.measurableSpace
  filter_upwards [condExp_bilin_of_stronglyMeasurable_right B
      ((hS.stronglyMeasurable_singleJump_min_const hξ t).mono hle) hint
      ((hL.integrable t).sub hstop),
    hsub,
    hL.stoppedValue_ae_eq_condExp_of_le_const' hprog hcont hρ
      fun _ ↦ max_le (min_le_right _ _) hst'] with ω h1 h2 h3
  rw [h1, h2, Pi.sub_apply, ← h3, condExp_of_stronglyMeasurable hρ.measurableSpace_le
    ((hprog.stronglyMeasurable_stoppedProcess_min_const hS t).mono hle) hstop]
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
  have hstop (t : ι) := hL.memLp_stoppedProcess hcont hS hp (hLp t)
  have hint (t : ι) :
      Integrable (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 ((hLp t).sub (hstop t)) (hξq t))
  have hadp : StronglyAdapted 𝓕
      fun t ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω) := fun t ↦
    B.continuous₂.comp_stronglyMeasurable <| ((hL.stronglyAdapted t).sub
      ((hprog.stronglyMeasurable_stoppedProcess_min_const hS t).mono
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

section StrictPast

variable [OrderBot ι] [CompleteSpace F] [CompleteSpace G] {η : Ω → E}

variable [IsFiniteMeasure μ] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [CompleteSpace E] [p.HolderConjugate q]

/-- **Product of a martingale with a centered jump.** Let `L` be a right-continuous martingale in
`L^p`, `S` a stopping time, and `ξ` known at time `S` with `ξ 1_{S < ∞}` in the dual `L^q` and
centered given the strict past of `S`. For every `η` known strictly before `S` such that
`B (η, ξ) 1_{S ≤ t}` is integrable for every time `t`, the process
`B (L, ξ 1_{[[S, ∞[[}) - B (L_S - η, ξ) 1_{[[S, ∞[[}` is a martingale. The
integrability holds for example when `η 1_{S ≤ t}` is in `L^p` for every `t`
(`MeasureTheory.MemLp.integrable_indicator_bilin`). With `η = L_{S−}` the correction is the product
of the jump of `L` at `S` with `ξ`. -/
theorem Martingale.bilin_singleJump_sub (B : E →L[ℝ] F →L[ℝ] G)
    (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hLp : ∀ t, MemLp (L t) p μ)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξq : MemLp ({ω | S ω < ⊤}.indicator ξ) q μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hη : StronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω < ⊤}.indicator η))
    (hint : ∀ t, Integrable (singleJump S (fun ω ↦ B (η ω) (ξ ω)) t) μ) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω) -
      singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω) 𝓕 μ := by
  have h1 := hL.bilin_sub_stoppedProcess_singleJump B hprog hcont hLp hS hξ fun t ↦ by
    simpa only [singleJump_indicator_lt_top] using hS.memLp_singleJump hξq t
  have h2 := martingale_singleJump_bilin B hS hξ hη
    (hξq.integrable (ENNReal.HolderConjugate.one_le q p)) hint hcond
  refine (congrArg (Martingale · 𝓕 μ) (funext₂ fun t ω ↦ ?_)).mpr (h1.add h2)
  exact bilin_singleJump_sub_singleJump B.toLinearMap₁₂ L S ξ η t ω

/-- **A martingale whose value at `S` is known strictly before `S` is orthogonal to the centered
jumps at `S`**. Let `L` be a right-continuous martingale in `L^p`, `S` a stopping time, and `ξ`
known at time `S` with `ξ 1_{S < ∞}` in the dual `L^q` and centered given the strict past of `S`. If
`L_S 1_{S < ∞}` is almost surely equal to a random variable of the strict past, then the product
`B (L, ξ 1_{[[S, ∞[[})` is a martingale. -/
theorem Martingale.bilin_singleJump (B : E →L[ℝ] F →L[ℝ] G)
    (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hLp : ∀ t, MemLp (L t) p μ)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξq : MemLp ({ω | S ω < ⊤}.indicator ξ) q μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hLS : AEStronglyMeasurable[𝓕.leftMeasurableSpace S]
      ({ω | S ω < ⊤}.indicator (stoppedValue L S)) μ) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω)) 𝓕 μ := by
  have hm : MeasurableSet[𝓕.leftMeasurableSpace S] {ω | S ω < ⊤} :=
    𝓕.measurable_leftMeasurableSpace S measurableSet_Iio
  have hae : {ω | S ω < ⊤}.indicator (hLS.mk _) =ᵐ[μ]
      {ω | S ω < ⊤}.indicator (stoppedValue L S) := by
    filter_upwards [hLS.ae_eq_mk] with ω hω
    by_cases h : ω ∈ {ω | S ω < ⊤}
    · rw [indicator_of_mem h, ← hω]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  -- At time `t`, the product at `S` is the product of the stopped martingale with the single jump.
  have hint (t : ι) : Integrable (fun ω ↦ B (stoppedProcess L S t ω) (singleJump S ξ t ω)) μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1
      (hL.memLp_stoppedProcess hcont hS (ENNReal.HolderConjugate.one_le p q) (hLp t))
      (by simpa only [singleJump_indicator_lt_top] using hS.memLp_singleJump hξq t))
  refine (hL.bilin_singleJump_sub B hprog hcont hLp hS hξ hξq hcond
    (hLS.stronglyMeasurable_mk.indicator hm) fun t ↦ (hint t).congr ?_).congr
      (fun t ↦ B.continuous₂.comp_stronglyMeasurable
        ((hL.stronglyAdapted t).prodMk (stronglyAdapted_singleJump hS hξ t))) fun t ↦ ?_
  · filter_upwards [hae] with ω hω
    rcases le_or_gt (S ω) t with h | h
    · have h' : ω ∈ {ω | S ω < ⊤} := h.trans_lt (WithTop.coe_lt_top t)
      rw [indicator_of_mem h', indicator_of_mem h'] at hω
      simp [h, hω, stoppedProcess_eq_of_ge h, stoppedValue]
    · simp [h]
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
    (hint : ∀ t, Integrable (singleJump S (fun ω ↦ B (η ω) (ξ ω)) t) μ) (t : ι) :
    ∫ ω, B (L t ω) (singleJump S ξ t ω) ∂μ =
      ∫ ω, singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω ∂μ := by
  have hN := hL.bilin_singleJump_sub B hprog hcont hLp hS hξ hξq hcond hη hint
  -- The martingale `hN` vanishes at time `⊥`, since `ξ` vanishes almost surely on `{S = ⊥}`.
  have h0 : (fun ω ↦ B (L ⊥ ω) (singleJump S ξ ⊥ ω) -
      singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) ⊥ ω) =ᵐ[μ] 0 := by
    filter_upwards [hS.ae_eq_zero_of_eq_bot_of_condExp_eq_zero hξ
      (hξq.integrable (ENNReal.HolderConjugate.one_le q p)) hcond] with ω hω
    by_cases h : S ω ≤ (⊥ : ι)
    · simp [singleJump_of_le h, hω (le_bot_iff.1 h)]
    · simp [singleJump_of_not_le h]
  have hsum := hN.setIntegral_eq (bot_le : ⊥ ≤ t) (@MeasurableSet.univ Ω (𝓕 ⊥))
  rw [setIntegral_univ, setIntegral_univ, integral_eq_zero_of_ae h0] at hsum
  have hBint : Integrable (fun ω ↦ B (L t ω) (singleJump S ξ t ω)) μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hLp t)
      (by simpa only [singleJump_indicator_lt_top] using hS.memLp_singleJump hξq t))
  have hjump : Integrable
      (singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t) μ := by
    refine (hBint.sub (hN.integrable t)).congr (.of_forall fun ω ↦ ?_)
    simp
  exact sub_eq_zero.1 ((integral_sub hBint hjump).symm.trans hsum.symm)

end StrictPast

end MeasureTheory
