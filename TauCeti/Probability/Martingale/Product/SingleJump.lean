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
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.SingleJump

/-!
# The product of a martingale with a single jump

Let `L` be a right-continuous martingale, `S` a stopping time and `ξ` a random variable known at
time `S`, and let `B` be a continuous bilinear map. This file studies the product of `L` with the
single-jump process `ξ 1_{[[S, ∞[[}` (`MeasureTheory.singleJump S ξ`).

After time `S` the product grows only through the increments of `L`, so subtracting the product at
time `S` leaves a martingale: `B (L - L^S, ξ 1_{[[S, ∞[[})` is a martingale as soon as it is
integrable at every time (`MeasureTheory.Martingale.bilin_sub_stoppedProcess_singleJump`), without
any centering of `ξ`.

What happens at time `S` itself is controlled by the strict past `𝓕_{S−}`. Suppose moreover that
`ξ 1_{S < ∞}` is integrable and centered given `𝓕_{S−}`, and let `η` be a random variable known
strictly before `S`, such as the left value `L_{S−}`, for which `B (η, ξ) 1_{S ≤ t}` is integrable
for every time `t`. Then

`B (L, ξ 1_{[[S, ∞[[}) - B (L_S - η, ξ) 1_{[[S, ∞[[}`

is a martingale (`MeasureTheory.Martingale.bilin_singleJump_sub`), and
`E[B (L_t, ξ 1_{S ≤ t})] = E[B (L_S - η, ξ) 1_{S ≤ t}]`
(`MeasureTheory.Martingale.integral_bilin_singleJump`), where integrability of the products is only
needed at the time `t`, and `η` and `ξ` only need to be known up to null sets. In particular the
product `B (L, ξ 1_{[[S, ∞[[})` is itself a martingale when `L_S 1_{S < ∞}` is known strictly before
`S` (`MeasureTheory.Martingale.bilin_singleJump`). Nothing is asked of the integrability of the
products on the whole event `{S < ∞}`.

By Hölder's inequality, the product `B (L_t - L_S, ξ) 1_{S ≤ t}` is integrable when `L_t ∈ L^p` and
`ξ 1_{S ≤ t} ∈ L^q` with `1/p + 1/q = 1`. Each result has a version under these hypotheses, whose
name ends in `_of_memLp`. The terminal value `ξ 1_{S < ∞}` need not be in `L^q`.

The martingale `L` is assumed to be strongly progressive only where the process of the conclusion
contains `L^S` or `L_S`, which has to be adapted.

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

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- If `ρ ≤ t` is a stopping time and `X` is known at time `ρ`, up to a null set, then
`B (L_t - L_ρ, X)` is centered given the past of `ρ`, as soon as it is integrable. This only uses
optional sampling for integrals, so `L` need not be progressive. -/
private theorem Martingale.condExp_bilin_sub_stoppedValue_eq_zero [Nonempty ι]
    (B : E →L[ℝ] F →L[ℝ] G) (hL : Martingale L 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ)
    {t : ι} (hρt : ∀ ω, ρ ω ≤ t) {X : Ω → F} (hX : AEStronglyMeasurable[hρ.measurableSpace] X μ)
    (hint : Integrable (fun ω ↦ B (L t ω - stoppedValue L ρ ω) (X ω)) μ) :
    μ[fun ω ↦ B (L t ω - stoppedValue L ρ ω) (X ω) | hρ.measurableSpace] =ᵐ[μ] 0 :=
  TauCeti.MeasureTheory.condExp_bilin_eq_zero_of_condExp_eq_zero B.flip hX hint
    ((hL.integrable t).sub (hL.integrable_stoppedValue hcont hρ hρt))
    (hL.condExp_sub_stoppedValue_ae_eq_zero hcont hρ hρt)

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The increments of the process `B (L_t - L_S, ξ) 1_{S ≤ t}` between `s` and `t` are centered
given `𝓕 s`. The process need not be adapted, since `L` is not assumed to be progressive. -/
private theorem Martingale.condExp_bilin_sub_stoppedProcess_singleJump_sub_eq_zero [Nonempty ι]
    (B : E →L[ℝ] F →L[ℝ] G) (hL : Martingale L 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω))
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hinc : ∀ t, Integrable
      (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) μ) {s t : ι}
    (hst : s ≤ t) :
    μ[(fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) -
      (fun ω ↦ B (L s ω - stoppedProcess L S s ω) (singleJump S ξ s ω)) | 𝓕 s] =ᵐ[μ] 0 := by
  -- Condition first on the past of `ρ = max (min S t) s`, which contains `𝓕 s`.
  have hρ := (hS.min_const t).max_const s
  have hst' : (s : WithTop ι) ≤ t := WithTop.coe_le_coe.2 hst
  have hle : (hS.min_const t).measurableSpace ≤ hρ.measurableSpace :=
    (hS.min_const t).measurableSpace_mono hρ fun _ ↦ le_max_left _ _
  -- The increment is `B (L_t - L_ρ, ξ) 1_{S ≤ t}`.
  have he : (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) -
      (fun ω ↦ B (L s ω - stoppedProcess L S s ω) (singleJump S ξ s ω)) =
      fun ω ↦ B (L t ω - stoppedValue L (fun ω ↦ max (min (S ω) t) s) ω) (singleJump S ξ t ω) := by
    ext ω
    rw [Pi.sub_apply]
    rcases le_or_gt (S ω) s with hSs | hsS
    · have h : max (min (S ω) t) (s : WithTop ι) = s := max_eq_right ((min_le_left _ _).trans hSs)
      rw [stoppedValue_of_eq (τ := fun ω ↦ max (min (S ω) t) s) h, singleJump_of_le hSs,
        singleJump_of_le (hSs.trans hst'), stoppedProcess_eq_of_ge hSs,
        stoppedProcess_eq_of_ge (hSs.trans hst')]
      simp
    · have h : max (min (S ω) t) (s : WithTop ι) = min (S ω) t := max_eq_left (le_min hsS.le hst')
      rw [singleJump_of_lt hsS, stoppedProcess, stoppedValue, h, min_comm]
      simp
  have hzero := hL.condExp_bilin_sub_stoppedValue_eq_zero B hcont hρ
    (fun _ ↦ max_le (min_le_right _ _) hst')
    ((hS.stronglyMeasurable_singleJump_min_const hξ t).mono hle).aestronglyMeasurable
    (he ▸ (hinc t).sub (hinc s))
  rw [he]
  exact (condExp_condExp_of_le (hρ.le_measurableSpace_of_const_le fun _ ↦ le_max_right _ _)
    hρ.measurableSpace_le).symm.trans ((condExp_congr_ae hzero).trans (.of_eq condExp_zero))

/-- **After the jump time, only the increments of the martingale matter.** Let `L` be a
right-continuous martingale, `S` a stopping time and `ξ` known at time `S`. The process
`B (L - L^S, ξ 1_{[[S, ∞[[})`, whose value at `t` is `B (L_t - L_S, ξ) 1_{S ≤ t}`, is a martingale
as soon as it is integrable at every time. No centering of `ξ` is required. See
`MeasureTheory.Martingale.bilin_sub_stoppedProcess_singleJump_of_memLp` for a sufficient condition
on `L` and `ξ` separately. -/
theorem Martingale.bilin_sub_stoppedProcess_singleJump [Nonempty ι]
    (B : E →L[ℝ] F →L[ℝ] G) (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω))
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hinc : ∀ t, Integrable
      (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) μ) :
    Martingale (fun t ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) 𝓕 μ := by
  have hadp : StronglyAdapted 𝓕
      fun t ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω) := fun t ↦
    B.continuous₂.comp_stronglyMeasurable <| ((hL.stronglyAdapted t).sub
      ((hprog.stronglyMeasurable_stoppedProcess_min_const hS t).mono
        ((hS.min_const t).measurableSpace_le_of_le_const fun _ ↦ min_le_right _ _))).prodMk
      (stronglyAdapted_singleJump hS hξ t)
  exact hadp.martingale_of_condExp_sub_eq_zero hinc fun _ _ hst ↦
    hL.condExp_bilin_sub_stoppedProcess_singleJump_sub_eq_zero B hcont hS hξ hinc hst

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The product `B (L_t - L_S, ξ) 1_{S ≤ t}` has mean zero as soon as it is integrable. This only
uses optional sampling for integrals, so `L` need not be progressive. -/
private theorem Martingale.integral_bilin_sub_stoppedProcess_singleJump [Nonempty ι]
    (B : E →L[ℝ] F →L[ℝ] G) (hL : Martingale L 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω))
    (hS : IsStoppingTime 𝓕 S)
    (hξ : AEStronglyMeasurable[hS.measurableSpace] ({ω | S ω < ⊤}.indicator ξ) μ) {t : ι}
    (hint : Integrable (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) μ) :
    ∫ ω, B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω) ∂μ = 0 := by
  have he : stoppedProcess L S t = stoppedValue L fun ω ↦ min (S ω) t := by
    simp only [stoppedProcess_eq_stoppedValue, min_comm]
  rw [he] at hint ⊢
  rw [← integral_condExp (hS.min_const t).measurableSpace_le]
  exact integral_eq_zero_of_ae (hL.condExp_bilin_sub_stoppedValue_eq_zero B hcont (hS.min_const t)
    (fun _ ↦ min_le_right _ _) (hS.aestronglyMeasurable_singleJump_min_const hξ t) hint)

omit [MeasurableSpace ι] [BorelSpace ι] [CompleteSpace G] in
/-- By Hölder's inequality, `B (L_t - L_S, ξ) 1_{S ≤ t}` is integrable if `L_t ∈ L^p` and
`ξ 1_{S ≤ t} ∈ L^q`. -/
private theorem Martingale.integrable_bilin_sub_stoppedProcess_singleJump [Nonempty ι]
    [p.HolderConjugate q] (B : E →L[ℝ] F →L[ℝ] G) (hL : Martingale L 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hS : IsStoppingTime 𝓕 S) {t : ι}
    (hLp : MemLp (L t) p μ) (hξq : MemLp (singleJump S ξ t) q μ) :
    Integrable (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) μ :=
  memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hLp.sub
    (hL.memLp_stoppedProcess hcont hS (ENNReal.HolderConjugate.one_le p q) hLp)) hξq)

/-- The increments of a right-continuous martingale `L` in `L^p` after a stopping time `S`,
multiplied by `ξ` known at time `S`, with the values of `ξ 1_{[[S, ∞[[}` in the dual `L^q`: the
process `B (L - L^S, ξ 1_{[[S, ∞[[})` is a martingale. This is
`MeasureTheory.Martingale.bilin_sub_stoppedProcess_singleJump` with the integrability given by
Hölder's inequality. -/
theorem Martingale.bilin_sub_stoppedProcess_singleJump_of_memLp [Nonempty ι] [p.HolderConjugate q]
    (B : E →L[ℝ] F →L[ℝ] G) (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hLp : ∀ t, MemLp (L t) p μ)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξq : ∀ t, MemLp (singleJump S ξ t) q μ) :
    Martingale (fun t ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) 𝓕 μ :=
  hL.bilin_sub_stoppedProcess_singleJump B hprog hcont hS hξ fun t ↦
    hL.integrable_bilin_sub_stoppedProcess_singleJump B hcont hS (hLp t) (hξq t)

end Product

section StrictPast

variable [OrderBot ι] [CompleteSpace F] [CompleteSpace G] {η : Ω → E}

variable [IsFiniteMeasure μ] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [CompleteSpace E]

/-- **Product of a martingale with a centered jump.** Let `L` be a right-continuous martingale, `S`
a stopping time, and `ξ` known at time `S` with `ξ 1_{S < ∞}` integrable and centered given the
strict past of `S`. Let `η` be known strictly before `S`. If `B (L_t - L_S, ξ) 1_{S ≤ t}` and
`B (η, ξ) 1_{S ≤ t}` are integrable for every time `t`, then the process
`B (L, ξ 1_{[[S, ∞[[}) - B (L_S - η, ξ) 1_{[[S, ∞[[}` is a martingale. With `η = L_{S−}` the
correction is the product of the jump of `L` at `S` with `ξ`. See
`MeasureTheory.Martingale.bilin_singleJump_sub_of_memLp` for `L` in `L^p` and `ξ` in `L^q`. -/
theorem Martingale.bilin_singleJump_sub (B : E →L[ℝ] F →L[ℝ] G)
    (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω))
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hη : StronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω < ⊤}.indicator η))
    (hinc : ∀ t, Integrable
      (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) μ)
    (hint : ∀ t, Integrable (singleJump S (fun ω ↦ B (η ω) (ξ ω)) t) μ) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω) -
      singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω) 𝓕 μ := by
  refine (congrArg (Martingale · 𝓕 μ) (funext₂ fun t ω ↦ ?_)).mpr
    ((hL.bilin_sub_stoppedProcess_singleJump B hprog hcont hS hξ hinc).add
      (martingale_singleJump_bilin B hS hξ hη hξint hint hcond))
  exact bilin_singleJump_sub_singleJump B.toLinearMap₁₂ L S ξ η t ω

/-- **Product of a martingale in `L^p` with a centered jump in `L^q`**, for Hölder conjugate
exponents: `MeasureTheory.Martingale.bilin_singleJump_sub` with the integrability of the increment
product given by Hölder's inequality. The jump `ξ 1_{S ≤ t}` is in `L^q` at every time `t`; its
terminal value `ξ 1_{S < ∞}` only needs to be integrable. The integrability of `B (η, ξ) 1_{S ≤ t}`
holds for example when `η 1_{S ≤ t}` is in `L^p`
(`MeasureTheory.MemLp.integrable_indicator_bilin`). -/
theorem Martingale.bilin_singleJump_sub_of_memLp [p.HolderConjugate q] (B : E →L[ℝ] F →L[ℝ] G)
    (hL : Martingale L 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 L)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hLp : ∀ t, MemLp (L t) p μ)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (hξq : ∀ t, MemLp (singleJump S ξ t) q μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hη : StronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω < ⊤}.indicator η))
    (hint : ∀ t, Integrable (singleJump S (fun ω ↦ B (η ω) (ξ ω)) t) μ) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω) -
      singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω) 𝓕 μ :=
  hL.bilin_singleJump_sub B hprog hcont hS hξ hξint hcond hη
    (fun t ↦ hL.integrable_bilin_sub_stoppedProcess_singleJump B hcont hS (hLp t) (hξq t)) hint

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **A martingale whose value at `S` is known strictly before `S` is orthogonal to the centered
jumps at `S`**. Let `L` be a right-continuous martingale, `S` a stopping time, and `ξ` known at time
`S` with `ξ 1_{S < ∞}` integrable and centered given the strict past of `S`. Suppose that
`B (L_t - L_S, ξ) 1_{S ≤ t}` and `B (L_S, ξ) 1_{S ≤ t}` are integrable for every time `t`. If
`L_S 1_{S < ∞}` is almost surely equal to a random variable of the strict past, then the product
`B (L, ξ 1_{[[S, ∞[[})` is a martingale. The martingale `L` need not be progressive. -/
theorem Martingale.bilin_singleJump (B : E →L[ℝ] F →L[ℝ] G)
    (hL : Martingale L 𝓕 μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω))
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hLS : AEStronglyMeasurable[𝓕.leftMeasurableSpace S]
      ({ω | S ω < ⊤}.indicator (stoppedValue L S)) μ)
    (hinc : ∀ t, Integrable
      (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) μ)
    (hint : ∀ t, Integrable (singleJump S (fun ω ↦ B (stoppedValue L S ω) (ξ ω)) t) μ) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω)) 𝓕 μ := by
  have hm : MeasurableSet[𝓕.leftMeasurableSpace S] {ω | S ω < ⊤} :=
    𝓕.measurable_leftMeasurableSpace S measurableSet_Iio
  -- The product at time `S` is almost surely equal to a centered jump `N`, which is a martingale.
  set N := singleJump S fun ω ↦ B (hLS.mk _ ω) (ξ ω)
  have hNae (t : ι) : singleJump S (fun ω ↦ B (stoppedValue L S ω) (ξ ω)) t =ᵐ[μ] N t := by
    filter_upwards [hLS.ae_eq_mk] with ω hω
    rcases le_or_gt (S ω) t with h | h
    · simp [N, h, ← hω, h.trans_lt (WithTop.coe_lt_top t)]
    · simp [N, h]
  have hN : Martingale N 𝓕 μ := martingale_singleJump_bilin B hS hξ
    (hLS.stronglyMeasurable_mk.indicator hm) hξint (fun t ↦ (hint t).congr (hNae t)) hcond
  set I := fun t ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)
  have hprod (t : ι) : (fun ω ↦ B (L t ω) (singleJump S ξ t ω)) =ᵐ[μ] I t + N t := by
    filter_upwards [hNae t] with ω hω
    have h0 : singleJump S (fun _ ↦ (0 : G)) t ω = 0 := congrFun₂ (singleJump_zero S) t ω
    simpa [I, ← hω, h0] using
      bilin_singleJump_sub_singleJump B.toLinearMap₁₂ L S ξ (stoppedValue L S) t ω
  refine StronglyAdapted.martingale_of_condExp_sub_eq_zero
    (fun t ↦ B.continuous₂.comp_stronglyMeasurable
      ((hL.stronglyAdapted t).prodMk (stronglyAdapted_singleJump hS hξ t)))
    (fun t ↦ ((hinc t).add (hN.integrable t)).congr (hprod t).symm) fun s t hst ↦ ?_
  refine (condExp_congr_ae (((hprod t).sub (hprod s)).trans
    (.of_eq (add_sub_add_comm (I t) (N t) (I s) (N s))))).trans ?_
  filter_upwards [condExp_add ((hinc t).sub (hinc s)) ((hN.integrable t).sub (hN.integrable s))
      (𝓕 s), hL.condExp_bilin_sub_stoppedProcess_singleJump_sub_eq_zero B hcont hS hξ hinc hst,
    hN.condExp_sub_ae_eq le_rfl hst] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  simp

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **A martingale in `L^p` whose value at `S` is known strictly before `S` is orthogonal to the
centered jumps in `L^q` at `S`**, for Hölder conjugate exponents:
`MeasureTheory.Martingale.bilin_singleJump` with the integrability of the products given by Hölder's
inequality. The jump `ξ 1_{S ≤ t}` is in `L^q` at every time `t`; its terminal value `ξ 1_{S < ∞}`
only needs to be integrable. -/
theorem Martingale.bilin_singleJump_of_memLp [p.HolderConjugate q] (B : E →L[ℝ] F →L[ℝ] G)
    (hL : Martingale L 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hLp : ∀ t, MemLp (L t) p μ)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (hξq : ∀ t, MemLp (singleJump S ξ t) q μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hLS : AEStronglyMeasurable[𝓕.leftMeasurableSpace S]
      ({ω | S ω < ⊤}.indicator (stoppedValue L S)) μ) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω)) 𝓕 μ := by
  refine hL.bilin_singleJump B hcont hS hξ hξint hcond hLS
    (fun t ↦ hL.integrable_bilin_sub_stoppedProcess_singleJump B hcont hS (hLp t) (hξq t))
    fun t ↦ ?_
  -- At time `t`, the product at `S` is the product of the stopped martingale with the single jump.
  refine (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hL.memLp_stoppedProcess hcont hS
    (ENNReal.HolderConjugate.one_le p q) (hLp t)) (hξq t))).congr (.of_forall fun ω ↦ ?_)
  rcases le_or_gt (S ω) t with h | h
  · simp [h, stoppedProcess_eq_of_ge h, stoppedValue]
  · simp [h]

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **Expected product of a martingale with a centered jump**, at a time `t`. Let `L` be a
right-continuous martingale and `S` a stopping time. Let `ξ 1_{S < ∞}` be integrable, centered given
the strict past of `S`, and almost surely equal to a random variable known at time `S`, and let
`η 1_{S < ∞}` be almost surely equal to a random variable known strictly before `S`. If
`B (L_t - L_S, ξ) 1_{S ≤ t}` and `B (η, ξ) 1_{S ≤ t}` are integrable at this time `t`, then
`E[B (L_t, ξ 1_{S ≤ t})] = E[B (L_S - η, ξ) 1_{S ≤ t}]`. The martingale need not be progressive. -/
theorem Martingale.integral_bilin_singleJump (B : E →L[ℝ] F →L[ℝ] G)
    (hL : Martingale L 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) (hS : IsStoppingTime 𝓕 S)
    (hξ : AEStronglyMeasurable[hS.measurableSpace] ({ω | S ω < ⊤}.indicator ξ) μ)
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hη : AEStronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω < ⊤}.indicator η) μ) {t : ι}
    (hinc : Integrable (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) μ)
    (hint : Integrable (singleJump S (fun ω ↦ B (η ω) (ξ ω)) t) μ) :
    ∫ ω, B (L t ω) (singleJump S ξ t ω) ∂μ =
      ∫ ω, singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω ∂μ := by
  have h1 := hL.integral_bilin_sub_stoppedProcess_singleJump B hcont hS hξ hinc
  have h2 : ∫ ω, singleJump S (fun ω ↦ B (η ω) (ξ ω)) t ω ∂μ = 0 := by
    rw [← integral_condExp hS.leftMeasurableSpace_le_ambient]
    exact integral_eq_zero_of_ae (condExp_singleJump_bilin_eq_zero B hη hξint hcond hint)
  set f := fun ω ↦ B (L t ω) (singleJump S ξ t ω)
  set g := singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t
  have hfg : f - g = (fun ω ↦ B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω)) +
      singleJump S (fun ω ↦ B (η ω) (ξ ω)) t :=
    funext fun ω ↦ bilin_singleJump_sub_singleJump B.toLinearMap₁₂ L S ξ η t ω
  have hsub : Integrable (f - g) μ := hfg ▸ hinc.add hint
  have hzero : ∫ ω, (f - g) ω ∂μ = 0 := by
    rw [hfg, integral_add' hinc hint, h1, h2, add_zero]
  -- The difference is integrable, so both sides are integrable, or both integrals are zero.
  by_cases hg : Integrable g μ
  · have hf : Integrable f μ := by simpa using hsub.add hg
    exact sub_eq_zero.1 ((integral_sub' hf hg).symm.trans hzero)
  · rw [integral_undef hg, integral_undef fun hf ↦ hg (sub_sub_cancel f g ▸ hf.sub hsub)]

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **Expected product of a martingale with a centered jump** at a time `t` for which `L_t ∈ L^p`
and `ξ 1_{S ≤ t}` is in the dual `L^q`: `MeasureTheory.Martingale.integral_bilin_singleJump` with
the integrability of the increment product given by Hölder's inequality. Nothing is asked of the
moments of `L` and of the jump at other times, beyond the integrability of `ξ 1_{S < ∞}`. -/
theorem Martingale.integral_bilin_singleJump_of_memLp [p.HolderConjugate q]
    (B : E →L[ℝ] F →L[ℝ] G) (hL : Martingale L 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (L · ω)) {t : ι} (hLp : MemLp (L t) p μ)
    (hS : IsStoppingTime 𝓕 S)
    (hξ : AEStronglyMeasurable[hS.measurableSpace] ({ω | S ω < ⊤}.indicator ξ) μ)
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ) (hξq : MemLp (singleJump S ξ t) q μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0)
    (hη : AEStronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω < ⊤}.indicator η) μ)
    (hint : Integrable (singleJump S (fun ω ↦ B (η ω) (ξ ω)) t) μ) :
    ∫ ω, B (L t ω) (singleJump S ξ t ω) ∂μ =
      ∫ ω, singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω ∂μ :=
  hL.integral_bilin_singleJump B hcont hS hξ hξint hcond hη
    (hL.integrable_bilin_sub_stoppedProcess_singleJump B hcont hS hLp hξq) hint

end StrictPast

end MeasureTheory
