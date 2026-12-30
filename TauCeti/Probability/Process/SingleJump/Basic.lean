/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Process.StopIndicator
public import TauCeti.Topology.Order.Cadlag
import TauCeti.Order.WithBot

/-!
# Processes with a single jump

For a random time `S : Ω → WithTop ι` and a random variable `ξ : Ω → E`, the process
`MeasureTheory.singleJump S ξ` is `ξ 1_{[[S, ∞[[}`: it is `0` strictly before `S` and equal to `ξ`
from `S` on. It is the elementary pure-jump process. Subtracting `singleJump τ (ΔX_τ)` from the
stopped process `X^τ` removes the jump of `X` at `τ`, which is how a process is stopped strictly
before a random time, and sums of single jumps at successive times build the pure-jump parts of
semimartingales.

Every path is a step function with at most one step, so the path properties hold for every random
time and every `ξ`, without any measurability:

* the paths are càdlàg (`MeasureTheory.isCadlag_singleJump`), converge to `ξ 1_{S < t}` at `t` from
  the left (`MeasureTheory.tendsto_singleJump_nhdsLT`) and have limit `ξ 1_{S < ∞}` at infinity
  (`MeasureTheory.tendsto_singleJump_atTop`);
* the value at the predecessor of `t` is also `ξ 1_{S < t}`
  (`MeasureTheory.singleJump_of_covBy`), and the value at `t` is `ξ 1_{S < t} + ξ 1_{S = t}`
  (`MeasureTheory.singleJump_eq_indicator_lt_add_indicator_eq`), so the jump at `t` is
  `ξ 1_{S = t}`, almost surely for any process indistinguishable from the single-jump process
  (`ProbabilityTheory.Indistinguishable.ae_jump_singleJump`);
* the total variation of a path is at most `‖ξ‖` (`MeasureTheory.eVariationOn_singleJump_le`);
* stopping at `τ` keeps the jump exactly on the event `{S ≤ τ}`
  (`MeasureTheory.stoppedProcess_singleJump`), and stopping at `τ` while killing the process where
  `τ = ⊥` keeps it exactly on `{⊥ < τ, S ≤ τ}` (`MeasureTheory.stopIndicator_singleJump`);
* a product `B (L, ξ 1_{[[S, ∞[[})` with another process `L` is the sum of `B (L_S, ξ) 1_{[[S, ∞[[}`
  and of the product with the increments `L - L^S` after `S`, and the value `L_S` can be split at an
  arbitrary `η` (`MeasureTheory.bilin_singleJump_sub_singleJump`).

If `S` is a deterministic time `s`, the path is the indicator function `ξ 1_{[s, ∞)}`
(`MeasureTheory.singleJump_coe_apply`).

Measurability enters when `S` is a stopping time. The process is then in `L^p`, or integrable, at
every time as soon as `ξ` is (`MeasureTheory.IsStoppingTime.memLp_singleJump`,
`MeasureTheory.IsStoppingTime.integrable_singleJump`), and the integrals of `ξ 1_{S < ∞}` and of the
process at time `t` differ by the integral of `ξ 1_{S < ∞}` over `{t < S}`
(`MeasureTheory.IsStoppingTime.setIntegral_indicator_lt_top_sub_singleJump`). If moreover `ξ` is
measurable with respect to the σ-algebra `𝓕_S` of events known at time `S`, then `singleJump S ξ`
is adapted
(`MeasureTheory.stronglyAdapted_singleJump`), and its value at time `t` is already known at time
`min S t` (`MeasureTheory.IsStoppingTime.stronglyMeasurable_singleJump_min_const`). The latter also
holds up to null sets (`MeasureTheory.IsStoppingTime.aestronglyMeasurable_singleJump_min_const`).

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, 1992.

## Provenance

The definition of `singleJump` and the statements of its basic properties follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: files
`BrownianMotion/GeneralTheory/MartingalePredictable.lean` and
`BrownianMotion/MartingaleStructure/PredictableJump.lean` by Rémy Degenne. No code was copied; the
proofs are written from the mathematics.
-/

public section

open Filter ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E F : Type*}

section Values

variable [LE ι] [Zero E] {S : Ω → WithTop ι} {ξ η : Ω → E} {t : ι} {ω : Ω}

/-- The process `ξ 1_{[[S, ∞[[}` with a single jump, of size `ξ`, at the random time `S`: it is `0`
strictly before `S` and `ξ` from `S` on. -/
noncomputable def singleJump (S : Ω → WithTop ι) (ξ : Ω → E) : ι → Ω → E :=
  fun t ↦ {ω | S ω ≤ t}.indicator ξ

/-- At time `t`, the single-jump process is `ξ` restricted to the event `{S ≤ t}`. -/
theorem singleJump_eq_indicator (S : Ω → WithTop ι) (ξ : Ω → E) (t : ι) :
    singleJump S ξ t = {ω | S ω ≤ t}.indicator ξ := (rfl)

/-- The value of the single-jump process at `(t, ω)`. -/
theorem singleJump_apply (S : Ω → WithTop ι) (ξ : Ω → E) (t : ι) (ω : Ω)
    [Decidable (S ω ≤ t)] : singleJump S ξ t ω = if S ω ≤ t then ξ ω else 0 := by
  classical
  simp [singleJump_eq_indicator, indicator_apply]

/-- From time `S` on, the single-jump process is `ξ`. -/
@[simp]
theorem singleJump_of_le (h : S ω ≤ t) : singleJump S ξ t ω = ξ ω :=
  indicator_of_mem (s := {ω | S ω ≤ t}) h ξ

/-- The single-jump process vanishes at the times `t` for which `S ≤ t` fails. -/
@[simp]
theorem singleJump_of_not_le (h : ¬ S ω ≤ t) : singleJump S ξ t ω = 0 :=
  indicator_of_notMem (s := {ω | S ω ≤ t}) h ξ

/-- On the paths where `S = ∞` there is no jump. -/
theorem singleJump_of_eq_top (h : S ω = ⊤) : singleJump S ξ t ω = 0 :=
  singleJump_of_not_le (by simp [h])

/-- The single-jump process of a jump which never occurs is zero. -/
@[simp]
theorem singleJump_const_top (ξ : Ω → E) : singleJump (fun _ ↦ (⊤ : WithTop ι)) ξ = 0 :=
  funext₂ fun _ _ ↦ singleJump_of_eq_top rfl

/-- The single-jump process of a jump at the initial time is constant in time. -/
@[simp]
theorem singleJump_const_bot [OrderBot ι] (ξ : Ω → E) :
    singleJump (fun _ ↦ (⊥ : WithTop ι)) ξ = fun _ ↦ ξ :=
  funext₂ fun _ _ ↦ singleJump_of_le bot_le

/-- The single-jump process depends on `ξ` only through its values on `{S < ∞}`. -/
theorem singleJump_congr (h : ∀ ω, S ω ≠ ⊤ → ξ ω = η ω) : singleJump S ξ = singleJump S η := by
  ext t ω
  by_cases hS : S ω = ⊤
  · rw [singleJump_of_eq_top hS, singleJump_of_eq_top hS]
  · simp only [singleJump_eq_indicator, indicator, h ω hS]

/-- Restricting the jump to an event restricts the process to that event. -/
theorem singleJump_indicator (S : Ω → WithTop ι) (A : Set Ω) (ξ : Ω → E) (t : ι) :
    singleJump S (A.indicator ξ) t = A.indicator (singleJump S ξ t) := by
  simp only [singleJump_eq_indicator, indicator_indicator, inter_comm]

/-- A single-jump process with zero jump is zero. -/
@[simp]
theorem singleJump_zero (S : Ω → WithTop ι) : singleJump S (0 : Ω → E) = 0 :=
  funext fun _ ↦ indicator_zero' _

/-- A map preserving `0` can be applied to a single-jump process by applying it to the jump. -/
theorem singleJump_comp [Zero F] (S : Ω → WithTop ι) (ξ : Ω → E) {g : E → F} (hg : g 0 = 0)
    (t : ι) : singleJump S (g ∘ ξ) t = g ∘ singleJump S ξ t :=
  indicator_comp_of_zero hg

end Values

/-- Strictly before time `S`, the single-jump process vanishes. -/
@[simp]
theorem singleJump_of_lt [Preorder ι] [Zero E] {S : Ω → WithTop ι} {ξ : Ω → E} {t : ι} {ω : Ω}
    (h : t < S ω) : singleJump S ξ t ω = 0 :=
  singleJump_of_not_le h.not_ge

/-- The path of a process with a single jump at the deterministic time `s` is the step function
`ξ ω 1_{[s, ∞)}`. -/
theorem singleJump_coe_apply [Preorder ι] [Zero E] (s : ι) (ξ : Ω → E) (t : ι) (ω : Ω) :
    singleJump (fun _ ↦ (s : WithTop ι)) ξ t ω = (Ici s).indicator (fun _ ↦ ξ ω) t := by
  classical
  simp [singleJump_apply, indicator_apply]

/-- Restricting the jump to `{S < ∞}` does not change the single-jump process. -/
@[simp]
theorem singleJump_indicator_lt_top [Preorder ι] [Zero E] (S : Ω → WithTop ι) (ξ : Ω → E) :
    singleJump S ({ω | S ω < ⊤}.indicator ξ) = singleJump S ξ :=
  singleJump_congr fun _ hω ↦ indicator_of_mem (WithTop.lt_top_iff_ne_top.2 hω) ξ

section Algebra

variable [LE ι]

/-- The single-jump process is additive in the jump. -/
@[simp]
theorem singleJump_add [AddZeroClass E] (S : Ω → WithTop ι) (ξ η : Ω → E) :
    singleJump S (ξ + η) = singleJump S ξ + singleJump S η :=
  funext fun _ ↦ indicator_add' _ _ _

/-- The single-jump process of an opposite jump. -/
@[simp]
theorem singleJump_neg [NegZeroClass E] (S : Ω → WithTop ι) (ξ : Ω → E) :
    singleJump S (-ξ) = -singleJump S ξ :=
  funext fun t ↦ singleJump_comp S ξ neg_zero t

/-- The single-jump process of a difference of jumps. -/
@[simp]
theorem singleJump_sub [SubNegZeroMonoid E] (S : Ω → WithTop ι) (ξ η : Ω → E) :
    singleJump S (ξ - η) = singleJump S ξ - singleJump S η := by
  simp only [sub_eq_add_neg, singleJump_add, singleJump_neg]

/-- The single-jump process of a scalar multiple of a jump. -/
@[simp]
theorem singleJump_const_smul {R : Type*} [Zero E] [SMulZeroClass R E] (S : Ω → WithTop ι) (c : R)
    (ξ : Ω → E) : singleJump S (c • ξ) = c • singleJump S ξ :=
  funext fun _ ↦ indicator_const_smul _ _ _

end Algebra

section Stopping

variable [LinearOrder ι] [Zero E]

/-- Stopping a single-jump process at a random time `τ` keeps the jump exactly on `{S ≤ τ}`. -/
theorem stoppedProcess_singleJump [Nonempty ι] (S τ : Ω → WithTop ι) (ξ : Ω → E) :
    stoppedProcess (singleJump S ξ) τ = singleJump S ({ω | S ω ≤ τ ω}.indicator ξ) := by
  classical
  ext t ω
  rw [stoppedProcess_apply, singleJump_apply, singleJump_apply, WithTop.coe_untopA_min,
    indicator_apply]
  simp only [le_min_iff, mem_ofPred_eq, ite_and]

/-- Stopping a single-jump process at a random time `τ`, and killing it where `τ = ⊥`, keeps the
jump exactly on `{⊥ < τ, S ≤ τ}`. -/
theorem stopIndicator_singleJump [OrderBot ι] (S τ : Ω → WithTop ι) (ξ : Ω → E) :
    stopIndicator τ (singleJump S ξ) = singleJump S ({ω | ⊥ < τ ω ∧ S ω ≤ τ ω}.indicator ξ) := by
  ext1 t
  rw [stopIndicator_eq_indicator, stoppedProcess_singleJump, ← singleJump_indicator,
    indicator_indicator]
  rfl

/-- The product of a process `L` with a single-jump process, for a bilinear map `B`: up to the
product at time `S`, it is the product with the increment `L - L^S`. The value `L_S` is split at an
arbitrary `η`, for example the left value `L_{S-}`; then the subtracted term is the product of the
jump of `L` at `S` with `ξ`. -/
theorem bilin_singleJump_sub_singleJump {R E F G : Type*} [CommSemiring R] [AddCommGroup E]
    [Module R E] [AddCommMonoid F] [Module R F] [AddCommGroup G] [Module R G] [Nonempty ι]
    (B : E →ₗ[R] F →ₗ[R] G) (L : ι → Ω → E) (S : Ω → WithTop ι) (ξ : Ω → F) (η : Ω → E) (t : ι)
    (ω : Ω) :
    B (L t ω) (singleJump S ξ t ω) -
        singleJump S (fun ω ↦ B (stoppedValue L S ω - η ω) (ξ ω)) t ω =
      B (L t ω - stoppedProcess L S t ω) (singleJump S ξ t ω) +
        singleJump S (fun ω ↦ B (η ω) (ξ ω)) t ω := by
  rcases le_or_gt (S ω) t with h | h
  · simp only [singleJump_of_le h, stoppedProcess_eq_of_ge h, stoppedValue, map_sub,
      LinearMap.sub_apply]
    abel
  · simp [h]

end Stopping

section Paths

variable {S : Ω → WithTop ι}

/-- Every path of a single-jump process is càdlàg. -/
theorem isCadlag_singleJump [LinearOrder ι] [TopologicalSpace ι] [OrderClosedTopology ι]
    [TopologicalSpace E] [Zero E] (S : Ω → WithTop ι) (ξ : Ω → E) (ω : Ω) :
    IsCadlag (singleJump S ξ · ω) := by
  classical
  cases hS : S ω with
  | top => simpa only [singleJump_of_eq_top hS] using IsCadlag.const
  | coe a => simpa [singleJump_apply, hS] using TauCeti.isCadlag_ite_le a (ξ ω) 0

/-- A single-jump process converges to `ξ 1_{S < t}` at `t` from the left. -/
theorem tendsto_singleJump_nhdsLT [LinearOrder ι] [TopologicalSpace ι] [OrderClosedTopology ι]
    [TopologicalSpace E] [Zero E] (S : Ω → WithTop ι) (ξ : Ω → E) (t : ι) (ω : Ω) :
    Tendsto (singleJump S ξ · ω) (𝓝[<] t) (𝓝 ({ω | S ω < t}.indicator ξ ω)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : S ω < t
  · lift S ω to ι using h.ne_top with a ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (WithTop.coe_lt_coe.1 h))] with s hs
    rw [singleJump_of_le (ha ▸ WithTop.coe_le_coe.2 (mem_Ioi.1 hs).le),
      indicator_of_mem (by simpa [← ha] using h)]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [singleJump_of_lt ((WithTop.coe_lt_coe.2 hs).trans_le (not_lt.1 h)),
      indicator_of_notMem (by simpa using h)]

/-- If `r` is the predecessor of `t`, the value at `r` of a single-jump process is `ξ 1_{S < t}`. -/
theorem singleJump_of_covBy [LinearOrder ι] [Zero E] (S : Ω → WithTop ι) (ξ : Ω → E) (ω : Ω)
    {r t : ι} (hr : r ⋖ t) : singleJump S ξ r ω = {ω | S ω < t}.indicator ξ ω := by
  simp_rw [(WithTop.coe_covBy_coe.2 hr).lt_iff_le_left, singleJump_eq_indicator]

/-- The value at `t` of a single-jump process is the sum of `ξ 1_{S < t}`, its value just before
`t`, and of `ξ 1_{S = t}`, its jump at `t`. -/
theorem singleJump_eq_indicator_lt_add_indicator_eq [PartialOrder ι] [AddZeroClass E]
    (S : Ω → WithTop ι) (ξ : Ω → E) (t : ι) (ω : Ω) :
    singleJump S ξ t ω = {ω | S ω < t}.indicator ξ ω + {ω | S ω = t}.indicator ξ ω := by
  classical
  rcases eq_or_ne (S ω) t with h | h
  · simp [h]
  · simp [singleJump_apply, indicator_apply, lt_iff_le_and_ne, h]

/-- **The jumps of a single-jump process.** Almost surely, the path of a process indistinguishable
from `ξ 1_{[[S, ∞[[}` jumps by `ξ 1_{S = t}` at every time `t`. The jump is given by the left limit,
and by the value at the predecessor of `t` if there is one. -/
theorem _root_.ProbabilityTheory.Indistinguishable.ae_jump_singleJump [LinearOrder ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [AddGroup E] [TopologicalSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {ξ : Ω → E}
    (hX : X ≡ᵐ[P] singleJump S ξ) :
    ∀ᵐ ω ∂P, ∀ t : ι,
      Tendsto (X · ω) (𝓝[<] t) (𝓝 (X t ω - {ω | S ω = t}.indicator ξ ω)) ∧
      ∀ r, r ⋖ t → X r ω = X t ω - {ω | S ω = t}.indicator ξ ω := by
  filter_upwards [hX] with ω hω t
  have h : X t ω - {ω | S ω = t}.indicator ξ ω = {ω | S ω < t}.indicator ξ ω := by
    rw [hω, singleJump_eq_indicator_lt_add_indicator_eq, add_sub_cancel_right]
  rw [h]
  simp only [hω]
  exact ⟨tendsto_singleJump_nhdsLT S ξ t ω, fun r hr ↦ singleJump_of_covBy S ξ ω hr⟩

/-- The limit at infinity of a single-jump process is `ξ 1_{S < ∞}`; the limit is attained as soon
as the jump has occurred. -/
theorem tendsto_singleJump_atTop [Preorder ι] [TopologicalSpace E] [Zero E] (S : Ω → WithTop ι)
    (ξ : Ω → E) (ω : Ω) :
    Tendsto (singleJump S ξ · ω) atTop (𝓝 ({ω | S ω < ⊤}.indicator ξ ω)) := by
  have hmono : Monotone fun t : ι ↦ {ω | S ω ≤ t} := fun _ _ hst _ hω ↦
    le_trans hω (WithTop.coe_le_coe.2 hst)
  rw [← WithTop.iUnion_setOf_le_coe]
  exact (hmono.tendsto_indicator _ ξ ω).mono_right (pure_le_nhds _)

/-- The total variation of a path of a single-jump process is at most the norm of its jump. -/
theorem eVariationOn_singleJump_le [LinearOrder ι] [SeminormedAddGroup E] (S : Ω → WithTop ι)
    (ξ : Ω → E) (ω : Ω) (s : Set ι) : eVariationOn (singleJump S ξ · ω) s ≤ ‖ξ ω‖ₑ := by
  classical
  -- The path is the monotone step function `1_{[S ω, ∞)}` followed by a map on `{0, 1}`.
  let g : ι → ℝ := fun t ↦ if S ω ≤ t then 1 else 0
  let f : ℝ → E := fun x ↦ if x = 1 then ξ ω else 0
  have hg : Monotone g := fun a b hab ↦ by
    by_cases ha : S ω ≤ a
    · simp [g, ha, ha.trans (WithTop.coe_le_coe.2 hab)]
    · simp only [g, ha, ite_false]
      split_ifs <;> simp
  have hfg : (singleJump S ξ · ω) = f ∘ g := by
    ext t
    by_cases h : S ω ≤ t <;> simp [f, g, h]
  calc eVariationOn (singleJump S ξ · ω) s = eVariationOn (f ∘ g) s := by rw [hfg]
    _ ≤ eVariationOn f {0, 1} := eVariationOn.comp_le_of_monotoneOn f g (hg.monotoneOn s)
        fun t _ ↦ by by_cases h : S ω ≤ t <;> simp [g, h]
    _ = ‖ξ ω‖ₑ := by simp [eVariationOn.pair, f, eNorm_eq_nnNorm]

/-- The paths of a single-jump process have bounded variation. -/
theorem boundedVariationOn_singleJump [LinearOrder ι] [SeminormedAddGroup E]
    (S : Ω → WithTop ι) (ξ : Ω → E) (ω : Ω) (s : Set ι) :
    BoundedVariationOn (singleJump S ξ · ω) s :=
  ((eVariationOn_singleJump_le S ξ ω s).trans_lt eNorm_lt_top).ne

end Paths

section Norm

variable [LE ι]

/-- The norm of a single-jump process is at most the norm of its jump. -/
theorem norm_singleJump_le [SeminormedAddGroup E] (S : Ω → WithTop ι) (ξ : Ω → E) (t : ι) (ω : Ω) :
    ‖singleJump S ξ t ω‖ ≤ ‖ξ ω‖ :=
  norm_indicator_le_norm_self _ _

end Norm

namespace IsStoppingTime

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι] [TopologicalSpace E]
  [ESeminormedAddMonoid E] {𝓕 : Filtration ι mΩ} {S : Ω → WithTop ι} {ξ : Ω → E}

/-- At every time, the `L^p` seminorm of a single jump at a stopping time is at most that of its
size. -/
theorem eLpNorm_singleJump_le (hS : IsStoppingTime 𝓕 S) (ξ : Ω → E) (p : ℝ≥0∞) (t : ι) :
    eLpNorm (singleJump S ξ t) p μ ≤ eLpNorm ξ p μ :=
  eLpNorm_indicator_le ξ (𝓕.le t _ (hS.measurableSet_le t)).nullMeasurableSet

/-- A single jump at a stopping time is in `L^p` at every time if its size is. -/
theorem memLp_singleJump {p : ℝ≥0∞} (hS : IsStoppingTime 𝓕 S) (hξ : MemLp ξ p μ) (t : ι) :
    MemLp (singleJump S ξ t) p μ :=
  hξ.indicator (𝓕.le t _ (hS.measurableSet_le t)).nullMeasurableSet

/-- A single jump at a stopping time is integrable at every time if its size is. -/
theorem integrable_singleJump (hS : IsStoppingTime 𝓕 S) (hξ : Integrable ξ μ) (t : ι) :
    Integrable (singleJump S ξ t) μ :=
  hξ.indicator (𝓕.le t _ (hS.measurableSet_le t))

/-- Over any set `A`, the integral of the terminal value `ξ 1_{S < ∞}` of a single-jump process
minus the integral of its value at time `t` is the integral of `ξ 1_{S < ∞}` over `A ∩ {t < S}`. -/
theorem setIntegral_indicator_lt_top_sub_singleJump {ι E : Type*} [LinearOrder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ} {S : Ω → WithTop ι} {ξ : Ω → E}
    {A : Set Ω} (hS : IsStoppingTime 𝓕 S)
    (hint : IntegrableOn ({ω | S ω < ⊤}.indicator ξ) A μ) (t : ι) :
    ∫ ω in A, {ω | S ω < ⊤}.indicator ξ ω ∂μ - ∫ ω in A, singleJump S ξ t ω ∂μ =
      ∫ ω in A ∩ {ω | t < S ω}, {ω | S ω < ⊤}.indicator ξ ω ∂μ := by
  have hle : MeasurableSet {ω | S ω ≤ t} := 𝓕.le t _ (hS.measurableSet_le t)
  have hlt : A ∩ {ω | t < S ω} = A \ {ω | S ω ≤ t} := by ext; simp
  rw [← singleJump_indicator_lt_top, singleJump_eq_indicator, setIntegral_indicator hle, hlt,
    ← integral_inter_add_sdiff hle hint, add_sub_cancel_left]

end IsStoppingTime

/-- A single jump at a stopping time `S`, whose size is known at time `S`, is an adapted process. -/
theorem stronglyAdapted_singleJump {mΩ : MeasurableSpace Ω} [LinearOrder ι] [TopologicalSpace E]
    [Zero E] {𝓕 : Filtration ι mΩ} {S : Ω → WithTop ι} {ξ : Ω → E} (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ) : StronglyAdapted 𝓕 (singleJump S ξ) :=
  hS.stronglyMeasurable_indicator_le hξ

/-- The value at time `t` of a single-jump process at a stopping time `S`, whose size is known at
time `S`, is already known at time `min S t`. -/
theorem IsStoppingTime.stronglyMeasurable_singleJump_min_const {mΩ : MeasurableSpace Ω}
    [LinearOrder ι] [TopologicalSpace E] [Zero E] {𝓕 : Filtration ι mΩ} {S : Ω → WithTop ι}
    {ξ : Ω → E} (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ) (t : ι) :
    StronglyMeasurable[(hS.min_const t).measurableSpace] (singleJump S ξ t) :=
  hS.stronglyMeasurable_indicator_le_min_const hξ t

/-- If `ξ 1_{S < ∞}` is almost everywhere equal to a variable known at the stopping time `S`, then
the value at time `t` of the single-jump process is almost everywhere equal to a variable known at
time `min S t`. -/
theorem IsStoppingTime.aestronglyMeasurable_singleJump_min_const {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [LinearOrder ι] [TopologicalSpace E] [Zero E] {𝓕 : Filtration ι mΩ}
    {S : Ω → WithTop ι} {ξ : Ω → E} (hS : IsStoppingTime 𝓕 S)
    (hξ : AEStronglyMeasurable[hS.measurableSpace] ({ω | S ω < ⊤}.indicator ξ) μ) (t : ι) :
    AEStronglyMeasurable[(hS.min_const t).measurableSpace] (singleJump S ξ t) μ := by
  refine ⟨_, hS.stronglyMeasurable_singleJump_min_const hξ.stronglyMeasurable_mk t, ?_⟩
  rw [← singleJump_indicator_lt_top]
  exact hξ.ae_eq_mk.indicator

end MeasureTheory
