/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Jump.PointMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Process.Jump.Window
import TauCeti.Probability.Process.SkorokhodSpace.Measurable

/-!
# The jump measure of a process

For a process `X : ℝ≥0 → Ω → E` and an outcome `ω`, the jump measure
`TauCeti.levyJumpMeasure X ω` is the jump point measure `∑ δ_{(s, ΔX_s(ω))}` of the path
`t ↦ X t ω`, over the times `s` at which the path jumps. A path that is not càdlàg is read as the
constant path at its value at `0`, which has no jumps. For a Lévy process this is the random
measure of its jumps, which the Lévy–Itô decomposition identifies as a Poisson random measure.

The main result, `TauCeti.measurable_levyJumpMeasure`, says that the jump measure is a random
measure: if every coordinate `X t` is measurable and every path is càdlàg, then
`ω ↦ levyJumpMeasure X ω` is measurable for the Giry σ-algebra on measures on `ℝ≥0 × E`. Integrals
against the jump measure are sums over the jumps (`TauCeti.lintegral_levyJumpMeasure`; for a Banach
space valued function vanishing near `0`, `IsCadlag.setIntegral_levyJumpMeasure_Ioc_prod`), and a
window of times holds only finitely many jumps with size in a set bounded away from `0`
(`TauCeti.levyJumpMeasure_Ioc_prod_lt_top`). On a càdlàg path, a measurable set which
contains no point `(s, 0)` is null for the jump measure exactly when it contains no point
`(s, ΔX_s)` (`IsCadlag.levyJumpMeasure_apply_eq_zero_iff`).

On càdlàg paths, the integral over a window `(a, b]` of a strongly measurable function vanishing
near `0` is a strongly measurable function of the centred path `s ↦ X s - X a` on `[a, b]`
(`TauCeti.exists_stronglyMeasurable_setIntegral_levyJumpMeasure_eq`), and the number of jumps with
sizes in a measurable set bounded away from `0` is a measurable function of it
(`TauCeti.exists_measurable_measureReal_levyJumpMeasure_eq`). Every linear functional of the numbers
of jumps with sizes in finitely many measurable sets bounded away from `0` is such an integral
(`TauCeti.exists_linearMap_measureReal_levyJumpMeasure_eq_setIntegral`).

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Springer, 2003, Chapter II, Proposition 1.16.
* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, §9.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω E : Type*}

/-- The jump measure `∑ δ_{(s, X s ω - X (s-) ω)}` of a process `X` at the outcome `ω`: the jump
point measure of the path `t ↦ X t ω`, read as the constant path at `X 0 ω` (which has no jumps)
when it is not càdlàg. -/
noncomputable def levyJumpMeasure [TopologicalSpace E] [Sub E] [MeasurableSpace E]
    (X : ℝ≥0 → Ω → E) (ω : Ω) : Measure (ℝ≥0 × E) :=
  (Cadlag.ofFun fun t ↦ X t ω).jumpPointMeasure

/-- The jump measure of `X` at `ω` is the jump point measure of the path `t ↦ X t ω`, read as a
càdlàg path. -/
theorem levyJumpMeasure_def [TopologicalSpace E] [Sub E] [MeasurableSpace E]
    (X : ℝ≥0 → Ω → E) (ω : Ω) :
    levyJumpMeasure X ω = (Cadlag.ofFun fun t ↦ X t ω).jumpPointMeasure :=
  (rfl)

/-- At an outcome with càdlàg path, the jump measure is the jump point measure of the path. -/
theorem _root_.IsCadlag.levyJumpMeasure_eq_jumpPointMeasure [TopologicalSpace E] [Sub E]
    [MeasurableSpace E] {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : IsCadlag fun t ↦ X t ω) :
    levyJumpMeasure X ω = (⟨_, hc⟩ : Cadlag E).jumpPointMeasure := by
  rw [levyJumpMeasure_def]
  exact congrArg _ (Cadlag.ofFun_coe (⟨_, hc⟩ : Cadlag E))

/-- On a càdlàg path, the jump measure of a measurable set `A` counts the jump times `s` with
`(s, X s ω - X (s-) ω) ∈ A`. -/
theorem levyJumpMeasure_apply [TopologicalSpace E] [Sub E] [MeasurableSpace E]
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : IsCadlag fun t ↦ X t ω) {A : Set (ℝ≥0 × E)}
    (hA : MeasurableSet A) :
    levyJumpMeasure X ω A = {s | Function.leftLim (fun t ↦ X t ω) s ≠ X s ω ∧
      (s, X s ω - Function.leftLim (fun t ↦ X t ω) s) ∈ A}.encard := by
  rw [levyJumpMeasure, Cadlag.jumpPointMeasure_apply _ hA, Cadlag.coe_ofFun hc]

/-- **Integrals against the jump measure are sums over the jumps.** On a càdlàg path, the integral
of a measurable `f ≥ 0` which vanishes at the points `(s, 0)` is the sum of `f (s, ΔX_s)` over all
times `s`, where `ΔX_s = X s ω - X (s-) ω`. -/
theorem lintegral_levyJumpMeasure [TopologicalSpace E] [AddGroup E] [MeasurableSpace E]
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : IsCadlag fun t ↦ X t ω) {f : ℝ≥0 × E → ℝ≥0∞}
    (hf : Measurable f) (hf0 : ∀ s, f (s, 0) = 0) :
    ∫⁻ p, f p ∂levyJumpMeasure X ω =
      ∑' s, f (s, X s ω - Function.leftLim (fun t ↦ X t ω) s) := by
  simpa only [levyJumpMeasure_def, Cadlag.coe_ofFun hc] using
    (Cadlag.ofFun fun t ↦ X t ω).lintegral_jumpPointMeasure hf hf0

/-- On a càdlàg path, the jump measure does not charge a measurable set `A` which contains no point
`(s, 0)` if and only if `(s, ΔX_s) ∉ A` for every time `s`, where `ΔX_s = X s ω - X (s-) ω`. -/
theorem _root_.IsCadlag.levyJumpMeasure_apply_eq_zero_iff [TopologicalSpace E] [AddGroup E]
    [MeasurableSpace E] {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : IsCadlag fun t ↦ X t ω) {A : Set (ℝ≥0 × E)}
    (hA : MeasurableSet A) (hA0 : ∀ s, (s, 0) ∉ A) :
    levyJumpMeasure X ω A = 0 ↔ ∀ s, (s, X s ω - Function.leftLim (fun t ↦ X t ω) s) ∉ A := by
  simpa only [levyJumpMeasure_def, Cadlag.coe_ofFun hc] using
    (Cadlag.ofFun fun t ↦ X t ω).jumpPointMeasure_apply_eq_zero_iff hA hA0

/-- The jump measure has no mass at time `0`. -/
@[simp]
theorem levyJumpMeasure_singleton_zero_prod_univ [TopologicalSpace E] [Sub E] [MeasurableSpace E]
    (X : ℝ≥0 → Ω → E) (ω : Ω) : levyJumpMeasure X ω ({0} ×ˢ univ) = 0 :=
  Cadlag.jumpPointMeasure_singleton_zero_prod_univ _

/-- The jump measure has no mass at jump size `0`. -/
@[simp]
theorem levyJumpMeasure_univ_prod_singleton_zero [TopologicalSpace E] [AddGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (X : ℝ≥0 → Ω → E) (ω : Ω) :
    levyJumpMeasure X ω (univ ×ˢ {0}) = 0 :=
  Cadlag.jumpPointMeasure_univ_prod_singleton_zero _

section Window

variable [SeminormedAddCommGroup E] [MeasurableSpace E] {X : ℝ≥0 → Ω → E} {ω : Ω}

/-- On a càdlàg path, the integral over a window of a function of the jump size which vanishes near
`0` is the finite sum of its values at the jumps in the window. -/
theorem setLIntegral_levyJumpMeasure_Ioc_prod (hc : IsCadlag fun t ↦ X t ω) {h : E → ℝ≥0}
    (hh : Measurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (a b : ℝ≥0) :
    ∫⁻ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω =
      ENNReal.ofReal
        (∑ᶠ s ∈ Ioc a b, (h (X s ω - Function.leftLim (fun t ↦ X t ω) s) : ℝ)) := by
  simpa only [levyJumpMeasure_def, Cadlag.coe_ofFun hc] using
    (Cadlag.ofFun fun t ↦ X t ω).setLIntegral_jumpPointMeasure_Ioc_prod hh h0 a b

/-- A strongly measurable function of the jump size which vanishes near `0` is integrable over the
jumps in a window. -/
theorem integrableOn_levyJumpMeasure_Ioc_prod {F : Type*} [SeminormedAddCommGroup F]
    (X : ℝ≥0 → Ω → E) (ω : Ω) {h : E → F} (hh : StronglyMeasurable h)
    (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (a b : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × E ↦ h p.2) (Ioc a b ×ˢ univ) (levyJumpMeasure X ω) :=
  Cadlag.integrableOn_jumpPointMeasure_Ioc_prod _ hh h0 a b

/-- On a càdlàg path, the integral over a window of a Banach space valued function of the jump size
which vanishes near `0` is the finite sum of its values at the jumps in the window. -/
theorem _root_.IsCadlag.setIntegral_levyJumpMeasure_Ioc_prod {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hc : IsCadlag fun t ↦ X t ω) {h : E → F}
    (hh : StronglyMeasurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0) (a b : ℝ≥0) :
    ∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω =
      ∑ᶠ s ∈ Ioc a b, h (X s ω - Function.leftLim (fun t ↦ X t ω) s) := by
  simpa only [levyJumpMeasure_def, Cadlag.coe_ofFun hc] using
    (Cadlag.ofFun fun t ↦ X t ω).setIntegral_jumpPointMeasure_Ioc_prod hh h0 a b

/-- A linear functional of the numbers of jumps in a window with sizes in finitely many measurable
sets bounded away from `0` is the integral over the jumps in the window of a strongly measurable
function `h` vanishing near `0`. The same `h` serves for all processes, outcomes and windows. -/
theorem exists_linearMap_measureReal_levyJumpMeasure_eq_setIntegral {ι : Type*} [Finite ι]
    {B : ι → Set E} (hB : ∀ i, MeasurableSet (B i)) (hB0 : ∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i)
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ h : E → ℝ, StronglyMeasurable h ∧ (∀ᶠ r in 𝓝 0, h r = 0) ∧
      ∀ (X : ℝ≥0 → Ω → E) (ω : Ω) (a b : ℝ≥0),
        L (fun i ↦ (levyJumpMeasure X ω).real (Ioc a b ×ˢ B i)) =
          ∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω := by
  classical
  have := Fintype.ofFinite ι
  have hi (i : ι) : StronglyMeasurable ((B i).indicator (1 : E → ℝ)) :=
    stronglyMeasurable_one.indicator (hB i)
  have hi0 (i : ι) : ∀ᶠ r in 𝓝 0, (B i).indicator (1 : E → ℝ) r = 0 :=
    (hB0 i).mono fun r hr ↦ indicator_of_notMem hr _
  refine ⟨fun r ↦ ∑ i, L (fun j ↦ if i = j then 1 else 0) * (B i).indicator (1 : E → ℝ) r,
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hi i).const_mul _, ?_, fun X ω a b ↦ ?_⟩
  · filter_upwards [Filter.eventually_all.2 hi0] with r hr using by simp [hr]
  · rw [integral_finsetSum _ fun i _ ↦
      (integrableOn_levyJumpMeasure_Ioc_prod X ω (hi i) (hi0 i) a b).const_mul _]
    simp only [integral_const_mul, ← setIntegral_prod_eq_setIntegral_prod_univ_indicator _ _ (hB _)]
    simpa [mul_comm] using LinearMap.pi_apply_eq_sum_univ L
      fun i ↦ (levyJumpMeasure X ω).real (Ioc a b ×ˢ B i)

/-- On a càdlàg path, the number of jumps in a window with size in a set bounded away from `0` is
the sum of the indicator of the set over the jumps in the window. -/
theorem levyJumpMeasure_Ioc_prod (hc : IsCadlag fun t ↦ X t ω) {B : Set E}
    (hB : MeasurableSet B) (hB0 : ∀ᶠ r in 𝓝 0, r ∉ B) (a b : ℝ≥0) :
    levyJumpMeasure X ω (Ioc a b ×ˢ B) =
      ENNReal.ofReal (∑ᶠ s ∈ Ioc a b,
        B.indicator (1 : E → ℝ) (X s ω - Function.leftLim (fun t ↦ X t ω) s)) := by
  simpa only [levyJumpMeasure_def, Cadlag.coe_ofFun hc] using
    (Cadlag.ofFun fun t ↦ X t ω).jumpPointMeasure_Ioc_prod hB hB0 a b

/-- A window holds only finitely many jumps with size in a set bounded away from `0`. -/
theorem levyJumpMeasure_Ioc_prod_lt_top (X : ℝ≥0 → Ω → E) (ω : Ω) {B : Set E}
    (hB : MeasurableSet B) (hB0 : ∀ᶠ r in 𝓝 0, r ∉ B) (a b : ℝ≥0) :
    levyJumpMeasure X ω (Ioc a b ×ˢ B) < ∞ :=
  Cadlag.jumpPointMeasure_Ioc_prod_lt_top _ hB hB0 a b

end Window

/-- **Integrals over the jumps in a window are measurable functions of the window.** For a strongly
measurable `h` which vanishes near `0`, the integral of `h` over the jumps in `(a, b]` is a strongly
measurable function of the centred path `s ↦ X s ω - X a ω`, `s ∈ [a, b]`, the same function for all
processes and all outcomes with a càdlàg path. -/
theorem exists_stronglyMeasurable_setIntegral_levyJumpMeasure_eq [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {h : E → F}
    (hh : StronglyMeasurable h) (h0 : ∀ᶠ r in 𝓝 0, h r = 0) {a b : ℝ≥0} (hab : a ≤ b) :
    ∃ Φ : (Icc a b → E) → F, StronglyMeasurable Φ ∧ ∀ (X : ℝ≥0 → Ω → E) (ω : Ω),
      IsCadlag (fun t ↦ X t ω) → ∫ p in Ioc a b ×ˢ univ, h p.2 ∂levyJumpMeasure X ω =
        Φ fun s ↦ X s ω - X a ω := by
  obtain ⟨ε, hε, hhε⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1 h0
  obtain ⟨Φ, hΦ, H⟩ := exists_stronglyMeasurable_finsum_mem_jump_eq hh hε (fun y hy ↦ hhε hy) hab
  exact ⟨Φ, hΦ, fun X ω hc ↦ by rw [hc.setIntegral_levyJumpMeasure_Ioc_prod hh h0, H _ hc]⟩

/-- **The number of jumps in a window is a measurable function of the window.** For a measurable set
`B` of jump sizes bounded away from `0`, the number of jumps in `(a, b]` with size in `B` is a
measurable function of the centred path `s ↦ X s ω - X a ω`, `s ∈ [a, b]`, the same function for all
processes and all outcomes with a càdlàg path. -/
theorem exists_measurable_measureReal_levyJumpMeasure_eq [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {B : Set E}
    (hB : MeasurableSet B) (hB0 : ∀ᶠ r in 𝓝 0, r ∉ B) {a b : ℝ≥0} (hab : a ≤ b) :
    ∃ Φ : (Icc a b → E) → ℝ, Measurable Φ ∧ ∀ (X : ℝ≥0 → Ω → E) (ω : Ω),
      IsCadlag (fun t ↦ X t ω) → (levyJumpMeasure X ω).real (Ioc a b ×ˢ B) =
        Φ fun s ↦ X s ω - X a ω := by
  obtain ⟨Φ, hΦ, H⟩ := exists_stronglyMeasurable_setIntegral_levyJumpMeasure_eq (Ω := Ω)
    (stronglyMeasurable_one.indicator hB : StronglyMeasurable (B.indicator (1 : E → ℝ)))
    (hB0.mono fun r hr ↦ indicator_of_notMem hr _) hab
  refine ⟨Φ, hΦ.measurable, fun X ω hc ↦ ?_⟩
  rw [← H X ω hc, ← setIntegral_prod_eq_setIntegral_prod_univ_indicator _ _ hB]
  simp

/-- The jump measure vanishes at an outcome whose path is not càdlàg. -/
theorem levyJumpMeasure_of_not_isCadlag [TopologicalSpace E] [T2Space E] [Sub E]
    [MeasurableSpace E] {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : ¬IsCadlag fun t ↦ X t ω) :
    levyJumpMeasure X ω = 0 := by
  rw [levyJumpMeasure, Cadlag.ofFun_of_not_isCadlag hc, Cadlag.jumpPointMeasure_const]

/-- The jump measure vanishes at an outcome whose path is continuous. -/
theorem _root_.Continuous.levyJumpMeasure_eq_zero [TopologicalSpace E] [T2Space E] [Sub E]
    [MeasurableSpace E] {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : Continuous fun t ↦ X t ω) :
    levyJumpMeasure X ω = 0 := by
  rw [hc.isCadlag.levyJumpMeasure_eq_jumpPointMeasure]
  exact (Cadlag.jumpPointMeasure_eq_zero_iff _).2 hc

/-- **The jump measure of a process is measurable.** If every coordinate `X t` is measurable and
every path of `X` is càdlàg, then `ω ↦ levyJumpMeasure X ω` is measurable for the Giry
σ-algebra on measures on `ℝ≥0 × E`. -/
theorem measurable_levyJumpMeasure [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ω] {X : ℝ≥0 → Ω → E}
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag fun t ↦ X t ω) :
    Measurable (levyJumpMeasure X) := by
  refine Cadlag.measurable_jumpPointMeasure.comp (Cadlag.measurable_iff_eval.2 fun t ↦ ?_)
  simp only [Cadlag.coe_ofFun (hc _)]
  exact hm t

end TauCeti
