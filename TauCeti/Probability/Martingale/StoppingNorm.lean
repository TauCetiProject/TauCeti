/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Probability.Martingale.OptionalSampling
public import TauCeti.Probability.Process.TwoSidedStopping

/-!
# Norm bounds for stopped and started martingales

For a Banach-valued martingale on a σ-finite filtration indexed by a first-countable linear
order, optional sampling at a countable-range stopping time between two constants contracts
every `Lᵖ` seminorm, `1 ≤ p ≤ ∞`.

For an integer-indexed martingale, stopping before a terminal time contracts every `Lᵖ`
seminorm (`MeasureTheory.Martingale.eLpNorm_stoppedProcess_le_int`). The measure may be infinite
and the stopping time, with values in `WithTop ℤ`, need not have a deterministic lower bound. In
particular, its stopping σ-algebra need not be σ-finite. Lower truncation of the stopping time
gives bounded optional sampling, and Fatou removes the truncation, including at `p = ∞`.

The same holds for two-sided stopping times, which may also equal `−∞`
(`TauCeti.IsTwoSidedStoppingTime`), and the stopped path `TauCeti.stoppedPath τ u f`, provided
the value `u` used on `{τ = ⊥}` is the a.e. limit of the martingale at `−∞` there
(`MeasureTheory.Martingale.eLpNorm_stoppedPath_le`): clamp `τ` below at a deterministic time `a`
and let `a → −∞`, again by Fatou. The difference of two stopped paths costs at most twice the
terminal seminorm (`MeasureTheory.Martingale.eLpNorm_stoppedPath_sub_stoppedPath_le`); this
covers starting a martingale, or a stopped martingale, at a stopping time
(`MeasureTheory.Martingale.eLpNorm_sub_stoppedPath_le`,
`MeasureTheory.Martingale.eLpNorm_stoppedPath_sub_stoppedPath_stoppedPath_le`), and the two times
need not be ordered. A stopping time `σ` with values in `WithTop ℤ` is the two-sided stopping
time `fun ω ↦ (σ ω : WithBot (WithTop ℤ))` (`TauCeti.isTwoSidedStoppingTime_coe_iff`), whose
stopped path is `MeasureTheory.stoppedProcess f σ` (`TauCeti.stoppedPath_coe`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §3.1, in particular Proposition 3.1.14.
-/

public section

noncomputable section

open Filter Set TauCeti
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section BoundedBelow

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [FirstCountableTopology ι] [Nonempty ι] {ℱ : Filtration ι m}
  [SigmaFiniteFiltration μ ℱ] {f : ι → Ω → E} {τ : Ω → WithTop ι}

/-- For a stopping time with countable range between constants `a ≤ τ ≤ b` on a linearly ordered
time set, the stopped value has `Lᵖ` seminorm at most that of `f b`, for `1 ≤ p ≤ ∞`.
The deterministic lower bound ensures σ-finiteness of the stopping σ-algebra. -/
theorem Martingale.eLpNorm_stoppedValue_le_of_bounds (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {a b : ι}
    (ha : ∀ ω, (a : WithTop ι) ≤ τ ω) (hb : ∀ ω, τ ω ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (stoppedValue f τ) p μ ≤ eLpNorm (f b) p μ := by
  have : SigmaFinite (μ.trim (hτ.measurableSpace_le_of_le hb)) :=
    sigmaFiniteTrim_mono (hτ.measurableSpace_le_of_le hb)
      (hτ.le_measurableSpace_of_const_le ha)
  rw [eLpNorm_congr_ae
    (hf.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hb hc)]
  exact eLpNorm_condExp_le_eLpNorm _ hp

end BoundedBelow

section Int

variable {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {f : ℤ → Ω → E} {τ σ : Ω → WithTop ℤ} {s t : ℤ} {p : ℝ≥0∞}

/-- On an integer-indexed σ-finite filtration, sampling before `t` contracts the `Lᵖ` seminorm
for `1 ≤ p ≤ ∞`, without a lower bound on the stopping time or σ-finiteness of its σ-algebra. -/
theorem Martingale.eLpNorm_stoppedValue_le_of_le_const_int (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (ht : ∀ ω, τ ω ≤ t) (hp : 1 ≤ p) :
    eLpNorm (stoppedValue f τ) p μ ≤ eLpNorm (f t) p μ := by
  let ρ (n : ℕ) (ω : Ω) : WithTop ℤ := max ((t - (n : ℤ) : ℤ) : WithTop ℤ) (τ ω)
  have hρ (n : ℕ) : IsStoppingTime ℱ (ρ n) :=
    (isStoppingTime_const ℱ (t - (n : ℤ))).max hτ
  have hm (n : ℕ) : AEStronglyMeasurable (stoppedValue f (ρ n)) μ :=
    ((hf.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
      (hρ n) (to_countable _)).mono (hρ n).measurableSpace_le).aestronglyMeasurable
  have hb (n : ℕ) (ω : Ω) : ρ n ω ≤ t := by
    exact max_le (by exact_mod_cast sub_le_self t (Int.natCast_nonneg n)) (ht ω)
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n ↦ stoppedValue f (ρ n))
    (.of_forall fun n ↦ hf.eLpNorm_stoppedValue_le_of_bounds (hρ n) (to_countable _)
      (fun ω ↦ le_max_left _ _) (hb n) hp) hm
    ((hf.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hτ
      (to_countable _)).mono hτ.measurableSpace_le).aestronglyMeasurable ?_
  -- Every path is eventually unchanged by the lower truncation.
  refine .of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
  have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (ht ω)
  lift τ ω to ℤ using hne with k hk
  filter_upwards [eventually_ge_atTop (t - k).natAbs] with n hn
  have hnk : t - (n : ℤ) ≤ k := by omega
  simp only [stoppedValue, ρ, ← hk, max_eq_right (WithTop.coe_le_coe.mpr hnk)]

/-- A terminal `Lᵖ` bound gives `Lᵖ` membership at every stopping time bounded above by that
terminal time, even if the stopping time has no deterministic lower bound. -/
theorem Martingale.memLp_stoppedValue_of_le_const_int (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (ht : ∀ ω, τ ω ≤ t) (hp : 1 ≤ p)
    (hft : MemLp (f t) p μ) : MemLp (stoppedValue f τ) p μ := by
  exact memLp_iff.mpr
    ((hf.eLpNorm_stoppedValue_le_of_le_const_int hτ ht hp).trans_lt hft.eLpNorm_lt_top)

/-- Stopping an integer-indexed martingale at time `s ≤ t` has `Lᵖ` seminorm at most that
of its terminal value at `t`. Both infinite measure and `p = ∞` are allowed. -/
theorem Martingale.eLpNorm_stoppedProcess_le_int (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hst : s ≤ t) (hp : 1 ≤ p) :
    eLpNorm (stoppedProcess f τ s) p μ ≤ eLpNorm (f t) p μ := by
  rw [stoppedProcess_eq_stoppedValue]
  exact hf.eLpNorm_stoppedValue_le_of_le_const_int ((isStoppingTime_const ℱ s).min hτ)
    (fun ω ↦ (min_le_left _ _).trans (WithTop.coe_le_coe.mpr hst)) hp

end Int

section TwoSided

variable {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ] {f : ℤ → Ω → E} {u : Ω → E}
  {τ σ : Ω → WithBot (WithTop ℤ)} {s t : ℤ} {p : ℝ≥0∞}

/-- Stopping an integer-indexed martingale at a two-sided stopping time contracts every `Lᵖ`
seminorm, `1 ≤ p ≤ ∞`, provided the value `u` used on `{τ = ⊥}` is the a.e. limit of the
martingale at `−∞` there. The measure may be infinite. -/
theorem Martingale.eLpNorm_stoppedPath_le (hf : Martingale f ℱ μ)
    (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) (hst : s ≤ t)
    (hp : 1 ≤ p) : eLpNorm (stoppedPath τ u f s) p μ ≤ eLpNorm (f t) p μ := by
  have hρ (a : ℤ) := hτ.isStoppingTime_max_unbotD a
  exact Lp.eLpNorm_le_of_ae_tendsto (u := atBot)
    (.of_forall fun a ↦ hf.eLpNorm_stoppedProcess_le_int (hρ a) hst hp)
    (fun a ↦ ((hf.stronglyAdapted.stoppedProcess_of_countable_range (hρ a) (to_countable _)
      s).mono (ℱ.le s)).aestronglyMeasurable)
    (hf.stronglyAdapted.aestronglyMeasurable_stoppedPath hτ (to_countable _) hu s)
    (hu.mono fun _ hω ↦ tendsto_stoppedProcess_max_unbotD s hω)

/-- A terminal `Lᵖ` bound gives `Lᵖ` membership of the path stopped at a two-sided stopping time
at every earlier time, `1 ≤ p ≤ ∞`, provided the value `u` used on `{τ = ⊥}` is the a.e. limit of
the martingale at `−∞` there. -/
theorem Martingale.memLp_stoppedPath (hf : Martingale f ℱ μ) (hτ : IsTwoSidedStoppingTime ℱ τ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) (hst : s ≤ t)
    (hp : 1 ≤ p) (hft : MemLp (f t) p μ) : MemLp (stoppedPath τ u f s) p μ :=
  memLp_iff.2 ((hf.eLpNorm_stoppedPath_le hτ hu hst hp).trans_lt hft.eLpNorm_lt_top)

/-- The difference of the paths of an integer-indexed martingale stopped at two two-sided
stopping times has `Lᵖ` seminorm at most twice the terminal seminorm, `1 ≤ p ≤ ∞`, provided the
value `u` used on `{τ = ⊥} ∪ {σ = ⊥}` is the a.e. limit of the martingale at `−∞` there. The two
times need not be ordered. -/
theorem Martingale.eLpNorm_stoppedPath_sub_stoppedPath_le (hf : Martingale f ℱ μ)
    (hτ : IsTwoSidedStoppingTime ℱ τ) (hσ : IsTwoSidedStoppingTime ℱ σ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ ∨ σ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω)))
    (hst : s ≤ t) (hp : 1 ≤ p) :
    eLpNorm (stoppedPath τ u f s - stoppedPath σ u f s) p μ ≤ 2 * eLpNorm (f t) p μ :=
  calc
    eLpNorm (stoppedPath τ u f s - stoppedPath σ u f s) p μ
        ≤ eLpNorm (stoppedPath τ u f s) p μ + eLpNorm (stoppedPath σ u f s) p μ :=
      eLpNorm_sub_le hp
    _ ≤ eLpNorm (f t) p μ + eLpNorm (f t) p μ :=
      add_le_add (hf.eLpNorm_stoppedPath_le hτ (hu.mono fun _ h h' ↦ h (.inl h')) hst hp)
        (hf.eLpNorm_stoppedPath_le hσ (hu.mono fun _ h h' ↦ h (.inr h')) hst hp)
    _ = 2 * eLpNorm (f t) p μ := (two_mul _).symm

/-- Starting an integer-indexed martingale at a two-sided stopping time costs at most twice its
terminal `Lᵖ` seminorm, `1 ≤ p ≤ ∞`, provided the value `u` used on `{σ = ⊥}` is the a.e. limit
of the martingale at `−∞` there. -/
theorem Martingale.eLpNorm_sub_stoppedPath_le (hf : Martingale f ℱ μ)
    (hσ : IsTwoSidedStoppingTime ℱ σ)
    (hu : ∀ᵐ ω ∂μ, σ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω))) (hst : s ≤ t)
    (hp : 1 ≤ p) : eLpNorm (f s - stoppedPath σ u f s) p μ ≤ 2 * eLpNorm (f t) p μ := by
  -- Stopping at the constant time `s` leaves the value at time `s` unchanged.
  have hs : stoppedPath (fun _ ↦ ((s : WithTop ℤ) : WithBot (WithTop ℤ))) u f s = f s :=
    funext fun _ ↦ stoppedPath_of_le le_rfl
  simpa only [hs] using hf.eLpNorm_stoppedPath_sub_stoppedPath_le
    (isTwoSidedStoppingTime_const ℱ ((s : WithTop ℤ) : WithBot (WithTop ℤ))) hσ
    (hu.mono fun _ h h' ↦ h (h'.resolve_left WithBot.coe_ne_bot)) hst hp

/-- Starting a stopped path of an integer-indexed martingale at a second two-sided stopping time
costs at most twice the original terminal `Lᵖ` seminorm, `1 ≤ p ≤ ∞`, provided the value `u` used
on `{τ = ⊥} ∪ {σ = ⊥}` is the a.e. limit of the martingale at `−∞` there. The two times need not
be ordered. -/
theorem Martingale.eLpNorm_stoppedPath_sub_stoppedPath_stoppedPath_le (hf : Martingale f ℱ μ)
    (hτ : IsTwoSidedStoppingTime ℱ τ) (hσ : IsTwoSidedStoppingTime ℱ σ)
    (hu : ∀ᵐ ω ∂μ, τ ω = ⊥ ∨ σ ω = ⊥ → Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω)))
    (hst : s ≤ t) (hp : 1 ≤ p) :
    eLpNorm (stoppedPath τ u f s - stoppedPath σ u (stoppedPath τ u f) s) p μ ≤
      2 * eLpNorm (f t) p μ := by
  rw [stoppedPath_stoppedPath]
  exact hf.eLpNorm_stoppedPath_sub_stoppedPath_le hτ (hσ.min hτ)
    (hu.mono fun _ h h' ↦ h (h'.elim .inl fun h'' ↦ (min_eq_bot.1 h'').symm)) hst hp

end TwoSided

end MeasureTheory
