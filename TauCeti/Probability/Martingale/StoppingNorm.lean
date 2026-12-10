/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Probability.Martingale.OptionalSampling
public import TauCeti.Probability.Process.StoppedValue

/-!
# Norm bounds for stopped and started martingales

For a Banach-valued martingale on a σ-finite filtration indexed by a first-countable linear
order, optional sampling at a countable-range stopping time between two constants contracts
every `Lᵖ` seminorm, `1 ≤ p ≤ ∞`.

For an integer-indexed martingale, stopping before a terminal time contracts every `Lᵖ`
seminorm. The difference of two stopped processes costs at most twice the terminal seminorm;
this covers starting a martingale, or a stopped martingale, at a stopping time, and the two
times need not be ordered.

The measure may be infinite and the stopping time need not have a deterministic lower bound.
In particular, its stopping σ-algebra need not be σ-finite. Lower truncation of the stopping
time gives bounded optional sampling, and Fatou removes the truncation, including at `p = ∞`.
The stopping times take values in `WithTop ℤ`, so they may be unbounded below and no value at
`−∞` is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §3.1, in particular Proposition 3.1.14.
-/

public section

noncomputable section

open Filter Set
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

/-- Only the terminal value of an integer-indexed martingale needs to lie in `Lᵖ` to obtain
`Lᵖ` membership of its stopped process at earlier times, for `1 ≤ p ≤ ∞`. -/
theorem Martingale.memLp_stoppedProcess_int (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hst : s ≤ t) (hp : 1 ≤ p) (hft : MemLp (f t) p μ) :
    MemLp (stoppedProcess f τ s) p μ := by
  rw [stoppedProcess_eq_stoppedValue]
  exact hf.memLp_stoppedValue_of_le_const_int ((isStoppingTime_const ℱ s).min hτ)
    (fun ω ↦ (min_le_left _ _).trans (WithTop.coe_le_coe.mpr hst)) hp hft

/-- The difference of two stopped processes of an integer-indexed martingale at time `s ≤ t` has
`Lᵖ` seminorm at most twice the terminal seminorm, for `1 ≤ p ≤ ∞`. The two stopping times
need not be ordered. -/
theorem Martingale.eLpNorm_stoppedProcess_sub_stoppedProcess_le_int
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hst : s ≤ t) (hp : 1 ≤ p) :
    eLpNorm (stoppedProcess f τ s - stoppedProcess f σ s) p μ ≤ 2 * eLpNorm (f t) p μ :=
  calc
    eLpNorm (stoppedProcess f τ s - stoppedProcess f σ s) p μ
        ≤ eLpNorm (stoppedProcess f τ s) p μ + eLpNorm (stoppedProcess f σ s) p μ :=
      eLpNorm_sub_le hp
    _ ≤ eLpNorm (f t) p μ + eLpNorm (f t) p μ :=
      add_le_add (hf.eLpNorm_stoppedProcess_le_int hτ hst hp)
        (hf.eLpNorm_stoppedProcess_le_int hσ hst hp)
    _ = 2 * eLpNorm (f t) p μ := (two_mul _).symm

/-- Starting an integer-indexed martingale at a stopping time costs at most twice its terminal
`Lᵖ` seminorm, for `1 ≤ p ≤ ∞`. -/
theorem Martingale.eLpNorm_sub_stoppedProcess_le_int (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hst : s ≤ t) (hp : 1 ≤ p) :
    eLpNorm (f s - stoppedProcess f τ s) p μ ≤ 2 * eLpNorm (f t) p μ := by
  -- Stopping at the constant time `s` leaves the value at time `s` unchanged.
  have hs : stoppedProcess f (fun _ ↦ (s : WithTop ℤ)) s = f s := by
    ext ω
    simp [stoppedProcess]
  simpa only [hs] using
    hf.eLpNorm_stoppedProcess_sub_stoppedProcess_le_int (isStoppingTime_const ℱ s) hτ hst hp

/-- Starting a stopped martingale has `Lᵖ` seminorm at most twice the original terminal
seminorm. There is no ordering assumption between the stopping and starting times. -/
theorem Martingale.eLpNorm_stoppedProcess_sub_stoppedProcess_stoppedProcess_le_int
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hst : s ≤ t) (hp : 1 ≤ p) :
    eLpNorm (stoppedProcess f τ s - stoppedProcess (stoppedProcess f τ) σ s) p μ ≤
      2 * eLpNorm (f t) p μ := by
  rw [stoppedProcess_stoppedProcess]
  exact hf.eLpNorm_stoppedProcess_sub_stoppedProcess_le_int hτ (hσ.min hτ) hst hp

end Int

end MeasureTheory
