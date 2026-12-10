/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Probability.Martingale.OptionalSampling
public import TauCeti.Probability.Martingale.LeafDistribution
public import TauCeti.Probability.Process.StoppedValue
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.Probability.Martingale.Basic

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

The constants are sharp over Banach spaces (`TauCeti.exists_stop_start_counterexample`). On `N`
equiprobable atoms, let the terminal value be the corresponding unit vector of `ℓ¹` and the
initial value its mean, the uniform probability vector. Every level has norm one, so stopping
at the initial time attains the constant one, while starting at the initial time gives norm
`(1 - 1 / N) + (N - 1) / N = 2 - 2 / N` on each atom, also when the process is first stopped at
the terminal time.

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

namespace TauCeti

open MeasureTheory ProbabilityTheory

/-- **The factors in the stopping and starting bounds are sharp.** For every `c < 2` there is an
`ℓ¹`-valued integer-indexed martingale on a finite probability space, and stopping times `σ` and
`τ`, such that for every `p ≠ 0` the level at time `1` has `Lᵖ` seminorm one, so does the process
stopped at `σ`, and both the process started at `σ` and the process stopped at `τ` and then
started at `σ` have `Lᵖ` seminorm larger than `c` times that of the level at time `1`.

Thus the factor `1` in `MeasureTheory.Martingale.eLpNorm_stoppedProcess_le_int` and the factor `2`
in `MeasureTheory.Martingale.eLpNorm_sub_stoppedProcess_le_int` and
`MeasureTheory.Martingale.eLpNorm_stoppedProcess_sub_stoppedProcess_stoppedProcess_le_int` cannot
be lowered, for any `1 ≤ p ≤ ∞`. -/
theorem exists_stop_start_counterexample {c : ℝ≥0∞} (hc : c < 2) :
    ∃ (N : ℕ) (μ : Measure (Fin N))
      (ℱ : Filtration ℤ (inferInstance : MeasurableSpace (Fin N)))
      (f : ℤ → Fin N → lp (fun _ : ℕ => ℝ) 1) (σ τ : Fin N → WithTop ℤ),
        IsProbabilityMeasure μ ∧ Martingale f ℱ μ ∧ IsStoppingTime ℱ σ ∧ IsStoppingTime ℱ τ ∧
        ∀ p : ℝ≥0∞, p ≠ 0 → eLpNorm (f 1) p μ = 1 ∧ eLpNorm (stoppedProcess f σ 1) p μ = 1 ∧
          c * eLpNorm (f 1) p μ < eLpNorm (f 1 - stoppedProcess f σ 1) p μ ∧
          c * eLpNorm (f 1) p μ <
            eLpNorm (stoppedProcess f τ 1 - stoppedProcess (stoppedProcess f τ) σ 1) p μ := by
  -- Choose the number `b` of atoms so that the jump `2 - 2 / b` of the leaf distribution
  -- exceeds `c`.
  have hc' : c.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hc.ne_top ENNReal.ofNat_ne_top).2 hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos (sub_pos.2 hc'))
  set b := n + 1
  have hbpos : 0 < b := n.succ_pos
  have hjump : c.toReal < 2 - 2 / b := by
    rw [Nat.cast_succ, show (2 : ℝ) / (n + 1) = 2 * (1 / (n + 1)) by ring]
    linarith
  have : NeZero (b ^ 1) := ⟨by positivity⟩
  -- Sample the depth-one tree martingale along `Int.toNat`: level `0` is the mean and every
  -- positive level is the unit vector of the atom.
  have hmono : Monotone Int.toNat := fun _ _ h => Int.toNat_le_toNat h
  let f : ℤ → Fin (b ^ 1) → lp (fun _ : ℕ => ℝ) 1 := fun k => leafDistribution b 1 k.toNat
  let σ : Fin (b ^ 1) → WithTop ℤ := fun _ => 0
  let τ : Fin (b ^ 1) → WithTop ℤ := fun _ => 1
  have hσ : stoppedProcess f σ 1 = f 0 := by
    ext1 x
    simp [stoppedProcess_eq_of_ge (show σ x ≤ (1 : ℤ) by simp [σ]), σ]
  have hτ : stoppedProcess f τ 1 = f 1 := by
    ext1 x
    exact stoppedProcess_eq_of_le (by simp [τ])
  have hτσ : stoppedProcess (stoppedProcess f τ) σ 1 = f 0 := by
    rw [stoppedProcess_stoppedProcess]
    ext1 x
    simp [stoppedProcess, σ, τ]
  refine ⟨b ^ 1, uniformOn Set.univ, (treeFiltration b 1).comp hmono, f, σ, τ, inferInstance,
    (martingale_leafDistribution hbpos 1).comp hmono, isStoppingTime_const _ _,
    isStoppingTime_const _ _, fun p hp => ?_⟩
  -- Every function here has constant norm, which is then its `Lᵖ` seminorm.
  have hL {g : Fin (b ^ 1) → lp (fun _ : ℕ => ℝ) 1} {a : ℝ} (hg : ∀ x, ‖g x‖ = a) :
      eLpNorm g p (uniformOn Set.univ) = ENNReal.ofReal a := by
    simpa using eLpNorm_eq_ofReal_of_ae_norm_eq
      StronglyMeasurable.of_discrete.aestronglyMeasurable (.of_forall hg) hp
      (IsProbabilityMeasure.ne_zero (uniformOn Set.univ))
  have hnorm (k : ℤ) : eLpNorm (f k) p (uniformOn Set.univ) = 1 := by
    simpa using hL fun x => norm_leafDistribution hbpos 1 k.toNat x
  have hlt : c * eLpNorm (f 1) p (uniformOn Set.univ) <
      eLpNorm (f 1 - f 0) p (uniformOn Set.univ) := by
    rw [hnorm, mul_one, hL (g := f 1 - f 0) fun x => norm_leafDistribution_succ_sub hbpos
      zero_lt_one x, ENNReal.lt_ofReal_iff_toReal_lt hc.ne_top]
    exact hjump
  exact ⟨hnorm 1, hσ ▸ hnorm 0, hσ ▸ hlt, hτ ▸ hτσ ▸ hlt⟩

end TauCeti
