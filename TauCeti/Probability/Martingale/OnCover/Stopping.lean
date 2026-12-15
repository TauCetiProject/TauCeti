/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.LeafDistribution
public import TauCeti.Probability.Process.StoppedValue
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Stopped and started martingales on a cover

Let `f` be a martingale on a cover (`TauCeti.MartingaleOnCover`), indexed by a countable linear
order, and let `τ` be a stopping time with values in `WithTop ι`.

On a discrete time order (`SuccOrder` and `IsSuccArchimedean`, as for `ℕ` and `ℤ`), the stopped
process `f^τ` is again a martingale on a cover (`TauCeti.MartingaleOnCover.stoppedProcess`). Its
increment from `i` to `Order.succ i` is the increment of `f` on the event `{i < τ}`
(`MeasureTheory.stoppedProcess_succ_sub_stoppedProcess`), and this event belongs to the level `i`,
so the increment keeps relative conditional mean zero. The started process `f - f^τ` and the
stopped process `f^τ` started at `σ`, namely `f^τ - (f^τ)^σ = f^τ - f^(τ ∧ σ)`, are then
martingales on a cover by `TauCeti.MartingaleOnCover.sub`; the increments of the started process
are those of `f` on `{τ ≤ i}` (`MeasureTheory.sub_stoppedProcess_succ_sub_sub_stoppedProcess`).
In particular, `f` started at time `k` on an `ℱ k`-measurable set `A` and stopped at time `b ≥ k`,
`1_A (f (min n b) - f (min n k))`, is a martingale on a cover
(`TauCeti.MartingaleOnCover.indicator_sub_min`). Shifted by a function `c` that is strongly
measurable for `⨅ i, ℱ i` and σ-integrable at every level, the process
`c + (f (min n b) - f (min n a))` started at `a` and stopped at `b` is a martingale on a cover
(`TauCeti.MartingaleOnCover.add_sub_min`) that equals `c` up to time `a` and `c + (f b - f a)`
from time `b` on. On `ℤ`, a martingale on a cover with `f b ∈ L¹`,
stopped at time `b` and shifted to start at time `a`, is a martingale for the shifted filtration
`k ↦ ℱ (a + k)` indexed by `ℕ` (`TauCeti.MartingaleOnCover.martingale_min_add_natCast`). In
particular, a martingale on a cover for a sampled filtration `j ↦ ℱ (τ j)` with `τ : ℤ → ℕ`
fixing the natural numbers, such as `j ↦ ℱ j.toNat`, that is constant from an integrable time on
is a martingale for `ℱ` at the natural times
(`TauCeti.MartingaleOnCover.martingale_natCast_of_comp`).

On a σ-finite filtration, sampling at a stopping time bounded by `j` contracts every `Lᵖ`
seminorm, `1 ≤ p ≤ ∞`, onto that of `f j` (`TauCeti.MartingaleOnCover.eLpNorm_stoppedValue_le`).
Consequently stopping before time `j` costs no constant, while starting, or starting a stopped
martingale, costs at most a factor two. The levels need not be integrable, the measure may be
infinite, the stopping time need not be bounded below, and its σ-algebra need not be σ-finite.
For Mathlib's martingales on σ-finite filtrations these bounds apply through
`MeasureTheory.Martingale.martingaleOnCover`.

The constants are sharp over Banach spaces (`TauCeti.exists_stop_start_counterexample`). On `N`
equiprobable atoms, let the terminal value be the corresponding unit vector of `ℓ¹` and the
initial value its mean, the uniform probability vector. Every level has norm one, so stopping
at the initial time attains the constant one, while starting at the initial time gives norm
`(1 - 1 / N) + (N - 1) / N = 2 - 2 / N` on each atom, also when the process is first stopped at
the terminal time.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §3.1,
  3.1.11–3.1.14.
-/

public section

open Filter Function MeasureTheory Order Set
open scoped ENNReal

namespace TauCeti

variable {Ω E ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder ι] [Countable ι] [Nonempty ι]
  {ℱ : Filtration ι m} {f : ι → Ω → E} {τ σ ρ : Ω → WithTop ι} {i j : ι}

section Window

variable {κ M : Type*} [LinearOrder κ] [AddGroup M] {g : κ → M} {c : M} {a b k : κ}

/-- A process `g` started at time `a`, stopped at time `b ≥ a` and shifted by `c`, namely
`n ↦ c + (g (min n b) - g (min n a))`, is constant up to time `a`. -/
theorem add_sub_min_eq_of_le (hab : a ≤ b) (hk : k ≤ a) :
    c + (g (min k b) - g (min k a)) = c + (g (min a b) - g (min a a)) := by
  rw [min_eq_left (hk.trans hab), min_eq_left hk, min_eq_left hab, min_self, sub_self, sub_self]

/-- A process `g` started at time `a`, stopped at time `b ≥ a` and shifted by `c`, namely
`n ↦ c + (g (min n b) - g (min n a))`, is constant from time `b` on. -/
theorem add_sub_min_eq_of_ge (hab : a ≤ b) (hk : b ≤ k) :
    c + (g (min k b) - g (min k a)) = c + (g (min b b) - g (min b a)) := by
  rw [min_eq_right hk, min_eq_right (hab.trans hk), min_self, min_eq_right hab]

end Window

namespace MartingaleOnCover

/-- Sampling a martingale on a cover at a stopping time bounded by `i` gives a function that is
σ-integrable with respect to the level `i`. -/
theorem sigmaIntegrable_stoppedValue (hf : MartingaleOnCover f ℱ μ) (hρ : IsStoppingTime ℱ ρ)
    (hρi : ∀ ω, ρ ω ≤ i) : SigmaIntegrable (ℱ i) (stoppedValue f ρ) μ := by
  refine sigmaIntegrable_of_iUnion_eq_univ (ℱ.le i) (s := fun k : ι ↦ {ω | ρ ω = k}) (g := f)
    (fun k ↦ hρ.measurableSpace_le_of_le_const hρi _
      (hρ.measurableSet_stopping_eq_of_countable_range (to_countable _) k))
    (iUnion_setOf_eq_coe_eq_univ fun ω ↦ ((hρi ω).trans_lt (WithTop.coe_lt_top i)).ne)
    (fun k ↦ hf.sigmaIntegrable_of_linearOrder i k) fun k ω hω ↦ stoppedValue_of_eq hω

/-- On a discrete countable time order, a martingale on a cover stopped at a stopping time is a
martingale on a cover. The stopping time may take the value `⊤` and need not be bounded below. -/
theorem stoppedProcess [CompleteSpace E] [SuccOrder ι] [IsSuccArchimedean ι]
    (hf : MartingaleOnCover f ℱ μ) (hτ : IsStoppingTime ℱ τ) :
    MartingaleOnCover (stoppedProcess f τ) ℱ μ := by
  refine of_succ_sub (hf.stronglyAdapted.stoppedProcess_of_countable_range hτ (to_countable _))
    (fun i j hij ↦ ?_) fun i ↦ ?_
  · -- Add the increments `1_{k < τ} (f (k + 1) - f k)` one at a time, starting at level `i`.
    induction hij using Succ.rec with
    | rfl =>
      rw [MeasureTheory.stoppedProcess_eq_stoppedValue]
      exact hf.sigmaIntegrable_stoppedValue ((isStoppingTime_const ℱ i).min hτ)
        fun ω ↦ min_le_left _ _
    | succ k hik ih =>
      rw [← sub_add_cancel (MeasureTheory.stoppedProcess f τ (succ k))
        (MeasureTheory.stoppedProcess f τ k), stoppedProcess_succ_sub_stoppedProcess]
      exact (((hf.sigmaIntegrable (hik.trans (le_succ k))).sub
        (hf.sigmaIntegrable hik)).indicator (ℱ.le k _ (hτ.measurableSet_gt k))).add ih
  · rw [stoppedProcess_succ_sub_stoppedProcess]
    simpa using (hf.isRelativeCondExp_sub (le_succ i)).indicator (hτ.measurableSet_gt i)

/-- A martingale on a cover, started at time `k` on an `ℱ k`-measurable set `A` and stopped at
time `b ≥ k`, is a martingale on a cover. It is the difference of `f` stopped at `b` and `f`
stopped at the stopping time equal to `k` on `A` and to `b` off `A`. -/
theorem indicator_sub_min [CompleteSpace E] [SuccOrder ι] [IsSuccArchimedean ι]
    (hf : MartingaleOnCover f ℱ μ) {k b : ι} (hkb : k ≤ b) {A : Set Ω}
    (hA : MeasurableSet[ℱ k] A) :
    MartingaleOnCover (fun n ↦ A.indicator (f (min n b) - f (min n k))) ℱ μ := by
  classical
  -- Where a stopping time equals `t`, the stopped process samples `f` at `min n t`.
  have hval (τ : Ω → WithTop ι) {t : ι} (n : ι) {ω : Ω} (h : τ ω = t) :
      MeasureTheory.stoppedProcess f τ n ω = f (min n t) ω := by
    rcases le_total n t with h' | h'
    · rw [stoppedProcess_eq_of_le (h ▸ WithTop.coe_le_coe.2 h'), min_eq_left h']
    · rw [stoppedProcess_eq_of_ge (h ▸ WithTop.coe_le_coe.2 h')]
      simp [h, min_eq_right h']
  have heq : MeasureTheory.stoppedProcess f (fun _ ↦ (b : WithTop ι)) -
      MeasureTheory.stoppedProcess f (A.piecewise (fun _ ↦ (k : WithTop ι)) fun _ ↦ b) =
        fun n ↦ A.indicator (f (min n b) - f (min n k)) := by
    funext n ω
    by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω, hval (fun _ ↦ (b : WithTop ι)) (t := b) n (ω := ω) rfl,
        hval (A.piecewise (fun _ ↦ (k : WithTop ι)) fun _ ↦ b) (t := k) n
          (Set.piecewise_eq_of_mem A (fun _ ↦ (k : WithTop ι)) (fun _ ↦ (b : WithTop ι)) hω)]
    · simp [Set.indicator_of_notMem hω, hval (fun _ ↦ (b : WithTop ι)) (t := b) n (ω := ω) rfl,
        hval (A.piecewise (fun _ ↦ (k : WithTop ι)) fun _ ↦ b) (t := b) n
          (Set.piecewise_eq_of_notMem A (fun _ ↦ (k : WithTop ι)) (fun _ ↦ (b : WithTop ι)) hω)]
  exact heq ▸ (hf.stoppedProcess (isStoppingTime_const ℱ b)).sub
    (hf.stoppedProcess (isStoppingTime_piecewise_const hkb hA))

/-- A martingale on a cover `f`, started at time `a`, stopped at time `b ≥ a` and shifted by a
function `c` that is strongly measurable for `⨅ i, ℱ i` and σ-integrable at every level, is a
martingale on a cover. It equals `c` up to time `a` (`TauCeti.add_sub_min_eq_of_le`) and
`c + (f b - f a)` from time `b` on (`TauCeti.add_sub_min_eq_of_ge`). -/
theorem add_sub_min [CompleteSpace E] [SuccOrder ι] [IsSuccArchimedean ι]
    (hf : MartingaleOnCover f ℱ μ) {a b : ι} (hab : a ≤ b) {c : Ω → E}
    (hc : StronglyMeasurable[⨅ i, ℱ i] c) (hcσ : ∀ i, SigmaIntegrable (ℱ i) c μ) :
    MartingaleOnCover (fun n ↦ c + (f (min n b) - f (min n a))) ℱ μ := by
  have h := (const hc hcσ).add (hf.indicator_sub_min hab MeasurableSet.univ)
  simp only [Set.indicator_univ] at h
  exact h

section SigmaFinite

variable [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] {p : ℝ≥0∞}

/-- On a σ-finite filtration, sampling a martingale on a cover at a stopping time bounded by `j`
has `Lᵖ` seminorm at most that of `f j`, for `1 ≤ p ≤ ∞`. The stopping time need not be bounded
below, and its σ-algebra need not be σ-finite. -/
theorem eLpNorm_stoppedValue_le (hf : MartingaleOnCover f ℱ μ) (hρ : IsStoppingTime ℱ ρ)
    (hρj : ∀ ω, ρ ω ≤ j) (hp : 1 ≤ p) :
    eLpNorm (stoppedValue f ρ) p μ ≤ eLpNorm (f j) p μ := by
  have hA (k : ι) : MeasurableSet[ℱ k] {ω | ρ ω = k} := hρ.measurableSet_eq_of_countable k
  -- The level sets `{ρ = k}` partition the space.
  have hd : Pairwise (Disjoint on fun k : ι ↦ {ω | ρ ω = k}) := fun k l hkl ↦
    disjoint_left.2 fun ω (hk : ρ ω = k) (hl : ρ ω = l) ↦
      hkl (WithTop.coe_injective (hk.symm.trans hl))
  have hsum : Measure.sum (fun k : ι ↦ μ.restrict {ω | ρ ω = k}) = μ := by
    rw [← Measure.restrict_iUnion hd fun k ↦ ℱ.le k _ (hA k),
      iUnion_setOf_eq_coe_eq_univ fun ω ↦ ((hρj ω).trans_lt (WithTop.coe_lt_top j)).ne,
      Measure.restrict_univ]
  -- On `{ρ = k}` the sampled value is `f k`, the relative conditional expectation of `f j`.
  have hpiece (k : ι) : eLpNorm (stoppedValue f ρ) p (μ.restrict {ω | ρ ω = k}) ≤
      1 * eLpNorm (f j) p (μ.restrict {ω | ρ ω = k}) := by
    rw [one_mul, eLpNorm_congr_ae (ae_restrict_of_forall_mem (ℱ.le k _ (hA k))
      fun ω hω ↦ stoppedValue_of_eq hω)]
    rcases le_or_gt k j with hkj | hjk
    · have : SigmaFinite ((μ.restrict {ω | ρ ω = k}).trim (ℱ.le k)) := by
        rw [← restrict_trim (ℱ.le k) μ (hA k)]
        infer_instance
      exact ((hf.isRelativeCondExp hkj).restrict (hA k)).eLpNorm_le hp
    · have hempty : {ω | ρ ω = (k : WithTop ι)} = ∅ :=
        eq_empty_of_forall_notMem fun ω (hω : ρ ω = k) ↦
          hjk.not_ge (WithTop.coe_le_coe.1 (hω ▸ hρj ω))
      simp [hempty]
  simpa only [hsum, one_mul] using eLpNorm_sum_measure_le_mul_of_forall_le _ hpiece

/-- On a σ-finite filtration, an `Lᵖ` level `f j` gives `Lᵖ` membership of the martingale on a
cover sampled at any stopping time bounded by `j`, for `1 ≤ p ≤ ∞`. -/
theorem memLp_stoppedValue (hf : MartingaleOnCover f ℱ μ) (hρ : IsStoppingTime ℱ ρ)
    (hρj : ∀ ω, ρ ω ≤ j) (hp : 1 ≤ p) (hfj : MemLp (f j) p μ) :
    MemLp (stoppedValue f ρ) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    ((hf.eLpNorm_stoppedValue_le hρ hρj hp).trans_lt hfj.eLpNorm_lt_top)

/-- On a σ-finite filtration, a martingale on a cover stopped at a stopping time has `Lᵖ`
seminorm at time `i` at most that of `f j` for `i ≤ j`, for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_stoppedProcess_le (hf : MartingaleOnCover f ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hij : i ≤ j) (hp : 1 ≤ p) :
    eLpNorm (MeasureTheory.stoppedProcess f τ i) p μ ≤ eLpNorm (f j) p μ := by
  rw [MeasureTheory.stoppedProcess_eq_stoppedValue]
  exact hf.eLpNorm_stoppedValue_le ((isStoppingTime_const ℱ i).min hτ)
    (fun ω ↦ (min_le_left _ _).trans (WithTop.coe_le_coe.2 hij)) hp

/-- On a σ-finite filtration, an `Lᵖ` level `f j` gives `Lᵖ` membership of the stopped martingale
on a cover at every time `i ≤ j`, for `1 ≤ p ≤ ∞`. -/
theorem memLp_stoppedProcess (hf : MartingaleOnCover f ℱ μ) (hτ : IsStoppingTime ℱ τ)
    (hij : i ≤ j) (hp : 1 ≤ p) (hfj : MemLp (f j) p μ) :
    MemLp (MeasureTheory.stoppedProcess f τ i) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    ((hf.eLpNorm_stoppedProcess_le hτ hij hp).trans_lt hfj.eLpNorm_lt_top)

/-- On a σ-finite filtration, the difference of two stopped processes of a martingale on a cover
has `Lᵖ` seminorm at time `i` at most twice that of `f j` for `i ≤ j`, for `1 ≤ p ≤ ∞`. The two
stopping times need not be ordered. -/
theorem eLpNorm_stoppedProcess_sub_stoppedProcess_le (hf : MartingaleOnCover f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) (hij : i ≤ j) (hp : 1 ≤ p) :
    eLpNorm (MeasureTheory.stoppedProcess f τ i - MeasureTheory.stoppedProcess f σ i) p μ ≤
      2 * eLpNorm (f j) p μ :=
  calc
    _ ≤ eLpNorm (MeasureTheory.stoppedProcess f τ i) p μ +
          eLpNorm (MeasureTheory.stoppedProcess f σ i) p μ :=
      eLpNorm_sub_le hp
    _ ≤ eLpNorm (f j) p μ + eLpNorm (f j) p μ :=
      add_le_add (hf.eLpNorm_stoppedProcess_le hτ hij hp) (hf.eLpNorm_stoppedProcess_le hσ hij hp)
    _ = 2 * eLpNorm (f j) p μ := (two_mul _).symm

/-- On a σ-finite filtration, starting a martingale on a cover at a stopping time costs at most
twice the `Lᵖ` seminorm of a later level, for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_sub_stoppedProcess_le (hf : MartingaleOnCover f ℱ μ) (hσ : IsStoppingTime ℱ σ)
    (hij : i ≤ j) (hp : 1 ≤ p) :
    eLpNorm (f i - MeasureTheory.stoppedProcess f σ i) p μ ≤ 2 * eLpNorm (f j) p μ := by
  -- Stopping at the constant time `i` leaves the value at time `i` unchanged.
  have hi : MeasureTheory.stoppedProcess f (fun _ ↦ (i : WithTop ι)) i = f i :=
    funext fun _ ↦ stoppedProcess_eq_of_le le_rfl
  simpa only [hi] using
    hf.eLpNorm_stoppedProcess_sub_stoppedProcess_le (isStoppingTime_const ℱ i) hσ hij hp

/-- On a σ-finite filtration, starting a stopped martingale on a cover costs at most twice the
`Lᵖ` seminorm of a later level of the original martingale, for `1 ≤ p ≤ ∞`. The stopping and
starting times need not be ordered. -/
theorem eLpNorm_stoppedProcess_sub_stoppedProcess_stoppedProcess_le
    (hf : MartingaleOnCover f ℱ μ) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hij : i ≤ j) (hp : 1 ≤ p) :
    eLpNorm (MeasureTheory.stoppedProcess f τ i -
        MeasureTheory.stoppedProcess (MeasureTheory.stoppedProcess f τ) σ i) p μ ≤
      2 * eLpNorm (f j) p μ := by
  rw [stoppedProcess_stoppedProcess]
  exact hf.eLpNorm_stoppedProcess_sub_stoppedProcess_le hτ (hσ.min hτ) hij hp

end SigmaFinite

/-- A martingale on a cover indexed by `ℤ` with `f b ∈ L¹`, stopped at time `b` and shifted to
start at time `a`, is a martingale for the shifted filtration `k ↦ ℱ (a + k)` indexed by `ℕ`. -/
theorem martingale_min_add_natCast [CompleteSpace E] {ℱ : Filtration ℤ m}
    [SigmaFiniteFiltration μ ℱ] {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {b : ℤ}
    (hfb : Integrable (f b) μ) (a : ℤ) :
    Martingale (fun k : ℕ ↦ f (min (a + k) b)) (ℱ.comp (Nat.mono_cast.const_add a)) μ := by
  have hfst : MartingaleOnCover (fun i ↦ f (min i b)) ℱ μ := by
    have hsp : MeasureTheory.stoppedProcess f (fun _ ↦ (b : WithTop ℤ)) =
        fun i ↦ f (min i b) := by
      funext i ω
      simp [MeasureTheory.stoppedProcess, ← WithTop.coe_inf]
    exact hsp ▸ hf.stoppedProcess (isStoppingTime_const ℱ b)
  have hint (k : ℕ) : Integrable (f (min (a + k) b)) μ :=
    memLp_one_iff_integrable.1 <| hf.memLp_of_le (i := min (a + k) b)
      (min_le_right _ _) le_rfl (memLp_one_iff_integrable.2 hfb)
  exact (martingaleOnCover_iff hint).1 (hfst.comp _)

/-- Let `τ : ℤ → ℕ` be monotone and fix the natural numbers, for instance `Int.toNat`. A martingale
on a cover for the sampled filtration `j ↦ ℱ (τ j)` indexed by `ℤ`, constant from time `b` on
with `f b ∈ L¹`, is a martingale for `ℱ` when read at the natural times. -/
theorem martingale_natCast_of_comp [CompleteSpace E] {ℱ : Filtration ℕ m}
    [SigmaFiniteFiltration μ ℱ] {τ : ℤ → ℕ} (hτ : Monotone τ) (hτk : ∀ k : ℕ, τ k = k)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f (ℱ.comp hτ) μ) {b : ℤ}
    (hfb : ∀ j, b ≤ j → f j = f b) (hint : Integrable (f b) μ) :
    Martingale (fun k : ℕ ↦ f k) ℱ μ := by
  have hℱ : (ℱ.comp hτ).comp (Nat.mono_cast.const_add 0) = ℱ :=
    Filtration.ext <| funext fun k ↦ by simp [hτk]
  have := hf.martingale_min_add_natCast hint 0
  rw [hℱ] at this
  convert this using 2 with k
  rcases le_total (k : ℤ) b with hk | hk
  · rw [zero_add, min_eq_left hk]
  · rw [zero_add, min_eq_right hk, hfb _ hk]

end MartingaleOnCover

section Sharp

open ProbabilityTheory

/-- **The factors in the stopping and starting bounds are sharp.** For every `c < 2` there is an
`ℓ¹`-valued integer-indexed martingale on a finite probability space, and stopping times `σ` and
`τ`, such that for every `p ≠ 0` the level at time `1` has `Lᵖ` seminorm one, so does the process
stopped at `σ`, and both the process started at `σ` and the process stopped at `τ` and then
started at `σ` have `Lᵖ` seminorm larger than `c` times that of the level at time `1`.

Thus the factor `1` in `TauCeti.MartingaleOnCover.eLpNorm_stoppedProcess_le` and the factor `2`
in `TauCeti.MartingaleOnCover.eLpNorm_sub_stoppedProcess_le` and
`TauCeti.MartingaleOnCover.eLpNorm_stoppedProcess_sub_stoppedProcess_stoppedProcess_le` cannot be
lowered, for any `1 ≤ p ≤ ∞`, already for Mathlib's martingales. -/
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
    (martingale_leafDistribution b 1).comp hmono, isStoppingTime_const _ _,
    isStoppingTime_const _ _, fun p hp => ?_⟩
  -- Every function here has constant norm, which is then its `Lᵖ` seminorm.
  have hL {g : Fin (b ^ 1) → lp (fun _ : ℕ => ℝ) 1} {a : ℝ} (hg : ∀ x, ‖g x‖ = a) :
      eLpNorm g p (uniformOn Set.univ) = ENNReal.ofReal a := by
    simpa using eLpNorm_eq_ofReal_of_ae_norm_eq
      StronglyMeasurable.of_discrete.aestronglyMeasurable (.of_forall hg) hp
      (IsProbabilityMeasure.ne_zero (uniformOn Set.univ))
  have hnorm (k : ℤ) : eLpNorm (f k) p (uniformOn Set.univ) = 1 := by
    simpa using hL fun x => norm_leafDistribution b 1 k.toNat x
  have hlt : c * eLpNorm (f 1) p (uniformOn Set.univ) <
      eLpNorm (f 1 - f 0) p (uniformOn Set.univ) := by
    rw [hnorm, mul_one, hL (g := f 1 - f 0) fun x => norm_leafDistribution_succ_sub zero_lt_one x,
      ENNReal.lt_ofReal_iff_toReal_lt hc.ne_top]
    exact hjump
  exact ⟨hnorm 1, hσ ▸ hnorm 0, hσ ▸ hlt, hτ ▸ hτσ ▸ hlt⟩

end Sharp

end TauCeti
