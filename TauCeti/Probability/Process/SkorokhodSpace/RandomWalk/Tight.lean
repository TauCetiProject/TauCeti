/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath
import TauCeti.Algebra.Order.Floor.Semiring
import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Independence.DrawShift
import TauCeti.Probability.InfinitelyDivisible.PartialSums
import TauCeti.Probability.Process.Aldous
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Probability.Process.SkorokhodSpace.Modulus
import TauCeti.Probability.Process.SkorokhodSpace.Tight

/-!
# Tightness of the paths of random walks

Let `ρ i` be probability laws on a finite-dimensional real normed space `E` and `k i` natural
numbers, for `i` in any index type. The random walk with independent steps of law `ρ i`, run at
speed `k i`, is the random càdlàg path `t ↦ ∑_{l < ⌊k i t⌋} ω l`. Its value at time `1` is the sum
of `k i` steps, of law `TauCeti.iidSumLaw (ρ i) (k i)`.

The laws of these paths form a tight set for the J1 topology iff the laws of their values at time
`1` do (`TauCeti.Cadlag.isTightMeasureSet_map_stepPath_iff`). In particular they are tight if the
sums converge in distribution
(`MeasureTheory.TendstoInDistribution.isTightMeasureSet_map_stepPath`). This is the tightness part
of Skorokhod's theorem on the convergence of random walks to Lévy processes. The speeds `k i` need
not tend to infinity: the paths of slow walks have few jumps, far from each other.

The proof is Aldous's. After a stopping time `τ`, the increment of the walk over `[τ, τ + u]` is the
sum of `⌊k u⌋` or `⌊k u⌋ + 1` steps independent of the past, which is small in probability for
small `u` and large `k` (`MeasureTheory.IsTightMeasureSet.exists_forall_iidSumLaw_le`).

## References

* A. V. Skorokhod, *Limit theorems for stochastic processes with independent increments*, Theory
  Probab. Appl. 2 (1957), 138–171, Theorem 2.7.
* D. Aldous, *Stopping times and tightness*, Ann. Probab. 6 (1978), 335–340, Theorem 1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Cadlag

section Walk

/-- The filtration of the walk at speed `c`: at time `t` it knows the first `⌊c t⌋` steps. -/
private noncomputable def walkFiltration (E : Type*) [MeasurableSpace E] (c : ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → E)) :=
  (Probability.drawFiltration (fun l (ω : ℕ → E) ↦ ω l) measurable_pi_apply).comp
    (Nat.floor_mono.comp mul_right_mono : Monotone fun t : ℝ≥0 ↦ ⌊c * t⌋₊)

/-- The walk is adapted to its filtration. -/
private theorem adapted_walkFiltration {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (c : ℝ≥0) :
    Adapted (walkFiltration E c) fun t ω ↦ ∑ l ∈ Finset.range ⌊c * t⌋₊, ω l := fun t ↦ by
  rw [walkFiltration, Filtration.measurable_comp_iff]
  exact Finset.measurable_fun_sum _ fun l hl ↦
    Probability.measurable_drawFiltration measurable_pi_apply (Finset.mem_range.1 hl)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (ρ : Measure E) [IsProbabilityMeasure ρ]

/-- **The walk after a stopping time.** The sum of the `m` steps that follow a stopping time of the
walk at speed `c` is a sum of `m` independent draws. -/
private theorem hasLaw_sum_range_stoppingTime {c : ℝ≥0} {τ : (ℕ → E) → ℝ≥0}
    (hτ : IsStoppingTime (walkFiltration E c) (fun ω ↦ (τ ω : WithTop ℝ≥0))) (m : ℕ) :
    HasLaw (fun ω ↦ ∑ l ∈ Finset.range m, ω (⌊c * τ ω⌋₊ + l)) (iidSumLaw ρ m)
      (Measure.infinitePi fun _ ↦ ρ) := by
  have hsum : Measurable fun ω : ℕ → E ↦ ∑ l ∈ Finset.range m, ω l := by fun_prop
  refine hτ.hasLaw_stoppedValue (P := Measure.infinitePi fun _ ↦ ρ)
    (U := fun s ω ↦ ∑ l ∈ Finset.range m, ω (⌊c * s⌋₊ + l))
    (ae_of_all _ fun ω ↦ WithTop.coe_ne_top) (ae_of_all _ fun ω ↦ ?_) (fun s ↦ ?_) fun s ↦ ?_
  · have h := (stepPath c fun n ↦ ∑ l ∈ Finset.range m, ω (n + l)).isCadlag.isRightContinuous
    rwa [funext (stepPath_apply c _)] at h
  · exact (hasLaw_sum_range_infinitePi ρ m).comp
      (SymbolicDynamics.FullShift.measurePreserving_shift ρ ⌊c * s⌋₊).hasLaw
  · rw [walkFiltration, Filtration.comp_apply]
    refine indep_of_indep_of_le_left (Probability.indep_shift_drawFiltration ⌊c * s⌋₊) ?_
    exact (hsum.comp (comap_measurable _)).comap_le

/-- If the sums of at most `⌊c u⌋ + 1` draws have norm at least `ε` with probability at most `η`,
then the walk at speed `c` moves by at least `ε` between a stopping time `τ` and `τ + u` with
probability at most `2 η`. -/
private theorem measure_le_dist_sum_range_le {c : ℝ≥0} {τ : (ℕ → E) → ℝ≥0}
    (hτ : IsStoppingTime (walkFiltration E c) (fun ω ↦ (τ ω : WithTop ℝ≥0))) {u : ℝ≥0} {ε : ℝ}
    {η : ℝ≥0∞} (h : ∀ m ≤ ⌊c * u⌋₊ + 1, iidSumLaw ρ m {x | ε ≤ ‖x‖} ≤ η) :
    Measure.infinitePi (fun _ ↦ ρ) {ω : ℕ → E | ε ≤ dist (∑ l ∈ Finset.range ⌊c * (τ ω + u)⌋₊, ω l)
      (∑ l ∈ Finset.range ⌊c * τ ω⌋₊, ω l)} ≤ 2 * η := by
  have hle (m : ℕ) (hm : m ≤ ⌊c * u⌋₊ + 1) : Measure.infinitePi (fun _ ↦ ρ)
      {ω : ℕ → E | ε ≤ ‖∑ l ∈ Finset.range m, ω (⌊c * τ ω⌋₊ + l)‖} ≤ η := by
    exact ((hasLaw_sum_range_stoppingTime ρ hτ m).measure_eq
      (measurableSet_le measurable_const measurable_norm)).trans_le (h m hm)
  rw [two_mul]
  refine (measure_mono fun ω hω ↦ ?_).trans
    ((measure_union_le _ _).trans (add_le_add (hle ⌊c * u⌋₊ (by omega)) (hle _ le_rfl)))
  -- the number of steps between `τ` and `τ + u` is `⌊c u⌋` or `⌊c u⌋ + 1`
  have h1 := Nat.le_floor_add (zero_le (a := c * τ ω)) (zero_le (a := c * u))
  have h2 := Nat.floor_add_le_floor_add_floor_add_one (c * τ ω) (c * u)
  rw [← mul_add] at h1 h2
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_self_add.trans h1)
  rw [mem_ofPred_eq, hm, dist_eq_norm, Finset.sum_range_add, add_sub_cancel_left] at hω
  obtain rfl | rfl : m = ⌊c * u⌋₊ ∨ m = ⌊c * u⌋₊ + 1 := by omega
  · exact Or.inl hω
  · exact Or.inr hω

end Walk

section Tight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {ρ : ι → Measure E}
  [∀ i, IsProbabilityMeasure (ρ i)] {k : ι → ℕ}

/-- If the sums of `k i` draws from `ρ i` have tight laws, then for walks that are fast enough the
increments after stopping times over short times are small in probability. -/
private theorem exists_eventually_forall_measure_le_dist_le
    (h : IsTightMeasureSet (range fun i ↦ iidSumLaw (ρ i) (k i))) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞}
    (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ i in comap k atTop, ∀ τ : (ℕ → E) → ℝ≥0,
      IsStoppingTime (walkFiltration E (k i)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) → ∀ u ≤ δ,
        Measure.infinitePi (fun _ ↦ ρ i) {ω : ℕ → E |
          ε ≤ dist (∑ l ∈ Finset.range ⌊(k i : ℝ≥0) * (τ ω + u)⌋₊, ω l)
            (∑ l ∈ Finset.range ⌊(k i : ℝ≥0) * τ ω⌋₊, ω l)} ≤ η := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨a, ha, haS⟩ := h.exists_forall_iidSumLaw_le hε (ENNReal.half_pos hη.ne')
  lift a to ℝ≥0 using ha.le
  have ha : 0 < a := NNReal.coe_pos.1 ha
  refine ⟨a / 2, by positivity, ?_⟩
  filter_upwards [tendsto_comap.eventually
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / a : ℝ≥0))] with i hi τ hτ u hu
  refine (measure_le_dist_sum_range_le (ρ i) hτ fun m hm ↦ haS i m ?_).trans_eq
    (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top)
  -- `m ≤ k u + 1 ≤ k a / 2 + k a / 2`
  rw [div_le_iff₀ ha] at hi
  have hmk : (m : ℝ≥0) ≤ a * k i := by
    calc (m : ℝ≥0) ≤ ⌊(k i : ℝ≥0) * u⌋₊ + 1 := by exact_mod_cast hm
      _ ≤ k i * (a / 2) + k i * a / 2 := by
        gcongr
        · exact (Nat.floor_le zero_le).trans (by gcongr)
        · rwa [le_div_iff₀ two_pos, one_mul]
      _ = a * k i := by rw [← mul_div_assoc, add_halves, mul_comm]
  exact_mod_cast hmk

/-- If the sums of `k i` draws from `ρ i` have tight laws, then the càdlàg modulus of the walk with
steps of law `ρ i` at speed `k i` is small in probability, uniformly in `i`. -/
private theorem exists_forall_measure_le_cadlagModulus_le
    (h : IsTightMeasureSet (range fun i ↦ iidSumLaw (ρ i) (k i))) {T : ℝ≥0} (hT : 0 < T)
    {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, Measure.infinitePi (fun _ ↦ ρ i) {ω : ℕ → E |
      ε ≤ cadlagModulus (stepPath (k i) fun j ↦ ∑ l ∈ Finset.range j, ω l) δ T} ≤ η := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_measure_le_cadlagModulus_le (l := comap k atTop)
    (μ := fun i ↦ Measure.infinitePi fun _ : ℕ ↦ ρ i) (F := fun i ↦ walkFiltration E (k i))
    (X := fun i t ω ↦ stepPath (k i) (fun j ↦ ∑ l ∈ Finset.range j, ω l) t)
    (fun i ↦ by simpa only [stepPath_apply] using (adapted_walkFiltration (k i)).stronglyAdapted)
    (fun i ω ↦ (stepPath (k i) _).isCadlag)
    (fun N ε hε η hη ↦ by
      obtain ⟨δ, hδ, hev⟩ := exists_eventually_forall_measure_le_dist_le h hε hη
      simp only [stepPath_apply]
      exact ⟨δ, hδ, hev.mono fun i hi τ hτ _ ↦ hi τ hτ⟩) hT hε hη
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_comap.1 hev)
  refine ⟨min δ (K + 1 : ℝ≥0)⁻¹, by positivity, fun i ↦ ?_⟩
  rcases le_or_gt K (k i) with hi | hi
  · refine (measure_mono fun ω hω ↦ ?_).trans (hK _ hi i rfl)
    exact le_trans hω (monotone_cadlagModulus _ T (min_le_left _ _))
  · -- the jumps of a walk at speed less than `K` are more than `1 / (K + 1)` apart
    have hlt : (k i : ℝ≥0) * min δ (K + 1 : ℝ≥0)⁻¹ < 1 := by
      calc (k i : ℝ≥0) * min δ (K + 1 : ℝ≥0)⁻¹ ≤ k i * (K + 1 : ℝ≥0)⁻¹ := by
            gcongr
            exact min_le_right _ _
        _ < 1 := by
          rw [← div_eq_mul_inv, div_lt_one (by positivity)]
          exact_mod_cast hi.trans (Nat.lt_succ_self K)
    simp [cadlagModulus_stepPath_eq_zero _ hlt hT, hε.ne']

/-- **Tightness of the paths of random walks.** For `i` in any index type, let `ρ i` be a
probability law on a finite-dimensional real normed space and `k i` a natural number. The
laws of the step paths `t ↦ ∑_{l < ⌊k i t⌋} ω l` of the random walks with independent steps of law
`ρ i`, run at speed `k i`, form a tight set for the J1 topology iff the laws of the sums of `k i`
steps, which are the laws of the values of these paths at time `1`, form a tight set. -/
theorem isTightMeasureSet_map_stepPath_iff :
    IsTightMeasureSet (range fun i ↦ (Measure.infinitePi fun _ : ℕ ↦ ρ i).map
      fun ω ↦ stepPath (k i) fun j ↦ ∑ l ∈ Finset.range j, ω l) ↔
      IsTightMeasureSet (range fun i ↦ iidSumLaw (ρ i) (k i)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hm (i : ι) : Measurable fun ω : ℕ → E ↦
      stepPath (k i) fun j ↦ ∑ l ∈ Finset.range j, ω l :=
    (measurable_stepPath (k i)).comp (by fun_prop)
  -- the value of the path at time `t` is the sum of `⌊k i t⌋` steps
  have heval (i : ι) (t : ℝ≥0) : ((Measure.infinitePi fun _ : ℕ ↦ ρ i).map
      fun ω ↦ stepPath (k i) fun j ↦ ∑ l ∈ Finset.range j, ω l).map (fun x ↦ x t) =
        iidSumLaw (ρ i) ⌊(k i : ℝ≥0) * t⌋₊ := by
    rw [Measure.map_map (measurable_eval t) (hm i), ← (hasLaw_sum_range_infinitePi (ρ i) _).map_eq]
    simp only [Function.comp_def, stepPath_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [← range_comp, Function.comp_def, heval, mul_one, Nat.floor_natCast]
      using h.cadlag_map_eval 1
  · refine dense_univ.cadlag_isTightMeasureSet_iff_map_eval_and_cadlagModulus.2
      ⟨fun t _ ↦ ?_, fun T hT ε η hε hη ↦ ?_⟩
    · refine (h.iidSumLaw_of_le_mul t).subset ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, _, ?_, (heval i t).symm⟩
      have hfloor : (⌊(k i : ℝ≥0) * t⌋₊ : ℝ≥0) ≤ t * k i := by
        rw [mul_comm (t : ℝ≥0)]
        exact Nat.floor_le zero_le
      exact_mod_cast hfloor
    · obtain ⟨δ, hδ, hle⟩ := exists_forall_measure_le_cadlagModulus_le h hT hε hη
      refine ⟨δ, hδ, forall_mem_range.2 fun i ↦ ?_⟩
      rw [Measure.map_apply (hm i)
        (measurableSet_le measurable_const (measurable_cadlagModulus δ T))]
      exact hle i

end Tight

end TauCeti.Cadlag

/-- **Tightness in Skorokhod's theorem for random walks.** If the sums of `k n` independent draws
from `ρ n` converge in distribution, then the laws of the step paths `t ↦ ∑_{l < ⌊k n t⌋} ω l` of
the random walks with steps of law `ρ n`, run at speed `k n`, form a tight set for the J1 topology.
The numbers `k n` need not tend to infinity. -/
theorem MeasureTheory.TendstoInDistribution.isTightMeasureSet_map_stepPath {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {ρ : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ρ n)] {k : ℕ → ℕ}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E}
    (h : TendstoInDistribution (fun n (x : Fin (k n) → E) ↦ ∑ l, x l) atTop Z
      (fun n ↦ Measure.pi fun _ ↦ ρ n) P) :
    IsTightMeasureSet (range fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ ρ n).map
      fun ω ↦ TauCeti.Cadlag.stepPath (k n) fun j ↦ ∑ l ∈ Finset.range j, ω l) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [TauCeti.Cadlag.isTightMeasureSet_map_stepPath_iff]
  simpa only [TauCeti.iidSumLaw_def, Measure.coe_toProbabilityMeasure]
    using TauCeti.isTightMeasureSet_range_of_tendsto h.tendsto
