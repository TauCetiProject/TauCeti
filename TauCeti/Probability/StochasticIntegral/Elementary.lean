/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.SimpleStrategy.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Order.Lattice
import TauCeti.Probability.Finance.SimpleStrategy.Congruence
import TauCeti.Probability.Finance.SimpleStrategy.Refinement
import TauCeti.Probability.Finance.SimpleStrategy.Associativity
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Process.TimeMeasure

/-!
# Bounded elementary predictable integrands

`TauCeti.ElementaryIntegrand` records a finite nondecreasing trading grid and bounded
real positions measurable at the left endpoints. These are presentations, not a quotient
by equality of processes: repeated dates and the empty grid are allowed. The associated
process uses intervals open on the left and closed on the right, and is zero at time zero.

The elementary integral is the existing `TauCeti.Finance.simpleGains`, not a new
integration operator. It depends only on the represented process (`integral_congr_toProcess`), and
its finite-sum formula, path continuity, martingale property, finite-time Lᵖ membership, filtration
monotonicity (`ElementaryProcess.monoFiltration`), interval clipping
(`ElementaryProcess.clipIocMul`), and conversion to and from bounded monotone-grid simple holdings
(`ElementaryProcess.ofSimpleHolding`, `ElementaryProcess.exists_simpleHolding_eq`) provide the
starting objects for stochastic-integral completion. Neither completion nor an integral of an
arbitrary predictable process is asserted here.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  §3.2: elementary predictable processes and their stochastic integrals.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A finite-grid presentation of a bounded elementary real predictable integrand.
The height on `(grid i.castSucc, grid i.succ]` is measurable at `grid i.castSucc`. Boundedness is
pointwise; no probability measure or usual-filtration condition is needed. -/
@[ext]
structure ElementaryIntegrand (ℱ : Filtration ℝ≥0 mΩ) where
  /-- Number of trading intervals. -/
  n : ℕ
  /-- The `n+1` endpoints, including the terminal endpoint. -/
  grid : Fin (n + 1) → ℝ≥0
  /-- Endpoints are nondecreasing; empty intervals are permitted. -/
  monotone_grid : Monotone grid
  /-- The positions on the `n` intervals. -/
  height : Fin n → Ω → ℝ
  /-- Every position is known at its left endpoint. -/
  measurable_height : ∀ i, StronglyMeasurable[ℱ (grid i.castSucc)] (height i)
  /-- Every position is bounded, uniformly over sample points. -/
  bounded_height : ∀ i, ∃ C : ℝ, ∀ ω, |height i ω| ≤ C

namespace ElementaryIntegrand

variable {ℱ : Filtration ℝ≥0 mΩ} (K : ElementaryIntegrand ℱ)

private def dates (j : ℕ) : ℝ≥0 := K.grid ⟨min j K.n, by omega⟩

private def positions (j : ℕ) : Ω → ℝ :=
  if h : j < K.n then K.height ⟨j, h⟩ else 0

private theorem positions_of_le {j : ℕ} (hj : K.n ≤ j) : K.positions j = 0 := by
  simp [positions, not_lt.mpr hj]

private theorem dates_castSucc (i : Fin K.n) : K.dates i = K.grid i.castSucc := by
  rw [dates]
  congr 1
  ext
  simp

private theorem dates_succ (i : Fin K.n) : K.dates (i + 1) = K.grid i.succ := by
  simp [dates, Fin.succ]

private theorem positions_eq (i : Fin K.n) : K.positions i = K.height i := by
  simp [positions, i.isLt]

private theorem monotone_dates : Monotone K.dates := fun _ _ hij ↦
  K.monotone_grid (min_le_min_right _ hij)

private theorem measurable_positions (j : ℕ) (hj : j < K.n) :
    StronglyMeasurable[ℱ (K.dates j)] (K.positions j) := by
  rw [K.dates_castSucc ⟨j, hj⟩, K.positions_eq ⟨j, hj⟩]
  exact K.measurable_height ⟨j, hj⟩

private theorem bounded_positions (j : ℕ) : ∃ C : ℝ, ∀ ω, |K.positions j ω| ≤ C := by
  by_cases hj : j < K.n
  · simpa [positions, hj] using K.bounded_height ⟨j, hj⟩
  · exact ⟨0, fun ω ↦ by simp [positions, hj]⟩

private theorem exists_bound_positions : ∃ C : ℝ, ∀ j ω, ‖K.positions j ω‖ ≤ C := by
  choose C hC using K.bounded_height
  obtain ⟨M, hM⟩ := Finite.bddAbove_range C
  refine ⟨max M 0, fun j ω ↦ ?_⟩
  by_cases hj : j < K.n
  · rw [K.positions_eq ⟨j, hj⟩, Real.norm_eq_abs]
    exact (hC ⟨j, hj⟩ ω).trans ((hM ⟨⟨j, hj⟩, rfl⟩).trans (le_max_left _ _))
  · rw [K.positions_of_le (not_lt.mp hj), Pi.zero_apply, norm_zero]
    exact le_max_right _ _

/-- The predictable process represented by the bounded positions and their half-open
trading intervals. It vanishes outside the finite grid. -/
def toProcess : ℝ≥0 → Ω → ℝ :=
  Finance.simpleHolding K.dates K.n K.positions

/-- The elementary integral against an arbitrary real process `X`, with terminal partial
intervals truncated at the evaluation time. -/
def integral (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  Finance.simpleGains K.dates K.n K.positions X

/-- Every `ElementaryIntegrand` has a monotone-grid, left-measurable, uniformly bounded
simple-holding presentation with the same represented process and elementary integrals. -/
private theorem exists_simpleHolding_eq (K : ElementaryIntegrand ℱ) :
    ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ),
      MonotoneOn τ (Set.Iic n) ∧
      (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) ∧
      (∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) ∧
      K.toProcess = Finance.simpleHolding τ n a ∧
      ∀ X : ℝ≥0 → Ω → ℝ, K.integral X = Finance.simpleGains τ n a X :=
  ⟨K.n, K.dates, K.positions, K.monotone_dates.monotoneOn _, K.measurable_positions,
    fun j _ ↦ K.bounded_positions j, rfl, fun _ ↦ rfl⟩

/-- Two elementary integrands that represent the same process have the same elementary integral
against every integrator. -/
theorem integral_congr_toProcess {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {K : ElementaryIntegrand ℱ} {L : ElementaryIntegrand 𝒢}
    (hKL : K.toProcess = L.toProcess) (X : ℝ≥0 → Ω → ℝ) :
    K.integral X = L.integral X := by
  ext t ω
  exact Finance.simpleGains_congr_of_ae_eq_nnvolume
    (K.monotone_dates.monotoneOn _) (L.monotone_dates.monotoneOn _) ω
    (ae_of_all _ fun u ↦ congrFun (congrFun hKL u) ω) t

/-- Finite-sum formula for the represented predictable process. -/
theorem toProcess_def (t : ℝ≥0) (ω : Ω) :
    K.toProcess t ω = ∑ i : Fin K.n,
      (Set.Ioc (K.grid i.castSucc) (K.grid i.succ)).indicator (fun _ ↦ K.height i ω) t := by
  rw [toProcess, Finance.simpleHolding_def, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ by rw [K.dates_castSucc i, K.dates_succ i, K.positions_eq i]

/-- Finite-sum formula for the elementary integral. -/
theorem integral_def (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    K.integral X t ω = ∑ i : Fin K.n, K.height i ω *
      (X (min (K.grid i.succ) t) ω - X (min (K.grid i.castSucc) t) ω) := by
  rw [integral, Finance.simpleGains_def, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ by rw [K.dates_castSucc i, K.dates_succ i, K.positions_eq i]

/-- On a trading interval the represented process equals its height. -/
theorem toProcess_of_mem_Ioc (i : Fin K.n) {t : ℝ≥0}
    (ht : t ∈ Set.Ioc (K.grid i.castSucc) (K.grid i.succ)) (ω : Ω) :
    K.toProcess t ω = K.height i ω := by
  have ht' : t ∈ Set.Ioc (K.dates i) (K.dates (i + 1)) := by
    rwa [K.dates_castSucc i, K.dates_succ i]
  simpa [toProcess, K.positions_eq i] using
    Finance.simpleHolding_of_mem_Ioc (a := K.positions)
      (K.monotone_dates.monotoneOn _) i.isLt ht' ω

/-- Outside the interval from the first to the last grid point the process vanishes. -/
@[simp]
theorem toProcess_of_notMem_Ioc {t : ℝ≥0}
    (ht : t ∉ Set.Ioc (K.grid 0) (K.grid (Fin.last K.n))) (ω : Ω) :
    K.toProcess t ω = 0 := by
  apply Finance.simpleHolding_of_notMem_Ioc (K.monotone_dates.monotoneOn _)
  simpa [dates, Fin.last] using ht

/-- The elementary integral vanishes up to and including the first grid point. -/
@[simp]
theorem integral_of_le {t : ℝ≥0} (ht : t ≤ K.grid 0)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : K.integral X t ω = 0 := by
  apply Finance.simpleGains_of_le (K.monotone_dates.monotoneOn _)
  simpa [dates] using ht

/-- After the last grid point the elementary integral stays at its terminal value. -/
theorem integral_of_ge {t : ℝ≥0} (ht : K.grid (Fin.last K.n) ≤ t)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    K.integral X t ω = K.integral X (K.grid (Fin.last K.n)) ω := by
  have ht' : K.dates K.n ≤ t := by simpa [dates, Fin.last] using ht
  simpa [integral, dates, Fin.last] using
    Finance.simpleGains_of_ge (a := K.positions) (K.monotone_dates.monotoneOn _) ht' X ω

/-- Elementary integrands are strongly predictable on the original filtration. -/
theorem isStronglyPredictable : IsStronglyPredictable ℱ K.toProcess :=
  Finance.isStronglyPredictable_simpleHolding K.measurable_positions

/-- The represented process has one deterministic bound, independent of time and sample. -/
theorem exists_bound_toProcess : ∃ C : ℝ, ∀ t ω, |K.toProcess t ω| ≤ C := by
  obtain ⟨C, hC⟩ := K.exists_bound_positions
  exact ⟨max C 0, fun t ω ↦ Real.norm_eq_abs _ ▸
    Finance.norm_simpleHolding_le (K.monotone_dates.monotoneOn _) t ω fun j _ ↦ hC j ω⟩

/-- The holding is zero at the initial time, which belongs to no trading interval. -/
@[simp high]
theorem toProcess_zero (ω : Ω) : K.toProcess 0 ω = 0 := by
  rw [K.toProcess_def]
  exact sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by simp) _

/-- Every elementary integral starts at zero, even for a nonzero initial integrator. -/
@[simp high]
theorem integral_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : K.integral X 0 ω = 0 := by
  exact K.integral_of_le zero_le X ω

/-- Elementary integration against a continuous path has a continuous path. -/
theorem continuous_integral {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : Continuous (fun t ↦ X t ω)) : Continuous (fun t ↦ K.integral X t ω) := by
  simp_rw [K.integral_def]
  fun_prop

/-- The elementary integral is strongly adapted whenever its integrator is. -/
theorem stronglyAdapted_integral {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (K.integral X) :=
  Finance.stronglyAdapted_simpleGains (K.monotone_dates.monotoneOn _) K.measurable_positions hX

/-- Bounded elementary integration preserves the martingale property, without path
regularity or usual conditions on the filtration. -/
theorem martingale_integral {P : Measure Ω} [SigmaFiniteFiltration P ℱ]
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) : Martingale (K.integral X) ℱ P := by
  apply hX.simpleGains_of_bdd (K.monotone_dates.monotoneOn _) K.measurable_positions
  intro j hj
  obtain ⟨C, hC⟩ := K.bounded_height ⟨j, hj⟩
  exact ⟨C, Filter.Eventually.of_forall fun ω ↦ by simpa [positions, hj] using hC ω⟩

/-- Finite-time Lᵖ membership is preserved by elementary integration with bounded heights.
This includes `p = ∞`; only values of the integrator on the truncated finite grid are used. -/
theorem memLp_integral {P : Measure Ω} {p : ℝ≥0∞}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) p P) (t : ℝ≥0) :
    MemLp (K.integral X t) p P := by
  have hsum : K.integral X t = fun ω ↦ ∑ i : Fin K.n, K.height i ω *
      (X (min (K.grid i.succ) t) ω - X (min (K.grid i.castSucc) t) ω) :=
    funext (K.integral_def X t)
  rw [hsum]
  apply memLp_finsetSum
  intro i _
  obtain ⟨C, hC⟩ := K.bounded_height i
  have hi : MemLp (K.height i) ∞ P := memLp_top_of_bound
    ((K.measurable_height i).mono (ℱ.le _)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)
  exact hi.mul ((hX _).sub (hX _))

private def monoFiltration {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) : ElementaryIntegrand 𝒢 where
  n := K.n
  grid := K.grid
  monotone_grid := K.monotone_grid
  height := K.height
  measurable_height i := (K.measurable_height i).mono (hℱ𝒢 _)
  bounded_height := K.bounded_height

private theorem toProcess_monoFiltration {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) :
    (K.monoFiltration hℱ𝒢).toProcess = K.toProcess := by
  ext t ω
  simp [toProcess_def, monoFiltration]

private theorem integral_monoFiltration {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (X : ℝ≥0 → Ω → ℝ) :
    (K.monoFiltration hℱ𝒢).integral X = K.integral X := by
  ext t ω
  simp [integral_def, monoFiltration]

private def ofSimpleHolding {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) : ElementaryIntegrand ℱ where
  n := n
  grid i := τ i
  monotone_grid i j hij := hτ (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hij
  height i := a i
  measurable_height i := ha i i.isLt
  bounded_height i := hb i i.isLt

private theorem ofSimpleHolding_n {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) :
    (ofSimpleHolding hτ ha hb).n = n := by
  rw [ofSimpleHolding]

private theorem toProcess_ofSimpleHolding {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) (t : ℝ≥0) (ω : Ω) :
    (ofSimpleHolding hτ ha hb).toProcess t ω = Finance.simpleHolding τ n a t ω := by
  rw [toProcess, Finance.simpleHolding_def, Finance.simpleHolding_def, ofSimpleHolding_n]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j < n := mem_range.mp hj
  simp [dates, positions, ofSimpleHolding, hj', Nat.min_eq_left hj'.le]

private theorem integral_ofSimpleHolding {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (ofSimpleHolding hτ ha hb).integral X t ω = Finance.simpleGains τ n a X t ω := by
  rw [integral, Finance.simpleGains_def, Finance.simpleGains_def, ofSimpleHolding_n]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j < n := mem_range.mp hj
  simp [dates, positions, ofSimpleHolding, hj', Nat.min_eq_left hj'.le]

/-- The empty presentation has no intervals and its sole grid point is zero. -/
instance : Zero (ElementaryIntegrand ℱ) where
  zero :=
    { n := 0
      grid := 0
      monotone_grid := monotone_const
      height := Fin.elim0
      measurable_height := fun i ↦ i.elim0
      bounded_height := fun i ↦ i.elim0 }

/-- The empty presentation represents the zero process. -/
@[simp]
theorem toProcess_zero_integrand (t : ℝ≥0) (ω : Ω) :
    (0 : ElementaryIntegrand ℱ).toProcess t ω = 0 := by
  rw [toProcess_def]
  exact Fin.sum_univ_zero _

/-- The elementary integral of the empty presentation is zero. -/
@[simp]
theorem integral_zero_integrand (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (0 : ElementaryIntegrand ℱ).integral X t ω = 0 := by
  rw [integral_def]
  exact Fin.sum_univ_zero _

/-- Scalar multiplication keeps the grid and scales every position. -/
instance : SMul ℝ (ElementaryIntegrand ℱ) where
  smul c K :=
    { n := K.n
      grid := K.grid
      monotone_grid := K.monotone_grid
      height := fun i ω ↦ c * K.height i ω
      measurable_height := fun i ↦ stronglyMeasurable_const.mul (K.measurable_height i)
      bounded_height := fun i ↦ by
        obtain ⟨C, hC⟩ := K.bounded_height i
        exact ⟨|c| * C, fun ω ↦ by
          simpa [abs_mul] using mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg c)⟩ }

private theorem n_smul (c : ℝ) : (c • K).n = K.n := rfl

private theorem dates_smul (c : ℝ) : (c • K).dates = K.dates := rfl

private theorem positions_smul (c : ℝ) : (c • K).positions = c • K.positions := by
  ext j ω
  by_cases hj : j < K.n
  · simp only [positions, HSMul.hSMul, SMul.smul, hj, dite_true]
    rfl
  · simp only [positions, HSMul.hSMul, SMul.smul, hj, dite_false]
    exact (mul_zero c).symm

/-- Scaling the presentation scales its represented process. -/
@[simp]
theorem toProcess_smul (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    (c • K).toProcess t ω = c * K.toProcess t ω := by
  simpa only [toProcess, n_smul, dates_smul, positions_smul] using
    Finance.simpleHolding_smul K.dates K.n c K.positions t ω

/-- Elementary integration commutes with scaling the positions. -/
@[simp]
theorem integral_smul (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (c • K).integral X t ω = c * K.integral X t ω := by
  simpa only [integral, n_smul, dates_smul, positions_smul] using
    Finance.simpleGains_smul K.dates K.n c K.positions X t ω

private theorem exists_toProcess_add_integral_add (K L : ElementaryIntegrand ℱ) :
    ∃ M : ElementaryIntegrand ℱ,
      M.toProcess = K.toProcess + L.toProcess ∧
      ∀ X : ℝ≥0 → Ω → ℝ, M.integral X = K.integral X + L.integral X := by
  obtain ⟨N, ρ, c, -, hρ, hc, hbdd, hhold, hgain⟩ :=
    Finance.exists_simpleHolding_simpleGains_eq_add ℱ
      (K.monotone_dates.monotoneOn _) (L.monotone_dates.monotoneOn _)
      K.measurable_positions L.measurable_positions
  obtain ⟨CK, hCK⟩ := K.exists_bound_positions
  obtain ⟨CL, hCL⟩ := L.exists_bound_positions
  have hc_bdd : ∀ j < N, ∃ C : ℝ, ∀ ω, |c j ω| ≤ C := by
    refine fun j hj ↦ ⟨(∑ _ ∈ range K.n, CK) + ∑ _ ∈ range L.n, CL, fun ω ↦ ?_⟩
    exact (Real.norm_eq_abs _ ▸ hbdd j hj ω).trans (add_le_add
      (sum_le_sum fun i _ ↦ hCK i ω) (sum_le_sum fun i _ ↦ hCL i ω))
  refine ⟨ofSimpleHolding hρ.monotoneOn hc hc_bdd, ?_, fun X ↦ ?_⟩
  · ext t ω
    rw [toProcess_ofSimpleHolding, hhold t ω]
    rfl
  · ext t ω
    rw [integral_ofSimpleHolding, hgain X t ω]
    rfl

/-- A one-interval elementary integrand. The height is selected at `s`, not at `t`. -/
def single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C) :
    ElementaryIntegrand ℱ where
  n := 1
  grid := ![s, t]
  monotone_grid := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  height := fun _ ↦ a
  measurable_height := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ha
  bounded_height := fun _ ↦ hb

/-- A single elementary interval represents exactly its predictable rectangle. -/
@[simp]
theorem toProcess_single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C)
    (u : ℝ≥0) (ω : Ω) :
    (single s t hst a ha hb).toProcess u ω = (Set.Ioc s t).indicator (fun _ ↦ a ω) u := by
  simp [toProcess_def, single]

/-- On a single interval the elementary integral is height times the truncated increment. -/
@[simp]
theorem integral_single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C)
    (X : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    (single s t hst a ha hb).integral X u ω = a ω * (X (min t u) ω - X (min s u) ω) := by
  simp [integral_def, single]

private theorem exists_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ) :
    ∃ M : ElementaryIntegrand ℱ,
      (∀ u ω, M.toProcess u ω = if s < u ∧ u ≤ t then ξ ω * K.toProcess u ω else 0) ∧
      ∀ X T ω, M.integral X T ω = ξ ω * (K.integral X (min T t) ω - K.integral X (min T s) ω) := by
  let S := single s t hst ξ hξ ⟨Cξ, fun ω ↦ Real.norm_eq_abs (ξ ω) ▸ hCξ ω⟩
  obtain ⟨N, σ, c, -, hσ, hc, hbdd, hhold, hgain⟩ :=
    Finance.exists_simpleHolding_simpleGains_eq_mul ℱ
      (K.monotone_dates.monotoneOn _) (S.monotone_dates.monotoneOn _)
      K.measurable_positions S.measurable_positions
  obtain ⟨CK, hCK⟩ := K.exists_bound_positions
  have hc_bdd : ∀ j < N, ∃ C : ℝ, ∀ ω, |c j ω| ≤ C := by
    refine fun j hj ↦ ⟨max Cξ 0 * ∑ _ ∈ range K.n, max CK 0, fun ω ↦ ?_⟩
    refine (Real.norm_eq_abs _ ▸ hbdd j hj ω).trans (mul_le_mul ?_ ?_
      (sum_nonneg fun _ _ ↦ norm_nonneg _) (le_max_right _ _))
    · rw [show S.n = 1 from rfl, sum_range_one]
      exact (show ‖S.positions 0 ω‖ ≤ Cξ by
        simpa [S, single, positions] using hCξ ω).trans (le_max_left _ _)
    · exact sum_le_sum fun i _ ↦ (hCK i ω).trans (le_max_left _ _)
  refine ⟨ofSimpleHolding hσ.monotoneOn hc hc_bdd, fun u ω ↦ ?_, fun X T ω ↦ ?_⟩
  · rw [toProcess_ofSimpleHolding, hhold u ω]
    change S.toProcess u ω * K.toProcess u ω =
      if s < u ∧ u ≤ t then ξ ω * K.toProcess u ω else 0
    rw [toProcess_single]
    simp [Set.indicator_apply]
  · rw [integral_ofSimpleHolding, hgain X T ω]
    change S.integral (K.integral X) T ω =
      ξ ω * (K.integral X (min T t) ω - K.integral X (min T s) ω)
    rw [integral_single, min_comm t T, min_comm s T]

end ElementaryIntegrand

end TauCeti

namespace MeasureTheory.Filtration

open TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The `ℝ`-submodule of bounded elementary predictable processes on a filtration `ℱ`. -/
def elementaryProcessSubmodule (ℱ : Filtration ℝ≥0 mΩ) : Submodule ℝ (ℝ≥0 → Ω → ℝ) where
  carrier := {f | ∃ K : ElementaryIntegrand ℱ, K.toProcess = f}
  zero_mem' := ⟨0, by ext t ω; simp⟩
  add_mem' := by
    rintro f g ⟨K, rfl⟩ ⟨L, rfl⟩
    obtain ⟨M, hM, -⟩ := K.exists_toProcess_add_integral_add L
    exact ⟨M, hM⟩
  smul_mem' := by
    rintro c f ⟨K, rfl⟩
    exact ⟨c • K, by ext t ω; simp⟩

/-- Membership in `elementaryProcessSubmodule` is representability by a finite-grid
`ElementaryIntegrand`. -/
@[simp]
theorem mem_elementaryProcessSubmodule (ℱ : Filtration ℝ≥0 mΩ) {f : ℝ≥0 → Ω → ℝ} :
    f ∈ ℱ.elementaryProcessSubmodule ↔ ∃ K : ElementaryIntegrand ℱ, K.toProcess = f :=
  Iff.rfl

end MeasureTheory.Filtration

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A canonical bounded elementary predictable integrand on a filtration `ℱ`, extensional under
equality of represented processes. Finite-grid presentations (`ElementaryIntegrand`) are
quotiented out via `MeasureTheory.Filtration.elementaryProcessSubmodule` while retaining
well-defined elementary integrals and `ℝ`-module structure. -/
abbrev ElementaryProcess (ℱ : Filtration ℝ≥0 mΩ) := ↥(ℱ.elementaryProcessSubmodule)

/-- Project a finite-grid presentation to its canonical extensional `ElementaryProcess`. -/
def ElementaryIntegrand.toElementaryProcess {ℱ : Filtration ℝ≥0 mΩ}
    (K : ElementaryIntegrand ℱ) : ElementaryProcess ℱ :=
  ⟨K.toProcess, ⟨K, rfl⟩⟩

namespace ElementaryProcess

variable {ℱ : Filtration ℝ≥0 mΩ} (H : ElementaryProcess ℱ)

/-- The represented real-valued predictable process of an `ElementaryProcess`. -/
abbrev toProcess : ℝ≥0 → Ω → ℝ := (H : ℝ≥0 → Ω → ℝ)

/-- Existence of a finite-grid `ElementaryIntegrand` representing `H.toProcess`. -/
theorem exists_integrand : ∃ K : ElementaryIntegrand ℱ, K.toProcess = H.toProcess :=
  H.property

/-- Two `ElementaryProcess`es representing the same process are equal. -/
@[ext]
theorem ext {H K : ElementaryProcess ℱ} (h : ∀ t ω, H.toProcess t ω = K.toProcess t ω) :
    H = K :=
  Subtype.ext (funext₂ h)

end ElementaryProcess

/-- `ElementaryIntegrand.toElementaryProcess` preserves the represented process. -/
@[simp]
theorem ElementaryIntegrand.toProcess_toElementaryProcess {ℱ : Filtration ℝ≥0 mΩ}
    (K : ElementaryIntegrand ℱ) : K.toElementaryProcess.toProcess = K.toProcess := by
  rw [ElementaryIntegrand.toElementaryProcess]

/-- The empty presentation projects to the zero `ElementaryProcess`. -/
@[simp]
theorem ElementaryIntegrand.toElementaryProcess_zero {ℱ : Filtration ℝ≥0 mΩ} :
    (0 : ElementaryIntegrand ℱ).toElementaryProcess = 0 := by
  ext u ω
  simp

namespace ElementaryProcess

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- Elementary integration against `X` as an `ℝ`-linear map on `ElementaryProcess ℱ`. -/
def integralLinearMap (X : ℝ≥0 → Ω → ℝ) : ElementaryProcess ℱ →ₗ[ℝ] (ℝ≥0 → Ω → ℝ) where
  toFun H := H.exists_integrand.choose.integral X
  map_add' H K := by
    obtain ⟨M, hMp, hMi⟩ :=
      H.exists_integrand.choose.exists_toProcess_add_integral_add K.exists_integrand.choose
    have hHK : (H + K).exists_integrand.choose.toProcess = M.toProcess :=
      (H + K).exists_integrand.choose_spec.trans <| by
        simp [H.exists_integrand.choose_spec, K.exists_integrand.choose_spec, hMp]
    exact (ElementaryIntegrand.integral_congr_toProcess hHK X).trans (hMi X)
  map_smul' c H := by
    have hcH : (c • H).exists_integrand.choose.toProcess =
        (c • H.exists_integrand.choose).toProcess := by
      ext t ω
      rw [congrFun (congrFun (c • H).exists_integrand.choose_spec t) ω]
      simp [H.exists_integrand.choose_spec]
    refine (ElementaryIntegrand.integral_congr_toProcess hcH X).trans ?_
    ext t ω
    exact (H.exists_integrand.choose).integral_smul c X t ω

variable (H : ElementaryProcess ℱ)

/-- The elementary integral of an `ElementaryProcess` against an arbitrary real process `X`,
independent of the choice of finite-grid presentation. -/
abbrev integral (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  integralLinearMap X H

/-- Elementary integration of a fixed `ElementaryProcess` as an `ℝ`-linear map in the
integrator. -/
def integratorLinearMap : (ℝ≥0 → Ω → ℝ) →ₗ[ℝ] (ℝ≥0 → Ω → ℝ) :=
  LinearMap.pi fun t ↦ LinearMap.pi fun ω ↦
    ∑ i : Fin H.exists_integrand.choose.n,
      H.exists_integrand.choose.height i ω •
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Ω ↦ ℝ) ω).comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ≥0 ↦ Ω → ℝ)
              (min (H.exists_integrand.choose.grid i.succ) t)) -
          (LinearMap.proj (R := ℝ) (φ := fun _ : Ω ↦ ℝ) ω).comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ≥0 ↦ Ω → ℝ)
              (min (H.exists_integrand.choose.grid i.castSucc) t)))

/-- Evaluating `integratorLinearMap` applies `H.integral`. -/
@[simp]
theorem integratorLinearMap_apply (X : ℝ≥0 → Ω → ℝ) :
    H.integratorLinearMap X = H.integral X := by
  ext t ω
  simp only [integratorLinearMap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul,
    ← ElementaryIntegrand.integral_def]
  rfl

/-- Elementary integration against the zero integrator vanishes. -/
@[simp]
theorem integral_zero : H.integral 0 = 0 := by
  rw [← H.integratorLinearMap_apply]
  exact H.integratorLinearMap.map_zero

/-- Every `ElementaryProcess` has a monotone-grid, left-measurable, uniformly bounded
simple-holding presentation with the same represented process and elementary integrals. -/
theorem exists_simpleHolding_eq :
    ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ),
      MonotoneOn τ (Set.Iic n) ∧
      (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) ∧
      (∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) ∧
      H.toProcess = Finance.simpleHolding τ n a ∧
      ∀ X : ℝ≥0 → Ω → ℝ, H.integral X = Finance.simpleGains τ n a X := by
  obtain ⟨n, τ, a, hτ, ha, hb, hhold, hgain⟩ := H.exists_integrand.choose.exists_simpleHolding_eq
  exact ⟨n, τ, a, hτ, ha, hb, H.exists_integrand.choose_spec.symm.trans hhold, hgain⟩

/-- The elementary integral of `H` agrees with that of any finite-grid presentation `K`
representing `H.toProcess`. -/
theorem integral_eq_of_toProcess {H : ElementaryProcess ℱ} {K : ElementaryIntegrand ℱ}
    (hK : K.toProcess = H.toProcess) (X : ℝ≥0 → Ω → ℝ) :
    H.integral X = K.integral X :=
  ElementaryIntegrand.integral_congr_toProcess (H.exists_integrand.choose_spec.trans hK.symm) X

/-- Two canonical elementary processes agreeing `TauCeti.nnvolume`-almost everywhere at sample `ω`
have identical elementary integrals at every time against any integrator. -/
theorem integral_congr_of_ae_eq_nnvolume {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {H : ElementaryProcess ℱ} {K : ElementaryProcess 𝒢} (ω : Ω)
    (hHK : (fun u ↦ H.toProcess u ω) =ᵐ[TauCeti.nnvolume] fun u ↦ K.toProcess u ω)
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    H.integral X t ω = K.integral X t ω := by
  obtain ⟨n, τ, a, hτ, -, -, hHp, hHg⟩ := H.exists_simpleHolding_eq
  obtain ⟨m, ρ, b, hρ, -, -, hKp, hKg⟩ := K.exists_simpleHolding_eq
  rw [hHg X, hKg X]
  exact Finance.simpleGains_congr_of_ae_eq_nnvolume hτ hρ ω
    (by simpa only [← hHp, ← hKp] using hHK) t

/-- Two canonical elementary processes agreeing `TauCeti.nnvolume.prod P`-almost everywhere have
identical elementary integrals simultaneously at all times outside one `P`-null set. -/
theorem integral_congr_of_ae_eq_nnvolume_prod {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {H : ElementaryProcess ℱ} {K : ElementaryProcess 𝒢}
    (hHK : Function.uncurry H.toProcess =ᵐ[TauCeti.nnvolume.prod P]
      Function.uncurry K.toProcess)
    (X : ℝ≥0 → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ t, H.integral X t ω = K.integral X t ω := by
  obtain ⟨n, τ, a, hτ, -, -, hHp, hHg⟩ := H.exists_simpleHolding_eq
  obtain ⟨m, ρ, b, hρ, -, -, hKp, hKg⟩ := K.exists_simpleHolding_eq
  have h := Finance.simpleGains_congr_of_ae_eq_nnvolume_prod (P := P) (a := a) (b := b)
    (X := X) hτ hρ (by simpa only [Function.uncurry_def, ← hHp, ← hKp] using hHK)
  filter_upwards [h] with ω hω t
  rw [hHg X, hKg X]
  exact hω t

/-- Two canonical elementary processes agreeing `timeMeasure T`-almost everywhere at sample `ω`
have identical elementary integrals through `T` against any integrator. -/
theorem integral_congr_of_ae_eq_timeMeasure {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {H : ElementaryProcess ℱ} {K : ElementaryProcess 𝒢} {T : ℝ≥0} (ω : Ω)
    (hHK : (fun u ↦ H.toProcess u ω) =ᵐ[Probability.timeMeasure T] fun u ↦ K.toProcess u ω)
    (X : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    H.integral X t ω = K.integral X t ω := by
  obtain ⟨n, τ, a, hτ, -, -, hHp, hHg⟩ := H.exists_simpleHolding_eq
  obtain ⟨m, ρ, b, hρ, -, -, hKp, hKg⟩ := K.exists_simpleHolding_eq
  let e : ℝ≥0 ↪o ℝ := OrderEmbedding.subtype _
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hτ' : MonotoneOn (fun j ↦ e (τ j)) (Set.Iic n) := e.monotone.comp_monotoneOn hτ
  have hρ' : MonotoneOn (fun j ↦ e (ρ j)) (Set.Iic m) := e.monotone.comp_monotoneOn hρ
  have hmap : (Probability.timeMeasure T).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (0 : ℝ) T) := by
    ext s hs
    rw [he.map_apply, Probability.timeMeasure_apply T (he.measurable hs), Measure.restrict_apply hs]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    refine ⟨?_, fun hx ↦ ⟨x.toNNReal, ?_, Real.coe_toNNReal x hx.2.1.le⟩⟩
    · rintro ⟨y, ⟨hy, hy0, hyT⟩, rfl⟩
      exact ⟨hy, NNReal.coe_pos.2 hy0, NNReal.coe_le_coe.2 hyT⟩
    · rw [Real.coe_toNNReal x hx.2.1.le]
      exact ⟨hx.1, Real.toNNReal_pos.2 hx.2.1, Real.toNNReal_le_iff_le_coe.2 hx.2.2⟩
  have hT : (fun u ↦ Finance.simpleHolding (fun j ↦ e (τ j)) n a u ω)
      =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T)]
      fun u ↦ Finance.simpleHolding (fun j ↦ e (ρ j)) m b u ω := by
    rw [← hmap]
    apply he.ae_map_iff.mpr
    filter_upwards [hHK] with u hu
    have hu' : Finance.simpleHolding τ n a u ω = Finance.simpleHolding ρ m b u ω := by
      simpa only [← hHp, ← hKp] using hu
    exact (Finance.simpleHolding_map τ n a e u ω).trans
      (hu'.trans (Finance.simpleHolding_map ρ m b e u ω).symm)
  have ht_ae : (fun u ↦ Finance.simpleHolding (fun j ↦ e (τ j)) n a u ω)
      =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (e t))]
      fun u ↦ Finance.simpleHolding (fun j ↦ e (ρ j)) m b u ω :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)) hT
  have h := Finance.simpleGains_congr_on_horizon_of_ae_eq (X := fun u ↦ X u.toNNReal)
    (t := e t) hτ' hρ' (τ 0).coe_nonneg (ρ 0).coe_nonneg ω ht_ae
  have he_nn (u : ℝ≥0) : (e u).toNNReal = u := Real.toNNReal_coe
  rw [hHg X, hKg X]
  simpa only [Finance.simpleGains_map τ n a _ e e.monotone,
    Finance.simpleGains_map ρ m b _ e e.monotone, he_nn] using h

/-- Two canonical elementary processes agreeing `(timeMeasure T).prod P`-almost everywhere have
identical elementary integrals simultaneously through `T` outside one `P`-null set. -/
theorem integral_congr_of_ae_eq_timeMeasure_prod {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {H : ElementaryProcess ℱ} {K : ElementaryProcess 𝒢}
    {T : ℝ≥0}
    (hHK : Function.uncurry H.toProcess =ᵐ[(Probability.timeMeasure T).prod P]
      Function.uncurry K.toProcess)
    (X : ℝ≥0 → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, H.integral X t ω = K.integral X t ω := by
  have hswap := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P)
      (ν := Probability.timeMeasure T)).quasiMeasurePreserving.ae hHK)
  exact hswap.mono fun ω hω t ht ↦ integral_congr_of_ae_eq_timeMeasure ω hω X ht

/-- `ElementaryIntegrand.toElementaryProcess` preserves elementary integrals. -/
@[simp]
theorem integral_toElementaryProcess (K : ElementaryIntegrand ℱ) (X : ℝ≥0 → Ω → ℝ) :
    K.toElementaryProcess.integral X = K.integral X :=
  integral_eq_of_toProcess rfl X

/-- Construct a canonical `ElementaryProcess` from a bounded monotone-grid simple holding. -/
def ofSimpleHolding {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) : ElementaryProcess ℱ :=
  (ElementaryIntegrand.ofSimpleHolding hτ ha hb).toElementaryProcess

/-- `ofSimpleHolding` represents `Finance.simpleHolding`. -/
@[simp]
theorem toProcess_ofSimpleHolding {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) (t : ℝ≥0) (ω : Ω) :
    (ofSimpleHolding hτ ha hb).toProcess t ω = Finance.simpleHolding τ n a t ω :=
  ElementaryIntegrand.toProcess_ofSimpleHolding hτ ha hb t ω

/-- `ofSimpleHolding` has elementary integral `Finance.simpleGains`. -/
@[simp]
theorem integral_ofSimpleHolding {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (ofSimpleHolding hτ ha hb).integral X t ω = Finance.simpleGains τ n a X t ω := by
  rw [ofSimpleHolding, integral_toElementaryProcess, ElementaryIntegrand.integral_ofSimpleHolding]

/-- Constructing an `ElementaryProcess` from an empty grid produces `0`. -/
@[simp]
theorem ofSimpleHolding_zero {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic 0)) (ha : ∀ j < 0, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < 0, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) :
    ofSimpleHolding hτ ha hb = 0 := by
  ext u ω
  simp [Finance.simpleHolding_def]

/-- Constructing an `ElementaryProcess` from zero heights produces `0`. -/
@[simp]
theorem ofSimpleHolding_zero_height {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] ((0 : ℕ → Ω → ℝ) j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |(0 : ℕ → Ω → ℝ) j ω| ≤ C) :
    ofSimpleHolding hτ ha hb = 0 := by
  ext u ω
  simp [Finance.simpleHolding_def]

/-- Elementary processes are strongly predictable on the original filtration. -/
theorem isStronglyPredictable : IsStronglyPredictable ℱ H.toProcess := by
  rw [← H.exists_integrand.choose_spec]
  exact H.exists_integrand.choose.isStronglyPredictable

/-- The represented process has one deterministic bound, independent of time and sample. -/
theorem exists_bound_toProcess : ∃ C : ℝ, ∀ t ω, |H.toProcess t ω| ≤ C := by
  rw [← H.exists_integrand.choose_spec]
  exact H.exists_integrand.choose.exists_bound_toProcess

/-- Every elementary process vanishes at time zero. -/
@[simp high]
theorem toProcess_eval_zero (ω : Ω) : H.toProcess 0 ω = 0 := by
  rw [← H.exists_integrand.choose_spec]
  exact H.exists_integrand.choose.toProcess_zero ω

/-- Every elementary integral starts at zero, even for a nonzero initial integrator. -/
@[simp high]
theorem integral_eval_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : H.integral X 0 ω = 0 :=
  H.exists_integrand.choose.integral_zero X ω

/-- Elementary integration against a continuous path has a continuous path. -/
theorem continuous_integral {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : Continuous (fun t ↦ X t ω)) : Continuous (fun t ↦ H.integral X t ω) :=
  H.exists_integrand.choose.continuous_integral hX

/-- The elementary integral is strongly adapted whenever its integrator is. -/
theorem stronglyAdapted_integral {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (H.integral X) :=
  H.exists_integrand.choose.stronglyAdapted_integral hX

/-- Bounded elementary integration preserves the martingale property, without path
regularity or usual conditions on the filtration. -/
theorem martingale_integral {P : Measure Ω} [SigmaFiniteFiltration P ℱ]
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) : Martingale (H.integral X) ℱ P :=
  H.exists_integrand.choose.martingale_integral hX

/-- Finite-time Lᵖ membership is preserved by elementary integration. -/
theorem memLp_integral {P : Measure Ω} {p : ℝ≥0∞}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) p P) (t : ℝ≥0) :
    MemLp (H.integral X t) p P :=
  H.exists_integrand.choose.memLp_integral hX t

/-- Enlarging the filtration on the same measurable space preserves `ElementaryProcess`. -/
def monoFiltration {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) : ElementaryProcess 𝒢 :=
  ⟨H.toProcess,
    ⟨H.exists_integrand.choose.monoFiltration hℱ𝒢, by
      rw [ElementaryIntegrand.toProcess_monoFiltration, H.exists_integrand.choose_spec]⟩⟩

/-- Enlarging the filtration does not change the represented process. -/
@[simp]
theorem toProcess_monoFiltration {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) :
    (H.monoFiltration hℱ𝒢).toProcess = H.toProcess := by
  rw [monoFiltration]

/-- Enlarging the filtration does not change the elementary integral. -/
@[simp]
theorem integral_monoFiltration {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (X : ℝ≥0 → Ω → ℝ) :
    (H.monoFiltration hℱ𝒢).integral X = H.integral X := by
  rw [integral_eq_of_toProcess (K := H.exists_integrand.choose.monoFiltration hℱ𝒢)
    (by
      rw [ElementaryIntegrand.toProcess_monoFiltration, H.exists_integrand.choose_spec]
      rfl) X]
  exact H.exists_integrand.choose.integral_monoFiltration hℱ𝒢 X

/-- Enlarging the filtration preserves the zero `ElementaryProcess`. -/
@[simp]
theorem monoFiltration_zero {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) :
    (0 : ElementaryProcess ℱ).monoFiltration hℱ𝒢 = 0 := by
  ext u ω
  simp

/-- Enlarging the filtration distributes over addition. -/
@[simp]
theorem monoFiltration_add {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (H K : ElementaryProcess ℱ) :
    (H + K).monoFiltration hℱ𝒢 = H.monoFiltration hℱ𝒢 + K.monoFiltration hℱ𝒢 := by
  ext u ω
  simp

/-- Enlarging the filtration commutes with scalar multiplication. -/
@[simp]
theorem monoFiltration_smul {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (c : ℝ)
    (H : ElementaryProcess ℱ) :
    (c • H).monoFiltration hℱ𝒢 = c • H.monoFiltration hℱ𝒢 := by
  ext u ω
  simp

/-- Enlarging the filtration commutes with negation. -/
@[simp]
theorem monoFiltration_neg {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (H : ElementaryProcess ℱ) :
    (-H).monoFiltration hℱ𝒢 = -H.monoFiltration hℱ𝒢 := by
  ext u ω
  simp

/-- Enlarging the filtration distributes over subtraction. -/
@[simp]
theorem monoFiltration_sub {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (H K : ElementaryProcess ℱ) :
    (H - K).monoFiltration hℱ𝒢 = H.monoFiltration hℱ𝒢 - K.monoFiltration hℱ𝒢 := by
  ext u ω
  simp

/-- Clip an `ElementaryProcess` to `(s, t]` and multiply by a bounded
`ℱ s`-measurable random variable `ξ`. -/
def clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ) :
    ElementaryProcess ℱ :=
  (H.exists_integrand.choose.exists_clipIocMul hst hξ hCξ).choose.toElementaryProcess

/-- Clipping an `ElementaryProcess` to `(s, t]` and multiplying by `ξ` multiplies its
represented process by `1_{(s, t]} · ξ`. -/
@[simp]
theorem toProcess_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (u : ℝ≥0) (ω : Ω) :
    (H.clipIocMul hst hξ hCξ).toProcess u ω =
      if s < u ∧ u ≤ t then ξ ω * H.toProcess u ω else 0 := by
  rw [clipIocMul, ElementaryIntegrand.toProcess_toElementaryProcess,
    (H.exists_integrand.choose.exists_clipIocMul hst hξ hCξ).choose_spec.1,
    H.exists_integrand.choose_spec]

/-- Clipping an `ElementaryProcess` to `(s, t]` and multiplying by `ξ` multiplies the `(s, t]`
increment of its elementary integral by `ξ`. -/
@[simp]
theorem integral_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    (H.clipIocMul hst hξ hCξ).integral X T ω =
      ξ ω * (H.integral X (min T t) ω - H.integral X (min T s) ω) := by
  rw [clipIocMul, integral_toElementaryProcess,
    (H.exists_integrand.choose.exists_clipIocMul hst hξ hCξ).choose_spec.2]
  rfl

/-- Clipping an `ElementaryProcess` to an empty interval `(t, t]` produces `0`. -/
@[simp]
theorem clipIocMul_self {t : ℝ≥0} (ht : t ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ t] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ) :
    H.clipIocMul ht hξ hCξ = 0 := by
  ext u ω
  rw [toProcess_clipIocMul]
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, ite_eq_right_iff, and_imp]
  intro htu hut
  exact absurd (htu.trans_le hut) (lt_irrefl t)

/-- Clipping the zero `ElementaryProcess` to `(s, t]` produces `0`. -/
@[simp]
theorem zero_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ) :
    (0 : ElementaryProcess ℱ).clipIocMul hst hξ hCξ = 0 := by
  ext u ω
  simp

/-- Clipping an `ElementaryProcess` to `(s, t]` and multiplying by `0` produces `0`. -/
@[simp]
theorem clipIocMul_zero {s t : ℝ≥0} (hst : s ≤ t)
    (hξ : StronglyMeasurable[ℱ s] (0 : Ω → ℝ)) {Cξ : ℝ} (hCξ : ∀ ω, ‖(0 : Ω → ℝ) ω‖ ≤ Cξ) :
    H.clipIocMul hst hξ hCξ = 0 := by
  ext u ω
  simp

/-- Clipping a sum of `ElementaryProcess`es to `(s, t]` and multiplying by `ξ` distributes over
addition. -/
@[simp]
theorem add_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (H K : ElementaryProcess ℱ) :
    (H + K).clipIocMul hst hξ hCξ =
      H.clipIocMul hst hξ hCξ + K.clipIocMul hst hξ hCξ := by
  ext u ω
  by_cases h : s < u ∧ u ≤ t <;> simp [h, mul_add]

/-- Clipping a scalar multiple of an `ElementaryProcess` to `(s, t]` and multiplying by `ξ`
commutes with scalar multiplication. -/
@[simp]
theorem smul_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (c : ℝ) (H : ElementaryProcess ℱ) :
    (c • H).clipIocMul hst hξ hCξ = c • H.clipIocMul hst hξ hCξ := by
  ext u ω
  by_cases h : s < u ∧ u ≤ t <;> simp [h, mul_left_comm]

/-- Clipping a negated `ElementaryProcess` to `(s, t]` and multiplying by `ξ` commutes with
negation. -/
@[simp]
theorem neg_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (H : ElementaryProcess ℱ) :
    (-H).clipIocMul hst hξ hCξ = -H.clipIocMul hst hξ hCξ := by
  ext u ω
  by_cases h : s < u ∧ u ≤ t <;> simp [h]

/-- Clipping a difference of `ElementaryProcess`es to `(s, t]` and multiplying by `ξ`
distributes over subtraction. -/
@[simp]
theorem sub_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (H K : ElementaryProcess ℱ) :
    (H - K).clipIocMul hst hξ hCξ =
      H.clipIocMul hst hξ hCξ - K.clipIocMul hst hξ hCξ := by
  ext u ω
  by_cases h : s < u ∧ u ≤ t <;> simp [h, mul_sub]

/-- A one-interval elementary process. The height is selected at `s`, not at `t`. -/
def single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C) :
    ElementaryProcess ℱ :=
  (ElementaryIntegrand.single s t hst a ha hb).toElementaryProcess

/-- A single elementary interval represents its predictable rectangle. -/
@[simp]
theorem toProcess_single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C)
    (u : ℝ≥0) (ω : Ω) :
    (single s t hst a ha hb).toProcess u ω = (Set.Ioc s t).indicator (fun _ ↦ a ω) u :=
  ElementaryIntegrand.toProcess_single s t hst a ha hb u ω

/-- On a single interval the elementary integral is height times the truncated increment. -/
@[simp]
theorem integral_single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C)
    (X : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    (single s t hst a ha hb).integral X u ω = a ω * (X (min t u) ω - X (min s u) ω) := by
  rw [single, integral_toElementaryProcess, ElementaryIntegrand.integral_single]

/-- A single-interval elementary process on an empty interval `(t, t]` is `0`. -/
@[simp]
theorem single_self (t : ℝ≥0) (ht : t ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ t] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C) :
    single t t ht a ha hb = 0 := by
  ext u ω
  simp

/-- A single-interval elementary process with zero height is `0`. -/
@[simp]
theorem single_zero (s t : ℝ≥0) (hst : s ≤ t)
    (ha : StronglyMeasurable[ℱ s] (0 : Ω → ℝ)) (hb : ∃ C : ℝ, ∀ ω, |(0 : Ω → ℝ) ω| ≤ C) :
    single s t hst 0 ha hb = 0 := by
  ext u ω
  simp

end ElementaryProcess

end TauCeti
