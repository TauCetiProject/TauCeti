/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.SimpleStrategy.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Order.Lattice
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Finance.SimpleStrategy.Congruence
import TauCeti.Probability.Finance.SimpleStrategy.Refinement
import TauCeti.Probability.Finance.SimpleStrategy.Associativity
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Process.TimeMeasure

/-!
# Bounded elementary predictable integrands

`TauCeti.ElementaryIntegrand` is the canonical extensional `ℝ`-submodule of bounded
elementary predictable integrands on a filtration `ℱ`: processes represented by a finite
nondecreasing trading grid and uniformly bounded positions measurable at the left endpoints
(with half-open intervals `(t_i, t_{i+1}]` and value `0` at time `0`).

The elementary integral `ElementaryIntegrand.integral` is backed by the existing
`TauCeti.Finance.simpleGains` and is independent of the choice of finite-grid presentation,
forming an `ℝ`-linear map in both the integrand (`ElementaryIntegrand.integralLinearMap`) and the
integrator (`ElementaryIntegrand.integratorLinearMap`). Conversion to and from bounded
monotone-grid simple holdings (`ElementaryIntegrand.ofSimpleHolding`,
`ElementaryIntegrand.exists_simpleHolding_eq`), truncation of unbounded simple holdings
(`ElementaryIntegrand.exists_approx_of_simpleHolding`), filtration monotonicity
(`ElementaryIntegrand.monoFiltration`), interval clipping (`ElementaryIntegrand.clipIocMul`), path
continuity, martingale preservation, and finite-time `Lᵖ` membership provide the starting objects
for stochastic-integral completion.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  §3.2: elementary predictable processes and their stochastic integrals.
-/

noncomputable section

open MeasureTheory Finset
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Internal finite-grid presentation of a bounded elementary real predictable integrand.
The height on `(grid i.castSucc, grid i.succ]` is measurable at `grid i.castSucc`. Boundedness is
pointwise; no probability measure or usual-filtration condition is needed. -/
private structure ElementaryPresentation (ℱ : Filtration ℝ≥0 mΩ) where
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

namespace ElementaryPresentation

variable {ℱ : Filtration ℝ≥0 mΩ} (K : ElementaryPresentation ℱ)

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
private def toProcess : ℝ≥0 → Ω → ℝ :=
  Finance.simpleHolding K.dates K.n K.positions

/-- The elementary integral against an arbitrary real process `X`, with terminal partial
intervals truncated at the evaluation time. -/
private def integral (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  Finance.simpleGains K.dates K.n K.positions X

private theorem toProcess_eq_simpleHolding :
    K.toProcess = Finance.simpleHolding K.dates K.n K.positions := rfl

private theorem integral_eq_simpleGains (X : ℝ≥0 → Ω → ℝ) :
    K.integral X = Finance.simpleGains K.dates K.n K.positions X := rfl

/-- Every `ElementaryPresentation` has a monotone-grid, left-measurable, uniformly bounded
simple-holding presentation with the same represented process and elementary integrals. -/
private theorem exists_simpleHolding_eq (K : ElementaryPresentation ℱ) :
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
private theorem integral_congr_toProcess {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {K : ElementaryPresentation ℱ} {L : ElementaryPresentation 𝒢}
    (hKL : K.toProcess = L.toProcess) (X : ℝ≥0 → Ω → ℝ) :
    K.integral X = L.integral X := by
  ext t ω
  exact Finance.simpleGains_congr_of_ae_eq_nnvolume
    (K.monotone_dates.monotoneOn _) (L.monotone_dates.monotoneOn _) ω
    (ae_of_all _ fun u ↦ congrFun (congrFun hKL u) ω) t

/-- Finite-sum formula for the represented predictable process. -/
private theorem toProcess_def (t : ℝ≥0) (ω : Ω) :
    K.toProcess t ω = ∑ i : Fin K.n,
      (Set.Ioc (K.grid i.castSucc) (K.grid i.succ)).indicator (fun _ ↦ K.height i ω) t := by
  rw [toProcess, Finance.simpleHolding_def, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ by rw [K.dates_castSucc i, K.dates_succ i, K.positions_eq i]

/-- Finite-sum formula for the elementary integral. -/
private theorem integral_def (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    K.integral X t ω = ∑ i : Fin K.n, K.height i ω *
      (X (min (K.grid i.succ) t) ω - X (min (K.grid i.castSucc) t) ω) := by
  rw [integral, Finance.simpleGains_def, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ by rw [K.dates_castSucc i, K.dates_succ i, K.positions_eq i]

/-- Elementary integrands are strongly predictable on the original filtration. -/
private theorem isStronglyPredictable : IsStronglyPredictable ℱ K.toProcess :=
  Finance.isStronglyPredictable_simpleHolding K.measurable_positions

/-- The represented process has one deterministic bound, independent of time and sample. -/
private theorem exists_bound_toProcess : ∃ C : ℝ, ∀ t ω, |K.toProcess t ω| ≤ C := by
  obtain ⟨C, hC⟩ := K.exists_bound_positions
  exact ⟨max C 0, fun t ω ↦ Real.norm_eq_abs _ ▸
    Finance.norm_simpleHolding_le (K.monotone_dates.monotoneOn _) t ω fun j _ ↦ hC j ω⟩

/-- The holding is zero at the initial time, which belongs to no trading interval. -/
@[simp high]
private theorem toProcess_zero (ω : Ω) : K.toProcess 0 ω = 0 := by
  rw [K.toProcess_def]
  exact sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by simp) _

/-- Every elementary integral starts at zero, even for a nonzero initial integrator. -/
@[simp high]
private theorem integral_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : K.integral X 0 ω = 0 := by
  apply Finance.simpleGains_of_le (K.monotone_dates.monotoneOn _)
  simp [dates]

/-- Elementary integration against a continuous path has a continuous path. -/
private theorem continuous_integral {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : Continuous (fun t ↦ X t ω)) : Continuous (fun t ↦ K.integral X t ω) := by
  simp_rw [K.integral_def]
  fun_prop

/-- The elementary integral is strongly adapted whenever its integrator is. -/
private theorem stronglyAdapted_integral {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (K.integral X) :=
  Finance.stronglyAdapted_simpleGains (K.monotone_dates.monotoneOn _) K.measurable_positions hX

/-- Bounded elementary integration preserves the martingale property, without path
regularity or usual conditions on the filtration. -/
private theorem martingale_integral {P : Measure Ω} [SigmaFiniteFiltration P ℱ]
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) : Martingale (K.integral X) ℱ P := by
  apply hX.simpleGains_of_bdd (K.monotone_dates.monotoneOn _) K.measurable_positions
  intro j hj
  obtain ⟨C, hC⟩ := K.bounded_height ⟨j, hj⟩
  exact ⟨C, Filter.Eventually.of_forall fun ω ↦ by simpa [positions, hj] using hC ω⟩

/-- Finite-time Lᵖ membership is preserved by elementary integration with bounded heights.
This includes `p = ∞`; only values of the integrator on the truncated finite grid are used. -/
private theorem memLp_integral {P : Measure Ω} {p : ℝ≥0∞}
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

private def monoFiltration {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) : ElementaryPresentation 𝒢 where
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
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) : ElementaryPresentation ℱ where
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
private instance : Zero (ElementaryPresentation ℱ) where
  zero :=
    { n := 0
      grid := 0
      monotone_grid := monotone_const
      height := Fin.elim0
      measurable_height := fun i ↦ i.elim0
      bounded_height := fun i ↦ i.elim0 }

/-- The empty presentation represents the zero process. -/
@[simp]
private theorem toProcess_zero_integrand (t : ℝ≥0) (ω : Ω) :
    (0 : ElementaryPresentation ℱ).toProcess t ω = 0 := by
  rw [toProcess_def]
  exact Fin.sum_univ_zero _

/-- The elementary integral of the empty presentation is zero. -/
@[simp]
private theorem integral_zero_integrand (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (0 : ElementaryPresentation ℱ).integral X t ω = 0 := by
  rw [integral_def]
  exact Fin.sum_univ_zero _

/-- Scalar multiplication keeps the grid and scales every position. -/
private instance : SMul ℝ (ElementaryPresentation ℱ) where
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
private theorem toProcess_smul (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    (c • K).toProcess t ω = c * K.toProcess t ω := by
  simpa only [toProcess, n_smul, dates_smul, positions_smul] using
    Finance.simpleHolding_smul K.dates K.n c K.positions t ω

/-- Elementary integration commutes with scaling the positions. -/
@[simp]
private theorem integral_smul (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (c • K).integral X t ω = c * K.integral X t ω := by
  simpa only [integral, n_smul, dates_smul, positions_smul] using
    Finance.simpleGains_smul K.dates K.n c K.positions X t ω

private theorem exists_toProcess_add_integral_add (K L : ElementaryPresentation ℱ) :
    ∃ M : ElementaryPresentation ℱ,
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
    rw [toProcess_ofSimpleHolding, hhold t ω, ← K.toProcess_eq_simpleHolding,
      ← L.toProcess_eq_simpleHolding]
    simp_rw [Pi.add_apply]
  · ext t ω
    rw [integral_ofSimpleHolding, hgain X t ω, ← K.integral_eq_simpleGains,
      ← L.integral_eq_simpleGains]
    simp_rw [Pi.add_apply]

/-- A one-interval elementary integrand. The height is selected at `s`, not at `t`. -/
private def single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C) :
    ElementaryPresentation ℱ where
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
private theorem toProcess_single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C)
    (u : ℝ≥0) (ω : Ω) :
    (single s t hst a ha hb).toProcess u ω = (Set.Ioc s t).indicator (fun _ ↦ a ω) u := by
  simp [toProcess_def, single]

/-- On a single interval the elementary integral is height times the truncated increment. -/
@[simp]
private theorem integral_single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C)
    (X : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    (single s t hst a ha hb).integral X u ω = a ω * (X (min t u) ω - X (min s u) ω) := by
  simp [integral_def, single]

private theorem exists_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ) :
    ∃ M : ElementaryPresentation ℱ,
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
  · rw [toProcess_ofSimpleHolding, hhold u ω, ← S.toProcess_eq_simpleHolding,
      ← K.toProcess_eq_simpleHolding, toProcess_single]
    simp [Set.indicator_apply]
  · rw [integral_ofSimpleHolding, hgain X T ω, ← S.integral_eq_simpleGains,
      ← K.integral_eq_simpleGains, integral_single, min_comm t T, min_comm s T]

end ElementaryPresentation

end TauCeti

public section

namespace MeasureTheory.Filtration

open TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The `ℝ`-submodule of bounded elementary predictable integrands on a filtration `ℱ`. -/
def elementaryIntegrandSubmodule (ℱ : Filtration ℝ≥0 mΩ) : Submodule ℝ (ℝ≥0 → Ω → ℝ) where
  carrier := {f | ∃ K : ElementaryPresentation ℱ, K.toProcess = f}
  zero_mem' := ⟨0, by ext t ω; simp⟩
  add_mem' := by
    rintro f g ⟨K, rfl⟩ ⟨L, rfl⟩
    obtain ⟨M, hM, -⟩ := K.exists_toProcess_add_integral_add L
    exact ⟨M, hM⟩
  smul_mem' := by
    rintro c f ⟨K, rfl⟩
    exact ⟨c • K, by ext t ω; simp⟩

end MeasureTheory.Filtration

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A canonical bounded elementary predictable integrand on a filtration `ℱ`, extensional under
equality of represented processes. Finite-grid presentations are quotiented out via
`MeasureTheory.Filtration.elementaryIntegrandSubmodule` while retaining well-defined elementary
integrals and `ℝ`-module structure. -/
abbrev ElementaryIntegrand (ℱ : Filtration ℝ≥0 mΩ) := ↥(ℱ.elementaryIntegrandSubmodule)

/-- Project an internal finite-grid presentation to its canonical extensional
`ElementaryIntegrand`. -/
private def ElementaryPresentation.toElementaryIntegrand {ℱ : Filtration ℝ≥0 mΩ}
    (K : ElementaryPresentation ℱ) : ElementaryIntegrand ℱ :=
  ⟨K.toProcess, ⟨K, rfl⟩⟩

namespace ElementaryIntegrand

variable {ℱ : Filtration ℝ≥0 mΩ} (H : ElementaryIntegrand ℱ)

/-- The represented real-valued predictable process of an `ElementaryIntegrand`. -/
abbrev toProcess : ℝ≥0 → Ω → ℝ := (H : ℝ≥0 → Ω → ℝ)

private theorem exists_presentation :
    ∃ K : ElementaryPresentation ℱ, K.toProcess = H.toProcess :=
  H.property

/-- Two `ElementaryIntegrand`s representing the same process are equal. -/
@[ext]
theorem ext {H K : ElementaryIntegrand ℱ} (h : ∀ t ω, H.toProcess t ω = K.toProcess t ω) :
    H = K :=
  Subtype.ext (funext₂ h)

end ElementaryIntegrand

@[simp]
private theorem ElementaryPresentation.toProcess_toElementaryIntegrand {ℱ : Filtration ℝ≥0 mΩ}
    (K : ElementaryPresentation ℱ) : K.toElementaryIntegrand.toProcess = K.toProcess := by
  rw [ElementaryPresentation.toElementaryIntegrand]

@[simp]
private theorem ElementaryPresentation.toElementaryIntegrand_zero {ℱ : Filtration ℝ≥0 mΩ} :
    (0 : ElementaryPresentation ℱ).toElementaryIntegrand = 0 := by
  ext u ω
  simp

namespace ElementaryIntegrand

variable {ℱ : Filtration ℝ≥0 mΩ}

/-- Elementary integration against `X` as an `ℝ`-linear map on `ElementaryIntegrand ℱ`. -/
def integralLinearMap (X : ℝ≥0 → Ω → ℝ) : ElementaryIntegrand ℱ →ₗ[ℝ] (ℝ≥0 → Ω → ℝ) where
  toFun H := H.exists_presentation.choose.integral X
  map_add' H K := by
    obtain ⟨M, hMp, hMi⟩ :=
      H.exists_presentation.choose.exists_toProcess_add_integral_add K.exists_presentation.choose
    have hHK : (H + K).exists_presentation.choose.toProcess = M.toProcess :=
      (H + K).exists_presentation.choose_spec.trans <| by
        simp [H.exists_presentation.choose_spec, K.exists_presentation.choose_spec, hMp]
    exact (ElementaryPresentation.integral_congr_toProcess hHK X).trans (hMi X)
  map_smul' c H := by
    have hcH : (c • H).exists_presentation.choose.toProcess =
        (c • H.exists_presentation.choose).toProcess := by
      ext t ω
      rw [congrFun (congrFun (c • H).exists_presentation.choose_spec t) ω]
      simp [H.exists_presentation.choose_spec]
    refine (ElementaryPresentation.integral_congr_toProcess hcH X).trans ?_
    ext t ω
    exact (H.exists_presentation.choose).integral_smul c X t ω

variable (H : ElementaryIntegrand ℱ)

/-- The elementary integral of an `ElementaryIntegrand` against an arbitrary real process `X`,
independent of the choice of finite-grid presentation. -/
def integral (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  integralLinearMap X H

private theorem integral_eq_choose (X : ℝ≥0 → Ω → ℝ) :
    H.integral X = H.exists_presentation.choose.integral X := rfl

/-- Evaluating `integralLinearMap` applies `H.integral`. -/
@[simp]
theorem integralLinearMap_apply (X : ℝ≥0 → Ω → ℝ) (H : ElementaryIntegrand ℱ) :
    integralLinearMap X H = H.integral X := by
  rw [integral]

/-- The elementary integral of the zero elementary integrand vanishes. -/
@[simp]
theorem integral_zero (X : ℝ≥0 → Ω → ℝ) : (0 : ElementaryIntegrand ℱ).integral X = 0 := by
  rw [← integralLinearMap_apply, map_zero]

/-- Elementary integration is additive in the integrand. -/
@[simp]
theorem integral_add (H K : ElementaryIntegrand ℱ) (X : ℝ≥0 → Ω → ℝ) :
    (H + K).integral X = H.integral X + K.integral X := by
  rw [← integralLinearMap_apply, map_add, integralLinearMap_apply, integralLinearMap_apply]

/-- Elementary integration is homogeneous in the integrand. -/
@[simp]
theorem integral_smul (c : ℝ) (H : ElementaryIntegrand ℱ) (X : ℝ≥0 → Ω → ℝ) :
    (c • H).integral X = c • H.integral X := by
  rw [← integralLinearMap_apply, map_smul, integralLinearMap_apply]

/-- Elementary integration commutes with negation of the integrand. -/
@[simp]
theorem integral_neg (H : ElementaryIntegrand ℱ) (X : ℝ≥0 → Ω → ℝ) :
    (-H).integral X = -H.integral X := by
  rw [← integralLinearMap_apply, map_neg, integralLinearMap_apply]

/-- Elementary integration distributes over subtraction of integrands. -/
@[simp]
theorem integral_sub (H K : ElementaryIntegrand ℱ) (X : ℝ≥0 → Ω → ℝ) :
    (H - K).integral X = H.integral X - K.integral X := by
  rw [← integralLinearMap_apply, map_sub, integralLinearMap_apply, integralLinearMap_apply]

/-- Elementary integration of a fixed `ElementaryIntegrand` as an `ℝ`-linear map in the
integrator. -/
def integratorLinearMap : (ℝ≥0 → Ω → ℝ) →ₗ[ℝ] (ℝ≥0 → Ω → ℝ) :=
  LinearMap.pi fun t ↦ LinearMap.pi fun ω ↦
    ∑ i : Fin H.exists_presentation.choose.n,
      H.exists_presentation.choose.height i ω •
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Ω ↦ ℝ) ω).comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ≥0 ↦ Ω → ℝ)
              (min (H.exists_presentation.choose.grid i.succ) t)) -
          (LinearMap.proj (R := ℝ) (φ := fun _ : Ω ↦ ℝ) ω).comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ≥0 ↦ Ω → ℝ)
              (min (H.exists_presentation.choose.grid i.castSucc) t)))

/-- Evaluating `integratorLinearMap` applies `H.integral`. -/
@[simp]
theorem integratorLinearMap_apply (X : ℝ≥0 → Ω → ℝ) :
    H.integratorLinearMap X = H.integral X := by
  ext t ω
  rw [H.integral_eq_choose]
  simp only [integratorLinearMap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul,
    ← ElementaryPresentation.integral_def]

/-- Elementary integration against the zero integrator vanishes. -/
@[simp]
theorem integral_zero_integrator : H.integral 0 = 0 := by
  rw [← H.integratorLinearMap_apply]
  exact H.integratorLinearMap.map_zero

/-- Elementary integration distributes over addition of integrators. -/
@[simp]
theorem integral_add_integrator (X Y : ℝ≥0 → Ω → ℝ) :
    H.integral (X + Y) = H.integral X + H.integral Y := by
  rw [← H.integratorLinearMap_apply, H.integratorLinearMap.map_add,
    H.integratorLinearMap_apply, H.integratorLinearMap_apply]

/-- Elementary integration commutes with scalar multiplication of the integrator. -/
@[simp]
theorem integral_smul_integrator (c : ℝ) (X : ℝ≥0 → Ω → ℝ) :
    H.integral (c • X) = c • H.integral X := by
  rw [← H.integratorLinearMap_apply, H.integratorLinearMap.map_smul,
    H.integratorLinearMap_apply]

/-- Elementary integration commutes with negation of the integrator. -/
@[simp]
theorem integral_neg_integrator (X : ℝ≥0 → Ω → ℝ) :
    H.integral (-X) = -H.integral X := by
  rw [← H.integratorLinearMap_apply, H.integratorLinearMap.map_neg,
    H.integratorLinearMap_apply]

/-- Elementary integration distributes over subtraction of integrators. -/
@[simp]
theorem integral_sub_integrator (X Y : ℝ≥0 → Ω → ℝ) :
    H.integral (X - Y) = H.integral X - H.integral Y := by
  rw [← H.integratorLinearMap_apply, H.integratorLinearMap.map_sub,
    H.integratorLinearMap_apply, H.integratorLinearMap_apply]

/-- Every `ElementaryIntegrand` has a monotone-grid, left-measurable, uniformly bounded
simple-holding presentation with the same represented process and elementary integrals. -/
theorem exists_simpleHolding_eq :
    ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ),
      MonotoneOn τ (Set.Iic n) ∧
      (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) ∧
      (∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) ∧
      H.toProcess = Finance.simpleHolding τ n a ∧
      ∀ X : ℝ≥0 → Ω → ℝ, H.integral X = Finance.simpleGains τ n a X := by
  obtain ⟨n, τ, a, hτ, ha, hb, hhold, hgain⟩ := H.exists_presentation.choose.exists_simpleHolding_eq
  exact ⟨n, τ, a, hτ, ha, hb, H.exists_presentation.choose_spec.symm.trans hhold, hgain⟩

private theorem integral_eq_of_toProcess {H : ElementaryIntegrand ℱ} {K : ElementaryPresentation ℱ}
    (hK : K.toProcess = H.toProcess) (X : ℝ≥0 → Ω → ℝ) :
    H.integral X = K.integral X :=
  ElementaryPresentation.integral_congr_toProcess
    (H.exists_presentation.choose_spec.trans hK.symm) X

/-- Two canonical elementary integrands agreeing `TauCeti.nnvolume`-almost everywhere at sample `ω`
have identical elementary integrals at every time against any integrator. -/
theorem integral_congr_of_ae_eq_nnvolume {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {H : ElementaryIntegrand ℱ} {K : ElementaryIntegrand 𝒢} (ω : Ω)
    (hHK : (fun u ↦ H.toProcess u ω) =ᵐ[TauCeti.nnvolume] fun u ↦ K.toProcess u ω)
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    H.integral X t ω = K.integral X t ω := by
  obtain ⟨n, τ, a, hτ, -, -, hHp, hHg⟩ := H.exists_simpleHolding_eq
  obtain ⟨m, ρ, b, hρ, -, -, hKp, hKg⟩ := K.exists_simpleHolding_eq
  rw [hHg X, hKg X]
  exact Finance.simpleGains_congr_of_ae_eq_nnvolume hτ hρ ω
    (by simpa only [← hHp, ← hKp] using hHK) t

/-- Two canonical elementary integrands agreeing `TauCeti.nnvolume.prod P`-almost everywhere have
identical elementary integrals simultaneously at all times outside one `P`-null set. -/
theorem integral_congr_of_ae_eq_nnvolume_prod {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {H : ElementaryIntegrand ℱ} {K : ElementaryIntegrand 𝒢}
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

@[simp]
private theorem integral_toElementaryIntegrand (K : ElementaryPresentation ℱ)
    (X : ℝ≥0 → Ω → ℝ) :
    K.toElementaryIntegrand.integral X = K.integral X :=
  integral_eq_of_toProcess rfl X

/-- Construct a canonical `ElementaryIntegrand` from a bounded monotone-grid simple holding. -/
def ofSimpleHolding {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) : ElementaryIntegrand ℱ :=
  (ElementaryPresentation.ofSimpleHolding hτ ha hb).toElementaryIntegrand

/-- `ofSimpleHolding` represents `Finance.simpleHolding`. -/
@[simp]
theorem toProcess_ofSimpleHolding {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) (t : ℝ≥0) (ω : Ω) :
    (ofSimpleHolding hτ ha hb).toProcess t ω = Finance.simpleHolding τ n a t ω :=
  ElementaryPresentation.toProcess_ofSimpleHolding hτ ha hb t ω

/-- `ofSimpleHolding` has elementary integral `Finance.simpleGains`. -/
@[simp]
theorem integral_ofSimpleHolding {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (ofSimpleHolding hτ ha hb).integral X t ω = Finance.simpleGains τ n a X t ω := by
  rw [ofSimpleHolding, integral_toElementaryIntegrand,
    ElementaryPresentation.integral_ofSimpleHolding]

/-- Constructing an `ElementaryIntegrand` from an empty grid produces `0`. -/
@[simp]
theorem ofSimpleHolding_zero {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic 0)) (ha : ∀ j < 0, StronglyMeasurable[ℱ (τ j)] (a j))
    (hb : ∀ j < 0, ∃ C : ℝ, ∀ ω, |a j ω| ≤ C) :
    ofSimpleHolding hτ ha hb = 0 := by
  ext u ω
  simp [Finance.simpleHolding_def]

/-- Constructing an `ElementaryIntegrand` from zero heights produces `0`. -/
@[simp]
theorem ofSimpleHolding_zero_height {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] ((0 : ℕ → Ω → ℝ) j))
    (hb : ∀ j < n, ∃ C : ℝ, ∀ ω, |(0 : ℕ → Ω → ℝ) j ω| ≤ C) :
    ofSimpleHolding hτ ha hb = 0 := by
  ext u ω
  simp [Finance.simpleHolding_def]

/-- On a finite measure space, any left-measurable simple holding can be truncated at a large
height threshold to yield a bounded canonical `ElementaryIntegrand` agreeing with the original
holding and its elementary gains outside a bad event of probability `< δ`. -/
theorem exists_approx_of_simpleHolding {P : Measure Ω} [IsFiniteMeasure P]
    {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (K : ElementaryIntegrand ℱ) (S : Set Ω), P S < δ ∧
      ∀ ω ∉ S, (∀ s, K.toProcess s ω = Finance.simpleHolding τ n a s ω) ∧
        ∀ (X : ℝ≥0 → Ω → ℝ) t, K.integral X t ω = Finance.simpleGains τ n a X t ω := by
  let M (ω : Ω) : ℝ := ∑ j ∈ Finset.range n, |a j ω|
  have hM_meas : Measurable M :=
    Finset.measurable_sum _ fun j hj ↦ by
      simpa only [← Real.norm_eq_abs] using
        ((ha j (Finset.mem_range.mp hj)).mono (ℱ.le _)).measurable.norm
  have hM_tendsto : Filter.Tendsto (fun R : ℕ ↦ P {ω | (R : ℝ) < M ω}) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((MeasureTheory.tendsto_measure_dist_ge_atTop hM_meas.aestronglyMeasurable 0).comp
        tendsto_natCast_atTop_atTop)
      (fun _ ↦ zero_le) fun R ↦ measure_mono fun ω (hω : (R : ℝ) < M ω) ↦ by
        simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] using hω.le.trans (le_abs_self _)
  obtain ⟨R, hR⟩ := ((hM_tendsto.eventually (gt_mem_nhds hδ))).exists
  let b (j : ℕ) (ω : Ω) : ℝ := if |a j ω| ≤ (R : ℝ) then a j ω else 0
  have hb_meas (j : ℕ) (hj : j < n) : StronglyMeasurable[ℱ (τ j)] (b j) :=
    StronglyMeasurable.ite
      ((by simpa only [Real.norm_eq_abs] using (ha j hj).norm.measurable :
        Measurable[ℱ (τ j)] (fun ω ↦ |a j ω|)) measurableSet_Iic)
      (ha j hj) stronglyMeasurable_const
  have hb_bdd (j : ℕ) (_ : j < n) : ∃ C : ℝ, ∀ ω, |b j ω| ≤ C :=
    ⟨R, fun ω ↦ by
      dsimp only [b]
      split_ifs with h
      · exact h
      · simp⟩
  let K : ElementaryIntegrand ℱ := ofSimpleHolding hτ hb_meas hb_bdd
  refine ⟨K, {ω | (R : ℝ) < M ω}, hR, fun ω hω ↦ ?_⟩
  have hMle : M ω ≤ (R : ℝ) := not_lt.mp hω
  have h_hold (s : ℝ≥0) : K.toProcess s ω = Finance.simpleHolding τ n a s ω := by
    rw [toProcess_ofSimpleHolding, Finance.simpleHolding_def, Finance.simpleHolding_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : |a j ω| ≤ (R : ℝ) :=
      (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hj).trans hMle
    simp [b, hle]
  refine ⟨h_hold, fun X t ↦ ?_⟩
  rw [integral_ofSimpleHolding]
  exact Finance.simpleGains_congr_of_ae_eq_nnvolume hτ hτ ω
    (ae_of_all _ fun s ↦ by
      simpa only [K, toProcess_ofSimpleHolding] using h_hold s) t

/-- Elementary integrands are strongly predictable on the original filtration. -/
theorem isStronglyPredictable : IsStronglyPredictable ℱ H.toProcess := by
  rw [← H.exists_presentation.choose_spec]
  exact H.exists_presentation.choose.isStronglyPredictable

/-- The represented process has one deterministic bound, independent of time and sample. -/
theorem exists_bound_toProcess : ∃ C : ℝ, ∀ t ω, |H.toProcess t ω| ≤ C := by
  rw [← H.exists_presentation.choose_spec]
  exact H.exists_presentation.choose.exists_bound_toProcess

/-- Every elementary integrand vanishes at time zero. -/
@[simp high]
theorem toProcess_eval_zero (ω : Ω) : H.toProcess 0 ω = 0 := by
  rw [← H.exists_presentation.choose_spec]
  exact H.exists_presentation.choose.toProcess_zero ω

/-- Every elementary integral starts at zero, even for a nonzero initial integrator. -/
@[simp high]
theorem integral_eval_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : H.integral X 0 ω = 0 :=
  H.exists_presentation.choose.integral_zero X ω

/-- Elementary integration against a continuous path has a continuous path. -/
theorem continuous_integral {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : Continuous (fun t ↦ X t ω)) : Continuous (fun t ↦ H.integral X t ω) :=
  H.exists_presentation.choose.continuous_integral hX

/-- The elementary integral is strongly adapted whenever its integrator is. -/
theorem stronglyAdapted_integral {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (H.integral X) :=
  H.exists_presentation.choose.stronglyAdapted_integral hX

/-- Bounded elementary integration preserves the martingale property, without path
regularity or usual conditions on the filtration. -/
theorem martingale_integral {P : Measure Ω} [SigmaFiniteFiltration P ℱ]
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) : Martingale (H.integral X) ℱ P :=
  H.exists_presentation.choose.martingale_integral hX

/-- Finite-time Lᵖ membership is preserved by elementary integration. -/
theorem memLp_integral {P : Measure Ω} {p : ℝ≥0∞}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) p P) (t : ℝ≥0) :
    MemLp (H.integral X t) p P :=
  H.exists_presentation.choose.memLp_integral hX t

/-- Enlarging the filtration on the same measurable space preserves `ElementaryIntegrand`. -/
def monoFiltration {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) : ElementaryIntegrand 𝒢 :=
  ⟨H.toProcess,
    ⟨H.exists_presentation.choose.monoFiltration hℱ𝒢, by
      rw [ElementaryPresentation.toProcess_monoFiltration, H.exists_presentation.choose_spec]⟩⟩

/-- Enlarging the filtration does not change the represented process. -/
@[simp]
theorem toProcess_monoFiltration {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) :
    (H.monoFiltration hℱ𝒢).toProcess = H.toProcess := by
  rw [monoFiltration]

/-- Enlarging the filtration does not change the elementary integral. -/
@[simp]
theorem integral_monoFiltration {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (X : ℝ≥0 → Ω → ℝ) :
    (H.monoFiltration hℱ𝒢).integral X = H.integral X := by
  rw [integral_eq_of_toProcess (K := H.exists_presentation.choose.monoFiltration hℱ𝒢)
    (by
      rw [ElementaryPresentation.toProcess_monoFiltration, H.exists_presentation.choose_spec]
      rfl) X]
  exact H.exists_presentation.choose.integral_monoFiltration hℱ𝒢 X

/-- Enlarging the filtration preserves the zero `ElementaryIntegrand`. -/
@[simp]
theorem monoFiltration_zero {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) :
    (0 : ElementaryIntegrand ℱ).monoFiltration hℱ𝒢 = 0 := by
  ext u ω
  simp

/-- Enlarging the filtration distributes over addition. -/
@[simp]
theorem monoFiltration_add {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (H K : ElementaryIntegrand ℱ) :
    (H + K).monoFiltration hℱ𝒢 = H.monoFiltration hℱ𝒢 + K.monoFiltration hℱ𝒢 := by
  ext u ω
  simp

/-- Enlarging the filtration commutes with scalar multiplication. -/
@[simp]
theorem monoFiltration_smul {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (c : ℝ)
    (H : ElementaryIntegrand ℱ) :
    (c • H).monoFiltration hℱ𝒢 = c • H.monoFiltration hℱ𝒢 := by
  ext u ω
  simp

/-- Enlarging the filtration commutes with negation. -/
@[simp]
theorem monoFiltration_neg {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (H : ElementaryIntegrand ℱ) :
    (-H).monoFiltration hℱ𝒢 = -H.monoFiltration hℱ𝒢 := by
  ext u ω
  simp

/-- Enlarging the filtration distributes over subtraction. -/
@[simp]
theorem monoFiltration_sub {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) (H K : ElementaryIntegrand ℱ) :
    (H - K).monoFiltration hℱ𝒢 = H.monoFiltration hℱ𝒢 - K.monoFiltration hℱ𝒢 := by
  ext u ω
  simp

/-- Clip an `ElementaryIntegrand` to `(s, t]` and multiply by a bounded
`ℱ s`-measurable random variable `ξ`. -/
def clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ) :
    ElementaryIntegrand ℱ :=
  (H.exists_presentation.choose.exists_clipIocMul hst hξ hCξ).choose.toElementaryIntegrand

/-- Clipping an `ElementaryIntegrand` to `(s, t]` and multiplying by `ξ` multiplies its
represented process by `1_{(s, t]} · ξ`. -/
@[simp]
theorem toProcess_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (u : ℝ≥0) (ω : Ω) :
    (H.clipIocMul hst hξ hCξ).toProcess u ω =
      if s < u ∧ u ≤ t then ξ ω * H.toProcess u ω else 0 := by
  rw [clipIocMul, ElementaryPresentation.toProcess_toElementaryIntegrand,
    (H.exists_presentation.choose.exists_clipIocMul hst hξ hCξ).choose_spec.1,
    H.exists_presentation.choose_spec]

/-- Clipping an `ElementaryIntegrand` to `(s, t]` and multiplying by `ξ` multiplies the `(s, t]`
increment of its elementary integral by `ξ`. -/
@[simp]
theorem integral_clipIocMul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    (H.clipIocMul hst hξ hCξ).integral X T ω =
      ξ ω * (H.integral X (min T t) ω - H.integral X (min T s) ω) := by
  rw [clipIocMul, integral_toElementaryIntegrand,
    (H.exists_presentation.choose.exists_clipIocMul hst hξ hCξ).choose_spec.2,
    H.integral_eq_choose]

/-- Clipping an `ElementaryIntegrand` to an empty interval `(t, t]` produces `0`. -/
@[simp]
theorem clipIocMul_self {t : ℝ≥0} (ht : t ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ t] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ) :
    H.clipIocMul ht hξ hCξ = 0 := by
  ext u ω
  rw [toProcess_clipIocMul]
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, ite_eq_right_iff, and_imp]
  intro htu hut
  exact absurd (htu.trans_le hut) (lt_irrefl t)

/-- Clipping the zero `ElementaryIntegrand` to `(s, t]` produces `0`. -/
@[simp]
theorem clipIocMul_zero {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ) :
    (0 : ElementaryIntegrand ℱ).clipIocMul hst hξ hCξ = 0 := by
  ext u ω
  simp

/-- Clipping an `ElementaryIntegrand` to `(s, t]` and multiplying by `0` produces `0`. -/
@[simp]
theorem clipIocMul_zero_mul {s t : ℝ≥0} (hst : s ≤ t)
    (hξ : StronglyMeasurable[ℱ s] (0 : Ω → ℝ)) {Cξ : ℝ} (hCξ : ∀ ω, ‖(0 : Ω → ℝ) ω‖ ≤ Cξ) :
    H.clipIocMul hst hξ hCξ = 0 := by
  ext u ω
  simp

/-- Clipping a sum of `ElementaryIntegrand`s to `(s, t]` and multiplying by `ξ` distributes over
addition. -/
@[simp]
theorem clipIocMul_add {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (H K : ElementaryIntegrand ℱ) :
    (H + K).clipIocMul hst hξ hCξ =
      H.clipIocMul hst hξ hCξ + K.clipIocMul hst hξ hCξ := by
  ext u ω
  by_cases h : s < u ∧ u ≤ t <;> simp [h, mul_add]

/-- Clipping a scalar multiple of an `ElementaryIntegrand` to `(s, t]` and multiplying by `ξ`
commutes with scalar multiplication. -/
@[simp]
theorem clipIocMul_smul {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (c : ℝ) (H : ElementaryIntegrand ℱ) :
    (c • H).clipIocMul hst hξ hCξ = c • H.clipIocMul hst hξ hCξ := by
  ext u ω
  by_cases h : s < u ∧ u ≤ t <;> simp [h, mul_left_comm]

/-- Clipping a negated `ElementaryIntegrand` to `(s, t]` and multiplying by `ξ` commutes with
negation. -/
@[simp]
theorem clipIocMul_neg {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (H : ElementaryIntegrand ℱ) :
    (-H).clipIocMul hst hξ hCξ = -H.clipIocMul hst hξ hCξ := by
  ext u ω
  by_cases h : s < u ∧ u ≤ t <;> simp [h]

/-- Clipping a difference of `ElementaryIntegrand`s to `(s, t]` and multiplying by `ξ`
distributes over subtraction. -/
@[simp]
theorem clipIocMul_sub {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ) {Cξ : ℝ} (hCξ : ∀ ω, ‖ξ ω‖ ≤ Cξ)
    (H K : ElementaryIntegrand ℱ) :
    (H - K).clipIocMul hst hξ hCξ =
      H.clipIocMul hst hξ hCξ - K.clipIocMul hst hξ hCξ := by
  ext u ω
  by_cases h : s < u ∧ u ≤ t <;> simp [h, mul_sub]

/-- Two canonical elementary integrands agreeing `timeMeasure T`-almost everywhere at sample `ω`
have identical elementary integrals through `T` against any integrator. -/
theorem integral_congr_of_ae_eq_timeMeasure {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {H : ElementaryIntegrand ℱ} {K : ElementaryIntegrand 𝒢} {T : ℝ≥0} (ω : Ω)
    (hHK : (fun u ↦ H.toProcess u ω) =ᵐ[Probability.timeMeasure T] fun u ↦ K.toProcess u ω)
    (X : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    H.integral X t ω = K.integral X t ω := by
  let H' := H.clipIocMul (bot_le : (0 : ℝ≥0) ≤ T) (stronglyMeasurable_const (b := (1 : ℝ)))
    (Cξ := 1) fun _ ↦ by simp
  let K' := K.clipIocMul (bot_le : (0 : ℝ≥0) ≤ T) (stronglyMeasurable_const (b := (1 : ℝ)))
    (Cξ := 1) fun _ ↦ by simp
  have hae : (fun u ↦ H'.toProcess u ω) =ᵐ[TauCeti.nnvolume] fun u ↦ K'.toProcess u ω := by
    have h_ind : (Set.Ioc 0 T).indicator (fun u ↦ H.toProcess u ω) =ᵐ[TauCeti.nnvolume]
        (Set.Ioc 0 T).indicator (fun u ↦ K.toProcess u ω) := by
      rw [← ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc]
      simpa only [Probability.timeMeasure_def, TauCeti.nnvolume_def] using hHK
    filter_upwards [h_ind] with u hu
    simpa [H', K', Set.indicator_apply, Set.mem_Ioc] using hu
  have h := integral_congr_of_ae_eq_nnvolume ω hae X t
  simpa [H', K', min_eq_left ht] using h

/-- Two canonical elementary integrands agreeing `(timeMeasure T).prod P`-almost everywhere have
identical elementary integrals simultaneously through `T` outside one `P`-null set. -/
theorem integral_congr_of_ae_eq_timeMeasure_prod {ℱ 𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {H : ElementaryIntegrand ℱ} {K : ElementaryIntegrand 𝒢}
    {T : ℝ≥0}
    (hHK : Function.uncurry H.toProcess =ᵐ[(Probability.timeMeasure T).prod P]
      Function.uncurry K.toProcess)
    (X : ℝ≥0 → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, H.integral X t ω = K.integral X t ω := by
  have hswap := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P)
      (ν := Probability.timeMeasure T)).quasiMeasurePreserving.ae hHK)
  exact hswap.mono fun ω hω t ht ↦ integral_congr_of_ae_eq_timeMeasure ω hω X ht

/-- A one-interval elementary integrand. The height is selected at `s`, not at `t`. -/
def single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C) :
    ElementaryIntegrand ℱ :=
  (ElementaryPresentation.single s t hst a ha hb).toElementaryIntegrand

/-- A single elementary interval represents its predictable rectangle. -/
@[simp]
theorem toProcess_single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C)
    (u : ℝ≥0) (ω : Ω) :
    (single s t hst a ha hb).toProcess u ω = (Set.Ioc s t).indicator (fun _ ↦ a ω) u :=
  ElementaryPresentation.toProcess_single s t hst a ha hb u ω

/-- On a single interval the elementary integral is height times the truncated increment. -/
@[simp]
theorem integral_single (s t : ℝ≥0) (hst : s ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ s] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C)
    (X : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    (single s t hst a ha hb).integral X u ω = a ω * (X (min t u) ω - X (min s u) ω) := by
  rw [single, integral_toElementaryIntegrand, ElementaryPresentation.integral_single]

/-- A single-interval elementary integrand on an empty interval `(t, t]` is `0`. -/
@[simp]
theorem single_self (t : ℝ≥0) (ht : t ≤ t) (a : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ t] a) (hb : ∃ C : ℝ, ∀ ω, |a ω| ≤ C) :
    single t t ht a ha hb = 0 := by
  ext u ω
  simp

/-- A single-interval elementary integrand with zero height is `0`. -/
@[simp]
theorem single_zero (s t : ℝ≥0) (hst : s ≤ t)
    (ha : StronglyMeasurable[ℱ s] (0 : Ω → ℝ)) (hb : ∃ C : ℝ, ∀ ω, |(0 : Ω → ℝ) ω| ≤ C) :
    single s t hst 0 ha hb = 0 := by
  ext u ω
  simp

end ElementaryIntegrand

end TauCeti
