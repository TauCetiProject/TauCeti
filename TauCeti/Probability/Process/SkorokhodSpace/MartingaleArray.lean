/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Algebra.Order.Floor.Semiring
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Martingale.Difference.Array
public import TauCeti.Probability.Process.Filtration.Comp
public import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Monotone
import TauCeti.Probability.BrownianMotion.Basic
import TauCeti.Probability.CentralLimitTheorem.McLeish
import TauCeti.Probability.CramerWold
import TauCeti.Probability.Process.SkorokhodSpace.Aldous

/-!
# The functional martingale central limit theorem

Let `X n j` be a martingale difference array on a probability space `(Ω, μ)`, with row filtrations
`ℱ n`, let `c n ≥ 0` be speeds, and let `S n t = ∑_{j < ⌊c n t⌋} X n j` be the partial sums, read as
random càdlàg paths `TauCeti.Cadlag.stepPath (c n) fun i ↦ ∑ j ∈ range i, X n j`. Suppose that for
every `T` the maxima of `|X n j|` over `j < ⌊c n T⌋` are bounded in `L²` uniformly in `n`, and that
the sums of squares `∑_{j < ⌊c n t⌋} (X n j) ^ 2` converge in probability to `g t` for every
`t ≥ 0`, with `g` continuous.

* When `g t = σ² t`, the paths `S n` converge in law to `σ B` on the Skorokhod space, `B` being a
  Brownian motion (`TauCeti.Cadlag.tendstoInDistribution_stepPath_of_sum_sq`). This is the
  **functional martingale central limit theorem**. Donsker's theorem is the case `c n = n` and
  `X n j = ξ j / √n`, with `ξ j` independent, identically distributed, centred and square
  integrable.

It is deduced from Aldous's criterion and the following two results, which come from McLeish's
central limit theorem.

* When `g t = σ² t`, the finite-dimensional laws of `S n` converge to those of `σ B`
  (`TauCeti.Cadlag.tendstoInDistribution_stepPath_eval_of_sum_sq`).
* The paths `S n` satisfy Aldous's condition: their increments over `[τ n, τ n + δ n]` tend to `0`
  in probability, for all stopping times `τ n` with a common bound and all constants `δ n → 0`
  (`TauCeti.Cadlag.tendstoInProbability_dist_stepPath_of_sum_sq`). So the laws of the paths `S n`
  have small càdlàg modulus uniformly in `n`
  (`TauCeti.Cadlag.exists_forall_map_stepPath_le_cadlagModulus_le_of_sum_sq`).

The results on Aldous's condition and on the modulus hold for finite measures `μ`. The array is only
assumed to be a martingale difference array for the row lengths `⌊c n T⌋`, so nothing is assumed on
a row with `c n = 0`.

## Implementation notes

McLeish's theorem also requires that the row maxima tend to `0` in probability. This follows from
the convergence of the sums of squares at every time to a continuous function
(`TauCeti.tendstoInProbability_sup_nnnorm_of_tendsto_sum_sq`). The finite-dimensional laws are
treated with the Cramér–Wold theorem. For Aldous's condition, `⌊c n τ n⌋` and `⌊c n (τ n + δ n)⌋`
are stopping times of the row filtration, and the sum of squares between them tends to `0`, so
McLeish's theorem applies with variance `0`.

## References

* D. Aldous, *Stopping times and tightness*, Ann. Probab. 6 (1978), 335–340, Theorem 3 and its
  proof, pp. 337–338, on `[0, 1]`, for `σ = 1` and general time scales.
* D. L. McLeish, *Dependent central limit theorems and invariance principles*, Ann. Probab. 2
  (1974), 620–628.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open TauCeti.MeasureTheory (IsMartingaleDiffArray)
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Cadlag

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : ℕ → Filtration ℕ m₀}
  {X : ℕ → ℕ → Ω → ℝ} {c : ℕ → ℝ≥0}

/-- The step path of the partial sums of a row of a martingale difference array is adapted to the
row filtration read at the times `⌊c n t⌋`. -/
theorem adapted_stepPath_sum_range
    (hX : ∀ T : ℝ≥0, IsMartingaleDiffArray μ ℱ (fun n ↦ ⌊c n * T⌋₊) X) (n : ℕ) :
    Adapted ((ℱ n).comp (Nat.monotone_floor_const_mul (a := c n) zero_le)) fun t ω ↦
      stepPath (c n) (fun i ↦ ∑ j ∈ range i, X n j ω) t := fun t ↦ by
  simp only [stepPath_apply, Filtration.measurable_comp_iff]
  exact Finset.measurable_sum _ fun j hj ↦
    (hX t).measurable_of_lt (mem_range.1 hj) (mem_range.1 hj)

/-- **Convergence of the finite-dimensional laws in the functional martingale central limit
theorem.** Let `X` be a martingale difference array whose row maxima up to `⌊c n T⌋` are bounded in
`L²` for every `T`, and whose sums of squares up to `⌊c n t⌋` tend to `σ² t` in probability for
every `t`. Then the values at finitely many times of the step paths `t ↦ ∑_{j < ⌊c n t⌋} X n j`
converge jointly in law to those of `σ B`, for `B` a pre-Brownian motion. -/
theorem tendstoInDistribution_stepPath_eval_of_sum_sq [IsProbabilityMeasure μ]
    (hX : ∀ T : ℝ≥0, IsMartingaleDiffArray μ ℱ (fun n ↦ ⌊c n * T⌋₊) X)
    (hmax : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n,
      ∫⁻ ω, (((range ⌊c n * T⌋₊).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    (σ2 : ℝ≥0)
    (hsq : ∀ t : ℝ≥0, TendstoInMeasure μ
      (fun n ω ↦ ∑ j ∈ range ⌊c n * t⌋₊, X n j ω ^ 2) atTop fun _ ↦ (σ2 : ℝ) * t)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B μ') (J : Finset ℝ≥0) :
    TendstoInDistribution
      (fun n ω (t : J) ↦ stepPath (c n) (fun i ↦ ∑ j ∈ range i, X n j ω) t) atTop
      (fun ω (t : J) ↦ √σ2 * B t ω) (fun _ ↦ μ) μ' := by
  simp only [stepPath_apply]
  -- By the Cramér–Wold theorem it suffices to treat the linear combinations of the values.
  suffices h : TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2 fun t : J ↦ ∑ j ∈ range ⌊c n * t⌋₊, X n j ω) atTop
      (fun ω ↦ WithLp.toLp 2 fun t : J ↦ √σ2 * B t ω) (fun _ ↦ μ) μ' from
    h.continuous_comp (PiLp.continuous_ofLp 2 _)
  refine tendstoInDistribution_iff_tendstoInDistribution_inner_dep.2 fun a ↦ ?_
  have hmono (n : ℕ) := Nat.monotone_floor_const_mul (a := c n) zero_le
  have hvar (s t : J) : a s * √σ2 * (a t * √σ2) * (min (s : ℝ≥0) t : ℝ≥0) =
      a s * a t * (σ2 * (min (s : ℝ≥0) t : ℝ≥0)) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt σ2.coe_nonneg, mul_assoc]
  have hZ := hB.hasLaw_sum_mul univ (fun t : J ↦ a t * √σ2) (fun t ↦ t)
  simp only [hvar] at hZ
  have h := (hX (J.sup id)).tendstoInDistribution_sum_mul_sum_range_of_sum_sq (hmax _)
    (tendstoInProbability_iff_tendstoInMeasure.1
      (tendstoInProbability_sup_nnnorm_of_tendsto_sum_sq (g := fun t ↦ (σ2 : ℝ) * t)
        (fun t ↦ tendstoInProbability_iff_tendstoInMeasure.2 (hsq t)) (by fun_prop) _))
    univ (r := fun n (t : J) ↦ ⌊c n * t⌋₊) (fun n t _ ↦ hmono n (le_sup (f := id) t.property)) (a ·)
    (V := fun s t ↦ σ2 * (min (s : ℝ≥0) t : ℝ≥0))
    (fun s _ t _ ↦ by simpa only [(hmono _).map_min] using hsq (min (s : ℝ≥0) t)) hZ
  simpa [PiLp.inner_apply, mul_assoc] using h

/-- **Aldous's condition for the step paths of a martingale difference array.** Let `X` be a
martingale difference array whose row maxima up to `⌊c n T⌋` are bounded in `L²` for every `T`, and
whose sums of squares up to `⌊c n t⌋` converge in probability to `g t` for every `t`, with `g`
continuous. Then the increments over `[τ n, τ n + δ n]` of the step paths
`t ↦ ∑_{j < ⌊c n t⌋} X n j` tend to `0` in probability, for all stopping times `τ n ≤ N` of the row
filtrations read at the times `⌊c n t⌋` and all constants `δ n → 0`. The measure is only assumed to
be finite. -/
theorem tendstoInProbability_dist_stepPath_of_sum_sq [IsFiniteMeasure μ]
    (hX : ∀ T : ℝ≥0, IsMartingaleDiffArray μ ℱ (fun n ↦ ⌊c n * T⌋₊) X)
    (hmax : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n,
      ∫⁻ ω, (((range ⌊c n * T⌋₊).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hsq : ∀ t : ℝ≥0, TendstoInMeasure μ
      (fun n ω ↦ ∑ j ∈ range ⌊c n * t⌋₊, X n j ω ^ 2) atTop fun _ ↦ g t)
    {N : ℝ≥0} {τ : ℕ → Ω → ℝ≥0} {δ : ℕ → ℝ≥0}
    (hτ : ∀ n, IsStoppingTime ((ℱ n).comp (Nat.monotone_floor_const_mul (a := c n) zero_le))
      fun ω ↦ (τ n ω : WithTop ℝ≥0))
    (hτN : ∀ n ω, τ n ω ≤ N) (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInProbability (fun _ ↦ μ) (fun n ω ↦
      dist (stepPath (c n) (fun i ↦ ∑ j ∈ range i, X n j ω) (τ n ω + δ n))
        (stepPath (c n) (fun i ↦ ∑ j ∈ range i, X n j ω) (τ n ω))) atTop 0 := by
  -- Only small `δ n` matter, so we may assume `δ n ≤ 1`.
  wlog hδ1 : ∀ n, δ n ≤ 1 generalizing δ
  · have h := this (δ := fun n ↦ min (δ n) 1)
      (by simpa using hδ.min (tendsto_const_nhds (x := 1))) fun n ↦ min_le_right _ _
    refine tendstoInProbability_iff_dist.2 fun ε hε ↦
      (tendstoInProbability_iff_dist.1 h ε hε).congr' ?_
    filter_upwards [hδ.eventually_le_const zero_lt_one] with n hn
    rw [min_eq_left hn]
  have hmono (n : ℕ) := Nat.monotone_floor_const_mul (a := c n) zero_le
  have hT (n : ℕ) (ω : Ω) : τ n ω + δ n ≤ N + 1 := add_le_add (hτN n ω) (hδ1 n)
  have hsq' (t : ℝ≥0) := tendstoInProbability_iff_tendstoInMeasure.2 (hsq t)
  -- The increment is the sum of the entries between two stopping times of the row filtration.
  have hIco (n : ℕ) (ω : Ω) (f : ℕ → ℝ) :
      ∑ j ∈ Ico ⌊c n * τ n ω⌋₊ ⌊c n * (τ n ω + δ n)⌋₊, f j =
        ∑ j ∈ range ⌊c n * (τ n ω + δ n)⌋₊, f j - ∑ j ∈ range ⌊c n * τ n ω⌋₊, f j :=
    sum_Ico_eq_sub f (hmono n le_self_add)
  have hstop (n : ℕ) (d : ℝ≥0) :
      IsStoppingTime (ℱ n) fun ω ↦ (⌊c n * (τ n ω + d)⌋₊ : WithTop ℕ) := by
    refine IsStoppingTime.map_of_secondCountableTopology ((hmono n).comp (add_left_mono (a := d)))
      (σ := fun ω ↦ (τ n ω : WithTop ℝ≥0)) ?_
    simpa only [Filtration.comp_comp] using
      (hτ n).comp_of_le (add_left_mono (a := d)) fun _ ↦ le_self_add
  -- The sums of squares between these times tend to `0`.
  have hsq0 : TendstoInMeasure μ
      (fun n ω ↦ ∑ j ∈ Ico ⌊c n * τ n ω⌋₊ ⌊c n * (τ n ω + δ n)⌋₊, X n j ω ^ 2) atTop
      fun _ ↦ 0 := by
    have h := tendstoInProbability_dist_of_monotone (α := Set.Icc 0 (N + 1)) (μ := fun _ ↦ μ)
      (V := fun n t ω ↦ ∑ j ∈ range ⌊c n * t⌋₊, X n j ω ^ 2)
      (fun n ω s t hst ↦ sum_le_sum_of_subset_of_nonneg
        (range_mono (hmono n (Subtype.coe_le_coe.2 hst))) fun _ _ _ ↦ sq_nonneg _)
      (hg.comp continuous_subtypeVal) (fun t ↦ hsq' t)
      (σ := fun n ω ↦ ⟨τ n ω + δ n, zero_le, hT n ω⟩)
      (τ := fun n ω ↦ ⟨τ n ω, zero_le, le_self_add.trans (hT n ω)⟩) (δ := fun n ↦ δ n)
      (NNReal.tendsto_coe.2 hδ) fun n ω ↦ by simp [Subtype.dist_eq, NNReal.dist_eq]
    refine tendstoInProbability_iff_tendstoInMeasure.1 (tendstoInProbability_iff_dist.2 ?_)
    simpa [hIco, Real.dist_eq] using tendstoInProbability_iff_dist.1 h
  have h := (hX (N + 1)).tendstoInMeasure_sum_Ico_of_sum_sq (hmax _)
    (tendstoInProbability_iff_tendstoInMeasure.1
      (tendstoInProbability_sup_nnnorm_of_tendsto_sum_sq hsq' hg _))
    (fun n ↦ by simpa using hstop n 0) (fun n ↦ hstop n (δ n)) (fun n ω ↦ hmono n (hT n ω)) hsq0
  refine tendstoInProbability_iff_dist.2 ?_
  simpa [hIco, Real.dist_eq] using
    tendstoInProbability_iff_dist.1 (tendstoInProbability_iff_tendstoInMeasure.2 h)

/-- **Uniformly small modulus of the step paths of a martingale difference array.** Let `X` be a
martingale difference array whose row maxima up to `⌊c n T⌋` are bounded in `L²` for every `T`, and
whose sums of squares up to `⌊c n t⌋` converge in probability to `g t` for every `t`, with `g`
continuous. Then for every `T > 0` and all `ε, η > 0` there is a `δ > 0` such that, for every `n`,
the step path `t ↦ ∑_{j < ⌊c n t⌋} X n j` has `w'(·, δ, T) ≥ ε` on a set of measure at most `η`. The
measure is only assumed to be finite. -/
theorem exists_forall_map_stepPath_le_cadlagModulus_le_of_sum_sq [IsFiniteMeasure μ]
    (hX : ∀ T : ℝ≥0, IsMartingaleDiffArray μ ℱ (fun n ↦ ⌊c n * T⌋₊) X)
    (hmax : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n,
      ∫⁻ ω, (((range ⌊c n * T⌋₊).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (hsq : ∀ t : ℝ≥0, TendstoInMeasure μ
      (fun n ω ↦ ∑ j ∈ range ⌊c n * t⌋₊, X n j ω ^ 2) atTop fun _ ↦ g t)
    {T : ℝ≥0} (hT : 0 < T) {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n,
      μ.map (fun ω ↦ stepPath (c n) fun i ↦ ∑ j ∈ range i, X n j ω)
        {x | ε ≤ cadlagModulus x δ T} ≤ η :=
  exists_forall_map_le_cadlagModulus_le_of_forall_tendstoInProbability (μ := fun _ ↦ μ)
    (adapted_stepPath_sum_range hX)
    (fun _ _ _ hτ hτN hδ ↦ tendstoInProbability_dist_stepPath_of_sum_sq hX hmax hg hsq hτ hτN hδ)
    hT hε hη

/-- **The functional martingale central limit theorem** (Aldous, Theorem 3). Let `X` be a martingale
difference array on a probability space, and let `c n ≥ 0` be speeds. Suppose that

* for every `T` the row maxima `max_{j < ⌊c n T⌋} |X n j|` are bounded in `L²` uniformly in `n`; and
* for every `t` the sums of squares `∑_{j < ⌊c n t⌋} (X n j) ^ 2` tend to `σ² t` in probability.

Then the step paths `t ↦ ∑_{j < ⌊c n t⌋} X n j` converge in distribution to `σ B`, for the J1
topology, where `B` is a pre-Brownian motion on any probability space.

The limit is given as a random càdlàg path `Z` with `Z t = σ B t` almost surely for each time `t`;
no regularity of the paths of `B` and no measurability of `Z` is needed. If `σ = 0`, then `Z` is
almost surely the zero path. -/
theorem tendstoInDistribution_stepPath_of_sum_sq [IsProbabilityMeasure μ]
    (hX : ∀ T : ℝ≥0, IsMartingaleDiffArray μ ℱ (fun n ↦ ⌊c n * T⌋₊) X)
    (hmax : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ n,
      ∫⁻ ω, (((range ⌊c n * T⌋₊).sup fun j ↦ ‖X n j ω‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    (σ2 : ℝ≥0)
    (hsq : ∀ t : ℝ≥0, TendstoInMeasure μ
      (fun n ω ↦ ∑ j ∈ range ⌊c n * t⌋₊, X n j ω ^ 2) atTop fun _ ↦ (σ2 : ℝ) * t)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B μ') {Z : Ω' → Cadlag ℝ}
    (hZ : ∀ t, ∀ᵐ ω ∂μ', Z ω t = √σ2 * B t ω) :
    TendstoInDistribution (fun n ω ↦ stepPath (c n) fun i ↦ ∑ j ∈ range i, X n j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  refine tendstoInDistribution_of_aldous (adapted_stepPath_sum_range hX) dense_univ
    (fun J _ ↦ ?_) fun _ _ _ hτ hτN hδ ↦
      tendstoInProbability_dist_stepPath_of_sum_sq hX hmax (by fun_prop) hsq hτ hτN hδ
  refine (tendstoInDistribution_stepPath_eval_of_sum_sq hX hmax σ2 hsq hB J).congr
    (fun _ ↦ .rfl) ?_
  filter_upwards [ae_all_iff.2 fun t : J ↦ hZ t] with ω hω using funext fun t ↦ (hω t).symm

end TauCeti.Cadlag
