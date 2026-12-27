/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.LevyProcesses.Dynkin
public import TauCeti.Probability.Process.SkorokhodSpace.MartingaleApproximation.Convergence
import TauCeti.Probability.InfinitelyDivisible.Convergence
import TauCeti.Probability.LevyProcesses.Limit
import TauCeti.Probability.Process.SkorokhodSpace.FiniteDimensional
import TauCeti.Probability.Process.SkorokhodSpace.Measurable

/-!
# Checks: tightness and convergence of paths through martingale approximations

These examples check
`TauCeti.Probability.Process.SkorokhodSpace.MartingaleApproximation.Convergence`.

* Under compact containment, if the functions of an algebra separating points are martingale
  approximable along the paths `X n`, uniformly in `n`, then convergence of the finite-dimensional
  laws gives convergence in law of the paths.
* Compact containment cannot be omitted: all functions of the constant real paths `n` are
  martingale approximable, but the laws of these paths are not tight, as shown in
  `TauCeti.Examples.Probability.Process.SkorokhodSpace.Map.Law`. They are tight as laws of paths in
  the one-point compactification of the line.
* The random walks in continuous time on `ℝ` which jump by `1 / m` and by `-1 / m`, each at rate
  `m² / 2`, for `m = n + 1`, converge in law to Brownian motion on `D([0, ∞); ℝ)`. The functions
  vanishing at infinity are martingale approximable along these walks, so only the
  finite-dimensional laws have to be identified.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 4, Corollary 8.6, p. 231, for the first item.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Cadlag TauCeti.Examples.LevyDynkin
open scoped BoundedContinuousFunction ENNReal NNReal Topology ZeroAtInfty

namespace TauCeti.Examples.SkorokhodMartingaleConvergence

/-! ### Convergence in law under compact containment -/

example {E : Type*} [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {F : ∀ n, Filtration ℝ≥0 (m n)} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → Cadlag E} (hX : ∀ n, Adapted (F n) fun t ω ↦ X n ω t)
    (hK : ∀ T : ℝ≥0, ∀ η : ℝ≥0∞, 0 < η → ∃ K : Set E, IsCompact K ∧
      ∀ n, μ n {ω | ∃ t ≤ T, X n ω t ∉ K} ≤ η)
    {A : Subalgebra ℝ (E →ᵇ ℝ)}
    (hA : (A.map (BoundedContinuousFunction.toContinuousMapₐ ℝ)).SeparatesPoints)
    (hAX : ∀ f ∈ A, IsMartingaleApproximable F μ (fun n t ω ↦ f (X n ω t)) ⊤)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → Cadlag E} {S : Set ℝ≥0} (hS : Dense S)
    (hfdd : ∀ J : Finset ℝ≥0, ↑J ⊆ S →
      TendstoInDistribution (fun n ω (t : J) ↦ X n ω t) atTop (fun ω (t : J) ↦ Z ω t) μ μ') :
    TendstoInDistribution X atTop Z μ μ' :=
  tendstoInDistribution_of_isTight (isTightMeasureSet_of_isMartingaleApproximable_of_separatesPoints
    hX hK hA fun f hf ↦ subset_closure ((hAX f hf).mono le_top)) hS hfdd

/-! ### Compact containment cannot be omitted -/

-- All functions of the constant paths `n` are martingale approximable, uniformly in `n`, but the
-- laws of these paths are not tight.
example {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {μ : Measure Ω}
    [IsFiniteMeasure μ] (f : ℝ → ℝ) :
    IsMartingaleApproximable (fun _ ↦ F) (fun _ ↦ μ) (fun (n : ℕ) t _ ↦ f (const (n : ℝ) t)) ⊤ := by
  simpa using .const fun n : ℕ ↦ f n

-- In the one-point compactification of the line, the laws of these paths are tight.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [PseudoEMetricSpace G] (e : OnePoint ℝ ≃ₜ G) :
    IsTightMeasureSet
      (range fun n : ℕ ↦ μ.map fun _ ↦ Cadlag.map (fun x : ℝ ↦ e x) (const (n : ℝ))) := by
  refine isTightMeasureSet_map_onePoint_of_isMartingaleApproximable (F := fun _ ↦ ⊤)
    (X := fun (n : ℕ) _ ↦ const (n : ℝ)) (fun _ _ ↦ measurable_const) e
    (dense_univ.mono fun f _ ↦ ?_)
  simpa using IsMartingaleApproximable.const fun n : ℕ ↦ f n

/-! ### Random walks with small steps converge to Brownian motion -/

/-- The exponent of the walk with steps `1 / (n + 1)` and `-1 / (n + 1)`. -/
theorem exponent_walkTriplet (n : ℕ) (u : ℝ) : (walkTriplet n).exponent u =
    ((-(u ^ 2 / 2 * Real.sinc (u / (2 * (n + 1))) ^ 2) : ℝ) : ℂ) := by
  have hi (g : ℝ → ℂ) (a : ℝ) : Integrable g (Measure.dirac a) := integrable_dirac (by simp)
  have hcos : (walkTriplet n).exponent u =
      (((n + 1) ^ 2 * (Real.cos (u / (n + 1)) - 1) : ℝ) : ℂ) := by
    rw [walkTriplet_def, LevyTriplet.exponent_compoundPoisson, integral_smul_nnreal_measure,
      integral_add_measure (hi _ _) (hi _ _), integral_dirac, integral_dirac, NNReal.smul_def]
    push_cast [Complex.cos, Complex.real_smul]
    ring_nf
  have hdouble : u / (n + 1) = 2 * (u / (2 * (n + 1))) := by field_simp
  rw [hcos, hdouble, Real.cos_two_mul_eq_one_sub]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [Real.sinc_of_ne_zero (by positivity)]
    congr 1
    field_simp
    ring

/-- The exponents of the walks converge to the exponent of the standard normal law. -/
theorem tendsto_exponent_walkTriplet (u : ℝ) :
    Tendsto (fun n ↦ (walkTriplet n).exponent u) atTop
      (𝓝 ((LevyTriplet.gaussian 0 1).exponent u)) := by
  have h0 : Tendsto (fun n : ℕ ↦ u / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (u / 2)
  have h := ((((Real.continuous_sinc.tendsto 0).comp h0).pow 2).const_mul (u ^ 2 / 2)).neg
  have hlim : (LevyTriplet.gaussian 0 1).exponent u =
      ((-(u ^ 2 / 2 * Real.sinc 0 ^ 2) : ℝ) : ℂ) := by
    simp [LevyTriplet.exponent_gaussian]
  simpa only [exponent_walkTriplet, hlim, Function.comp_apply] using h.ofReal

/-- Let `X n` be random càdlàg paths which are the walks above, and let `B` be a random càdlàg path
which is a Brownian motion. Then `X n → B` in distribution on `D([0, ∞); ℝ)`. -/
example {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω n → Cadlag ℝ}
    (hX : ∀ n, IsLevyProcessInLaw (fun t ω ↦ X n ω t) (μ n))
    (hT : ∀ n, HasLevyTriplet ((μ n).map fun ω ↦ X n ω 1) (walkTriplet n))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {B : Ω' → Cadlag ℝ} (hB : IsPreBrownianReal (fun t ω ↦ B ω t) μ') (hBm : Measurable B) :
    TendstoInDistribution X atTop B μ μ' := by
  have hBL : IsLevyProcessInLaw (fun t ω ↦ B ω t) μ' :=
    .of_isPreBrownianReal hB fun t ↦ measurable_iff_eval.1 hBm t
  have hBT : HasLevyTriplet (μ'.map fun ω ↦ B ω 1) (.gaussian 0 1) :=
    hasLevyTriplet_gaussian_iff.2 (hB.hasLaw_eval 1).map_eq
  -- The laws at time `1` converge, hence all finite-dimensional laws do.
  have h1 : TendstoInDistribution (fun n ω ↦ X n ω 1) atTop (fun ω ↦ B ω 1) μ μ' :=
    ⟨fun n ↦ (hX n).aemeasurable 1, hBL.aemeasurable 1,
      tendsto_of_tendsto_exponent (by simpa using hT) (by simpa using hBT)
        tendsto_exponent_walkTriplet⟩
  have hm (n : ℕ) (t : ℝ≥0) : StronglyMeasurable fun ω ↦ X n ω t :=
    ((hX n).measurable t).stronglyMeasurable
  -- All functions vanishing at infinity are martingale approximable.
  exact tendstoInDistribution_of_isMartingaleApproximable
    (fun n t ↦ (Filtration.stronglyAdapted_natural (hm n) t).measurable)
    (dense_univ.mono fun f _ ↦ (isMartingaleApproximable_walk_natural hX hT f).mono le_top)
    dense_univ fun J _ ↦ IsLevyProcessInLaw.tendstoInDistribution_finset hX hBL h1 J

end TauCeti.Examples.SkorokhodMartingaleConvergence
