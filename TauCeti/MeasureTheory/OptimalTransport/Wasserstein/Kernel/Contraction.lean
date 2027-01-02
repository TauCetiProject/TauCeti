/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Space
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Invariant laws of contracting Markov kernels

Let `κ` be a Markov kernel on a Polish metric space whose rows satisfy
`W_p (κ x, κ y) ≤ c * d (x, y)` for a constant `c < 1` and an exponent `1 ≤ p ≤ ∞`, and suppose that
some row has a finite `p`-moment. By Banach's fixed point theorem in the complete space of laws with
finite `p`-moment, `κ` has an invariant law `π` in that space, and the laws `κ ^ n x` converge
weakly to `π` from every state `x`.

The convergence from every state gives uniqueness among *all* probability measures, also among those
at infinite Wasserstein distance from `π`: if `ν` is invariant and `f` is bounded and continuous,
then `∫ f ∂ν = ∫ (∫ f ∂κ ^ n x) ∂ν(x)` for every `n`, and the right-hand side tends to `∫ f ∂π`. As
the distances increase with the exponent, existence and uniqueness need a finite moment of order `1`
only.

## Main results

* `ProbabilityTheory.Kernel.exists_invariant_of_wassersteinEDist_le`: an invariant law with finite
  `p`-moment, to which the chain converges weakly from every state.
* `ProbabilityTheory.Kernel.existsUnique_invariant_of_wassersteinEDist_le`: there is exactly one
  invariant probability measure, for `1 ≤ p ≤ ∞` and a row with a finite first moment.
* `ProbabilityTheory.Kernel.Invariant.hasFiniteMoment_of_wassersteinEDist_le`: every invariant
  probability measure has a finite `p`-moment.

## References

* Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, J. Funct. Anal. 256 (2009),
  810–864, arXiv:math/0701886, Corollary 21, for `p = 1`.
-/

public section

open Filter MeasureTheory TauCeti
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory.Kernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [CompleteSpace X] {p : ℝ≥0∞} {c : ℝ≥0} {κ : Kernel X X} [IsMarkovKernel κ]

/-- **An invariant law of a contracting Markov kernel.** Let the rows of `κ` satisfy
`W_p (κ x, κ y) ≤ c * edist x y` with `c < 1` and `1 ≤ p ≤ ∞`, and let some row have a finite
`p`-moment. Then `κ` has an invariant probability measure `π` with finite `p`-moment, and the laws
`(κ ^ n) x` converge weakly to `π` from every state `x`. -/
theorem exists_invariant_of_wassersteinEDist_le (hp1 : 1 ≤ p) (hc : c < 1)
    (hκ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ c * edist x y)
    (hκ₀ : ∃ x, HasFiniteMoment p (κ x)) :
    ∃ π : ProbabilityMeasure X, κ.Invariant (π : Measure X) ∧
      HasFiniteMoment p (π : Measure X) ∧ ∀ (x : X) (f : X →ᵇ ℝ),
        Tendsto (fun n : ℕ ↦ ∫ y, f y ∂(κ ^ n) x) atTop (𝓝 (∫ y, f y ∂π)) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  let F : WassersteinSpace p X → WassersteinSpace p X := fun μ ↦ μ.comp κ hκ hκ₀
  have hF : ContractingWith c F := ⟨hc, WassersteinSpace.lipschitzWith_comp_of_polishSpace hκ hκ₀⟩
  obtain ⟨x₀, hx₀⟩ := hκ₀
  have : Nonempty (WassersteinSpace p X) := ⟨.mk ⟨κ x₀, inferInstance⟩ hx₀⟩
  set π := hF.fixedPoint F
  have hπ : F π = π := hF.fixedPoint_isFixedPt
  refine ⟨π, ?_, π.hasFiniteMoment, fun x f ↦ ?_⟩
  · have h := congrArg (fun μ : WassersteinSpace p X ↦ ((μ : ProbabilityMeasure X) : Measure X)) hπ
    rw [WassersteinSpace.toMeasure_comp] at h
    simpa only [Kernel.Invariant] using h
  · have hδ : HasFiniteMoment p (Measure.dirac x) := hasFiniteMoment_dirac p x
    let δ : WassersteinSpace p X := .mk ⟨Measure.dirac x, inferInstance⟩ hδ
    have hiter (n : ℕ) : ((F^[n] δ : ProbabilityMeasure X) : Measure X) = (κ ^ n) x := by
      induction n with
      | zero =>
        rw [Function.iterate_zero, id_eq, pow_zero, one_def, id_apply]
        exact congrArg ((↑) : ProbabilityMeasure X → Measure X) (WassersteinSpace.coe_mk _ hδ)
      | succ n ih =>
        rw [Function.iterate_succ_apply', WassersteinSpace.toMeasure_comp, ih, pow_succ', mul_def,
          comp_apply]
    have hlim := (WassersteinSpace.continuous_toProbabilityMeasure.tendsto π).comp
      (hF.tendsto_iterate_fixedPoint δ)
    have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f
    simpa only [Function.comp_apply, hiter] using this

/-- **Existence and uniqueness of the invariant law.** Let the rows of `κ` satisfy
`W_p (κ x, κ y) ≤ c * edist x y` with `c < 1` and `1 ≤ p ≤ ∞`, and let some row have a finite first
moment. Then `κ` has exactly one invariant probability measure, among all probability measures and
with no moment condition. -/
theorem existsUnique_invariant_of_wassersteinEDist_le (hp1 : 1 ≤ p) (hc : c < 1)
    (hκ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ c * edist x y)
    (hκ₀ : ∃ x, HasFiniteMoment 1 (κ x)) :
    ∃! π : Measure X, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨π, hπ, -, hlim⟩ := exists_invariant_of_wassersteinEDist_le le_rfl hc
    (fun x y ↦ (wassersteinEDist_mono_exponent hp1 _ _).trans (hκ x y)) hκ₀
  refine ⟨π, ⟨inferInstance, hπ⟩, fun ν ⟨hν, hνκ⟩ ↦ ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hinv (n : ℕ) : (κ ^ n).Invariant ν := by simpa only [Kernel.Invariant] using hνκ.pow_comp n
  have hstat (n : ℕ) : ∫ x, ∫ y, f y ∂(κ ^ n) x ∂ν = ∫ y, f y ∂ν :=
    (hinv n).integral_integral (f.integrable ν)
  have h := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ ↦ ‖f‖)
    (F := fun (n : ℕ) x ↦ ∫ y, f y ∂(κ ^ n) x) (f := fun _ ↦ ∫ y, f y ∂π)
    (fun n ↦ f.continuous.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ .of_forall fun x ↦ (f.norm_integral_le_norm _)) (.of_forall fun x ↦ hlim x f)
  simp only [hstat, integral_const, probReal_univ, one_smul] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- **Moments of the invariant law.** Under the hypotheses of
`ProbabilityTheory.Kernel.exists_invariant_of_wassersteinEDist_le`, every invariant probability
measure of `κ` has a finite `p`-moment. -/
theorem Invariant.hasFiniteMoment_of_wassersteinEDist_le (hp1 : 1 ≤ p) (hc : c < 1)
    (hκ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ c * edist x y)
    (hκ₀ : ∃ x, HasFiniteMoment p (κ x)) {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) : HasFiniteMoment p π := by
  obtain ⟨π', hπ', hp', -⟩ := exists_invariant_of_wassersteinEDist_le hp1 hc hκ hκ₀
  have hκ₁ : ∃ x, HasFiniteMoment 1 (κ x) := hκ₀.imp fun x h ↦
    hasFiniteMoment_def.2 ((hasFiniteMoment_def.1 h).imp fun _ h ↦ h.mono_exponent hp1)
  rwa [(existsUnique_invariant_of_wassersteinEDist_le hp1 hc hκ hκ₁).unique
    ⟨inferInstance, hπ⟩ ⟨inferInstance, hπ'⟩]

end ProbabilityTheory.Kernel
