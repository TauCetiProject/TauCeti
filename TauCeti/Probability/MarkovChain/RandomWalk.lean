/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.MarkovChain.Simulation
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Random walks on monoids and groups as Markov chains

For an s-finite increment law `μ`, `Measure.multiplicativeWalk μ` (with additive counterpart
`Measure.additiveWalk μ` generated via `@[to_additive]`) is the Markov transition kernel sending
`x` to `x * ξ` (respectively `x + ξ`) with `ξ` of law `μ`. Partial sums of independent increments
with common law `μ` have the corresponding Markov-chain path law, on any measurable sample space.
No cancellation, topology, or countability of the state space is needed.

This identifies the discrete skeleton of a counting process from its increment laws,
rather than merely identifying its separate one-time marginals.

See J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §1.1, for
random walks viewed as homogeneous Markov chains.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

section Monoid

variable {M : Type*} [MeasurableSpace M] [Monoid M] [MeasurableMul₂ M]

/-- The transition kernel on `M` that multiplies the current state on the right by an independent
increment with s-finite law `μ`. -/
@[to_additive additiveWalk /-- The transition kernel that adds an independent increment with
s-finite law `μ`. -/]
def multiplicativeWalk (μ : Measure M) : Kernel M M :=
  (Kernel.id ×ₖ Kernel.const M μ).map (fun p ↦ p.1 * p.2)

/-- The transition measure from `a` under `multiplicativeWalk μ` is `μ` translated on the left by
`a`. -/
@[to_additive (attr := simp) additiveWalk_apply /-- The transition measure from `a` is the
increment law translated by `a`. -/]
theorem multiplicativeWalk_apply (μ : Measure M) [SFinite μ] (a : M) :
    multiplicativeWalk μ a = μ.map (fun b ↦ a * b) := by
  rw [multiplicativeWalk, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def]

@[to_additive instIsSFiniteKernelAdditiveWalk]
instance (μ : Measure M) : IsSFiniteKernel (multiplicativeWalk μ) := by
  unfold multiplicativeWalk
  infer_instance

@[to_additive instIsMarkovKernelAdditiveWalkOfIsProbabilityMeasure]
instance (μ : Measure M) [IsProbabilityMeasure μ] : IsMarkovKernel (multiplicativeWalk μ) :=
  ⟨fun a ↦ by rw [multiplicativeWalk_apply]; infer_instance⟩

/-- Evaluating a multiplicative random-walk transition on a measurable set pulls it back along
left multiplication. -/
@[to_additive additiveWalk_apply' /-- Evaluating a random-walk transition is evaluating the
increment law on a preimage. -/]
theorem multiplicativeWalk_apply' (μ : Measure M) [SFinite μ] (a : M) {s : Set M}
    (hs : MeasurableSet s) :
    multiplicativeWalk μ a s = μ ((fun b ↦ a * b) ⁻¹' s) := by
  rw [multiplicativeWalk_apply, Measure.map_apply (by fun_prop) hs]

/-- The point mass at one induces the identity transition kernel. -/
@[to_additive (attr := simp) additiveWalk_dirac_zero /-- The zero increment gives the identity
transition. -/]
theorem multiplicativeWalk_dirac_one :
    multiplicativeWalk (Measure.dirac (1 : M)) = Kernel.id := by
  ext a : 1
  simp [Kernel.id_apply, Measure.map_dirac' (by fun_prop : Measurable (fun b : M ↦ a * b))]

/-- Integrating a nonnegative measurable function against one step of `multiplicativeWalk μ`
shifts its argument by left multiplication. -/
@[to_additive lintegral_additiveWalk /-- Integrating a test function against a random-walk step
translates its argument. -/]
theorem lintegral_multiplicativeWalk (μ : Measure M) [SFinite μ] (a : M)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b, f b ∂multiplicativeWalk μ a = ∫⁻ b, f (a * b) ∂μ := by
  rw [multiplicativeWalk_apply, MeasureTheory.lintegral_map hf (by fun_prop)]

/-- Composing two multiplicative random walks corresponds to convolving their step laws. -/
@[to_additive additiveWalk_comp /-- Successive independent increments combine by convolution of
their laws. -/]
theorem multiplicativeWalk_comp (μ ν : Measure M) [SFinite μ] [SFinite ν] :
    multiplicativeWalk ν ∘ₖ multiplicativeWalk μ = multiplicativeWalk (μ ∗ₘ ν) := by
  ext a : 1
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Kernel.comp_apply, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  simp_rw [lintegral_multiplicativeWalk _ _ hf]
  rw [lintegral_multiplicativeWalk μ a (by fun_prop), Measure.lintegral_mconv (by fun_prop)]
  simp only [mul_assoc]

attribute [local to_additive_dont_translate] ProbabilityTheory.Kernel

/-- The `n`-th power of a multiplicative random walk is the random walk driven by the `n`-th
multiplicative convolution power. -/
@[to_additive additiveWalk_pow /-- Kernel powers of a random walk use convolution powers of the
increment law. -/]
theorem multiplicativeWalk_pow (μ : Measure M) [SFinite μ] (n : ℕ) :
    multiplicativeWalk μ ^ n = multiplicativeWalk (μ.mconvPow n) := by
  induction n with
  | zero => rw [mconvPow_zero, multiplicativeWalk_dirac_one, pow_zero, Kernel.one_def]
  | succ n ih =>
    rw [Kernel.pow_add, pow_one, ih, multiplicativeWalk_comp, mconvPow_succ']

/-- Pushing a measure forward by one step of `multiplicativeWalk μ` convolves it with `μ` on the
right. -/
@[to_additive additiveWalk_comp_eq_conv /-- Pushing a measure forward by one step of
`additiveWalk μ` convolves it with `μ` on the right. -/]
theorem multiplicativeWalk_comp_eq_mconv (μ π : Measure M) [SFinite μ] :
    μ.multiplicativeWalk ∘ₘ π = π ∗ₘ μ := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, Measure.lintegral_mconv hf]
  simp_rw [lintegral_multiplicativeWalk μ _ hf]

/-- Every s-finite right-invariant measure is stationary for `multiplicativeWalk μ` when `μ` is a
probability measure. -/
@[to_additive invariant_additiveWalk_of_isAddRightInvariant /-- Every s-finite additive
right-invariant measure is stationary for `additiveWalk μ` when `μ` is a probability measure. -/]
theorem invariant_multiplicativeWalk_of_isMulRightInvariant (μ π : Measure M)
    [IsProbabilityMeasure μ] [SFinite π] [π.IsMulRightInvariant] :
    μ.multiplicativeWalk.Invariant π := by
  rw [Kernel.Invariant, multiplicativeWalk_comp_eq_mconv, mconv_eq_self_of_isMulRightInvariant]

end Monoid

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- The one-step transition mass from `x` to `y` under `multiplicativeWalk μ` is `μ {x⁻¹ * y}`. -/
@[to_additive additiveWalk_apply_singleton_of_addGroup /-- The one-step transition mass from `x`
to `y` under `additiveWalk μ` is `μ {-x + y}`. -/]
theorem multiplicativeWalk_apply_singleton (μ : Measure G) [SFinite μ] (x y : G) :
    μ.multiplicativeWalk x {y} = μ {x⁻¹ * y} := by
  rw [multiplicativeWalk_apply, (measurableEmbedding_mulLeft x).map_apply,
    Set.preimage_mul_left_singleton]

/-- The `n`-step transition mass from `x` to `y` under `multiplicativeWalk μ` is
`μ.mconvPow n {x⁻¹ * y}`. -/
@[to_additive additiveWalk_pow_apply_singleton /-- The `n`-step transition mass from `x` to `y`
under `additiveWalk μ` is `μ.convolutionPower n {-x + y}`. -/]
theorem multiplicativeWalk_pow_apply_singleton (μ : Measure G) [SFinite μ] (n : ℕ) (x y : G) :
    (μ.multiplicativeWalk ^ n) x {y} = μ.mconvPow n {x⁻¹ * y} := by
  rw [multiplicativeWalk_pow, multiplicativeWalk_apply_singleton]

end Group

/-- A walk with natural-valued increments cannot decrease its state; its singleton
transition weights are shifted increment masses. -/
theorem additiveWalk_apply_singleton (μ : Measure ℕ) [SFinite μ] (i j : ℕ) :
    additiveWalk μ i {j} = if i ≤ j then μ {j - i} else 0 := by
  rw [additiveWalk_apply' _ _ (measurableSet_singleton _)]
  by_cases hij : i ≤ j
  · have hpre : (fun k : ℕ => i + k) ⁻¹' {j} = {j - i} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    simp [hpre, hij]
  · have hpre : (fun k : ℕ => i + k) ⁻¹' {j} = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      exact iff_false_intro (fun h => hij (by omega))
    simp [hpre, hij]

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {α Ω : Type*} [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α]
  [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → α} {μ : Measure α}
  [IsProbabilityMeasure μ]

/-- Partial sums of independent increments with common law `μ`, starting at `a`, have
Markov-chain path law with initial law `δ_a` and transition kernel `μ.additiveWalk`. -/
theorem hasLaw_markovChainLaw_partialSums (hU : ∀ n, Measurable (U n))
    (hindep : iIndepFun U P) (hlaw : ∀ n, HasLaw (U n) μ P) (a : α) :
    HasLaw (fun ω n => a + ∑ j ∈ Finset.range n, U j ω)
      (markovChainLaw (Measure.dirac a) μ.additiveWalk) P := by
  have := hindep.isProbabilityMeasure
  let S (u : ℕ → α) (n : ℕ) := a + ∑ j ∈ Finset.range n, u j
  have hS : Measurable S := by fun_prop
  have hsim := hasLaw_randomizedChain (g := fun _ : α => a) (f := fun x u => x + u)
    measurable_const (by fun_prop) hU hindep hlaw (Measure.dirac a) μ.additiveWalk
    (by simp) (fun x => (Measure.additiveWalk_apply μ x).symm)
  have heq (u : ℕ → α) (n : ℕ) :
      randomizedChain (fun _ => a) (fun x v => x + v) u n = S (fun j => u (j + 1)) n := by
    induction n with
    | zero => simp [S]
    | succ n ih => simp [randomizedChain_succ, ih, S, Finset.sum_range_succ, add_assoc]
  have htail : HasLaw (fun ω => S (fun j => U (j + 1) ω))
      (markovChainLaw (Measure.dirac a) μ.additiveWalk) P :=
    hsim.congr (Filter.Eventually.of_forall fun ω =>
      funext fun n => (heq (fun i => U i ω) n).symm)
  -- An i.i.d. sequence and its tail have the same product law, so their partial sums agree in law.
  exact HasLaw.comp_of_hasLaw_comp hS.aemeasurable
    ((hindep.precomp Nat.succ_injective).hasLaw_infinitePi (fun j => hlaw (j + 1))
      (by fun_prop))
    (hindep.hasLaw_infinitePi hlaw (by fun_prop)) htail

end TauCeti.Probability
