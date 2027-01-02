/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Simulation
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Group.Convolution.SMul
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Cylinder

/-!
# Random walks on monoids as Markov chains

For an s-finite increment law `μ` on a monoid, `Measure.multiplicativeWalk μ` is the transition
kernel that multiplies the current state on the right by a fresh increment with law `μ`: from `a`
it moves to `a * b` with `b` of law `μ`, so that from `a` its law is `μ.map (a * ·)`. Its additive
counterpart `Measure.additiveWalk μ` adds a fresh increment. Successive steps combine by
convolution, so the `n`-step kernel is the walk of the `n`-th convolution power
`μ.mconvolutionPower n`, and started from a law `π` one step gives `π ∗ₘ μ`. No cancellation,
topology, or countability of the state space is needed for these facts.

On a group, left translation carries the `n`-step law from `1` to the `n`-step law from any
other state. Against a left-invariant reference measure `π`, such as the uniform law on a finite
group, the distance to `π` therefore does not depend on the starting point: the distance to
stationarity `Kernel.tvToStationary` of the walk after `n` steps is `tvDist (μ^{*n}) π / 2`. A
right-invariant measure is stationary for the walk of every probability measure, so on a finite
group the uniform law is stationary. These identifications reduce the mixing of a random walk on a
finite group to the distance of the convolution powers of `μ` to the uniform law.

Ordered products `a * U 0 * ⋯ * U (n - 1)` of independent increments with common law `μ` on a
monoid have the corresponding Markov-chain path law, on any measurable sample space; the monoid need
not be commutative, and each increment multiplies the current state on the right. In particular the
walk started at `a` is the image of the product law of its increments under these ordered products,
and its law at time `n` is the translate by `a` of `μ.mconvolutionPower n`. In the additive
commutative case the products are partial sums, which identifies the discrete skeleton of a counting
process from its increment laws, rather than merely identifying its separate one-time marginals.

## Main declarations

* `MeasureTheory.Measure.multiplicativeWalk`, `MeasureTheory.Measure.additiveWalk`: the walks.
* `MeasureTheory.Measure.lintegral_multiplicativeWalk`,
  `MeasureTheory.Measure.integral_multiplicativeWalk`: integrating `f` against one step from `a` is
  integrating `b ↦ f (a * b)` against `μ`.
* `MeasureTheory.Measure.multiplicativeWalk_pow_apply`: the `n`-step law from `a` is
  `(μ.mconvolutionPower n).map (a * ·)`; on a group with measurable singletons the transition
  mass from `x` to `y` is the mass of `x⁻¹ * y` under `μ.mconvolutionPower n`
  (`MeasureTheory.Measure.multiplicativeWalk_pow_apply_singleton`, additive form
  `MeasureTheory.Measure.additiveWalk_pow_apply_singleton`).
* `MeasureTheory.Measure.multiplicativeWalk_apply_singleton`,
  `MeasureTheory.Measure.multiplicativeWalk_real_singleton_mul`: on a group with measurable
  singletons one step from `x` reaches `y` with mass `μ {x⁻¹ * y}`, that is `x * s` with mass
  `μ {s}`.
* `MeasureTheory.Measure.bind_multiplicativeWalk`: one step from the law `π` gives `π ∗ₘ μ`.
* `MeasureTheory.Measure.multiplicativeWalk_map_mul_left`: left translation by `x` carries the
  transition measure from `a` to the transition measure from `x * a`.
* `MeasureTheory.Measure.multiplicativeWalk_map_mulHom`,
  `MeasureTheory.Measure.markovChainLaw_multiplicativeWalk_map_mulHom`: a multiplicative map
  carries a walk, one step at a time and as a path law, to the walk whose increments have the image
  law.
* `MeasureTheory.Measure.invariant_multiplicativeWalk_of_isMulRightInvariant`: right-invariant
  measures are stationary.
* `MeasureTheory.Measure.tvDist_multiplicativeWalk_pow_apply` and
  `MeasureTheory.Measure.tvToStationary_multiplicativeWalk`: against a left-invariant measure the
  distance does not depend on the start, and `d(n) = tvDist (μ^{*n}) π / 2`. The additive forms
  `MeasureTheory.Measure.additiveWalk_pow_apply`,
  `MeasureTheory.Measure.tvDist_additiveWalk_pow_apply` and
  `MeasureTheory.Measure.tvToStationary_additiveWalk` are stated separately.
* `TauCeti.Probability.hasLaw_markovChainLaw_prod_ofFn`: the path law of ordered products of
  independent increments, with additive form `TauCeti.Probability.hasLaw_markovChainLaw_sum_ofFn`
  and the partial-sum form `TauCeti.Probability.hasLaw_markovChainLaw_partialSums` in a commutative
  monoid.
* `MeasureTheory.Measure.markovChainLaw_multiplicativeWalk`: the path law from `a` is the image of
  the product law of the increments (additive form
  `MeasureTheory.Measure.markovChainLaw_additiveWalk`).
* `MeasureTheory.Measure.markovChainLaw_multiplicativeWalk_map_eval`: the law at time `n` from `a`
  is `(μ.mconvolutionPower n).map (a * ·)` (additive form
  `MeasureTheory.Measure.markovChainLaw_additiveWalk_map_eval`).
* `MeasureTheory.Measure.markovChainLaw_multiplicativeWalk_setOf_one_two_eq` and
  `MeasureTheory.Measure.infinitePi_setOf_prod_reverse_one_two_eq`: on a group, the joint point
  probabilities at times `1` and `2` of the walk from `a`, and of the products of its increments in
  decreasing order (additive forms
  `MeasureTheory.Measure.markovChainLaw_additiveWalk_setOf_one_two_eq` and
  `MeasureTheory.Measure.infinitePi_setOf_sum_reverse_one_two_eq`).

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §1.1, for random walks viewed
  as homogeneous Markov chains.
* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346: the kernel
  `K_n(x, y) = p^(n)(x⁻¹ y)` on p. 270 and the independence of the distance from the starting
  point on p. 271.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, American
  Mathematical Society, 2017, Remark 2.9 and Proposition 2.12 (the uniform law is stationary).

## Attribution

The name `multiplicativeWalk`, with `additiveWalk` generated from it by `to_additive`, follows the
unmerged Tau Ceti pull request https://github.com/TauCetiProject/TauCeti/pull/49467 (feat: add
finite-group random walks and convergence to the uniform law) by chrisflav; the declarations and
proofs here were written independently.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

section Mul

variable {α : Type*} [MeasurableSpace α] [Mul α] [MeasurableMul₂ α]

/-- The transition kernel that multiplies the current state on the right by an independent
increment with s-finite law `μ`: from `a` it moves to `a * b`, with `b` of law `μ`. -/
@[to_additive additiveWalk
  /-- The transition kernel that adds an independent increment with s-finite law `μ`. -/]
def multiplicativeWalk (μ : Measure α) : Kernel α α :=
  (Kernel.id ×ₖ Kernel.const α μ).map (fun p => p.1 * p.2)

/-- The transition measure from `a` is the increment law translated by `a` on the left. -/
@[to_additive (attr := simp) additiveWalk_apply
  /-- The transition measure from `a` is the increment law translated by `a`. -/]
theorem multiplicativeWalk_apply (μ : Measure α) [SFinite μ] (a : α) :
    multiplicativeWalk μ a = μ.map (fun b => a * b) :=
  Kernel.map_id_prod_const_apply μ (fun p : α × α => p.1 * p.2) (by fun_prop) a

omit [MeasurableMul₂ α] in
/-- Right multiplication by an increment is the action of its image in the opposite magma. -/
@[to_additive additiveWalk_eq_vaddKernel
  /-- Right addition of an increment is the action of its image in the opposite magma. -/]
theorem multiplicativeWalk_eq_smulKernel (μ : Measure α) :
    multiplicativeWalk μ = (μ.map MulOpposite.op).smulKernel := by
  by_cases hm : Measurable (fun p : α × α ↦ p.1 * p.2)
  · have : MeasurableMul₂ α := ⟨hm⟩
    ext1 a
    by_cases hμ : SFinite μ
    · rw [multiplicativeWalk_apply, smulKernel_apply, Measure.map_map
        (measurable_smul_const a) measurable_mul_op]
      simp only [Function.comp_def, op_smul_eq_mul]
    · have : Nonempty α := ⟨a⟩
      have hop : ¬ SFinite (μ.map MulOpposite.op) := by
        intro h
        apply hμ
        simpa only [Measure.map_map measurable_mul_unop measurable_mul_op,
          MulOpposite.unop_comp_op, Measure.map_id] using
          (inferInstance : SFinite ((μ.map MulOpposite.op).map MulOpposite.unop))
      rw [smulKernel_eq_zero_of_not_sfinite hop, multiplicativeWalk,
        Kernel.prod_of_not_isSFiniteKernel_right _ (mt Kernel.isSFiniteKernel_const.mp hμ),
        Kernel.map_zero]
  · have hop : ¬ Measurable (fun p : α × αᵐᵒᵖ ↦ p.2 • p.1) :=
      fun h ↦ hm (by
        simpa only [Function.comp_def, op_smul_eq_mul] using
          h.comp (measurable_fst.prodMk (measurable_mul_op.comp measurable_snd)))
    rw [multiplicativeWalk, smulKernel_def, Kernel.map_of_not_measurable _ hm,
      Kernel.map_of_not_measurable _ hop]

@[to_additive isSFiniteKernel_additiveWalk]
instance isSFiniteKernel_multiplicativeWalk (μ : Measure α) :
    IsSFiniteKernel (multiplicativeWalk μ) := by
  unfold multiplicativeWalk
  infer_instance

/-- Every transition measure of the walk has the total mass of the finite increment law. -/
@[to_additive isFiniteKernel_additiveWalk
  /-- Every transition measure of the walk has the total mass of the finite increment law. -/]
instance isFiniteKernel_multiplicativeWalk (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteKernel (multiplicativeWalk μ) := by
  unfold multiplicativeWalk
  infer_instance

@[to_additive isMarkovKernel_additiveWalk]
instance isMarkovKernel_multiplicativeWalk (μ : Measure α) [IsProbabilityMeasure μ] :
    IsMarkovKernel (multiplicativeWalk μ) :=
  ⟨fun a => by rw [multiplicativeWalk_apply]; infer_instance⟩

/-- Evaluating a random-walk transition is evaluating the increment law on a preimage. -/
@[to_additive additiveWalk_apply'
  /-- Evaluating a random-walk transition is evaluating the increment law on a preimage. -/]
theorem multiplicativeWalk_apply' (μ : Measure α) [SFinite μ] (a : α) {s : Set α}
    (hs : MeasurableSet s) : multiplicativeWalk μ a s = μ ((fun b => a * b) ⁻¹' s) := by
  rw [multiplicativeWalk_apply, Measure.map_apply (by fun_prop) hs]

/-- Integrating a test function against a random-walk step translates its argument. -/
@[to_additive lintegral_additiveWalk
  /-- Integrating a test function against a random-walk step translates its argument. -/]
theorem lintegral_multiplicativeWalk (μ : Measure α) [SFinite μ] (a : α)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b, f b ∂multiplicativeWalk μ a = ∫⁻ b, f (a * b) ∂μ := by
  rw [multiplicativeWalk_apply, MeasureTheory.lintegral_map hf (by fun_prop)]

/-- The Bochner integral of a function against a random-walk step from `a` is the integral of its
left translate by `a` against the increment law. -/
@[to_additive integral_additiveWalk
  /-- The Bochner integral of a function against a random-walk step from `a` is the integral of its
  translate by `a` against the increment law. -/]
theorem integral_multiplicativeWalk (μ : Measure α) [SFinite μ] (a : α) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E}
    (hf : AEStronglyMeasurable f (multiplicativeWalk μ a)) :
    ∫ b, f b ∂multiplicativeWalk μ a = ∫ b, f (a * b) ∂μ := by
  rw [multiplicativeWalk_apply] at hf ⊢
  exact integral_map (by fun_prop) hf

end Mul

/-- Left translation commutes with the walk: translating the transition measure from `a` on the
left by `x` gives the transition measure from `x * a`. -/
@[to_additive additiveWalk_map_add_left
  /-- Translation commutes with the walk: translating the transition measure from `a` by `x`
  gives the transition measure from `x + a`. -/]
theorem multiplicativeWalk_map_mul_left {α : Type*} [MeasurableSpace α] [Semigroup α]
    [MeasurableMul₂ α] (μ : Measure α) [SFinite μ] (x a : α) :
    (multiplicativeWalk μ a).map (x * ·) = multiplicativeWalk μ (x * a) := by
  rw [multiplicativeWalk_apply, multiplicativeWalk_apply,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_assoc]

/-- A measurable multiplicative map `f` carries a step of the walk with increment law `μ` to a step
of the walk with increment law `μ.map f`. -/
@[to_additive additiveWalk_map_addHom
  /-- A measurable additive map `f` carries a step of the walk with increment law `μ` to a step of
  the walk with increment law `μ.map f`. -/]
theorem multiplicativeWalk_map_mulHom {α β F : Type*} [MeasurableSpace α] [Mul α]
    [MeasurableMul₂ α] [MeasurableSpace β] [Mul β] [MeasurableMul₂ β] [FunLike F α β]
    [MulHomClass F α β] (μ : Measure α) [SFinite μ] {f : F} (hf : Measurable f) (a : α) :
    (multiplicativeWalk μ a).map f = multiplicativeWalk (μ.map f) (f a) := by
  rw [multiplicativeWalk_apply, multiplicativeWalk_apply, Measure.map_map hf (by fun_prop),
    Measure.map_map (by fun_prop) hf]
  simp only [Function.comp_def, map_mul]

/-- The unit increment gives the identity transition. -/
@[to_additive (attr := simp) additiveWalk_dirac_zero
  /-- The zero increment gives the identity transition. -/]
theorem multiplicativeWalk_dirac_one {α : Type*} [MeasurableSpace α] [MulOneClass α]
    [MeasurableMul₂ α] : multiplicativeWalk (Measure.dirac (1 : α)) = Kernel.id := by
  ext a : 1
  simp [Kernel.id_apply, Measure.map_dirac' (by fun_prop : Measurable (fun b : α => a * b))]

section Monoid

variable {α : Type*} [MeasurableSpace α] [Monoid α] [MeasurableMul₂ α]

/-- Successive independent increments combine by convolution of their laws. -/
@[to_additive additiveWalk_comp
  /-- Successive independent increments combine by convolution of their laws. -/]
theorem multiplicativeWalk_comp (μ ν : Measure α) [SFinite μ] [SFinite ν] :
    multiplicativeWalk ν ∘ₖ multiplicativeWalk μ = multiplicativeWalk (μ ∗ₘ ν) := by
  ext a : 1
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Kernel.comp_apply, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  simp_rw [lintegral_multiplicativeWalk _ _ hf]
  rw [lintegral_multiplicativeWalk μ a (by fun_prop), Measure.lintegral_mconv (by fun_prop)]
  simp only [mul_assoc]

/-- Kernel powers of a random walk use convolution powers of the increment law. -/
theorem multiplicativeWalk_pow (μ : Measure α) [SFinite μ] (n : ℕ) :
    multiplicativeWalk μ ^ n = multiplicativeWalk (μ.mconvolutionPower n) := by
  induction n with
  | zero =>
    rw [pow_zero, Measure.mconvolutionPower_zero, multiplicativeWalk_dirac_one, Kernel.one_def]
  | succ n ih =>
    rw [Kernel.pow_add, pow_one, ih, multiplicativeWalk_comp, Measure.mconvolutionPower_succ']

/-- After `n` steps from `a`, the walk has the law of `a` times an `n`-fold product of independent
increments: the `n`-th convolution power of the increment law, translated by `a` on the left. -/
theorem multiplicativeWalk_pow_apply (μ : Measure α) [SFinite μ] (n : ℕ) (a : α) :
    (multiplicativeWalk μ ^ n) a = (μ.mconvolutionPower n).map (fun b => a * b) := by
  rw [multiplicativeWalk_pow, multiplicativeWalk_apply]

/-- Started from the law `π`, one step of the walk has the law `π ∗ₘ μ`. -/
@[to_additive bind_additiveWalk
  /-- Started from the law `π`, one step of the walk has the law `π ∗ μ`. -/]
theorem bind_multiplicativeWalk (π μ : Measure α) [SFinite μ] :
    π.bind (multiplicativeWalk μ) = π ∗ₘ μ := by
  simpa only [id_eq, Measure.map_id, ← multiplicativeWalk_apply] using
    bind_map_mul_eq_mconv π μ measurable_id

/-- A right-invariant s-finite measure is stationary for the walk driven by any probability
measure. -/
@[to_additive invariant_additiveWalk_of_isAddRightInvariant
  /-- A right-invariant s-finite measure is stationary for the walk driven by any probability
  measure. -/]
theorem invariant_multiplicativeWalk_of_isMulRightInvariant (μ π : Measure α)
    [IsProbabilityMeasure μ] [SFinite π] [π.IsMulRightInvariant] :
    (multiplicativeWalk μ).Invariant π := by
  rw [Kernel.Invariant, bind_multiplicativeWalk, mconv_eq_left_of_isMulRightInvariant]

end Monoid

section Group

variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]

/-- The transition mass of the walk from `x` to `y` is the mass of `x⁻¹ * y` under the increment
law. -/
@[to_additive additiveWalk_apply_singleton_of_addGroup
  /-- The transition mass of the additive walk from `x` to `y` is the mass of `-x + y` under the
  increment law. For increments in `ℕ`, see `additiveWalk_apply_singleton`. -/]
theorem multiplicativeWalk_apply_singleton [MeasurableSingletonClass G] (μ : Measure G) [SFinite μ]
    (x y : G) : multiplicativeWalk μ x {y} = μ {x⁻¹ * y} := by
  rw [multiplicativeWalk_apply' μ x (measurableSet_singleton y), Set.preimage_mul_left_singleton]

/-- The walk moves from `x` to `x * s` with the probability that its increment law gives to `s`. -/
@[to_additive additiveWalk_real_singleton_add
  /-- The walk moves from `x` to `x + s` with the probability that its increment law gives to
  `s`. -/]
theorem multiplicativeWalk_real_singleton_mul [MeasurableSingletonClass G] (μ : Measure G)
    [SFinite μ] (x s : G) : (multiplicativeWalk μ x).real {x * s} = μ.real {s} := by
  rw [measureReal_def, multiplicativeWalk_apply_singleton, inv_mul_cancel_left, measureReal_def]

/-- The `n`-step transition mass of the walk from `x` to `y` is the mass of `x⁻¹ * y` under the
`n`-th convolution power of the increment law. -/
theorem multiplicativeWalk_pow_apply_singleton [MeasurableSingletonClass G] (μ : Measure G)
    [SFinite μ] (n : ℕ) (x y : G) :
    (multiplicativeWalk μ ^ n) x {y} = μ.mconvolutionPower n {x⁻¹ * y} := by
  rw [multiplicativeWalk_pow_apply, map_apply (by fun_prop) (measurableSet_singleton y),
    Set.preimage_mul_left_singleton]

/-- Against a left-invariant measure `π`, the distance of the `n`-step law of the walk to `π`
does not depend on the starting point: it is the distance of the `n`-th convolution power of the
increment law to `π`. -/
theorem tvDist_multiplicativeWalk_pow_apply (μ π : Measure G) [SFinite μ]
    [π.IsMulLeftInvariant] (n : ℕ) (x : G) :
    tvDist ((multiplicativeWalk μ ^ n) x) π = tvDist (μ.mconvolutionPower n) π := by
  conv_lhs => rw [multiplicativeWalk_pow_apply, ← map_mul_left_eq_self π x]
  exact (measurableEmbedding_mulLeft x).tvDist_map _ _

/-- **Distance to stationarity of a random walk on a group.** Against a left-invariant measure
`π`, the worst-case distance `d(n)` of the walk is `tvDist (μ^{*n}) π / 2`, where `μ^{*n}` is the
`n`-th convolution power of the increment law. -/
@[simp]
theorem tvToStationary_multiplicativeWalk (μ π : Measure G) [SFinite μ]
    [π.IsMulLeftInvariant] (n : ℕ) :
    (multiplicativeWalk μ).tvToStationary π n = tvDist (μ.mconvolutionPower n) π / 2 := by
  simp only [Kernel.tvToStationary_def, tvDist_multiplicativeWalk_pow_apply, ciSup_const]

end Group

/-! The additive forms of the kernel-power results are proved separately, because `to_additive`
would also translate the power of kernels into a multiple. -/

section AddMonoid

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]

/-- Kernel powers of an additive random walk use convolution powers of the increment law. This is
the additive form of `multiplicativeWalk_pow`. -/
theorem additiveWalk_pow (μ : Measure α) [SFinite μ] (n : ℕ) :
    additiveWalk μ ^ n = additiveWalk (μ.convolutionPower n) := by
  induction n with
  | zero => rw [pow_zero, Measure.convolutionPower_zero, additiveWalk_dirac_zero, Kernel.one_def]
  | succ n ih =>
    rw [Kernel.pow_add, pow_one, ih, additiveWalk_comp, Measure.convolutionPower_succ']

/-- After `n` steps from `a`, the additive walk has the law of `a` plus an `n`-fold sum of
independent increments: the `n`-th convolution power of the increment law, translated by `a`. This
is the additive form of `multiplicativeWalk_pow_apply`. -/
theorem additiveWalk_pow_apply (μ : Measure α) [SFinite μ] (n : ℕ) (a : α) :
    (additiveWalk μ ^ n) a = (μ.convolutionPower n).map (fun b => a + b) := by
  rw [additiveWalk_pow, additiveWalk_apply]

end AddMonoid

section AddGroup

variable {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G]

/-- The `n`-step transition mass of the additive walk from `x` to `y` is the mass of `-x + y` under
the `n`-th convolution power of the increment law. This is the additive form of
`multiplicativeWalk_pow_apply_singleton`. -/
theorem additiveWalk_pow_apply_singleton [MeasurableSingletonClass G] (μ : Measure G)
    [SFinite μ] (n : ℕ) (x y : G) :
    (additiveWalk μ ^ n) x {y} = μ.convolutionPower n {-x + y} := by
  rw [additiveWalk_pow_apply, map_apply (by fun_prop) (measurableSet_singleton y),
    Set.preimage_add_left_singleton]

/-- Against a left-invariant measure `π`, the distance of the `n`-step law of the additive walk to
`π` does not depend on the starting point: it is the distance of the `n`-th convolution power of
the increment law to `π`. This is the additive form of `tvDist_multiplicativeWalk_pow_apply`. -/
theorem tvDist_additiveWalk_pow_apply (μ π : Measure G) [SFinite μ]
    [π.IsAddLeftInvariant] (n : ℕ) (x : G) :
    tvDist ((additiveWalk μ ^ n) x) π = tvDist (μ.convolutionPower n) π := by
  conv_lhs => rw [additiveWalk_pow_apply, ← map_add_left_eq_self π x]
  exact (measurableEmbedding_addLeft x).tvDist_map _ _

/-- **Distance to stationarity of an additive random walk on a group.** Against a left-invariant
measure `π`, the worst-case distance `d(n)` of the walk is `tvDist (μ^{*n}) π / 2`, where `μ^{*n}`
is the `n`-th convolution power of the increment law. This is the additive form of
`tvToStationary_multiplicativeWalk`. -/
@[simp]
theorem tvToStationary_additiveWalk (μ π : Measure G) [SFinite μ]
    [π.IsAddLeftInvariant] (n : ℕ) :
    (additiveWalk μ).tvToStationary π n = tvDist (μ.convolutionPower n) π / 2 := by
  simp only [Kernel.tvToStationary_def, tvDist_additiveWalk_pow_apply, ciSup_const]

end AddGroup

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

section Monoid

variable {α Ω : Type*} [MeasurableSpace α] [Monoid α] [MeasurableMul₂ α]
  [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → α} {μ : Measure α}
  [IsProbabilityMeasure μ]

/-- **A random walk is a random product of its increments.** Ordered products
`a * U 0 * ⋯ * U (n - 1)` of independent increments with common law `μ`, started at `a`, have the
Markov-chain path law with initial law `δ_a` and transition kernel `μ.multiplicativeWalk`. The
monoid need not be commutative: each new increment multiplies the current state on the right. The
increments need only be almost everywhere measurable, as `HasLaw` provides. -/
@[to_additive
  /-- Sums `a + U 0 + ⋯ + U (n - 1)`, in order, of independent increments with common law `μ`,
  started at `a`, have the Markov-chain path law with initial law `δ_a` and transition kernel
  `μ.additiveWalk`. The addition need not be commutative. -/]
theorem hasLaw_markovChainLaw_prod_ofFn (hindep : iIndepFun U P)
    (hlaw : ∀ n, HasLaw (U n) μ P) (a : α) :
    HasLaw (fun ω n => a * (List.ofFn fun i : Fin n => U i ω).prod)
      (markovChainLaw (Measure.dirac a) μ.multiplicativeWalk) P := by
  have := hindep.isProbabilityMeasure
  -- Replace the increments by measurable modifications; the products change only on a null set.
  let V (n : ℕ) := (hlaw n).aemeasurable.mk (U n)
  have hUV (n : ℕ) : U n =ᵐ[P] V n := (hlaw n).aemeasurable.ae_eq_mk
  have hV (n : ℕ) : Measurable (V n) := (hlaw n).aemeasurable.measurable_mk
  have hVindep : iIndepFun V P := hindep.congr hUV
  have hVlaw (n : ℕ) : HasLaw (V n) μ P := (hlaw n).congr (hUV n).symm
  let S (u : ℕ → α) (n : ℕ) := a * (List.ofFn fun i : Fin n => u i).prod
  have hS : Measurable S := measurable_pi_iff.2 fun n =>
    (List.measurable_prod_ofFn.comp
      (measurable_pi_iff.2 fun i : Fin n => measurable_pi_apply (i : ℕ))).const_mul a
  have hsim := hasLaw_randomizedChain (g := fun _ : α => a) (f := fun x u => x * u)
    measurable_const (by fun_prop) hV hVindep hVlaw (Measure.dirac a) μ.multiplicativeWalk
    (by simp) (fun x => (Measure.multiplicativeWalk_apply μ x).symm)
  have heq (u : ℕ → α) (n : ℕ) :
      randomizedChain (fun _ => a) (fun x v => x * v) u n = S (fun j => u (j + 1)) n := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [randomizedChain_succ, ih]
      simp only [S, List.ofFn_succ', List.prod_concat, Fin.val_castSucc, Fin.val_last, mul_assoc]
  have htail : HasLaw (fun ω => S (fun j => V (j + 1) ω))
      (markovChainLaw (Measure.dirac a) μ.multiplicativeWalk) P :=
    hsim.congr (Filter.Eventually.of_forall fun ω =>
      funext fun n => (heq (fun i => V i ω) n).symm)
  -- An i.i.d. sequence and its tail have the same product law, so their products agree in law.
  refine (HasLaw.comp_of_hasLaw_comp hS.aemeasurable
    ((hVindep.precomp Nat.succ_injective).hasLaw_infinitePi (fun j => hVlaw (j + 1))
      (by fun_prop))
    (hVindep.hasLaw_infinitePi hVlaw (by fun_prop)) htail).congr ?_
  filter_upwards [ae_all_iff.2 hUV] with ω hω
  funext n
  simp only [S, hω]

end Monoid

variable {α Ω : Type*} [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α]
  [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → α} {μ : Measure α}
  [IsProbabilityMeasure μ]

/-- Partial sums of independent increments with common law `μ`, starting at `a`, have
Markov-chain path law with initial law `δ_a` and transition kernel `μ.additiveWalk`.
The increments need only be almost everywhere measurable, as `HasLaw` provides. -/
theorem hasLaw_markovChainLaw_partialSums (hindep : iIndepFun U P)
    (hlaw : ∀ n, HasLaw (U n) μ P) (a : α) :
    HasLaw (fun ω n => a + ∑ j ∈ Finset.range n, U j ω)
      (markovChainLaw (Measure.dirac a) μ.additiveWalk) P := by
  refine (hasLaw_markovChainLaw_sum_ofFn hindep hlaw a).congr
    (Filter.Eventually.of_forall fun ω => funext fun n => congrArg (a + ·) ?_)
  rw [List.sum_ofFn]
  exact (Fin.sum_univ_eq_sum_range (fun j => U j ω) n).symm

end TauCeti.Probability

open TauCeti.Probability (markovChainLaw)

namespace MeasureTheory.Measure

section Monoid

variable {α : Type*} [MeasurableSpace α] [Monoid α] [MeasurableMul₂ α]

/-- **The path law of a random walk.** Started at `a`, the walk with increment law `μ` is the image
of the product law of independent increments `(g₀, g₁, …)` under the map sending them to the
ordered products `(a * g₀ * ⋯ * g_{n-1})ₙ`. -/
@[to_additive markovChainLaw_additiveWalk
  /-- Started at `a`, the additive walk with increment law `μ` is the image of the product law of
  independent increments `(g₀, g₁, …)` under the map sending them to the sums
  `(a + g₀ + ⋯ + g_{n-1})ₙ`. -/]
theorem markovChainLaw_multiplicativeWalk (μ : Measure α) [IsProbabilityMeasure μ] (a : α) :
    markovChainLaw (Measure.dirac a) μ.multiplicativeWalk =
      (infinitePi fun _ : ℕ => μ).map
        (fun u n => a * (List.ofFn fun i : Fin n => u i).prod) :=
  (TauCeti.Probability.hasLaw_markovChainLaw_prod_ofFn
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ => μ)
    (fun i => ⟨(measurable_pi_apply i).aemeasurable, infinitePi_map_eval _ i⟩) a).map_eq.symm

/-- **The walk with a constant increment.** Started at `a`, the walk whose increment is surely `g`
is surely at `a * g ^ n` at time `n`. -/
@[to_additive markovChainLaw_additiveWalk_dirac
  /-- Started at `a`, the additive walk whose increment is surely `g` is surely at `a + n • g` at
  time `n`. -/]
theorem markovChainLaw_multiplicativeWalk_dirac (g a : α) :
    markovChainLaw (Measure.dirac a) (multiplicativeWalk (Measure.dirac g)) =
      Measure.dirac fun n => a * g ^ n := by
  have h : multiplicativeWalk (Measure.dirac g) = Kernel.deterministic (· * g) (by fun_prop) := by
    ext1 x
    simp [Kernel.deterministic_apply, map_dirac' (by fun_prop : Measurable (x * ·))]
  simp only [h, TauCeti.Probability.markovChainLaw_dirac_deterministic, mul_right_iterate]

/-- **The law of the walk at time `n`.** Started at `a`, the walk is at time `n` distributed as the
`n`-th convolution power of the increment law, translated by `a` on the left. -/
theorem markovChainLaw_multiplicativeWalk_map_eval (μ : Measure α) [IsProbabilityMeasure μ]
    (a : α) (n : ℕ) :
    (markovChainLaw (Measure.dirac a) μ.multiplicativeWalk).map (fun u => u n) =
      (μ.mconvolutionPower n).map (a * ·) := by
  rw [markovChainLaw_map_eval, dirac_bind (Kernel.measurable _), multiplicativeWalk_pow_apply]

end Monoid

/-- **The image of a random walk under a multiplicative map.** A multiplicative map `f` that
carries the increment law `μ` to `μ'` carries, position by position, the path law of the walk with
increment law `μ` started from `ν` to the path law of the walk with increment law `μ'` started from
`ν.map f`. -/
@[to_additive markovChainLaw_additiveWalk_map_addHom
  /-- An additive map `f` that carries the increment law `μ` to `μ'` carries, position by position,
  the path law of the walk with increment law `μ` started from `ν` to the path law of the walk with
  increment law `μ'` started from `ν.map f`. -/]
theorem markovChainLaw_multiplicativeWalk_map_mulHom {α β F : Type*} [MeasurableSpace α] [Mul α]
    [MeasurableMul₂ α] [MeasurableSpace β] [Mul β] [MeasurableMul₂ β] [FunLike F α β]
    [MulHomClass F α β] (ν : Measure α) {μ : Measure α} [IsProbabilityMeasure μ] {μ' : Measure β}
    [IsProbabilityMeasure μ'] {f : F} (hf : MeasurePreserving f μ μ') :
    (markovChainLaw ν μ.multiplicativeWalk).map (fun ω n => f (ω n)) =
      markovChainLaw (ν.map f) μ'.multiplicativeWalk :=
  ν.markovChainLaw_map_comp _ _ hf.measurable fun a => by
    rw [multiplicativeWalk_map_mulHom μ hf.measurable, hf.map_eq]

section Group

variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableSingletonClass G]

/-- **The first two positions of a random walk.** Started at `a`, the walk with step law `μ` is at
`x` at time `1` and at `y` at time `2` with probability `μ {a⁻¹ * x} * μ {x⁻¹ * y}`: each step
multiplies the current position on the right. -/
theorem markovChainLaw_multiplicativeWalk_setOf_one_two_eq [MeasurableMul₂ G] (μ : Measure G)
    [IsProbabilityMeasure μ] (a x y : G) :
    markovChainLaw (Measure.dirac a) μ.multiplicativeWalk {ω | ω 1 = x ∧ ω 2 = y} =
      μ {a⁻¹ * x} * μ {x⁻¹ * y} := by
  have ht : Monotone ![1, 2] := by simp [Fin.monotone_iff_le_succ]
  simpa [Fin.forall_fin_two, dirac_bind (Kernel.measurable _), multiplicativeWalk_apply_singleton,
    -multiplicativeWalk_apply] using
    markovChainLaw_setOf_forall_apply_eq (Measure.dirac a) μ.multiplicativeWalk 1 ht ![x, y]

/-- **The first two products in the opposite order.** For independent steps `g₀, g₁, …` with law
`μ`, the product `g_{n-1} * ⋯ * g₀` is `x` for `n = 1` and `y` for `n = 2` with probability
`μ {x} * μ {y * x⁻¹}`: the second step multiplies `x` on the left. -/
@[to_additive infinitePi_setOf_sum_reverse_one_two_eq
  /-- For independent steps `g₀, g₁, …` with law `μ`, the sum `g_{n-1} + ⋯ + g₀` is `x` for `n = 1`
  and `y` for `n = 2` with probability `μ {x} * μ {y + -x}`: the second step is added to `x` on the
  left. -/]
theorem infinitePi_setOf_prod_reverse_one_two_eq (μ : Measure G) [IsProbabilityMeasure μ]
    (x y : G) :
    infinitePi (fun _ : ℕ => μ) {u | (List.ofFn fun i : Fin 1 => u i).reverse.prod = x ∧
      (List.ofFn fun i : Fin 2 => u i).reverse.prod = y} = μ {x} * μ {y * x⁻¹} := by
  have h := TauCeti.MeasureTheory.infinitePi_setOf_forall_fin_eq (fun _ : ℕ => μ) ![x, y * x⁻¹]
  simp only [Fin.forall_fin_two, Fin.prod_univ_two] at h
  refine .trans (congrArg _ ?_) h
  ext u
  simp +contextual [List.ofFn_succ, eq_mul_inv_iff_mul_eq]

end Group

/-- Started at `a`, the additive walk is at time `n` distributed as the `n`-th convolution power of
the increment law, translated by `a`. This is the additive form of
`markovChainLaw_multiplicativeWalk_map_eval`. -/
theorem markovChainLaw_additiveWalk_map_eval {α : Type*} [MeasurableSpace α] [AddMonoid α]
    [MeasurableAdd₂ α] (μ : Measure α) [IsProbabilityMeasure μ] (a : α) (n : ℕ) :
    (markovChainLaw (Measure.dirac a) μ.additiveWalk).map (fun u => u n) =
      (μ.convolutionPower n).map (a + ·) := by
  rw [markovChainLaw_map_eval, dirac_bind (Kernel.measurable _), additiveWalk_pow_apply]

/-- Started at `a`, the additive walk with step law `μ` is at `x` at time `1` and at `y` at time `2`
with probability `μ {-a + x} * μ {-x + y}`: each step is added to the current position on the right.
This is the additive form of `markovChainLaw_multiplicativeWalk_setOf_one_two_eq`. -/
theorem markovChainLaw_additiveWalk_setOf_one_two_eq {G : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableSingletonClass G] [MeasurableAdd₂ G] (μ : Measure G) [IsProbabilityMeasure μ]
    (a x y : G) :
    markovChainLaw (Measure.dirac a) μ.additiveWalk {ω | ω 1 = x ∧ ω 2 = y} =
      μ {-a + x} * μ {-x + y} := by
  have ht : Monotone ![1, 2] := by simp [Fin.monotone_iff_le_succ]
  simpa [Fin.forall_fin_two, dirac_bind (Kernel.measurable _),
    additiveWalk_apply_singleton_of_addGroup, -additiveWalk_apply] using
    markovChainLaw_setOf_forall_apply_eq (Measure.dirac a) μ.additiveWalk 1 ht ![x, y]

end MeasureTheory.Measure
