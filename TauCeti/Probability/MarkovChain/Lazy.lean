/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.MarkovChain.Period
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.TotalVariation
import TauCeti.Probability.Kernel.Composition.TotalVariation
import TauCeti.Topology.UnitInterval.Half

/-!
# Lazy Markov chains forget the parity of time

A Markov kernel `κ` is lazy when it holds every state with probability at least `1 / 2`,
`κ x {x} ≥ 1 / 2`. Exactly then `κ = (I + η) / 2` is the lazy version
`ProbabilityTheory.Kernel.lazyKernel η` of the Markov kernel `η = 2κ - I`
(`ProbabilityTheory.Kernel.exists_isMarkovKernel_eq_lazyKernel`). Expanding `((I + η) / 2)ⁿ`
binomially, `n` steps of the lazy chain from `x` are `K` steps of `η` from `x`, for `K` an
independent fair binomial variable with `n` trials
(`ProbabilityTheory.Kernel.lazyKernel_pow_apply`). Since a Markov kernel does not increase total
variation, the laws after `n` and `n + 1` steps are at most as far apart as `Bin(n, 1/2)` and
`Bin(n + 1, 1/2)`:

```text
‖κⁿ(x) - κⁿ⁺¹(x)‖ ≤ C(n, ⌊n/2⌋) / 2ⁿ → 0.
```

A family `Λ n` of functions, uniformly bounded (in `n` and `y`), is *space–time harmonic* when
`Λ n y = ∫ Λ (n + 1) dκ(y)` for all `n` and `y`. Iterating, `Λ n` and `Λ (n + 1)` integrate the
same function `Λ (n + 1 + m)` against `κᵐ⁺¹(y)` and `κᵐ(y)`, so for every chain whose consecutive
laws merge in total variation, in particular every lazy chain, a bounded space–time harmonic
family does not depend on the time `n`, and its common value is harmonic. A tail event `A` of
path space is the preimage of an event `A_n` under the `n`-fold shift for every `n`; applied to
`Λ n y = Pᵧ(A_n)`, this is what makes the tail events of a lazy chain invariant events up to null
sets.

Each state returns to itself in one step with positive probability, so a lazy chain is aperiodic.

## Main results

* `ProbabilityTheory.Kernel.isAperiodic_lazyKernel`: the lazy version of a kernel is aperiodic.
* `ProbabilityTheory.Kernel.lazyKernel_pow_apply`: `(lazyKernel η ^ n) x` is the mixture of the
  laws `(η ^ k) x` with fair binomial weights.
* `ProbabilityTheory.Kernel.tvDist_pow_apply_pow_succ_apply_le_of_lazy`: for a lazy Markov kernel,
  `tvDist ((κ ^ n) x) ((κ ^ (n + 1)) x) ≤ C(n, ⌊n/2⌋) / 2ⁿ`, and
  `ProbabilityTheory.Kernel.tendsto_tvDist_pow_apply_pow_succ_apply_of_lazy`: this tends to `0`.
* `ProbabilityTheory.Kernel.eq_of_tendsto_tvDist_of_eq_integral_succ`: a uniformly bounded
  space–time harmonic family of a chain whose consecutive laws merge does not depend on time, and
  `ProbabilityTheory.Kernel.eq_integral_of_tendsto_tvDist_of_eq_integral_succ`: its common value
  is harmonic;
  `ProbabilityTheory.Kernel.eq_of_lazy_of_eq_integral_succ` and
  `ProbabilityTheory.Kernel.eq_integral_of_lazy_of_eq_integral_succ` specialise this to lazy
  kernels, where the common value is harmonic.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.2, Lemma 14.16 and Proposition 14.17 with their proofs, pp. 479–480.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- The lazy version of a kernel is aperiodic: it holds every state with probability at least
`1 / 2`. -/
theorem isAperiodic_lazyKernel (κ : Kernel α α) : κ.lazyKernel.IsAperiodic :=
  isAperiodic_iff.2 fun _ => period_eq_one_of_pos_apply <|
    (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top).trans_le (inv_two_le_lazyKernel_apply_of_mem κ rfl)

/-- **Binomial expansion of a lazy kernel.** `n` steps of the lazy version of `η` from `x` are
`K` steps of `η` from `x`, where `K` is a fair binomial variable with `n` trials:
`(lazyKernel η ^ n) x = ∑ₖ C(n, k) 2⁻ⁿ (η ^ k) x`. -/
theorem lazyKernel_pow_apply (η : Kernel α α) (n : ℕ) (x : α) :
    (lazyKernel η ^ n) x = (binomial n unitInterval.half).bind fun k => (η ^ k) x := by
  induction n with
  | zero =>
    rw [binomial_zero, Measure.dirac_bind .of_discrete, pow_zero, pow_zero, one_apply]
  | succ n ih =>
    ext s hs
    -- One more lazy step either holds or moves by `η`, each with probability `1 / 2`.
    have hstep (k : ℕ) : ∫⁻ y, lazyKernel η y s ∂(η ^ k) x =
        2⁻¹ * ((η ^ k) x s + (η ^ (k + 1)) x s) := by
      simp only [lazyKernel_apply, smul_apply, add_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (measurable_one.indicator hs),
        lintegral_indicator_one hs, pow_succ_apply_eq_lintegral η k x hs]
    rw [pow_succ_apply_eq_lintegral _ n x hs, ih,
      Measure.lintegral_bind Measurable.of_discrete.aemeasurable
        ((lazyKernel η).measurable_coe hs).aemeasurable,
      Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
    simp only [hstep]
    -- Pascal's rule for the fair binomial law.
    rw [TauCeti.Probability.binomial_add_one, unitInterval.symm_half,
      unitInterval.toNNReal_half, lintegral_add_measure, lintegral_const_mul' _ _ (by simp),
      lintegral_add_left Measurable.of_discrete]
    simp only [ENNReal.smul_def, lintegral_smul_measure, ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_ofNat, smul_eq_mul]
    rw [MeasureTheory.lintegral_map Measurable.of_discrete (measurable_add_const 1)]
    ring

/-- **Consecutive steps of a lazy chain are close.** For a Markov kernel holding every state with
probability at least `1 / 2`, the laws after `n` and `n + 1` steps from `x` are at total variation
distance at most `C(n, ⌊n/2⌋) / 2ⁿ`, in Mathlib's normalization of `tvDist`. -/
theorem tvDist_pow_apply_pow_succ_apply_le_of_lazy {κ : Kernel α α} [IsMarkovKernel κ]
    (hκ : ∀ x, 2⁻¹ ≤ κ x {x}) (n : ℕ) (x : α) :
    tvDist ((κ ^ n) x) ((κ ^ (n + 1)) x) ≤ n.choose (n / 2) / 2 ^ n := by
  obtain ⟨η, _, rfl⟩ := exists_isMarkovKernel_eq_lazyKernel hκ
  let ξ : Kernel ℕ α := Kernel.ofFunOfCountable fun k => (η ^ k) x
  have : IsMarkovKernel ξ := ⟨fun k => inferInstanceAs (IsProbabilityMeasure ((η ^ k) x))⟩
  rw [lazyKernel_pow_apply, lazyKernel_pow_apply,
    ← TauCeti.Probability.tvDist_binomial_half_add_one]
  -- `ξ ∘ₘ μ` is `μ.bind ξ` by definition, and `ξ k = (η ^ k) x`: the binomial mixtures are the
  -- compositions of the two binomial laws with `ξ`.
  exact Measure.tvDist_comp_le ξ _ _

/-- **Lazy chains forget the parity of time.** For a Markov kernel holding every state with
probability at least `1 / 2`, the total variation distance between the laws after `n` and `n + 1`
steps from `x` tends to `0`. -/
theorem tendsto_tvDist_pow_apply_pow_succ_apply_of_lazy {κ : Kernel α α} [IsMarkovKernel κ]
    (hκ : ∀ x, 2⁻¹ ≤ κ x {x}) (x : α) :
    Tendsto (fun n => tvDist ((κ ^ n) x) ((κ ^ (n + 1)) x)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => tvDist_nonneg) (fun n => ?_)
    TauCeti.Probability.tendsto_tvDist_binomial_half_add_one
  rw [TauCeti.Probability.tvDist_binomial_half_add_one]
  exact tvDist_pow_apply_pow_succ_apply_le_of_lazy hκ n x

/-- **Bounded space–time harmonic families do not depend on time**, for a finite kernel whose laws
after `m` and `m + 1` steps merge in total variation from every start. If each `Λ n` is
measurable, `|Λ n y| ≤ C` for all `n` and `y`, and `Λ n y = ∫ Λ (n + 1) dκ(y)` for all `n` and
`y`, then `Λ n = Λ 0`. -/
theorem eq_of_tendsto_tvDist_of_eq_integral_succ {κ : Kernel α α} [IsFiniteKernel κ]
    (hκ : ∀ y, Tendsto (fun m => tvDist ((κ ^ m) y) ((κ ^ (m + 1)) y)) atTop (𝓝 0))
    {Λ : ℕ → α → ℝ} (hm : ∀ n, Measurable (Λ n)) {C : ℝ} (hC : ∀ n y, |Λ n y| ≤ C)
    (hΛ : ∀ n y, Λ n y = ∫ z, Λ (n + 1) z ∂κ y) (n : ℕ) : Λ n = Λ 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine ih ▸ funext fun y => (sub_eq_zero.1 (abs_nonpos_iff.1 ?_)).symm
    -- `Λ n y` and `Λ (n + 1) y` integrate `Λ (n + 1 + m)` against `κᵐ⁺¹(y)` and `κᵐ(y)`.
    have hbound (m : ℕ) : |Λ n y - Λ (n + 1) y| ≤ C * tvDist ((κ ^ m) y) ((κ ^ (m + 1)) y) := by
      have hint (k j : ℕ) : Integrable (Λ k) ((κ ^ j) y) :=
        .of_bound (hm k).aestronglyMeasurable C (.of_forall fun z => by simpa using hC k z)
      rw [eq_integral_pow_of_eq_integral_succ hΛ (hint (n + (m + 1)) (m + 1)),
        eq_integral_pow_of_eq_integral_succ hΛ (hint (n + 1 + m) m), ← add_assoc, add_right_comm,
        tvDist_comm, ← Real.norm_eq_abs]
      exact norm_integral_sub_integral_le_mul_tvDist (hm _).aestronglyMeasurable
        (hm _).aestronglyMeasurable (.of_forall fun z => hC _ z) (.of_forall fun z => hC _ z)
    exact ge_of_tendsto' (by simpa using (hκ y).const_mul C) hbound

/-- The common value of a bounded space–time harmonic family is harmonic, for a finite kernel
whose laws after `m` and `m + 1` steps merge in total variation from every start: if each `Λ n`
is measurable, `|Λ n y| ≤ C` for all `n` and `y`, and `Λ n y = ∫ Λ (n + 1) dκ(y)` for all `n`
and `y`, then `Λ 0 y = ∫ Λ 0 dκ(y)`. -/
theorem eq_integral_of_tendsto_tvDist_of_eq_integral_succ {κ : Kernel α α} [IsFiniteKernel κ]
    (hκ : ∀ y, Tendsto (fun m => tvDist ((κ ^ m) y) ((κ ^ (m + 1)) y)) atTop (𝓝 0))
    {Λ : ℕ → α → ℝ} (hm : ∀ n, Measurable (Λ n)) {C : ℝ} (hC : ∀ n y, |Λ n y| ≤ C)
    (hΛ : ∀ n y, Λ n y = ∫ z, Λ (n + 1) z ∂κ y) (y : α) : Λ 0 y = ∫ z, Λ 0 z ∂κ y := by
  rw [hΛ 0 y, eq_of_tendsto_tvDist_of_eq_integral_succ hκ hm hC hΛ 1]

/-- **Bounded space–time harmonic families of a lazy chain do not depend on time.** For a Markov
kernel holding every state with probability at least `1 / 2`, if each `Λ n` is measurable,
`|Λ n y| ≤ C` for all `n` and `y`, and `Λ n y = ∫ Λ (n + 1) dκ(y)` for all `n` and `y`, then
`Λ n = Λ 0`. -/
theorem eq_of_lazy_of_eq_integral_succ {κ : Kernel α α} [IsMarkovKernel κ]
    (hκ : ∀ x, 2⁻¹ ≤ κ x {x}) {Λ : ℕ → α → ℝ} (hm : ∀ n, Measurable (Λ n)) {C : ℝ}
    (hC : ∀ n y, |Λ n y| ≤ C) (hΛ : ∀ n y, Λ n y = ∫ z, Λ (n + 1) z ∂κ y) (n : ℕ) :
    Λ n = Λ 0 :=
  eq_of_tendsto_tvDist_of_eq_integral_succ (tendsto_tvDist_pow_apply_pow_succ_apply_of_lazy hκ)
    hm hC hΛ n

/-- The common value of a bounded space–time harmonic family of a lazy chain is harmonic: for a
Markov kernel holding every state with probability at least `1 / 2`, if each `Λ n` is measurable,
`|Λ n y| ≤ C` for all `n` and `y`, and `Λ n y = ∫ Λ (n + 1) dκ(y)` for all `n` and `y`, then
`Λ 0 y = ∫ Λ 0 dκ(y)`. -/
theorem eq_integral_of_lazy_of_eq_integral_succ {κ : Kernel α α} [IsMarkovKernel κ]
    (hκ : ∀ x, 2⁻¹ ≤ κ x {x}) {Λ : ℕ → α → ℝ} (hm : ∀ n, Measurable (Λ n)) {C : ℝ}
    (hC : ∀ n y, |Λ n y| ≤ C) (hΛ : ∀ n y, Λ n y = ∫ z, Λ (n + 1) z ∂κ y) (y : α) :
    Λ 0 y = ∫ z, Λ 0 z ∂κ y :=
  eq_integral_of_tendsto_tvDist_of_eq_integral_succ
    (tendsto_tvDist_pow_apply_pow_succ_apply_of_lazy hκ) hm hC hΛ y

end ProbabilityTheory.Kernel
