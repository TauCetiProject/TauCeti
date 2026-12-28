/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.InformationTheory.PartitionEntropy
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.InformationTheory.PartitionEntropy.Conditional
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.InformationTheory.PartitionEntropy.Mixture
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Entropy of convolution powers

On a countable discrete monoid, write `H(μ) = TauCeti.countablePartitionEntropy μ id`
for the Shannon entropy of a probability measure in natural units, with `H(0) = 0`.

* `MeasureTheory.Measure.countablePartitionEntropy_mconv_le_add` gives
  `H(μ ∗ₘ ν) ≤ H(μ) + H(ν)` for two such measures, each a probability measure or zero.
* `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_add_le` gives
  subadditivity along convolution powers of a probability measure or the zero measure.
  For a probability measure this says that the entropy of the position of a random walk
  started at the identity is subadditive in time, even when the step entropy is infinite.
* `MeasureTheory.Measure.countablePartitionEntropy_multiplicativeWalk_apply`: on a left-cancellative
  monoid, one step of a random walk has the entropy of the step law from every state.
* `MeasureTheory.Measure.countablePartitionEntropy_le_countablePartitionEntropy_mconv_left`
  gives `H(ν) ≤ H(μ ∗ₘ ν)` on a left-cancellative monoid, for a probability measure `μ` and
  a probability measure or zero `ν`: `μ ∗ₘ ν` is the mixture over `g ∼ μ` of the left
  translates of `ν`, each of entropy `H(ν)`, and entropy is concave.
* `MeasureTheory.Measure.monotone_countablePartitionEntropy_mconvolutionPower` deduces that
  the entropies of the convolution powers of a probability measure or the zero measure are
  nondecreasing.
* `MeasureTheory.Measure.countablePartitionEntropy_mconv_add_conditionalPartitionEntropy` is
  the chain-rule identity `H(ρ ∗ₘ σ) + H(X | XY) = H(ρ) + H(σ)` for independent `X ∼ ρ`,
  `Y ∼ σ` on a left-cancellative monoid: the pair `(X, XY)` determines `(X, Y)`.
* `MeasureTheory.Measure.countablePartitionEntropy_mconv_mconv_add_le_add` is the
  Kaimanovich–Vershik inequality `H(α ∗ₘ β ∗ₘ γ) + H(β) ≤ H(α ∗ₘ β) + H(β ∗ₘ γ)` for a
  probability measure `α` and probability or zero measures `β`, `γ` on a left-cancellative
  monoid, and
  `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_add_add_le_add` its form
  `H(μ^{*(l+m+n)}) + H(μ^{*m}) ≤ H(μ^{*(l+m)}) + H(μ^{*(m+n)})` for convolution powers.
* `MeasureTheory.Measure.antitone_countablePartitionEntropy_mconvolutionPower_succ_sub`: the case
  `l = n = 1` says that `n ↦ H(μ^{*n})` is concave, so the increments
  `H(μ^{*(n+1)}) - H(μ^{*n})` are nonincreasing.
* `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_ne_top`: if `H(μ) < ∞`, every
  convolution power has finite entropy.
* `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_uniformOn_univ` computes
  `H(μ^{*n}) = log |G|` for `n ≥ 1` when `μ` is the uniform law on a finite group `G`, which is
  its own convolution power at every positive time.

These bounds also hold for additive convolution on countable discrete additive monoids, and the
uniform-law formula for additive convolution on finite additive groups.
For walks on groups, subadditivity and monotonicity underlie the limit formula for Avez
entropy, the second one taking care of steps of infinite entropy, and, when `H(μ) < ∞`, concavity
shows that the entropy increments of the walk converge to the Avez entropy.

The Kaimanovich–Vershik inequality is proved with conditional entropies, without cancelling
`H(α)`, which may be infinite: for independent `A`, `B`, `C`, left cancellation gives
`H(ABC) + H(AB | ABC) = H(AB) + H(C)` and `H(BC) + H(B | BC) = H(B) + H(C)`, and
`H(B | BC) = H(AB | A, ABC) ≤ H(AB | ABC)`.
Earlier formalizations of the inequality for finitely supported laws on additive groups are
`entropyRV_add_add_sub_le` in google-deepmind/formal-papers-2024 (`arxiv/2404.02244`) and
`finiteEntropy_convolution_increment_le` in the ExactOverlaps development vendored in
sascha2718/lean-fractal-geometry; neither is used here.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, §14.1, p. 473,
  the paragraph before (14.3) (subadditivity and monotonicity).
* A. Avez, *Entropie des groupes de type fini*, C. R. Acad. Sci. Paris Sér. A 275 (1972),
  1363–1366, cited through Lyons and Peres.
* V. A. Kaimanovich and A. M. Vershik, Random walks on discrete groups: boundary and entropy,
  *Ann. Probab.* 11 (1983), 457–490 (concavity of `n ↦ H(μ^{*n})`).
-/

public section

open TauCeti ProbabilityTheory
open scoped MeasureTheory

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M] [MeasurableSpace M] [Countable M] [MeasurableSingletonClass M]

/-- The entropy of a convolution is the entropy of the product label `p.1 * p.2` under the product
measure. -/
@[to_additive]
private theorem countablePartitionEntropy_mconv_eq (μ ν : Measure M) :
    countablePartitionEntropy (μ ∗ₘ ν) id =
      countablePartitionEntropy (μ.prod ν) (fun p ↦ p.1 * p.2) := by
  rw [mconv, ← countablePartitionEntropy_comp_of_measurePreserving
    (measurable_mul.measurePreserving (μ.prod ν)) measurable_id, Function.id_comp]

/-- On a countable discrete monoid, the entropy of a convolution is at most the sum of the
entropies of the two factors when each is a probability measure or the zero measure. -/
@[to_additive
  /-- On a countable discrete additive monoid, the entropy of a convolution is at most the sum
  of the entropies of the two factors when each is a probability measure or the zero measure. -/]
theorem countablePartitionEntropy_mconv_le_add (μ ν : Measure M)
    [IsZeroOrProbabilityMeasure μ] [IsZeroOrProbabilityMeasure ν] :
    countablePartitionEntropy (μ ∗ₘ ν) id ≤
      countablePartitionEntropy μ id + countablePartitionEntropy ν id := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · simp
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure ν
  · simp
  calc
    _ = countablePartitionEntropy (μ.prod ν) (fun p ↦ p.1 * p.2) :=
      countablePartitionEntropy_mconv_eq μ ν
    _ ≤ countablePartitionEntropy (μ.prod ν) id := by
      simpa only [Function.comp_id] using
        countablePartitionEntropy_comp_le (μ := μ.prod ν) id (fun p ↦ p.1 * p.2)
    _ = _ := countablePartitionEntropy_prod_id

/-- On a countable discrete monoid, the entropies of the convolution powers of a probability
measure or the zero measure are subadditive, including at time zero. -/
@[to_additive countablePartitionEntropy_convolutionPower_add_le
  /-- On a countable discrete additive monoid, the entropies of the convolution powers of a
  probability measure or the zero measure are subadditive, including at time zero. -/]
theorem countablePartitionEntropy_mconvolutionPower_add_le (μ : Measure M)
    [IsZeroOrProbabilityMeasure μ] (m n : ℕ) :
    countablePartitionEntropy (μ.mconvolutionPower (m + n)) id ≤
      countablePartitionEntropy (μ.mconvolutionPower m) id +
        countablePartitionEntropy (μ.mconvolutionPower n) id := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · cases m + n <;> simp
  rw [mconvolutionPower_add]
  exact countablePartitionEntropy_mconv_le_add _ _

/-- On a countable discrete left-cancellative monoid, one step of a random walk has the entropy of
the step law from every state, since left multiplication is injective. -/
@[to_additive countablePartitionEntropy_additiveWalk_apply
  /-- On a countable discrete left-cancellative additive monoid, one step of a random walk has the
  entropy of the step law from every state, since addition on the left is injective. -/]
theorem countablePartitionEntropy_multiplicativeWalk_apply [IsLeftCancelMul M] (μ : Measure M)
    [SFinite μ] (g : M) :
    countablePartitionEntropy (multiplicativeWalk μ g) id = countablePartitionEntropy μ id := by
  rw [multiplicativeWalk_apply, ← countablePartitionEntropy_comp_of_measurePreserving
    ((measurable_const_mul g).measurePreserving μ) measurable_id]
  exact countablePartitionEntropy_comp_of_injective id (mul_right_injective g)

/-- On a countable discrete left-cancellative monoid, convolving on the left with a probability
measure does not decrease entropy: `H(ν) ≤ H(μ ∗ₘ ν)` when `ν` is a probability measure or the
zero measure. -/
@[to_additive
  /-- On a countable discrete left-cancellative additive monoid, convolving on the left with a
  probability measure does not decrease entropy: `H(ν) ≤ H(μ ∗ ν)` when `ν` is a probability
  measure or the zero measure. -/]
theorem countablePartitionEntropy_le_countablePartitionEntropy_mconv_left [IsLeftCancelMul M]
    (μ ν : Measure M) [IsProbabilityMeasure μ] [IsZeroOrProbabilityMeasure ν] :
    countablePartitionEntropy ν id ≤ countablePartitionEntropy (μ ∗ₘ ν) id := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure ν
  · simp
  -- `μ ∗ₘ ν` is the mixture over `g ∼ μ` of the left translates `ν.map (g * ·)` of `ν`, which
  -- all have the entropy of `ν`.
  calc
    _ = ∫⁻ g, countablePartitionEntropy (multiplicativeWalk ν g) id ∂μ := by
      simp only [countablePartitionEntropy_multiplicativeWalk_apply, lintegral_const, measure_univ,
        mul_one]
    _ ≤ countablePartitionEntropy (multiplicativeWalk ν ∘ₘ μ) id :=
      lintegral_countablePartitionEntropy_le_countablePartitionEntropy_comp μ _ measurable_id
    _ = _ := by rw [bind_multiplicativeWalk]

/-- On a countable discrete left-cancellative monoid, the entropies of the convolution powers of
a probability measure or the zero measure are nondecreasing, even when they are infinite. -/
@[to_additive monotone_countablePartitionEntropy_convolutionPower
  /-- On a countable discrete left-cancellative additive monoid, the entropies of the
  convolution powers of a probability measure or the zero measure are nondecreasing, even when
  they are infinite. -/]
theorem monotone_countablePartitionEntropy_mconvolutionPower [IsLeftCancelMul M] (μ : Measure M)
    [IsZeroOrProbabilityMeasure μ] :
    Monotone fun n ↦ countablePartitionEntropy (μ.mconvolutionPower n) id := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · refine monotone_nat_of_le_succ fun n ↦ ?_
    cases n <;> simp
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [mconvolutionPower_succ']
  exact countablePartitionEntropy_le_countablePartitionEntropy_mconv_left _ _

/-- On a left-cancellative monoid, the entropy of a convolution of two probability measures plus
the conditional entropy of the first factor given the product is the sum of their entropies:
`H(ρ ∗ₘ σ) + H(X | XY) = H(ρ) + H(σ)` for independent `X ∼ ρ`, `Y ∼ σ`. -/
@[to_additive
  /-- On a left-cancellative additive monoid, the entropy of a convolution of two probability
  measures plus the conditional entropy of the first summand given the sum is the sum of their
  entropies: `H(ρ ∗ σ) + H(X | X + Y) = H(ρ) + H(σ)` for independent `X ∼ ρ`, `Y ∼ σ`. -/]
theorem countablePartitionEntropy_mconv_add_conditionalPartitionEntropy
    [IsLeftCancelMul M] (ρ σ : Measure M) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
    countablePartitionEntropy (ρ ∗ₘ σ) id +
        conditionalPartitionEntropy (ρ.prod σ) Prod.fst (fun p ↦ p.1 * p.2) =
      countablePartitionEntropy ρ id + countablePartitionEntropy σ id := by
  -- The pair `(X, XY)` determines `(X, Y)` by left cancellation.
  rw [countablePartitionEntropy_mconv_eq, ← countablePartitionEntropy_pair_eq_add measurable_fst,
    ← countablePartitionEntropy_prod_id]
  refine countablePartitionEntropy_comp_of_injective (e := fun p : M × M ↦ (p.1, p.1 * p.2)) id ?_
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [mul_left_cancel h]

/-- On a left-cancellative monoid, `H(B | BC) ≤ H(AB | ABC)` for independent `A ∼ α`, `B ∼ β`,
`C ∼ γ`: conditioning `AB` given `ABC` also on `A` gives `H(B | BC)`, and conditioning on more
does not increase entropy. -/
@[to_additive]
private theorem conditionalPartitionEntropy_prod_le_mconv_prod [IsLeftCancelMul M]
    (α β γ : Measure M) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure γ] :
    conditionalPartitionEntropy (β.prod γ) Prod.fst (fun p ↦ p.1 * p.2) ≤
      conditionalPartitionEntropy ((α ∗ₘ β).prod γ) Prod.fst (fun p ↦ p.1 * p.2) := by
  -- Realize `(α ∗ₘ β) × γ` as the law of `(AB, C)` under `Q = α × (β × γ)`.
  set Q := α.prod (β.prod γ)
  set K := conditionalPartitionEntropy (β.prod γ) Prod.fst (fun p ↦ p.1 * p.2)
  let T : M × (M × M) → M × M := fun x ↦ (x.1 * x.2.1, x.2.2)
  have hT : MeasurePreserving T Q ((α ∗ₘ β).prod γ) := by
    refine ((measurable_mul.measurePreserving (α.prod β)).prod (MeasurePreserving.id γ)).comp
      (measurePreserving_prodAssoc α β γ).symm
  have hu : Measurable (Prod.fst ∘ T) := measurable_of_countable _
  have hv : Measurable ((fun p : M × M ↦ p.1 * p.2) ∘ T) := measurable_of_countable _
  rw [← conditionalPartitionEntropy_comp_of_measurePreserving hT measurable_fst measurable_mul]
  refine le_trans ?_ (conditionalPartitionEntropy_le_comp _ (measurable_fst.prodMk hv) Prod.snd)
  -- Given `A = a`, the pair `(AB, ABC)` is `(aB, aBC)`, which has the conditional entropy `K`.
  have hatom (a : M) : Q (Prod.fst ⁻¹' {a}) * K =
      Q (Prod.fst ⁻¹' {a}) * conditionalPartitionEntropy Q[|Prod.fst ⁻¹' {a}] (Prod.fst ∘ T)
        ((fun p : M × M ↦ p.1 * p.2) ∘ T) := by
    rcases eq_or_ne (α {a}) 0 with h0 | h0
    · simp [Q, ← Set.prod_univ, prod_prod, h0]
    have hcond : Q[|Prod.fst ⁻¹' {a}] = (β.prod γ).map (Prod.mk a) := by
      rw [ProbabilityTheory.cond, ← Set.prod_univ, ← restrict_prod_eq_prod_univ,
        restrict_singleton, prod_smul_left, prod_prod, measure_univ, mul_one, smul_smul,
        ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_smul, dirac_prod]
    rw [hcond, ← conditionalPartitionEntropy_comp_of_measurePreserving
      (measurable_prodMk_left.measurePreserving (β.prod γ)) hu hv]
    -- `T (a, p) = (a * p.1, p.2)` by definition of the local `T`.
    have h1 : Prod.fst ∘ T ∘ Prod.mk a = (a * ·) ∘ (Prod.fst : M × M → M) := rfl
    have h2 : (fun p : M × M ↦ p.1 * p.2) ∘ T ∘ Prod.mk a =
        (a * ·) ∘ fun p : M × M ↦ p.1 * p.2 := by
      funext p
      exact mul_assoc a p.1 p.2
    -- Left multiplication by `a` is injective, so it changes no atom of either label.
    rw [Function.comp_assoc, Function.comp_assoc, h1, h2,
      conditionalPartitionEntropy_comp_right_of_injective _ _ (mul_right_injective a)]
    simp only [K, conditionalPartitionEntropy_eq_tsum_cond _ measurable_mul,
      countablePartitionEntropy_comp_of_injective _ (mul_right_injective a)]
  rw [conditionalPartitionEntropy_pair_eq_tsum_cond _ measurable_fst hv, ← tsum_congr hatom,
    ENNReal.tsum_mul_right, tsum_measure_preimage_singleton_eq_measure_univ measurable_fst,
    measure_univ, one_mul]

/-- **The Kaimanovich–Vershik inequality.** On a countable discrete left-cancellative monoid, the
entropies of convolutions of a probability measure `α` and two measures `β`, `γ`, each a
probability measure or the zero measure, satisfy
`H(α ∗ₘ β ∗ₘ γ) + H(β) ≤ H(α ∗ₘ β) + H(β ∗ₘ γ)`, with values in `[0, ∞]`. For random variables
this is `H(ABC) + H(B) ≤ H(AB) + H(BC)` for independent `A`, `B`, `C`. -/
@[to_additive
  /-- **The Kaimanovich–Vershik inequality.** On a countable discrete left-cancellative additive
  monoid, the entropies of convolutions of a probability measure `α` and two measures `β`, `γ`,
  each a probability measure or the zero measure, satisfy
  `H(α ∗ β ∗ γ) + H(β) ≤ H(α ∗ β) + H(β ∗ γ)`, with values in `[0, ∞]`. -/]
theorem countablePartitionEntropy_mconv_mconv_add_le_add [IsLeftCancelMul M] (α β γ : Measure M)
    [IsProbabilityMeasure α] [IsZeroOrProbabilityMeasure β] [IsZeroOrProbabilityMeasure γ] :
    countablePartitionEntropy (α ∗ₘ β ∗ₘ γ) id + countablePartitionEntropy β id ≤
      countablePartitionEntropy (α ∗ₘ β) id + countablePartitionEntropy (β ∗ₘ γ) id := by
  -- If `β = 0` both sides vanish; if `γ = 0` this is `H(β) ≤ H(α ∗ₘ β)`.
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure β
  · simp
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure γ
  · simpa using countablePartitionEntropy_le_countablePartitionEntropy_mconv_left α β
  -- An infinite entropy of `β` or of `γ` makes the right side infinite.
  by_cases hβ : countablePartitionEntropy β id = ⊤
  · have := countablePartitionEntropy_le_countablePartitionEntropy_mconv_left α β
    simp [top_le_iff.1 (hβ ▸ this)]
  by_cases hγ : countablePartitionEntropy γ id = ⊤
  · have := countablePartitionEntropy_le_countablePartitionEntropy_mconv_left β γ
    simp [top_le_iff.1 (hγ ▸ this)]
  -- Write `K = H(B | BC)`, so that `H(BC) + K = H(B) + H(C)`, and similarly
  -- `H(ABC) + H(AB | ABC) = H(AB) + H(C)` with `K ≤ H(AB | ABC)`. Then cancel `H(C) + K < ∞`.
  have h₁ := countablePartitionEntropy_mconv_add_conditionalPartitionEntropy (α ∗ₘ β) γ
  rw [mconv_assoc] at h₁
  have h₂ := countablePartitionEntropy_mconv_add_conditionalPartitionEntropy β γ
  have hK := conditionalPartitionEntropy_prod_le_mconv_prod α β γ
  set K := conditionalPartitionEntropy (β.prod γ) Prod.fst (fun p ↦ p.1 * p.2)
  set K' := conditionalPartitionEntropy ((α ∗ₘ β).prod γ) Prod.fst (fun p ↦ p.1 * p.2)
  have hKtop : countablePartitionEntropy γ id + K ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨hγ, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hβ, hγ⟩) ?_⟩
    rw [← h₂]
    exact le_add_self
  rw [← ENNReal.add_le_add_iff_right hKtop]
  calc _ = countablePartitionEntropy (α ∗ₘ β ∗ₘ γ) id + K +
        (countablePartitionEntropy β id + countablePartitionEntropy γ id) := by ring
    _ ≤ countablePartitionEntropy (α ∗ₘ β ∗ₘ γ) id + K' +
        (countablePartitionEntropy β id + countablePartitionEntropy γ id) := by gcongr
    _ = countablePartitionEntropy (α ∗ₘ β) id + countablePartitionEntropy γ id +
        (countablePartitionEntropy (β ∗ₘ γ) id + K) := by rw [h₁, h₂]
    _ = _ := by ring

/-- On a countable discrete monoid, the convolution powers of a probability measure (or the zero
measure) of finite entropy have finite entropy. -/
@[to_additive countablePartitionEntropy_convolutionPower_ne_top
  /-- On a countable discrete additive monoid, the convolution powers of a probability measure (or
  the zero measure) of finite entropy have finite entropy. -/]
theorem countablePartitionEntropy_mconvolutionPower_ne_top (μ : Measure M)
    [IsZeroOrProbabilityMeasure μ] (hμ : countablePartitionEntropy μ id ≠ ⊤) (n : ℕ) :
    countablePartitionEntropy (μ.mconvolutionPower n) id ≠ ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ne_top_of_le_ne_top ?_ (countablePartitionEntropy_mconvolutionPower_add_le μ n 1)
    rw [mconvolutionPower_one]
    exact ENNReal.add_ne_top.2 ⟨ih, hμ⟩

/-- **The Kaimanovich–Vershik inequality for convolution powers.** On a countable discrete
left-cancellative monoid, the entropies of the convolution powers of a probability measure (or the
zero measure) satisfy `H(μ^{*(l+m+n)}) + H(μ^{*m}) ≤ H(μ^{*(l+m)}) + H(μ^{*(m+n)})`. -/
@[to_additive countablePartitionEntropy_convolutionPower_add_add_le_add
  /-- **The Kaimanovich–Vershik inequality for convolution powers.** On a countable discrete
  left-cancellative additive monoid, the entropies of the convolution powers of a probability
  measure (or the zero measure) satisfy
  `H(μ^{*(l+m+n)}) + H(μ^{*m}) ≤ H(μ^{*(l+m)}) + H(μ^{*(m+n)})`. -/]
theorem countablePartitionEntropy_mconvolutionPower_add_add_le_add [IsLeftCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] (l m n : ℕ) :
    countablePartitionEntropy (μ.mconvolutionPower (l + m + n)) id +
        countablePartitionEntropy (μ.mconvolutionPower m) id ≤
      countablePartitionEntropy (μ.mconvolutionPower (l + m)) id +
        countablePartitionEntropy (μ.mconvolutionPower (m + n)) id := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · have h0 (k : ℕ) : countablePartitionEntropy ((0 : Measure M).mconvolutionPower k) id = 0 := by
      cases k <;> simp
    simp [h0]
  rw [mconvolutionPower_add μ (l + m), mconvolutionPower_add μ l, mconvolutionPower_add μ m,
    mconv_assoc]
  exact countablePartitionEntropy_mconv_mconv_add_le_add _ _ _

/-- On a countable discrete left-cancellative monoid, the entropy increments
`H(μ^{*(n+1)}) - H(μ^{*n})` of the convolution powers of a probability measure (or the zero
measure) are nonincreasing in `n`: `n ↦ H(μ^{*n})` is concave. When `H(μ) = ∞` the increments are
`∞` at `n = 0` and `0` afterwards. -/
@[to_additive antitone_countablePartitionEntropy_convolutionPower_succ_sub
  /-- On a countable discrete left-cancellative additive monoid, the entropy increments
  `H(μ^{*(n+1)}) - H(μ^{*n})` of the convolution powers of a probability measure (or the zero
  measure) are nonincreasing in `n`: `n ↦ H(μ^{*n})` is concave. -/]
theorem antitone_countablePartitionEntropy_mconvolutionPower_succ_sub [IsLeftCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] :
    Antitone fun n : ℕ ↦ countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id := by
  have hmono := monotone_countablePartitionEntropy_mconvolutionPower μ
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hn : n ≤ n + 1 := Nat.le_add_right n 1
  have key : countablePartitionEntropy (μ.mconvolutionPower (n + 1 + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id ≤
    countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id := by
    by_cases h0 : countablePartitionEntropy (μ.mconvolutionPower n) id = ⊤
    · have h1 : countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id = ⊤ :=
        top_le_iff.1 (h0 ▸ hmono hn)
      rw [h1, ENNReal.sub_top]
      exact zero_le
    -- The Kaimanovich–Vershik inequality `H(μ^{*(n+2)}) + H(μ^{*n}) ≤ 2 H(μ^{*(n+1)})`.
    have hkv := countablePartitionEntropy_mconvolutionPower_add_add_le_add μ 1 n 1
    rw [show 1 + n + 1 = n + 1 + 1 by omega, add_comm 1 n] at hkv
    rw [tsub_le_iff_right, ← ENNReal.add_le_add_iff_right h0]
    refine hkv.trans_eq ?_
    rw [add_right_comm, tsub_add_cancel_of_le (hmono hn)]
  exact key

/-- On a finite group, the walk with uniform steps has the uniform law at every positive time, so
its entropy at time `n ≥ 1` is `log |G|`. -/
@[to_additive countablePartitionEntropy_convolutionPower_uniformOn_univ
  /-- On a finite additive group, the walk with uniform steps has the uniform law at every positive
  time, so its entropy at time `n ≥ 1` is `log |G|`. -/]
theorem countablePartitionEntropy_mconvolutionPower_uniformOn_univ {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype G] {n : ℕ} (hn : n ≠ 0) :
    countablePartitionEntropy ((uniformOn (Set.univ : Set G)).mconvolutionPower n) id =
      ENNReal.ofReal (Real.log (Fintype.card G)) := by
  rw [mconvolutionPower_eq_self_of_isMulLeftInvariant _ hn,
    countablePartitionEntropy_uniformOn_univ_id]

end MeasureTheory.Measure
