/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.InformationTheory.PartitionEntropy
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.InformationTheory.PartitionEntropy.Conditional
import TauCeti.InformationTheory.PartitionEntropy.Mixture
import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.Probability.MarkovChain.RandomWalk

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
* `MeasureTheory.Measure.countablePartitionEntropy_le_countablePartitionEntropy_mconv_left`
  gives `H(ν) ≤ H(μ ∗ₘ ν)` on a left-cancellative monoid, for a probability measure `μ` and
  a probability measure or zero `ν`: `μ ∗ₘ ν` is the mixture over `g ∼ μ` of the left
  translates of `ν`, each of entropy `H(ν)`, and entropy is concave.
* `MeasureTheory.Measure.monotone_countablePartitionEntropy_mconvolutionPower` deduces that
  the entropies of the convolution powers of a probability measure or the zero measure are
  nondecreasing.
* `MeasureTheory.Measure.countablePartitionEntropy_le_countablePartitionEntropy_mconv_right`
  gives `H(μ) ≤ H(μ ∗ₘ ν)` on a right-cancellative monoid, for a probability measure `ν`.
* `MeasureTheory.Measure.countablePartitionEntropy_mconv_mconv_add_le_add` is the
  Kaimanovich–Vershik inequality `H(α ∗ₘ β ∗ₘ γ) + H(β) ≤ H(α ∗ₘ β) + H(β ∗ₘ γ)` for probability
  measures on a cancellative monoid, and
  `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_add_add_le_add` its form
  `H(μ^{*(l+m+n)}) + H(μ^{*m}) ≤ H(μ^{*(l+m)}) + H(μ^{*(m+n)})` for convolution powers. With
  `l = n = 1` it says that `n ↦ H(μ^{*n})` is concave.
* `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_ne_top`: if `H(μ) < ∞`, every
  convolution power has finite entropy.

These bounds also hold for additive convolution on countable discrete additive monoids.
For walks on groups, subadditivity and monotonicity underlie the limit formula for Avez
entropy, the second one taking care of steps of infinite entropy, and concavity shows that the
entropy increments of the walk converge to the Avez entropy.

The Kaimanovich–Vershik inequality is proved from the general bound
`TauCeti.countablePartitionEntropy_pair_add_le_add_of_comp_eq`: for independent `A`, `B`, `C`,
the labels `(A, BC)` and `(AB, C)` both determine `ABC`, and together they determine `(A, B, C)`.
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
    _ = countablePartitionEntropy (μ.prod ν) (fun p ↦ p.1 * p.2) := by
      rw [mconv, ← countablePartitionEntropy_comp_of_measurePreserving
        (measurable_mul.measurePreserving (μ.prod ν)) measurable_id, Function.id_comp]
    _ ≤ countablePartitionEntropy (μ.prod ν) id := by
      simpa only [Function.comp_id] using
        countablePartitionEntropy_comp_le (μ := μ.prod ν) id (fun p ↦ p.1 * p.2)
    _ = _ := by
      simpa only [id_eq, Prod.id_prod] using
        countablePartitionEntropy_prod (μ := μ) (ν := ν) measurable_id measurable_id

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
  -- all have the entropy of `ν` since left multiplication is injective.
  have htr (g : M) :
      countablePartitionEntropy (multiplicativeWalk ν g) id = countablePartitionEntropy ν id := by
    rw [multiplicativeWalk_apply, ← countablePartitionEntropy_comp_of_measurePreserving
      ((measurable_const_mul g).measurePreserving ν) measurable_id]
    exact countablePartitionEntropy_comp_of_injective id (mul_right_injective g)
  calc
    _ = ∫⁻ g, countablePartitionEntropy (multiplicativeWalk ν g) id ∂μ := by
      simp only [htr, lintegral_const, measure_univ, mul_one]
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

/-- On a countable discrete right-cancellative monoid, convolving on the right with a probability
measure does not decrease entropy: `H(μ) ≤ H(μ ∗ₘ ν)` when `μ` is a probability measure or the
zero measure. -/
@[to_additive
  /-- On a countable discrete right-cancellative additive monoid, convolving on the right with a
  probability measure does not decrease entropy: `H(μ) ≤ H(μ ∗ ν)` when `μ` is a probability
  measure or the zero measure. -/]
theorem countablePartitionEntropy_le_countablePartitionEntropy_mconv_right [IsRightCancelMul M]
    (μ ν : Measure M) [IsZeroOrProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    countablePartitionEntropy μ id ≤ countablePartitionEntropy (μ ∗ₘ ν) id := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · simp
  -- `μ ∗ₘ ν` is the mixture over `h ∼ ν` of the right translates `μ.map (· * h)` of `μ`, which
  -- all have the entropy of `μ` since right multiplication is injective.
  let κ : ProbabilityTheory.Kernel M M := .ofFunOfCountable fun h ↦ μ.map (· * h)
  -- `κ` is a local abbreviation, so its values unfold by `rfl`.
  have hκ (h : M) : κ h = μ.map (· * h) := rfl
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun h ↦ by
    rw [hκ]
    exact (isProbabilityMeasure_map_iff (measurable_mul_const h).aemeasurable).2 inferInstance⟩
  have htr (h : M) : countablePartitionEntropy (κ h) id = countablePartitionEntropy μ id := by
    rw [hκ, ← countablePartitionEntropy_comp_of_measurePreserving
      ((measurable_mul_const h).measurePreserving μ) measurable_id]
    exact countablePartitionEntropy_comp_of_injective id (mul_left_injective h)
  calc
    _ = ∫⁻ h, countablePartitionEntropy (κ h) id ∂ν := by
      simp only [htr, lintegral_const, measure_univ, mul_one]
    _ ≤ countablePartitionEntropy (κ ∘ₘ ν) id :=
      lintegral_countablePartitionEntropy_le_countablePartitionEntropy_comp ν κ measurable_id
    _ = _ := by
      have hbind := bind_map_mul_const_eq_mconv ν μ measurable_id
      simp only [id_eq, map_id] at hbind
      rw [show ⇑κ = fun h ↦ μ.map (· * h) from funext hκ, hbind]

/-- The entropy of the identity label under a product of probability measures on countable
discrete spaces is the sum of the entropies of the factors. -/
private theorem countablePartitionEntropy_prod_id {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [Countable A] [MeasurableSingletonClass A] [Countable B]
    [MeasurableSingletonClass B] (ρ : Measure A) (ρ' : Measure B) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ρ'] :
    countablePartitionEntropy (ρ.prod ρ') id =
      countablePartitionEntropy ρ id + countablePartitionEntropy ρ' id := by
  simpa only [id_eq, Prod.id_prod] using
    countablePartitionEntropy_prod (μ := ρ) (ν := ρ') measurable_id measurable_id

/-- The Kaimanovich–Vershik inequality before cancelling `H(α)` and `H(γ)`, on a left-cancellative
monoid: `H(α) + H(β) + H(γ) + H(α ∗ₘ β ∗ₘ γ) ≤ (H(α) + H(β ∗ₘ γ)) + (H(α ∗ₘ β) + H(γ))`. -/
@[to_additive]
private theorem add_countablePartitionEntropy_mconv_mconv_le [IsLeftCancelMul M]
    (α β γ : Measure M) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure γ] :
    countablePartitionEntropy α id + countablePartitionEntropy β id +
        countablePartitionEntropy γ id + countablePartitionEntropy (α ∗ₘ β ∗ₘ γ) id ≤
      countablePartitionEntropy α id + countablePartitionEntropy (β ∗ₘ γ) id +
        (countablePartitionEntropy (α ∗ₘ β) id + countablePartitionEntropy γ id) := by
  -- Under `P = (α × β) × γ`, the labels `S = (a, bc)` and `T = (ab, c)` both determine `abc`,
  -- and together they determine `(a, b, c)` by left cancellation.
  set P := (α.prod β).prod γ
  let S : (M × M) × M → M × M := fun x ↦ (x.1.1, x.1.2 * x.2)
  let T : (M × M) × M → M × M := fun x ↦ (x.1.1 * x.1.2, x.2)
  have hmul (ρ : Measure (M × M)) :
      MeasurePreserving (fun p : M × M ↦ p.1 * p.2) ρ (ρ.map fun p ↦ p.1 * p.2) :=
    measurable_mul.measurePreserving ρ
  have hS : MeasurePreserving S P (α.prod (β ∗ₘ γ)) :=
    ((MeasurePreserving.id α).prod (hmul (β.prod γ))).comp (measurePreserving_prodAssoc α β γ)
  have hT : MeasurePreserving T P ((α ∗ₘ β).prod γ) :=
    (hmul (α.prod β)).prod (MeasurePreserving.id γ)
  have hfg : (fun p : M × M ↦ p.1 * p.2) ∘ S = (fun p : M × M ↦ p.1 * p.2) ∘ T := by
    funext x
    simp [S, T, mul_assoc]
  have hinj : Function.Injective fun x : (M × M) × M ↦ (S x, T x) := by
    rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h
    simp only [S, T, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, h, rfl⟩ := h
    rw [mul_left_cancel h]
  have hST : countablePartitionEntropy P (fun x ↦ (S x, T x)) =
      countablePartitionEntropy α id + countablePartitionEntropy β id +
        countablePartitionEntropy γ id := by
    rw [← countablePartitionEntropy_prod_id, ← countablePartitionEntropy_prod_id]
    exact countablePartitionEntropy_comp_of_injective (e := fun x ↦ (S x, T x)) id hinj
  have hR : countablePartitionEntropy P ((fun p : M × M ↦ p.1 * p.2) ∘ S) =
      countablePartitionEntropy (α ∗ₘ β ∗ₘ γ) id := by
    rw [countablePartitionEntropy_comp_of_measurePreserving hS measurable_mul,
      mconv.eq_1 α (β ∗ₘ γ)]
    simpa only [Function.id_comp] using
      (countablePartitionEntropy_comp_of_measurePreserving (hmul (α.prod (β ∗ₘ γ)))
        measurable_id)
  rw [← hST, ← hR, ← countablePartitionEntropy_prod_id, ← countablePartitionEntropy_prod_id,
    ← countablePartitionEntropy_comp_of_measurePreserving hS measurable_id,
    ← countablePartitionEntropy_comp_of_measurePreserving hT measurable_id]
  exact countablePartitionEntropy_pair_add_le_add_of_comp_eq hS.measurable hT.measurable hfg

/-- **The Kaimanovich–Vershik inequality.** On a countable discrete cancellative monoid, the
entropies of convolutions of three probability measures satisfy
`H(α ∗ₘ β ∗ₘ γ) + H(β) ≤ H(α ∗ₘ β) + H(β ∗ₘ γ)`, with values in `[0, ∞]`. For random variables
this is `H(ABC) + H(B) ≤ H(AB) + H(BC)` for independent `A`, `B`, `C`. -/
@[to_additive
  /-- **The Kaimanovich–Vershik inequality.** On a countable discrete cancellative additive monoid,
  the entropies of convolutions of three probability measures satisfy
  `H(α ∗ β ∗ γ) + H(β) ≤ H(α ∗ β) + H(β ∗ γ)`, with values in `[0, ∞]`. -/]
theorem countablePartitionEntropy_mconv_mconv_add_le_add [IsCancelMul M] (α β γ : Measure M)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure γ] :
    countablePartitionEntropy (α ∗ₘ β ∗ₘ γ) id + countablePartitionEntropy β id ≤
      countablePartitionEntropy (α ∗ₘ β) id + countablePartitionEntropy (β ∗ₘ γ) id := by
  -- An infinite outer entropy makes the right side infinite.
  by_cases hα : countablePartitionEntropy α id = ⊤
  · have := countablePartitionEntropy_le_countablePartitionEntropy_mconv_right α β
    simp [top_le_iff.1 (hα ▸ this)]
  by_cases hγ : countablePartitionEntropy γ id = ⊤
  · have := countablePartitionEntropy_le_countablePartitionEntropy_mconv_left β γ
    simp [top_le_iff.1 (hγ ▸ this)]
  -- Otherwise cancel the finite entropies of `α` and `γ`.
  rw [← ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.2 ⟨hα, hγ⟩)]
  calc _ = countablePartitionEntropy α id + countablePartitionEntropy β id +
        countablePartitionEntropy γ id + countablePartitionEntropy (α ∗ₘ β ∗ₘ γ) id := by ring
    _ ≤ _ := add_countablePartitionEntropy_mconv_mconv_le α β γ
    _ = _ := by ring

/-- **The Kaimanovich–Vershik inequality for convolution powers.** On a countable discrete
cancellative monoid, the entropies of the convolution powers of a probability measure (or the zero
measure) satisfy `H(μ^{*(l+m+n)}) + H(μ^{*m}) ≤ H(μ^{*(l+m)}) + H(μ^{*(m+n)})`. -/
@[to_additive countablePartitionEntropy_convolutionPower_add_add_le_add
  /-- **The Kaimanovich–Vershik inequality for convolution powers.** On a countable discrete
  cancellative additive monoid, the entropies of the convolution powers of a probability measure
  (or the zero measure) satisfy `H(μ^{*(l+m+n)}) + H(μ^{*m}) ≤ H(μ^{*(l+m)}) + H(μ^{*(m+n)})`. -/]
theorem countablePartitionEntropy_mconvolutionPower_add_add_le_add [IsCancelMul M]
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

end MeasureTheory.Measure
