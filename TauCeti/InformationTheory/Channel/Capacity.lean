/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.Channel.Defs
public import TauCeti.InformationTheory.LabelEntropy
public import TauCeti.Probability.Kernel.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Order.Compact

/-!
# Discrete memoryless channels, mutual information and capacity

A discrete channel from a finite input alphabet `A` to a finite output alphabet `B` is a table
`W : A → B → ℝ` satisfying `TauCeti.IsChannel W` (nonnegative entries whose rows sum to `1`).
An input law is a point `p` of the probability simplex `TauCeti.simplex A`.

Given weights `p : A → ℝ` and a table `W : A → B → ℝ`, `TauCeti.jointMeasure p W` is the finite
measure on `A × B` assigning mass `ENNReal.ofReal (p a * W a b)` to `(a, b)`. Its mutual
information `TauCeti.channelMutualInformation p W` is
`H(Prod.fst) + H(Prod.snd) - H((Prod.fst, Prod.snd))` under `jointMeasure p W`, measured in nats.

## Main definitions

* `TauCeti.jointMeasure p W`: the joint measure on `A × B` with point masses `p a * W a b`.
* `TauCeti.outputLaw p W`: the output distribution `b ↦ ∑ a, p a * W a b`.
* `TauCeti.informationDensity p W`: the information density `a b ↦ log (W a b / outputLaw p W b)`.
* `TauCeti.channelMutualInformation p W`: the mutual information `I(p, W)` of input and output.
* `TauCeti.IsChannel.rowPMF`, `TauCeti.IsChannel.toKernel`: the row PMFs and Markov kernel of `W`.
* `TauCeti.channelCapacity W`: the capacity `C(W) = sSup (I(·, W) '' simplex A)`.

## Main results

* `TauCeti.isProbabilityMeasure_jointMeasure`, `TauCeti.map_fst_jointMeasure`,
  `TauCeti.map_snd_jointMeasure`: for an input law `p` and a channel `W`, `jointMeasure p W` is a
  probability measure with marginals `p` and `outputLaw p W`.
* `TauCeti.isChannel_iff_exists_isMarkovKernel`, `TauCeti.jointMeasure_eq_compProd`: channels
  correspond to Markov kernels via `ProbabilityTheory.Kernel.toMatrix` and
  `ProbabilityTheory.Kernel.ofPMF`, and `jointMeasure p W` is the composition-product of the input
  measure with `hW.toKernel`.
* `TauCeti.channelMutualInformation_eq_entropy_sub`, `TauCeti.channelMutualInformation_eq_sum`:
  for nonnegative `p` and a channel `W` (without requiring `∑ a, p a = 1`),
  `I(p, W) = H(q) - ∑ a, p a * H(W a) = ∑ a, ∑ b, p a * W a b * i(a; b)`.
* `TauCeti.channelMutualInformation_nonneg`, `TauCeti.channelMutualInformation_le_min_log_card`:
  for an input law `p` and a channel `W`, `0 ≤ I(p, W) ≤ min (log |A|) (log |B|)`.
* `TauCeti.continuous_channelMutualInformation`, `TauCeti.concaveOn_channelMutualInformation`:
  for every real table `W`, `p ↦ I(p, W)` is continuous on `A → ℝ` and concave on the nonnegative
  cone (hence on `simplex A`).
* `TauCeti.isGreatest_channelCapacity`, `TauCeti.channelCapacity_nonneg`,
  `TauCeti.channelCapacity_le_min_log_card`: on a nonempty input alphabet, `C(W)` is attained by
  an input law, and for every channel `0 ≤ C(W) ≤ min (log |A|) (log |B|)`.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Theorem 5.3, Definition 18.1, Proposition 18.2, and Theorem 19.9.
* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University
  Press, 2003, Chapter 9.
* T. Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
  correlations*, Forum Math. Pi 4 (2016), arXiv:1509.05422, Section 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Joint law, output law and information density -/

section ChannelDefs

variable {A B : Type*}

/-- The joint measure on `A × B` of an input weight `p` and a channel `W`: the point mass at
`(a, b)` carries `ENNReal.ofReal (p a * W a b)`. -/
def jointMeasure [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    (p : A → ℝ) (W : A → B → ℝ) : Measure (A × B) :=
  ∑ x : A × B, ENNReal.ofReal (p x.fst * W x.fst x.snd) • Measure.dirac x

/-- The output weight `q b = ∑ a, p a * W a b` produced by passing `p` through `W`. -/
def outputLaw [Fintype A] (p : A → ℝ) (W : A → B → ℝ) (b : B) : ℝ :=
  ∑ a, p a * W a b

/-- The information density `i(a; b) = log (W a b / outputLaw p W b)`, in nats. -/
def informationDensity [Fintype A] (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) : ℝ :=
  log (W a b / outputLaw p W b)

/-- The mutual information `I(p, W)` of the input and output coordinates under `jointMeasure p W`,
in nats. -/
def channelMutualInformation [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    (p : A → ℝ) (W : A → B → ℝ) : ℝ :=
  labelEntropy (jointMeasure p W) Prod.fst + labelEntropy (jointMeasure p W) Prod.snd -
    labelEntropy (jointMeasure p W) (fun ω : A × B ↦ (ω.fst, ω.snd))

theorem jointMeasure_def [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    (p : A → ℝ) (W : A → B → ℝ) :
    jointMeasure p W =
      ∑ x : A × B, ENNReal.ofReal (p x.fst * W x.fst x.snd) • Measure.dirac x := (rfl)

theorem outputLaw_def [Fintype A] (p : A → ℝ) (W : A → B → ℝ) (b : B) :
    outputLaw p W b = ∑ a, p a * W a b := (rfl)

theorem informationDensity_def [Fintype A] (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) :
    informationDensity p W a b = log (W a b / outputLaw p W b) := (rfl)

theorem channelMutualInformation_def [Fintype A] [Fintype B] [MeasurableSpace A]
    [MeasurableSpace B] (p : A → ℝ) (W : A → B → ℝ) :
    channelMutualInformation p W =
      labelEntropy (jointMeasure p W) Prod.fst + labelEntropy (jointMeasure p W) Prod.snd -
        labelEntropy (jointMeasure p W) (fun ω : A × B ↦ (ω.fst, ω.snd)) := (rfl)

/-- The output law of nonnegative input weights through a nonnegative table is nonnegative. -/
theorem outputLaw_nonneg [Fintype A] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ}
    (hW : ∀ a b, 0 ≤ W a b) (b : B) : 0 ≤ outputLaw p W b :=
  sum_nonneg fun a _ ↦ mul_nonneg (hp a) (hW a b)

/-- Passing weights `p` through a table whose rows sum to `1` preserves the total mass. -/
theorem sum_outputLaw [Fintype A] [Fintype B] (p : A → ℝ) {W : A → B → ℝ}
    (hW : ∀ a, ∑ b, W a b = 1) : ∑ b, outputLaw p W b = ∑ a, p a := by
  simp only [outputLaw_def]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum, hW a, mul_one]

/-- Passing an input law through a channel produces a point of the output probability simplex. -/
theorem outputLaw_mem_simplex [Fintype A] [Fintype B] {p : A → ℝ} (hp : p ∈ simplex A)
    {W : A → B → ℝ} (hW : IsChannel W) : outputLaw p W ∈ simplex B := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  exact mem_simplex_iff.2
    ⟨outputLaw_nonneg hp0 hW.nonneg, (sum_outputLaw p hW.sum_eq_one).trans hp1⟩

/-- The output law of a point mass at `a₀` is the row `W a₀`. -/
@[simp]
theorem outputLaw_single [Fintype A] [DecidableEq A] (a₀ : A) (W : A → B → ℝ) (b : B) :
    outputLaw (Pi.single a₀ 1) W b = W a₀ b := by
  simp [outputLaw_def, Pi.single_apply]

/-- `jointMeasure p W` is always a finite measure. -/
instance isFiniteMeasure_jointMeasure [Fintype A] [Fintype B] [MeasurableSpace A]
    [MeasurableSpace B] (p : A → ℝ) (W : A → B → ℝ) : IsFiniteMeasure (jointMeasure p W) :=
  ⟨by
    simp only [jointMeasure_def, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top⟩

end ChannelDefs

/-! ### Marginals and probability-measure structure of `jointMeasure` -/

section JointLaw

/-- For a channel `W` and any real weight `p`, the row sum of `ENNReal.ofReal (p a * W a b)` is
`ENNReal.ofReal (p a)`. -/
private theorem sum_ofReal_mul_channel {A B : Type*} [Fintype B] (p : A → ℝ) {W : A → B → ℝ}
    (hW : IsChannel W) (a : A) :
    ∑ b, ENNReal.ofReal (p a * W a b) = ENNReal.ofReal (p a) := by
  rcases le_or_gt 0 (p a) with hpa | hpa
  · rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg hpa (hW.nonneg a b),
      ← Finset.mul_sum, hW.sum_eq_one a, mul_one]
  · rw [ENNReal.ofReal_of_nonpos hpa.le]
    exact sum_eq_zero fun b _ ↦ ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hpa.le (hW.nonneg a b))

private theorem finsetSum_dirac_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (w : ι → ℝ≥0∞) (x₀ : ι) :
    (∑ x : ι, w x • Measure.dirac x) {x₀} = w x₀ := by
  classical
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single x₀]
  · simp [Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  · exact fun _ _ hx ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton _), hx]
  · exact fun h ↦ absurd (Finset.mem_univ x₀) h

variable {A B : Type*} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]

/-- On a space with measurable singletons, `jointMeasure p W` gives `{(a, b)}` the mass
`ENNReal.ofReal (p a * W a b)`. -/
theorem jointMeasure_singleton [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) :
    jointMeasure p W {(a, b)} = ENNReal.ofReal (p a * W a b) :=
  finsetSum_dirac_singleton (fun x : A × B ↦ ENNReal.ofReal (p x.fst * W x.fst x.snd)) (a, b)

/-- The real mass of `{(a, b)}` under `jointMeasure p W` is `max (p a * W a b) 0`. -/
theorem jointMeasure_real_singleton_eq_max [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) :
    (jointMeasure p W).real {(a, b)} = max (p a * W a b) 0 := by
  rw [measureReal_def, jointMeasure_singleton, ENNReal.toReal_ofReal']

/-- When `p a` and `W a b` are nonnegative, `(jointMeasure p W).real {(a, b)} = p a * W a b`. -/
theorem jointMeasure_real_singleton [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    {p : A → ℝ} {W : A → B → ℝ} {a : A} {b : B} (hpa : 0 ≤ p a) (hWab : 0 ≤ W a b) :
    (jointMeasure p W).real {(a, b)} = p a * W a b := by
  rw [jointMeasure_real_singleton_eq_max, max_eq_left (mul_nonneg hpa hWab)]

private theorem map_fst_jointMeasure_eq_sum (p : A → ℝ) (W : A → B → ℝ) :
    (jointMeasure p W).map Prod.fst =
      ∑ a : A, (∑ b, ENNReal.ofReal (p a * W a b)) • Measure.dirac a := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, jointMeasure_def, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_sum, Finset.sum_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [_root_.smul_apply, Measure.dirac_apply' _ (measurable_fst hs),
    Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases ha : a ∈ s <;> simp [ha]

private theorem map_snd_jointMeasure_eq_sum (p : A → ℝ) (W : A → B → ℝ) :
    (jointMeasure p W).map Prod.snd =
      ∑ b : B, (∑ a, ENNReal.ofReal (p a * W a b)) • Measure.dirac b := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, jointMeasure_def, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_sum, Finset.sum_apply, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [_root_.smul_apply, Measure.dirac_apply' _ (measurable_snd hs),
    Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hb : b ∈ s <;> simp [hb]

/-- For a channel `W`, the first marginal of `jointMeasure p W` is the atomic measure with masses
`p a`. -/
theorem map_fst_jointMeasure (p : A → ℝ) {W : A → B → ℝ} (hW : IsChannel W) :
    (jointMeasure p W).map Prod.fst = ∑ a : A, ENNReal.ofReal (p a) • Measure.dirac a := by
  rw [map_fst_jointMeasure_eq_sum]
  exact sum_congr rfl fun a _ ↦ by rw [sum_ofReal_mul_channel p hW a]

/-- For nonnegative `p` and `W`, the second marginal of `jointMeasure p W` is the atomic measure
with masses `outputLaw p W b`. -/
theorem map_snd_jointMeasure {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ}
    (hW : ∀ a b, 0 ≤ W a b) :
    (jointMeasure p W).map Prod.snd =
      ∑ b : B, ENNReal.ofReal (outputLaw p W b) • Measure.dirac b := by
  rw [map_snd_jointMeasure_eq_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [outputLaw_def, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg (hp a) (hW a b)]

/-- For a channel `W`, the input fibre `Prod.fst ⁻¹' {a}` has mass `ENNReal.ofReal (p a)`. -/
theorem jointMeasure_preimage_fst_singleton [MeasurableSingletonClass A]
    (p : A → ℝ) {W : A → B → ℝ} (hW : IsChannel W) (a : A) :
    jointMeasure p W (Prod.fst ⁻¹' {a}) = ENNReal.ofReal (p a) := by
  rw [← Measure.map_apply measurable_fst (measurableSet_singleton a),
    map_fst_jointMeasure p hW, finsetSum_dirac_singleton]

/-- For nonnegative `p` and `W`, the output fibre `Prod.snd ⁻¹' {b}` has mass
`ENNReal.ofReal (outputLaw p W b)`. -/
theorem jointMeasure_preimage_snd_singleton [MeasurableSingletonClass B]
    {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ} (hW : ∀ a b, 0 ≤ W a b) (b : B) :
    jointMeasure p W (Prod.snd ⁻¹' {b}) = ENNReal.ofReal (outputLaw p W b) := by
  rw [← Measure.map_apply measurable_snd (measurableSet_singleton b),
    map_snd_jointMeasure hp hW, finsetSum_dirac_singleton]

/-- For a channel `W` and `0 ≤ p a`, the real mass of `Prod.fst ⁻¹' {a}` is `p a`. -/
theorem jointMeasure_real_preimage_fst_singleton [MeasurableSingletonClass A]
    {p : A → ℝ} {W : A → B → ℝ} (hW : IsChannel W) {a : A} (hpa : 0 ≤ p a) :
    (jointMeasure p W).real (Prod.fst ⁻¹' {a}) = p a := by
  rw [measureReal_def, jointMeasure_preimage_fst_singleton p hW a, ENNReal.toReal_ofReal hpa]

/-- For nonnegative `p` and `W`, the real mass of `Prod.snd ⁻¹' {b}` is `outputLaw p W b`. -/
theorem jointMeasure_real_preimage_snd_singleton [MeasurableSingletonClass B]
    {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ} (hW : ∀ a b, 0 ≤ W a b) (b : B) :
    (jointMeasure p W).real (Prod.snd ⁻¹' {b}) = outputLaw p W b := by
  rw [measureReal_def, jointMeasure_preimage_snd_singleton hp hW b,
    ENNReal.toReal_ofReal (outputLaw_nonneg hp hW b)]

/-- For nonnegative `p` and a channel `W`, the total mass of `jointMeasure p W` is
`ENNReal.ofReal (∑ a, p a)`. -/
theorem jointMeasure_univ {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ} (hW : IsChannel W) :
    jointMeasure p W Set.univ = ENNReal.ofReal (∑ a, p a) := by
  simp only [jointMeasure_def, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, Fintype.sum_prod_type,
    sum_ofReal_mul_channel p hW]
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp a]

/-- For an input law `p ∈ simplex A` and a channel `W`, `jointMeasure p W` is a probability
measure. -/
theorem isProbabilityMeasure_jointMeasure {p : A → ℝ} (hp : p ∈ simplex A) {W : A → B → ℝ}
    (hW : IsChannel W) : IsProbabilityMeasure (jointMeasure p W) := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  exact ⟨by rw [jointMeasure_univ hp0 hW, hp1, ENNReal.ofReal_one]⟩

end JointLaw

/-! ### Correspondence with Markov kernels -/

section MarkovKernel

variable {A B : Type*} [Fintype B]

/-- The probability mass function given by row `a` of a channel `W`. -/
def IsChannel.rowPMF {W : A → B → ℝ} (hW : IsChannel W) (a : A) : PMF B :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (W a b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hW.nonneg a b, hW.sum_eq_one a,
      ENNReal.ofReal_one])

/-- The weights of `hW.rowPMF a` are `ENNReal.ofReal (W a b)`. -/
@[simp]
theorem IsChannel.rowPMF_apply {W : A → B → ℝ} (hW : IsChannel W) (a : A) (b : B) :
    hW.rowPMF a b = ENNReal.ofReal (W a b) :=
  PMF.ofFintype_apply _ b

variable [MeasurableSpace A] [MeasurableSpace B]

/-- The real transition matrix of a Markov kernel into a finite space with measurable singletons
is a channel. -/
theorem isChannel_toMatrix [MeasurableSingletonClass B] (κ : Kernel A B) [IsMarkovKernel κ] :
    IsChannel fun a b ↦ (κ.toMatrix a b : ℝ) where
  nonneg _ _ := NNReal.coe_nonneg _
  sum_eq_one a := by
    have hsum : ∑ b, κ.toMatrix a b = 1 := by
      apply ENNReal.coe_injective
      simp only [ENNReal.ofNNReal_finsetSum, Kernel.coe_toMatrix_apply, ENNReal.coe_one]
      simp
    exact_mod_cast hsum

/-- The Markov kernel associated with a channel `W`, constructed via `Kernel.ofPMF`. -/
def IsChannel.toKernel [DiscreteMeasurableSpace A] {W : A → B → ℝ} (hW : IsChannel W) :
    Kernel A B :=
  Kernel.ofPMF hW.rowPMF

instance IsChannel.isMarkovKernel_toKernel [DiscreteMeasurableSpace A] {W : A → B → ℝ}
    (hW : IsChannel W) : IsMarkovKernel hW.toKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- The singleton transition masses of `hW.toKernel` are `ENNReal.ofReal (W a b)`. -/
@[simp]
theorem IsChannel.toKernel_apply_singleton [DiscreteMeasurableSpace A]
    [MeasurableSingletonClass B] {W : A → B → ℝ} (hW : IsChannel W) (a : A) (b : B) :
    hW.toKernel a {b} = ENNReal.ofReal (W a b) := by
  simp [IsChannel.toKernel]

/-- Reading the transition matrix of `hW.toKernel` recovers the channel `W`. -/
theorem IsChannel.toMatrix_toKernel [DiscreteMeasurableSpace A] [MeasurableSingletonClass B]
    {W : A → B → ℝ} (hW : IsChannel W) (a : A) (b : B) :
    (hW.toKernel.toMatrix a b : ℝ) = W a b := by
  simp [Kernel.toMatrix_apply, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_ofReal (hW.nonneg a b)]

/-- A matrix `W : A → B → ℝ` is a channel if and only if it is the real transition matrix of a
Markov kernel from `A` to `B`. -/
theorem isChannel_iff_exists_isMarkovKernel [DiscreteMeasurableSpace A]
    [MeasurableSingletonClass B] {W : A → B → ℝ} :
    IsChannel W ↔ ∃ κ : Kernel A B, IsMarkovKernel κ ∧ ∀ a b, (κ.toMatrix a b : ℝ) = W a b := by
  refine ⟨fun hW ↦ ⟨hW.toKernel, inferInstance, hW.toMatrix_toKernel⟩, ?_⟩
  rintro ⟨κ, hκ, hEq⟩
  convert isChannel_toMatrix κ using 1
  funext a b
  exact (hEq a b).symm

/-- For a channel `W`, `jointMeasure p W` is the composition-product of the atomic input measure
with masses `p a` and the channel Markov kernel `hW.toKernel`. -/
theorem jointMeasure_eq_compProd [Fintype A] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (p : A → ℝ) {W : A → B → ℝ} (hW : IsChannel W) :
    jointMeasure p W = (∑ a : A, ENNReal.ofReal (p a) • Measure.dirac a) ⊗ₘ hW.toKernel := by
  have : IsFiniteMeasure (∑ a : A, ENNReal.ofReal (p a) • Measure.dirac a) :=
    ⟨by
      simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [jointMeasure_singleton, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
    lintegral_singleton, finsetSum_dirac_singleton (fun a' ↦ ENNReal.ofReal (p a')) a,
    hW.toKernel_apply_singleton a b, mul_comm (p a), ENNReal.ofReal_mul (hW.nonneg a b), mul_comm]

end MarkovKernel

/-! ### Formulas, bounds, continuity and concavity of mutual information -/

section MutualInformation

variable {A B : Type*} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

omit [MeasurableSingletonClass B] in
private theorem jointMeasure_real_preimage_fst_eq_sum (p : A → ℝ) (W : A → B → ℝ) (a : A) :
    (jointMeasure p W).real (Prod.fst ⁻¹' {a}) = ∑ b, max (p a * W a b) 0 := by
  rw [measureReal_def, ← Measure.map_apply measurable_fst (measurableSet_singleton a),
    map_fst_jointMeasure_eq_sum, finsetSum_dirac_singleton,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  exact sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal'

omit [MeasurableSingletonClass A] in
private theorem jointMeasure_real_preimage_snd_eq_sum (p : A → ℝ) (W : A → B → ℝ) (b : B) :
    (jointMeasure p W).real (Prod.snd ⁻¹' {b}) = ∑ a, max (p a * W a b) 0 := by
  rw [measureReal_def, ← Measure.map_apply measurable_snd (measurableSet_singleton b),
    map_snd_jointMeasure_eq_sum, finsetSum_dirac_singleton,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  exact sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal'

/-- For nonnegative `p` and any real table `W`, replacing negative entries of `W` by `0` leaves
`jointMeasure p W` unchanged, and `I(p, W)` decomposes as the output entropy plus a linear term
in `p`. -/
private theorem channelMutualInformation_eq_posPart {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (W : A → B → ℝ) :
    let Wp : A → B → ℝ := fun a b ↦ max (W a b) 0
    channelMutualInformation p W =
      (∑ b, negMulLog (∑ a, p a * Wp a b)) +
        ∑ a, p a * (negMulLog (∑ b, Wp a b) - ∑ b, negMulLog (Wp a b)) := by
  intro Wp
  have hmax (a : A) (b : B) : max (p a * W a b) 0 = p a * Wp a b := by
    rw [mul_max_of_nonneg _ _ (hp a), mul_zero]
  have hfst (a : A) : (jointMeasure p W).real (Prod.fst ⁻¹' {a}) = p a * ∑ b, Wp a b := by
    rw [jointMeasure_real_preimage_fst_eq_sum, Finset.mul_sum]
    exact sum_congr rfl fun b _ ↦ hmax a b
  have hsnd (b : B) : (jointMeasure p W).real (Prod.snd ⁻¹' {b}) = ∑ a, p a * Wp a b := by
    rw [jointMeasure_real_preimage_snd_eq_sum]
    exact sum_congr rfl fun a _ ↦ hmax a b
  have hpair (a : A) (b : B) :
      (jointMeasure p W).real (Prod.fst ⁻¹' {a} ∩ Prod.snd ⁻¹' {b}) = p a * Wp a b := by
    rw [show (Prod.fst ⁻¹' ({a} : Set A) ∩ Prod.snd ⁻¹' ({b} : Set B) : Set (A × B)) = {(a, b)} from
      by ext ⟨x, y⟩; simp, jointMeasure_real_singleton_eq_max, hmax]
  rw [channelMutualInformation_def, labelEntropy_pair,
    labelEntropy_def, labelEntropy_def]
  simp only [hfst, hsnd, hpair, negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  ring

/-- For nonnegative input weights `p` and a channel `W`, the mutual information is the output
entropy minus the `p`-average of the row entropies:
`I(p, W) = H(q) - ∑ a, p a * H(W a)`. -/
theorem channelMutualInformation_eq_entropy_sub {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {W : A → B → ℝ} (hW : IsChannel W) :
    channelMutualInformation p W =
      (∑ b, negMulLog (outputLaw p W b)) - ∑ a, p a * ∑ b, negMulLog (W a b) := by
  have hWp (a : A) (b : B) : max (W a b) 0 = W a b := max_eq_left (hW.nonneg a b)
  rw [channelMutualInformation_eq_posPart hp W]
  simp only [hWp, hW.sum_eq_one, negMulLog_one, zero_sub, mul_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg, outputLaw_def]

/-- The mutual information is the average of the information density under the joint law:
`I(p, W) = ∑ a, ∑ b, p a * W a b * informationDensity p W a b`, for a channel `W` and nonnegative
weights `p` (without requiring `∑ a, p a = 1`). -/
theorem channelMutualInformation_eq_sum {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {W : A → B → ℝ} (hW : IsChannel W) :
    channelMutualInformation p W = ∑ a, ∑ b, p a * W a b * informationDensity p W a b := by
  rw [channelMutualInformation_eq_entropy_sub hp hW]
  have h1 : ∑ b, negMulLog (outputLaw p W b) =
      ∑ a, ∑ b, -(p a * W a b * log (outputLaw p W b)) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [negMulLog, outputLaw_def, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  have h2 : ∑ a, p a * ∑ b, negMulLog (W a b) = ∑ a, ∑ b, -(p a * W a b * log (W a b)) := by
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [negMulLog, Finset.mul_sum]
    exact sum_congr rfl fun b _ ↦ by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rcases (mul_nonneg (hp a) (hW.nonneg a b)).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hWpos : 0 < W a b := pos_of_mul_pos_right hpos (hp a)
    have hqpos : 0 < outputLaw p W b := hpos.trans_le
      (Finset.single_le_sum (f := fun a' ↦ p a' * W a' b)
        (fun a' _ ↦ mul_nonneg (hp a') (hW.nonneg a' b)) (Finset.mem_univ a))
    rw [informationDensity_def, log_div hWpos.ne' hqpos.ne']
    ring

/-- An input law concentrated on a single letter has zero mutual information through every
channel. -/
@[simp]
theorem channelMutualInformation_single [DecidableEq A] (a₀ : A) {W : A → B → ℝ}
    (hW : IsChannel W) : channelMutualInformation (Pi.single a₀ 1) W = 0 := by
  rw [channelMutualInformation_eq_entropy_sub (Pi.single_nonneg.2 zero_le_one) hW]
  simp [Pi.single_apply]

/-- For an input law `p ∈ simplex A` and a channel `W`, the mutual information is nonnegative. -/
theorem channelMutualInformation_nonneg {p : A → ℝ} (hp : p ∈ simplex A)
    {W : A → B → ℝ} (hW : IsChannel W) : 0 ≤ channelMutualInformation p W := by
  have := isProbabilityMeasure_jointMeasure hp hW
  exact sub_nonneg.2 (labelEntropy_pair_le_add measurable_fst measurable_snd)

omit [MeasurableSingletonClass B] in
/-- For an input law `p ∈ simplex A` and a channel `W`, `I(p, W) ≤ log |A|`. -/
theorem channelMutualInformation_le_log_card_left {p : A → ℝ} (hp : p ∈ simplex A)
    {W : A → B → ℝ} (hW : IsChannel W) :
    channelMutualInformation p W ≤ log (Fintype.card A) := by
  have := isProbabilityMeasure_jointMeasure hp hW
  have hle : channelMutualInformation p W ≤ labelEntropy (jointMeasure p W) Prod.fst := by
    rw [channelMutualInformation_def, labelEntropy_pair_eq_add measurable_fst Prod.snd]
    linarith [condLabelEntropy_nonneg (jointMeasure p W) Prod.fst Prod.snd]
  exact hle.trans (labelEntropy_nonneg_le_log_card measurable_fst).right

omit [MeasurableSingletonClass A] in
/-- For an input law `p ∈ simplex A` and a channel `W`, `I(p, W) ≤ log |B|`. -/
theorem channelMutualInformation_le_log_card_right {p : A → ℝ} (hp : p ∈ simplex A)
    {W : A → B → ℝ} (hW : IsChannel W) :
    channelMutualInformation p W ≤ log (Fintype.card B) := by
  have := isProbabilityMeasure_jointMeasure hp hW
  have hpair : labelEntropy (jointMeasure p W) (fun ω : A × B ↦ (ω.fst, ω.snd)) =
      labelEntropy (jointMeasure p W) (fun ω : A × B ↦ (ω.snd, ω.fst)) := by
    simpa [Function.comp_def] using
      labelEntropy_comp_of_injective (μ := jointMeasure p W)
        (fun ω : A × B ↦ (ω.snd, ω.fst)) Prod.swap_injective
  have hle : channelMutualInformation p W ≤ labelEntropy (jointMeasure p W) Prod.snd := by
    rw [channelMutualInformation_def, hpair, labelEntropy_pair_eq_add measurable_snd Prod.fst]
    linarith [condLabelEntropy_nonneg (jointMeasure p W) Prod.snd Prod.fst]
  exact hle.trans (labelEntropy_nonneg_le_log_card measurable_snd).right

/-- For an input law `p ∈ simplex A` and a channel `W`,
`I(p, W) ≤ min (log |A|) (log |B|)`. -/
theorem channelMutualInformation_le_min_log_card {p : A → ℝ} (hp : p ∈ simplex A)
    {W : A → B → ℝ} (hW : IsChannel W) :
    channelMutualInformation p W ≤ min (log (Fintype.card A)) (log (Fintype.card B)) :=
  le_min (channelMutualInformation_le_log_card_left hp hW)
    (channelMutualInformation_le_log_card_right hp hW)

/-- For every table `W : A → B → ℝ`, the mutual information `p ↦ I(p, W)` is continuous on
`A → ℝ`. -/
theorem continuous_channelMutualInformation (W : A → B → ℝ) :
    Continuous fun p : A → ℝ ↦ channelMutualInformation p W := by
  have hfst (a : A) : Continuous fun p : A → ℝ ↦ (jointMeasure p W).real (Prod.fst ⁻¹' {a}) := by
    simp_rw [jointMeasure_real_preimage_fst_eq_sum]
    exact continuous_finsetSum _ fun _ _ ↦
      ((continuous_apply a).mul continuous_const).max continuous_const
  have hsnd (b : B) : Continuous fun p : A → ℝ ↦ (jointMeasure p W).real (Prod.snd ⁻¹' {b}) := by
    simp_rw [jointMeasure_real_preimage_snd_eq_sum]
    exact continuous_finsetSum _ fun a _ ↦
      ((continuous_apply a).mul continuous_const).max continuous_const
  have hpair (x : A × B) : Continuous fun p : A → ℝ ↦
      (jointMeasure p W).real ((fun y : A × B ↦ (y.fst, y.snd)) ⁻¹' {x}) := by
    have heq (p : A → ℝ) : (jointMeasure p W).real ((fun y : A × B ↦ (y.fst, y.snd)) ⁻¹' {x}) =
        max (p x.fst * W x.fst x.snd) 0 := by
      simpa using jointMeasure_real_singleton_eq_max p W x.fst x.snd
    simp_rw [heq]
    exact ((continuous_apply x.fst).mul continuous_const).max continuous_const
  simp only [channelMutualInformation_def, labelEntropy_def]
  exact ((continuous_finsetSum _ fun a _ ↦ continuous_negMulLog.comp (hfst a)).add
    (continuous_finsetSum _ fun b _ ↦ continuous_negMulLog.comp (hsnd b))).sub
    (continuous_finsetSum _ fun x _ ↦ continuous_negMulLog.comp (hpair x))

/-- For every table `W : A → B → ℝ`, `p ↦ I(p, W)` is continuous on the input simplex. -/
theorem continuousOn_channelMutualInformation (W : A → B → ℝ) :
    ContinuousOn (fun p : A → ℝ ↦ channelMutualInformation p W) (simplex A) :=
  (continuous_channelMutualInformation W).continuousOn

/-- For every table `W : A → B → ℝ`, the mutual information `p ↦ I(p, W)` is concave on the
nonnegative orthant `{p : A → ℝ | ∀ a, 0 ≤ p a}`. -/
theorem concaveOn_channelMutualInformation_nonneg (W : A → B → ℝ) :
    ConcaveOn ℝ {p : A → ℝ | ∀ a, 0 ≤ p a} (fun p ↦ channelMutualInformation p W) := by
  refine ⟨fun p hp q hq u v hu hv _ a ↦ add_nonneg (mul_nonneg hu (hp a)) (mul_nonneg hv (hq a)),
    fun p hp q hq u v hu hv huv ↦ ?_⟩
  let Wp : A → B → ℝ := fun a b ↦ max (W a b) 0
  have hcomb : ∀ a, 0 ≤ (u • p + v • q) a := fun a ↦
    add_nonneg (mul_nonneg hu (hp a)) (mul_nonneg hv (hq a))
  have hlin (f : A → ℝ) : ∑ a, (u • p + v • q) a * f a =
      u * (∑ a, p a * f a) + v * (∑ a, q a * f a) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  dsimp only
  rw [channelMutualInformation_eq_posPart hp W, channelMutualInformation_eq_posPart hq W,
    channelMutualInformation_eq_posPart hcomb W]
  have hconc : u * (∑ b, negMulLog (∑ a, p a * Wp a b)) +
      v * (∑ b, negMulLog (∑ a, q a * Wp a b)) ≤
      ∑ b, negMulLog (∑ a, (u • p + v • q) a * Wp a b) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [hlin (fun a ↦ Wp a b)]
    exact concaveOn_negMulLog.2
      (Set.mem_Ici.2 (sum_nonneg fun a _ ↦ mul_nonneg (hp a) (le_max_right _ _)))
      (Set.mem_Ici.2 (sum_nonneg fun a _ ↦ mul_nonneg (hq a) (le_max_right _ _))) hu hv huv
  have hlin2 := hlin fun a ↦ negMulLog (∑ b, Wp a b) - ∑ b, negMulLog (Wp a b)
  simp only [smul_eq_mul]
  linarith

/-- For every table `W : A → B → ℝ` (in particular, every channel), the mutual information
`p ↦ I(p, W)` is concave on the simplex of input laws. -/
theorem concaveOn_channelMutualInformation (W : A → B → ℝ) :
    ConcaveOn ℝ (simplex A) (fun p ↦ channelMutualInformation p W) :=
  (concaveOn_channelMutualInformation_nonneg W).subset
    (fun _ hp ↦ (mem_simplex_iff.1 hp).left) (convex_simplex A)

end MutualInformation

/-! ### Channel capacity and attainment -/

section Capacity

variable {A B : Type*} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]

/-- The capacity `C(W)` of a channel `W`, in nats: the supremum of `I(p, W)` over all input laws
`p ∈ simplex A`. -/
def channelCapacity (W : A → B → ℝ) : ℝ :=
  sSup ((fun p ↦ channelMutualInformation p W) '' simplex A)

theorem channelCapacity_def (W : A → B → ℝ) :
    channelCapacity W = sSup ((fun p ↦ channelMutualInformation p W) '' simplex A) := (rfl)

/-- On an empty input alphabet the simplex is empty, so `channelCapacity W = 0`. -/
@[simp]
theorem channelCapacity_of_isEmpty [IsEmpty A] (W : A → B → ℝ) : channelCapacity W = 0 := by
  have hempty : simplex A = ∅ := Set.eq_empty_of_isEmpty (simplex A)
  simp [channelCapacity_def, hempty]

variable [MeasurableSingletonClass A] [MeasurableSingletonClass B]

/-- On a nonempty finite input alphabet, the capacity `C(W)` is the greatest value of `I(p, W)`
over `simplex A`; in particular, some input law attains it. -/
theorem isGreatest_channelCapacity [Nonempty A] (W : A → B → ℝ) :
    IsGreatest ((fun p ↦ channelMutualInformation p W) '' simplex A) (channelCapacity W) := by
  have hne : ((fun p ↦ channelMutualInformation p W) '' simplex A).Nonempty :=
    (simplex_nonempty A).image _
  have hcomp : IsCompact ((fun p ↦ channelMutualInformation p W) '' simplex A) :=
    (isCompact_simplex A).image_of_continuousOn (continuousOn_channelMutualInformation W)
  exact ⟨hcomp.sSup_mem hne, fun _ hx ↦ le_csSup hcomp.bddAbove hx⟩

/-- On a nonempty finite input alphabet, some input law attains the channel capacity. -/
theorem exists_channelMutualInformation_eq_channelCapacity [Nonempty A] (W : A → B → ℝ) :
    ∃ p ∈ simplex A, channelMutualInformation p W = channelCapacity W := by
  obtain ⟨⟨p, hp, hpeq⟩, _⟩ := isGreatest_channelCapacity W
  exact ⟨p, hp, hpeq⟩

/-- Every input law `p ∈ simplex A` has mutual information at most the capacity `C(W)`. -/
theorem channelMutualInformation_le_channelCapacity {p : A → ℝ} (hp : p ∈ simplex A)
    (W : A → B → ℝ) : channelMutualInformation p W ≤ channelCapacity W := by
  have := nonempty_of_mem_simplex hp
  obtain ⟨_, hupper⟩ := isGreatest_channelCapacity W
  exact hupper ⟨p, hp, rfl⟩

/-- On a nonempty finite input alphabet, `C(W) ≤ c` if and only if `I(p, W) ≤ c` for every
input law `p ∈ simplex A`. -/
theorem channelCapacity_le_iff [Nonempty A] (W : A → B → ℝ) {c : ℝ} :
    channelCapacity W ≤ c ↔ ∀ p ∈ simplex A, channelMutualInformation p W ≤ c := by
  refine ⟨fun hc p hp ↦ (channelMutualInformation_le_channelCapacity hp W).trans hc, fun h ↦ ?_⟩
  obtain ⟨p, hp, hpeq⟩ := exists_channelMutualInformation_eq_channelCapacity W
  exact hpeq ▸ h p hp

/-- The capacity of every channel is nonnegative (also when the input alphabet is empty). -/
theorem channelCapacity_nonneg {W : A → B → ℝ} (hW : IsChannel W) :
    0 ≤ channelCapacity W := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp
  · obtain ⟨p, hp, hpeq⟩ := exists_channelMutualInformation_eq_channelCapacity W
    exact hpeq ▸ channelMutualInformation_nonneg hp hW

/-- The capacity of every channel satisfies `C(W) ≤ min (log |A|) (log |B|)` (also when either
alphabet is empty). -/
theorem channelCapacity_le_min_log_card {W : A → B → ℝ} (hW : IsChannel W) :
    channelCapacity W ≤ min (log (Fintype.card A)) (log (Fintype.card B)) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [channelCapacity_of_isEmpty]
    exact le_min (log_natCast_nonneg _) (log_natCast_nonneg _)
  · obtain ⟨p, hp, hpeq⟩ := exists_channelMutualInformation_eq_channelCapacity W
    exact hpeq ▸ channelMutualInformation_le_min_log_card hp hW

end Capacity

/-! ### Concrete checks and hypothesis sharpness -/

section Checks

private def noiselessBinary : Fin 2 → Fin 2 → ℝ :=
  fun a b ↦ if a = b then 1 else 0

private theorem isChannel_noiselessBinary : IsChannel noiselessBinary where
  nonneg a b := by by_cases h : a = b <;> simp [noiselessBinary, h]
  sum_eq_one a := by fin_cases a <;> simp [noiselessBinary]

private theorem channelMutualInformation_noiselessBinary {p : Fin 2 → ℝ} (hp : ∀ a, 0 ≤ p a) :
    channelMutualInformation p noiselessBinary = negMulLog (p 0) + negMulLog (p 1) := by
  rw [channelMutualInformation_eq_entropy_sub hp isChannel_noiselessBinary]
  simp [Fin.sum_univ_two, outputLaw_def, noiselessBinary]

/-- Noiseless binary channel: `I = log 2` for the uniform law and `I = h(1/4)` for `(3/4, 1/4)`. -/
example :
    channelMutualInformation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) noiselessBinary = log 2 ∧
      channelMutualInformation ![3 / 4, 1 / 4] noiselessBinary = binEntropy (1 / 4) := by
  rw [channelMutualInformation_noiselessBinary (fun _ ↦ by norm_num),
    channelMutualInformation_noiselessBinary (fun a ↦ by fin_cases a <;> norm_num)]
  refine ⟨by simp only [negMulLog, one_div, log_inv]; ring, ?_⟩
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  norm_num [add_comm]

/-- Mutual information is not convex on the input simplex: for the noiseless binary channel, the
two point masses give `0` while their midpoint gives `log 2 > 0`. -/
example : ¬ ConvexOn ℝ (simplex (Fin 2))
    (fun p ↦ channelMutualInformation p noiselessBinary) := by
  intro hconv
  have h := hconv.2 (single_mem_simplex (0 : Fin 2)) (single_mem_simplex (1 : Fin 2))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : ((1 / 2 : ℝ) • (Pi.single (0 : Fin 2) (1 : ℝ)) +
      (1 / 2 : ℝ) • (Pi.single (1 : Fin 2) (1 : ℝ))) = fun _ ↦ 1 / 2 := by
    ext a
    fin_cases a <;> norm_num [Pi.single_apply]
  dsimp only at h
  rw [hmid, channelMutualInformation_single 0 isChannel_noiselessBinary,
    channelMutualInformation_single 1 isChannel_noiselessBinary,
    channelMutualInformation_noiselessBinary (fun _ ↦ by norm_num)] at h
  simp only [smul_eq_mul, mul_zero, add_zero, negMulLog, one_div, log_inv] at h
  linarith [log_pos one_lt_two]

private def zChannel : Fin 2 → Fin 2 → ℝ :=
  fun a b ↦ if a = 0 then (if b = 0 then 1 else 0) else 1 / 2

private theorem isChannel_zChannel : IsChannel zChannel where
  nonneg a b := by fin_cases a <;> fin_cases b <;> norm_num [zChannel]
  sum_eq_one a := by fin_cases a <;> norm_num [Fin.sum_univ_two, zChannel]

private theorem channelMutualInformation_zChannel {p : Fin 2 → ℝ} (hp : p ∈ simplex (Fin 2)) :
    channelMutualInformation p zChannel =
      negMulLog (1 - p 1 / 2) + negMulLog (p 1 / 2) - p 1 * log 2 := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  rw [channelMutualInformation_eq_entropy_sub hp0 isChannel_zChannel]
  have hp0_eq : p 0 = 1 - p 1 := by rw [Fin.sum_univ_two] at hp1; linarith
  have hq0 : outputLaw p zChannel 0 = 1 - p 1 / 2 := by
    simp only [outputLaw_def, Fin.sum_univ_two, zChannel]; norm_num; linarith
  have hq1 : outputLaw p zChannel 1 = p 1 / 2 := by
    simp only [outputLaw_def, Fin.sum_univ_two, zChannel]; norm_num; ring
  have hrow1 : negMulLog (1 / 2 : ℝ) + negMulLog (1 / 2) = log 2 := by
    simp only [negMulLog, one_div, log_inv]; ring
  simp only [Fin.sum_univ_two, hq0, hq1, zChannel, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, negMulLog_one, negMulLog_zero, add_zero, mul_zero, zero_add, hrow1]

private theorem log_four : log (4 : ℝ) = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num

private theorem channelMutualInformation_zChannel_le {p : Fin 2 → ℝ} (hp : p ∈ simplex (Fin 2)) :
    channelMutualInformation p zChannel ≤ log (5 / 4) := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  set u := p 1 / 2 with hu_def
  have hu0 : 0 ≤ u := by linarith [hp0 1, hu_def]
  have h1u : 0 < 1 - u := by rw [Fin.sum_univ_two] at hp1; linarith [hp0 0, hu_def]
  have hkl {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : x * log (c / x) ≤ c - x := by
    rcases hx.eq_or_lt with rfl | hpos
    · simpa using hc.le
    · exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hc hpos))
        hpos.le).trans_eq (by field_simp)
  have hA := hkl (show (0 : ℝ) < 4 / 5 by norm_num) h1u.le
  have hB := hkl (show (0 : ℝ) < 1 / 5 by norm_num) hu0
  have hA' : (1 - u) * log ((4 / 5) / (1 - u)) =
      (1 - u) * (2 * log 2 - log 5) + negMulLog (1 - u) := by
    rw [log_div (by norm_num) h1u.ne', log_div (by norm_num) (by norm_num), log_four, negMulLog]
    ring
  have hB' : u * log ((1 / 5) / u) = -(u * log 5) + negMulLog u := by
    rcases hu0.eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [log_div (by norm_num) hpos.ne', log_div one_ne_zero (by norm_num), log_one, negMulLog]
      ring
  rw [channelMutualInformation_zChannel hp, log_div (by norm_num) (by norm_num), log_four]
  change negMulLog (1 - u) + negMulLog u - p 1 * log 2 ≤ log 5 - 2 * log 2
  rw [show p 1 = 2 * u by linarith [hu_def]]
  linarith

/-- Z channel: the capacity is `log (5/4)`, attained at `(3/5, 2/5)` and strictly greater than
the mutual information `h(1/4) - (1/2) log 2` at the uniform input law. -/
example :
    channelCapacity zChannel = log (5 / 4) ∧
      channelMutualInformation ![3 / 5, 2 / 5] zChannel = log (5 / 4) ∧
      channelMutualInformation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) zChannel =
        binEntropy (1 / 4) - (1 / 2) * log 2 ∧
      channelMutualInformation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) zChannel < log (5 / 4) := by
  have hopt_mem : (![3 / 5, 2 / 5] : Fin 2 → ℝ) ∈ simplex (Fin 2) := mem_simplex_iff.2
    ⟨fun a ↦ by fin_cases a <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hunif_mem : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ simplex (Fin 2) := mem_simplex_iff.2
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hopt : channelMutualInformation ![3 / 5, 2 / 5] zChannel = log (5 / 4) := by
    rw [channelMutualInformation_zChannel hopt_mem]; simp only [Matrix.cons_val_one, negMulLog]
    norm_num [log_div, log_four]; ring
  have hcap : channelCapacity zChannel = log (5 / 4) := le_antisymm
    ((channelCapacity_le_iff zChannel).2 fun _ hp ↦ channelMutualInformation_zChannel_le hp)
    (hopt ▸ channelMutualInformation_le_channelCapacity hopt_mem zChannel)
  have hunif : channelMutualInformation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) zChannel =
      binEntropy (1 / 4) - (1 / 2) * log 2 := by
    rw [channelMutualInformation_zChannel hunif_mem, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    norm_num [add_comm]
  have hlt : channelMutualInformation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) zChannel < log (5 / 4) := by
    rw [hunif, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h64 : log (64 : ℝ) = 6 * log 2 := by rw [show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]; simp
    have h27 : log (27 : ℝ) = 3 * log 3 := by rw [show (27 : ℝ) = 3 ^ 3 by norm_num, log_pow]; simp
    have h1 : negMulLog (1 / 4 : ℝ) + negMulLog (1 - 1 / 4) - (1 / 2) * log 2 =
        (1 / 4) * log (64 / 27) := by
      simp only [negMulLog]; norm_num [log_div, log_four, h64, h27]; ring
    have h2 : log (5 / 4 : ℝ) = (1 / 4) * log (625 / 256) := by
      rw [show (625 / 256 : ℝ) = (5 / 4) ^ 4 by norm_num, log_pow]; ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left (log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  exact ⟨hcap, hopt, hunif, hlt⟩

/-- Sharpness of `[Nonempty A]` in `isGreatest_channelCapacity`: for an empty input alphabet,
there is no input law, so `channelCapacity W = 0` is not attained. -/
example :
    let W : Empty → Fin 1 → ℝ := isEmptyElim
    IsChannel W ∧ channelCapacity W = 0 ∧
      ¬ IsGreatest ((fun p ↦ channelMutualInformation p W) '' simplex Empty)
        (channelCapacity W) := by
  refine ⟨⟨fun a ↦ a.elim, fun a ↦ a.elim⟩, channelCapacity_of_isEmpty _, fun h ↦ ?_⟩
  obtain ⟨⟨p, hp, _⟩, _⟩ := h
  exact (nonempty_of_mem_simplex hp).elim IsEmpty.false

/-- Sharpness of the normalization `∑ a, p a = 1` in `channelMutualInformation_nonneg` and
`channelMutualInformation_le_min_log_card`: on a one-letter alphabet with the trivial channel,
`p = 2` gives negative mutual information and `p = 1/2` exceeds `log 1 = 0`. -/
example :
    let W : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    IsChannel W ∧
      channelMutualInformation (fun _ ↦ 2) W < 0 ∧
      log (Fintype.card (Fin 1)) < channelMutualInformation (fun _ ↦ 1 / 2) W := by
  have hW : IsChannel (fun (_ _ : Fin 1) ↦ (1 : ℝ)) := ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp⟩
  refine ⟨hW, ?_, ?_⟩
  · rw [channelMutualInformation_eq_entropy_sub (fun _ ↦ by norm_num) hW]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, outputLaw_def,
      mul_one, negMulLog, log_one]
    linarith [log_pos one_lt_two]
  · rw [channelMutualInformation_eq_entropy_sub (fun _ ↦ by norm_num) hW]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, outputLaw_def,
      mul_one, negMulLog, Fintype.card_fin, Nat.cast_one, log_one, one_div, log_inv]
    linarith [log_pos one_lt_two]

end Checks

end TauCeti
