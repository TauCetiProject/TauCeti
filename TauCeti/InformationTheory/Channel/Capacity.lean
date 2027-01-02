/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.Channel.Defs
public import TauCeti.InformationTheory.LabelEntropy.MutualInformation
public import TauCeti.Probability.Kernel.Matrix.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.ProbabilityMassFunction.StdSimplex

/-!
# Discrete memoryless channels, mutual information and capacity

A discrete channel from finite `A` to finite `B` is `W : A → B → ℝ` with `TauCeti.IsChannel W`.
For `p : A → ℝ`, `TauCeti.jointMeasure p W` assigns mass `ENNReal.ofReal (p a * W a b)` to `(a, b)`,
and `TauCeti.channelMutualInformation p W` is
`TauCeti.finiteMutualInformation (jointMeasure p W) Prod.fst Prod.snd`, in nats.

## Main definitions

* `TauCeti.jointMeasure`, `TauCeti.outputLaw`, `TauCeti.informationDensity`: joint measure with
  masses `ENNReal.ofReal (p a * W a b)`, output law `b ↦ ∑ a, p a * W a b`, and information density.
* `TauCeti.channelMutualInformation`, `TauCeti.channelCapacity`: mutual information and capacity.
* `TauCeti.IsChannel.rowPMF`, `TauCeti.IsChannel.toKernel`: row PMFs and Markov kernel of `W`.

## Main results

* `TauCeti.isProbabilityMeasure_jointMeasure`, `TauCeti.map_fst_jointMeasure`,
  `TauCeti.map_snd_jointMeasure`: marginals and probability-measure structure.
* `ProbabilityTheory.Kernel.isChannel_toMatrix`, `TauCeti.isChannel_iff_exists_isMarkovKernel`,
  `TauCeti.jointMeasure_eq_compProd`: Markov kernel correspondence and composition-product formula.
* `TauCeti.channelMutualInformation_eq_entropy_sub`, `TauCeti.channelMutualInformation_eq_sum`,
  `TauCeti.channelMutualInformation_nonneg`, `TauCeti.channelMutualInformation_le_min_log_card`,
  `TauCeti.continuous_channelMutualInformation`, `TauCeti.concaveOn_channelMutualInformation`:
  entropy/density formulas, nonnegativity, alphabet bounds, global continuity, and concavity.
* `TauCeti.isGreatest_channelCapacity`, `TauCeti.channelCapacity_nonneg`,
  `TauCeti.channelCapacity_le_min_log_card`: attainment on nonempty alphabets and alphabet bounds.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Theorem 5.3, Definition 18.1, Proposition 18.2, and Theorem 19.9.
* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge, 2003, Ch. 9.
* T. Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*,
  Forum Math. Pi 4 (2016), arXiv:1509.05422, Section 3.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal
namespace TauCeti

/-! ### Joint law, output law and information density -/

section ChannelDefs

variable {A B : Type*} [Fintype A]

/-- The joint measure on `A × B` with point masses `ENNReal.ofReal (p a * W a b)`. -/
def jointMeasure [Fintype B] [MeasurableSpace A] [MeasurableSpace B] (p : A → ℝ) (W : A → B → ℝ) :
    Measure (A × B) :=
  ∑ x : A × B, ENNReal.ofReal (p x.fst * W x.fst x.snd) • Measure.dirac x

/-- The output weight `q b = ∑ a, p a * W a b` produced by passing `p` through `W`. -/
def outputLaw (p : A → ℝ) (W : A → B → ℝ) (b : B) : ℝ := ∑ a, p a * W a b

/-- The information density `i(a; b) = log (W a b / outputLaw p W b)`, in nats. -/
def informationDensity (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) : ℝ :=
  log (W a b / outputLaw p W b)

/-- The mutual information `I(p, W)` of the coordinates under `jointMeasure p W`, in nats. -/
def channelMutualInformation [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    (p : A → ℝ) (W : A → B → ℝ) : ℝ :=
  finiteMutualInformation (jointMeasure p W) Prod.fst Prod.snd

theorem jointMeasure_def [Fintype B] [MeasurableSpace A] [MeasurableSpace B] (p : A → ℝ)
    (W : A → B → ℝ) : jointMeasure p W =
      ∑ x : A × B, ENNReal.ofReal (p x.fst * W x.fst x.snd) • Measure.dirac x := (rfl)

theorem outputLaw_def (p : A → ℝ) (W : A → B → ℝ) (b : B) : outputLaw p W b = ∑ a, p a * W a b :=
  (rfl)

theorem informationDensity_def (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) :
    informationDensity p W a b = log (W a b / outputLaw p W b) := (rfl)

theorem channelMutualInformation_def [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    (p : A → ℝ) (W : A → B → ℝ) : channelMutualInformation p W =
      finiteMutualInformation (jointMeasure p W) Prod.fst Prod.snd := (rfl)

/-- Nonnegative inputs through a nonnegative column `W · b` yield a nonnegative output weight. -/
theorem outputLaw_nonneg {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ} {b : B}
    (hW : ∀ a, 0 ≤ W a b) : 0 ≤ outputLaw p W b := sum_nonneg fun a _ ↦ mul_nonneg (hp a) (hW a)

/-- Passing weights `p` through a table whose rows sum to `1` preserves the total mass. -/
theorem sum_outputLaw [Fintype B] (p : A → ℝ) {W : A → B → ℝ} (hW : ∀ a, ∑ b, W a b = 1) :
    ∑ b, outputLaw p W b = ∑ a, p a := by
  simp only [outputLaw_def]; rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, hW a, mul_one]

/-- Passing an input law through a channel produces a point of the output probability simplex. -/
theorem outputLaw_mem_simplex [Fintype B] {p : A → ℝ} (hp : p ∈ simplex A) {W : A → B → ℝ}
    (hW : IsChannel W) : outputLaw p W ∈ simplex B :=
  mem_simplex_iff.2 ⟨fun b ↦ outputLaw_nonneg (mem_simplex_iff.1 hp).left fun a ↦ hW.nonneg a b,
    (sum_outputLaw p hW.sum_eq_one).trans (mem_simplex_iff.1 hp).right⟩

/-- The output law of a point mass at `a₀` is the row `W a₀`. -/
@[simp] theorem outputLaw_single [DecidableEq A] (a₀ : A) (W : A → B → ℝ) (b : B) :
    outputLaw (Pi.single a₀ 1) W b = W a₀ b := by simp [outputLaw_def, Pi.single_apply]

/-- `jointMeasure p W` is always a finite measure. -/
instance isFiniteMeasure_jointMeasure [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    (p : A → ℝ) (W : A → B → ℝ) : IsFiniteMeasure (jointMeasure p W) := by
  have (x : A × B) : IsFiniteMeasure (ENNReal.ofReal (p x.fst * W x.fst x.snd) • Measure.dirac x) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [jointMeasure_def]; infer_instance

end ChannelDefs

/-! ### Marginals and probability-measure structure of `jointMeasure` -/

section JointLaw

private theorem sum_ofReal_mul_channel {A B : Type*} [Fintype B] (p : A → ℝ) {W : A → B → ℝ}
    {a : A} (hW0 : ∀ b, 0 ≤ W a b) (hW1 : ∑ b, W a b = 1) :
    ∑ b, ENNReal.ofReal (p a * W a b) = ENNReal.ofReal (p a) :=
  (le_or_gt 0 (p a)).elim
    (fun hpa ↦ by rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg hpa (hW0 b),
      ← Finset.mul_sum, hW1, mul_one])
    (fun hpa ↦ by rw [ENNReal.ofReal_of_nonpos hpa.le]
                  exact sum_eq_zero fun b _ ↦
                    ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hpa.le (hW0 b)))

variable {A B : Type*} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]

/-- On measurable singletons, `jointMeasure p W {(a, b)} = ENNReal.ofReal (p a * W a b)`. -/
@[simp] theorem jointMeasure_singleton [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) : jointMeasure p W {(a, b)} =
      ENNReal.ofReal (p a * W a b) := by
  rw [jointMeasure_def, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]

/-- The real mass of `{(a, b)}` under `jointMeasure p W` is `max (p a * W a b) 0`. -/
theorem jointMeasure_real_singleton_eq_max [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) : (jointMeasure p W).real {(a, b)} =
      max (p a * W a b) 0 := by rw [measureReal_def, jointMeasure_singleton, ENNReal.toReal_ofReal']

/-- When `p a` and `W a b` are nonnegative, `(jointMeasure p W).real {(a, b)} = p a * W a b`. -/
theorem jointMeasure_real_singleton [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    {p : A → ℝ} {W : A → B → ℝ} {a : A} {b : B} (hpa : 0 ≤ p a) (hWab : 0 ≤ W a b) :
    (jointMeasure p W).real {(a, b)} = p a * W a b :=
  (jointMeasure_real_singleton_eq_max p W a b).trans (max_eq_left (mul_nonneg hpa hWab))

private theorem map_fst_jointMeasure_eq_sum (p : A → ℝ) (W : A → B → ℝ) :
    (jointMeasure p W).map Prod.fst =
      ∑ a : A, (∑ b, ENNReal.ofReal (p a * W a b)) • Measure.dirac a := by
  rw [jointMeasure_def, Measure.map_finset_sum' measurable_fst.aemeasurable]
  simp_rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ ↦ by dsimp only; exact (Finset.sum_smul ..).symm

private theorem map_snd_jointMeasure_eq_sum (p : A → ℝ) (W : A → B → ℝ) :
    (jointMeasure p W).map Prod.snd =
      ∑ b : B, (∑ a, ENNReal.ofReal (p a * W a b)) • Measure.dirac b := by
  rw [jointMeasure_def, Measure.map_finset_sum' measurable_snd.aemeasurable]
  simp_rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd]
  rw [Fintype.sum_prod_type_right]
  exact sum_congr rfl fun _ _ ↦ by dsimp only; exact (Finset.sum_smul ..).symm

/-- For a channel `W`, the first marginal has masses `ENNReal.ofReal (p a)`. -/
theorem map_fst_jointMeasure (p : A → ℝ) {W : A → B → ℝ} (hW : IsChannel W) :
    (jointMeasure p W).map Prod.fst = ∑ a : A, ENNReal.ofReal (p a) • Measure.dirac a := by
  rw [map_fst_jointMeasure_eq_sum]
  exact sum_congr rfl fun a _ ↦ by rw [sum_ofReal_mul_channel p (hW.nonneg a) (hW.sum_eq_one a)]

/-- For nonnegative `p, W`, the second marginal has masses `ENNReal.ofReal (outputLaw p W b)`. -/
theorem map_snd_jointMeasure {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ}
    (hW : ∀ a b, 0 ≤ W a b) : (jointMeasure p W).map Prod.snd =
      ∑ b : B, ENNReal.ofReal (outputLaw p W b) • Measure.dirac b := by
  rw [map_snd_jointMeasure_eq_sum]; exact sum_congr rfl fun b _ ↦ by
    rw [outputLaw_def, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg (hp a) (hW a b)]

/-- For a channel `W`, the input fibre `Prod.fst ⁻¹' {a}` has mass `ENNReal.ofReal (p a)`. -/
theorem jointMeasure_preimage_fst_singleton [MeasurableSingletonClass A] (p : A → ℝ)
    {W : A → B → ℝ} (hW : IsChannel W) (a : A) :
    jointMeasure p W (Prod.fst ⁻¹' {a}) = ENNReal.ofReal (p a) := by
  rw [← Measure.map_apply measurable_fst (measurableSet_singleton a), map_fst_jointMeasure p hW,
    ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]

/-- For nonnegative `p` and `W · b`, `Prod.snd ⁻¹' {b}` has mass `ofReal (outputLaw p W b)`. -/
theorem jointMeasure_preimage_snd_singleton [MeasurableSingletonClass B] {p : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ} {b : B} (hW : ∀ a, 0 ≤ W a b) :
    jointMeasure p W (Prod.snd ⁻¹' {b}) = ENNReal.ofReal (outputLaw p W b) := by
  rw [← Measure.map_apply measurable_snd (measurableSet_singleton b), map_snd_jointMeasure_eq_sum,
    ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton, outputLaw_def,
    ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg (hp a) (hW a)]

/-- For a channel `W` and `0 ≤ p a`, the real mass of `Prod.fst ⁻¹' {a}` is `p a`. -/
theorem jointMeasure_real_preimage_fst_singleton [MeasurableSingletonClass A] {p : A → ℝ}
    {W : A → B → ℝ} (hW : IsChannel W) {a : A} (hpa : 0 ≤ p a) :
    (jointMeasure p W).real (Prod.fst ⁻¹' {a}) = p a := by
  rw [measureReal_def, jointMeasure_preimage_fst_singleton p hW a, ENNReal.toReal_ofReal hpa]

/-- For nonnegative `p` and `W · b`, the real mass of `Prod.snd ⁻¹' {b}` is `outputLaw p W b`. -/
theorem jointMeasure_real_preimage_snd_singleton [MeasurableSingletonClass B] {p : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ} {b : B} (hW : ∀ a, 0 ≤ W a b) :
    (jointMeasure p W).real (Prod.snd ⁻¹' {b}) = outputLaw p W b := by
  rw [measureReal_def, jointMeasure_preimage_snd_singleton hp hW,
    ENNReal.toReal_ofReal (outputLaw_nonneg hp hW)]

/-- For nonnegative `p` and channel `W`, `jointMeasure p W Set.univ = ENNReal.ofReal (∑ a, p a)`. -/
theorem jointMeasure_univ {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) {W : A → B → ℝ} (hW : IsChannel W) :
    jointMeasure p W Set.univ = ENNReal.ofReal (∑ a, p a) := by
  simp only [jointMeasure_def, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, Fintype.sum_prod_type]
  rw [sum_congr rfl fun a _ ↦ sum_ofReal_mul_channel p (hW.nonneg a) (hW.sum_eq_one a),
    ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp a]

/-- For `p ∈ simplex A` and a channel `W`, `jointMeasure p W` is a probability measure. -/
theorem isProbabilityMeasure_jointMeasure {p : A → ℝ} (hp : p ∈ simplex A) {W : A → B → ℝ}
    (hW : IsChannel W) : IsProbabilityMeasure (jointMeasure p W) :=
  ⟨by rw [jointMeasure_univ (mem_simplex_iff.1 hp).left hW, (mem_simplex_iff.1 hp).right,
    ENNReal.ofReal_one]⟩

end JointLaw

/-! ### Correspondence with Markov kernels -/

end TauCeti

namespace ProbabilityTheory.Kernel

/-- The real transition matrix of a Markov kernel into a finite measurable-singleton space is a
channel. -/
theorem isChannel_toMatrix {A B : Type*} [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass B] (κ : Kernel A B) [IsMarkovKernel κ] :
    TauCeti.IsChannel fun a b ↦ (κ.toMatrix a b : ℝ) := by
  simpa [Kernel.toMatrix_apply, ENNReal.coe_toNNReal_eq_toReal] using
    TauCeti.isChannel_toReal κ.toPMF

end ProbabilityTheory.Kernel

namespace TauCeti

section MarkovKernel

variable {A B : Type*} [Fintype B]

/-- The probability mass function given by row `a` of a channel `W`. -/
def IsChannel.rowPMF {W : A → B → ℝ} (hW : IsChannel W) (a : A) : PMF B :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.2
    ⟨hW.nonneg a, hW.sum_eq_one a⟩).choose.toPMF

/-- The weights of `hW.rowPMF a` are `ENNReal.ofReal (W a b)`. -/
@[simp] theorem IsChannel.rowPMF_apply {W : A → B → ℝ} (hW : IsChannel W) (a : A) (b : B) :
    hW.rowPMF a b = ENNReal.ofReal (W a b) :=
  (Convexity.StdSimplex.toPMF_apply _ b).trans <| congrArg ENNReal.ofReal <|
    congrFun (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.2
      ⟨hW.nonneg a, hW.sum_eq_one a⟩).choose_spec b

variable [MeasurableSpace A] [MeasurableSpace B]

/-- The Markov kernel associated with a channel `W`, constructed via `Kernel.ofPMF`. -/
def IsChannel.toKernel [DiscreteMeasurableSpace A] {W : A → B → ℝ} (hW : IsChannel W) :
    Kernel A B := Kernel.ofPMF hW.rowPMF

instance IsChannel.isMarkovKernel_toKernel [DiscreteMeasurableSpace A] {W : A → B → ℝ}
    (hW : IsChannel W) : IsMarkovKernel hW.toKernel := inferInstanceAs (IsMarkovKernel (.ofPMF _))

/-- The singleton transition masses of `hW.toKernel` are `ENNReal.ofReal (W a b)`. -/
@[simp] theorem IsChannel.toKernel_apply_singleton [DiscreteMeasurableSpace A]
    [MeasurableSingletonClass B] {W : A → B → ℝ} (hW : IsChannel W) (a : A) (b : B) :
    hW.toKernel a {b} = ENNReal.ofReal (W a b) := by simp [IsChannel.toKernel]

/-- Reading the transition matrix of `hW.toKernel` recovers `W` as an `ℝ≥0`-valued matrix. -/
@[simp] theorem IsChannel.toMatrix_toKernel [DiscreteMeasurableSpace A] [MeasurableSingletonClass B]
    {W : A → B → ℝ} (hW : IsChannel W) : hW.toKernel.toMatrix = fun a b ↦ Real.toNNReal (W a b) :=
  funext fun _ ↦ funext fun _ ↦ by simp [Kernel.toMatrix_apply, ENNReal.ofReal]

/-- Reading the transition matrix of `hW.toKernel` recovers the channel `W` entrywise as reals. -/
theorem IsChannel.toMatrix_toKernel_apply [DiscreteMeasurableSpace A] [MeasurableSingletonClass B]
    {W : A → B → ℝ} (hW : IsChannel W) (a : A) (b : B) : (hW.toKernel.toMatrix a b : ℝ) = W a b :=
  hW.toMatrix_toKernel.symm ▸ Real.coe_toNNReal _ (hW.nonneg a b)

/-- A table `W : A → B → ℝ` is a channel iff it is the real transition matrix of a Markov kernel. -/
theorem isChannel_iff_exists_isMarkovKernel [DiscreteMeasurableSpace A]
    [MeasurableSingletonClass B] {W : A → B → ℝ} :
    IsChannel W ↔ ∃ κ : Kernel A B, IsMarkovKernel κ ∧ ∀ a b, (κ.toMatrix a b : ℝ) = W a b :=
  ⟨fun hW ↦ ⟨hW.toKernel, inferInstance, hW.toMatrix_toKernel_apply⟩,
    fun ⟨κ, _, hEq⟩ ↦ by convert κ.isChannel_toMatrix using 1; funext a b; exact (hEq a b).symm⟩

/-- For a channel `W`, `jointMeasure p W` is the composition-product of the atomic input measure
with masses `ENNReal.ofReal (p a)` and the channel Markov kernel `hW.toKernel`. -/
theorem jointMeasure_eq_compProd [Fintype A] [DiscreteMeasurableSpace A]
    (p : A → ℝ) {W : A → B → ℝ} (hW : IsChannel W) :
    jointMeasure p W = (∑ a : A, ENNReal.ofReal (p a) • Measure.dirac a) ⊗ₘ hW.toKernel := by
  let ν : Measure A := ∑ a : A, ENNReal.ofReal (p a) • Measure.dirac a
  have (a : A) : IsFiniteMeasure (ENNReal.ofReal (p a) • Measure.dirac a) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ν := inferInstance
  refine Measure.ext fun s hs ↦ ?_
  calc jointMeasure p W s
      = ∑ a : A, ENNReal.ofReal (p a) * hW.toKernel a (Prod.mk a ⁻¹' s) := by
        simp only [jointMeasure_def, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
          Measure.dirac_apply' _ hs, smul_eq_mul, Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [IsChannel.toKernel, Kernel.ofPMF_apply, PMF.toMeasure_apply (hW.rowPMF a)
          (measurable_prodMk_left hs), tsum_fintype, Finset.mul_sum]
        exact sum_congr rfl fun b _ ↦ by
          by_cases hab : (a, b) ∈ s
          · rw [Set.indicator_of_mem hab, Set.indicator_of_mem (show b ∈ Prod.mk a ⁻¹' s from hab),
              Pi.one_apply, mul_one, IsChannel.rowPMF_apply, mul_comm (p a),
              ENNReal.ofReal_mul (hW.nonneg a b), mul_comm]
          · simp [hab]
    _ = (ν ⊗ₘ hW.toKernel) s := by
        rw [Measure.compProd_apply hs, show ν = ∑ a : A, ENNReal.ofReal (p a) • Measure.dirac a
          from rfl, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
        exact sum_congr rfl fun a _ ↦ by rw [lintegral_smul_measure,
          lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs), smul_eq_mul]

end MarkovKernel

/-! ### Formulas, bounds, continuity and concavity of mutual information -/

section MutualInformation

private theorem measureReal_preimage_prod_eq_atom {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure (A × B)) :
    (∀ a, μ.real (Prod.fst ⁻¹' {a}) = μ.real (measurableAtom a ×ˢ Set.univ)) ∧
      (∀ b, μ.real (Prod.snd ⁻¹' {b}) = μ.real (Set.univ ×ˢ measurableAtom b)) ∧
      (∀ a b, μ.real ((fun ω : A × B ↦ (ω.fst, ω.snd)) ⁻¹' {(a, b)}) =
        μ.real (measurableAtom a ×ˢ measurableAtom b)) := by
  have hprod (x : A) (y : B) : measurableAtom (x, y) = measurableAtom x ×ˢ measurableAtom y :=
    Set.Subset.antisymm (fun ⟨_, _⟩ hxy ↦
      ⟨Set.mem_iInter₂.2 fun _ hxs ↦ Set.mem_iInter.2 fun hs ↦
          mem_of_mem_measurableAtom hxy (measurable_fst hs) hxs,
        Set.mem_iInter₂.2 fun _ hyt ↦ Set.mem_iInter.2 fun ht ↦
          mem_of_mem_measurableAtom hxy (measurable_snd ht) hyt⟩) fun ⟨_, _⟩ ⟨hx', hy'⟩ ↦
      Set.mem_iInter₂.2 fun _ hs ↦ Set.mem_iInter.2 fun hsm ↦
        mem_of_mem_measurableAtom hx' (measurable_prodMk_right hsm)
          (mem_of_mem_measurableAtom hy' (measurable_prodMk_left hsm) hs)
  have hhull {s t : Set (A × B)} (hst : s ⊆ t) (ht : ∀ x ∈ t, ∃ y ∈ s, x ∈ measurableAtom y) :
      μ.real s = μ.real t :=
    let ⟨_, hsu, hu, heq⟩ := exists_measurable_superset μ s
    congrArg ENNReal.toReal <| le_antisymm (measure_mono hst) (heq ▸ measure_mono fun x hx ↦
      let ⟨_, hys, hxy⟩ := ht x hx; measurableAtom_subset hu (hsu hys) hxy)
  exact ⟨fun a ↦ hhull (fun _ hx ↦ ⟨(Set.mem_singleton_iff.1 hx) ▸ mem_measurableAtom_self a,
      trivial⟩) fun ⟨_, y⟩ ⟨hx, _⟩ ↦ ⟨(a, y), rfl, (hprod a y).symm ▸ ⟨hx,
        mem_measurableAtom_self _⟩⟩,
    fun b ↦ hhull (fun _ hy ↦ ⟨trivial, (Set.mem_singleton_iff.1 hy) ▸ mem_measurableAtom_self b⟩)
      fun ⟨x, _⟩ ⟨_, hy⟩ ↦ ⟨(x, b), rfl, (hprod x b).symm ▸ ⟨mem_measurableAtom_self _, hy⟩⟩,
    fun a b ↦ hhull (fun ⟨_, _⟩ h ↦ let ⟨hx, hy⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h)
      ⟨hx ▸ mem_measurableAtom_self _, hy ▸ mem_measurableAtom_self _⟩)
      fun _ hx ↦ ⟨(a, b), rfl, (hprod a b).symm ▸ hx⟩⟩

private theorem atom_proj_preimage {α : Type*} [Fintype α] [MeasurableSpace α]
    [DecidableEq (Set α)] (s : Finset.univ.image (measurableAtom (β := α))) :
    (fun a : α ↦ (⟨measurableAtom a, mem_image_of_mem _ (mem_univ a)⟩ :
      Finset.univ.image (measurableAtom (β := α)))) ⁻¹' {s} = s.val ∧ MeasurableSet s.val ∧
      1 ≤ (#(Finset.univ.filter fun a : α ↦ measurableAtom a = s.val) : ℝ) :=
  let ⟨a, _, ha⟩ := mem_image.1 s.property
  ⟨Set.ext fun x ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, ← ha]
    exact ⟨fun h ↦ h ▸ mem_measurableAtom_self x, measurableAtom_eq_of_mem⟩,
    ha ▸ .measurableAtom_of_countable a,
    Nat.one_le_cast.2 (card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ a, ha⟩⟩)⟩

private theorem sum_atom_const {α : Type*} [Fintype α] [MeasurableSpace α]
    [DecidableEq (Set α)] (f : Set α → ℝ) : ∑ a : α, f (measurableAtom a) =
      ∑ s : Finset.univ.image (measurableAtom (β := α)),
        (#(Finset.univ.filter fun a : α ↦ measurableAtom a = s.val) : ℝ) * f s.val := by
  rw [← Finset.sum_fiberwise Finset.univ (fun a : α ↦ (⟨measurableAtom a,
    mem_image_of_mem _ (mem_univ a)⟩ : Finset.univ.image (measurableAtom (β := α))))]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_congr rfl fun _ ha ↦ congrArg f (congrArg Subtype.val (mem_filter.1 ha).right),
    Finset.sum_const, nsmul_eq_mul]; congr 3; ext a; simp [Subtype.ext_iff]

private theorem weighted_negMulLog_le_left {I J : Type*} [Fintype I] [Fintype J]
    {k : I → ℝ} {l : J → ℝ} {r : I → J → ℝ} (hk : ∀ i, 1 ≤ k i) (hl : ∀ j, 1 ≤ l j)
    (hr0 : ∀ i j, 0 ≤ r i j) (hr1 : ∀ i j, r i j ≤ 1) :
    ∑ i, k i * negMulLog (∑ j, r i j) + ∑ j, l j * negMulLog (∑ i, r i j) -
        ∑ i, ∑ j, k i * l j * negMulLog (r i j) ≤ ∑ i, negMulLog (∑ j, r i j) := by
  have h1 : ∑ i, (k i - 1) * negMulLog (∑ j, r i j) ≤ ∑ i, ∑ j, (k i - 1) * negMulLog (r i j) :=
    sum_le_sum fun i _ ↦ by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (le_sum_of_subadditive_on_pred
        negMulLog (0 ≤ ·) negMulLog_zero.le (fun _ _ ↦ negMulLog_add_le) (fun _ _ ↦ add_nonneg)
        (r i) fun _ _ ↦ hr0 i _) (sub_nonneg.2 (hk i))
  have h2 : ∑ j, l j * negMulLog (∑ i, r i j) ≤ ∑ i, ∑ j, l j * negMulLog (r i j) := by
    rw [Finset.sum_comm]; exact sum_le_sum fun j _ ↦ by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (le_sum_of_subadditive_on_pred
        negMulLog (0 ≤ ·) negMulLog_zero.le (fun _ _ ↦ negMulLog_add_le) (fun _ _ ↦ add_nonneg)
        (fun i ↦ r i j) fun _ _ ↦ hr0 _ j) (zero_le_one.trans (hl j))
  have h3 : ∑ i, ∑ j, (k i - 1) * negMulLog (r i j) + ∑ i, ∑ j, l j * negMulLog (r i j) ≤
      ∑ i, ∑ j, k i * l j * negMulLog (r i j) := by
    simp only [← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 (hk i)) (sub_nonneg.2 (hl j)))
        (negMulLog_nonneg (hr0 i j) (hr1 i j)); linarith
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at h1 h3; linarith

variable {A B : Type*} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]

private theorem continuous_jointMeasure_real (W : A → B → ℝ) (s : Set (A × B)) :
    Continuous fun p : A → ℝ ↦ (jointMeasure p W).real s := by
  classical
  let t : Set (A × B) := ⋃ x ∈ s, measurableAtom x
  have ht : MeasurableSet t :=
    MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ .measurableAtom_of_countable x
  have hst (p : A → ℝ) : jointMeasure p W s = jointMeasure p W t :=
    let ⟨u, hsu, hu, heq⟩ := exists_measurable_superset (jointMeasure p W) s
    le_antisymm (measure_mono fun x hx ↦ Set.mem_biUnion hx (mem_measurableAtom_self x))
      (heq ▸ measure_mono (Set.iUnion₂_subset fun x hx ↦ measurableAtom_subset hu (hsu hx)))
  have hval (p : A → ℝ) : (jointMeasure p W).real s =
      ∑ x ∈ Finset.univ.filter (· ∈ t), max (p x.fst * W x.fst x.snd) 0 := by
    rw [measureReal_def, hst, jointMeasure_def, FunLike.coe_sum, Finset.sum_apply,
      ENNReal.toReal_sum fun x _ ↦ by by_cases hx : x ∈ t <;> simp [Measure.dirac_apply' _ ht, hx],
      ← Finset.sum_filter_of_ne (p := (· ∈ t))]
    · exact sum_congr rfl fun x hx ↦ by
        simp [Measure.dirac_apply' _ ht, (mem_filter.1 hx).right, ENNReal.toReal_ofReal']
    · intro x _ hx; by_contra hxt; exact hx (by simp [Measure.dirac_apply' _ ht, hxt])
  simp_rw [hval]; exact continuous_finsetSum _ fun x _ ↦
    ((continuous_apply x.fst).mul continuous_const).max continuous_const

private theorem finiteMutualInformation_prod_le_log_card_left (μ : Measure (A × B))
    [IsZeroOrProbabilityMeasure μ] :
    finiteMutualInformation μ Prod.fst Prod.snd ≤ log (Fintype.card A) := by
  classical
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure (μ := μ); · simp [log_natCast_nonneg]
  let IA : Finset (Set A) := Finset.univ.image measurableAtom
  let IB : Finset (Set B) := Finset.univ.image measurableAtom
  let fA : A × B → IA := fun x ↦ ⟨measurableAtom x.fst, mem_image_of_mem _ (mem_univ _)⟩
  let fB : A × B → IB := fun x ↦ ⟨measurableAtom x.snd, mem_image_of_mem _ (mem_univ _)⟩
  have hX (s : IA) : fA ⁻¹' {s} = s.val ×ˢ Set.univ := Set.ext fun ⟨x, _⟩ ↦ by
    simpa only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, fA] using
      Set.ext_iff.1 (atom_proj_preimage s).left x
  have hY (t : IB) : fB ⁻¹' {t} = Set.univ ×ˢ t.val := Set.ext fun ⟨_, y⟩ ↦ by
    simpa only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, fB] using
      Set.ext_iff.1 (atom_proj_preimage t).left y
  have hXm (s : IA) : MeasurableSet (fA ⁻¹' {s}) :=
    hX s ▸ (atom_proj_preimage s).right.left.prod .univ
  have hYm (t : IB) : MeasurableSet (fB ⁻¹' {t}) :=
    hY t ▸ MeasurableSet.univ.prod (atom_proj_preimage t).right.left
  have hcell (s : IA) (t : IB) : fA ⁻¹' {s} ∩ fB ⁻¹' {t} = s.val ×ˢ t.val := by
    rw [hX s, hY t, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
  have hP (s : IA) : ∑ t : IB, μ.real (s.val ×ˢ t.val) = μ.real (s.val ×ˢ Set.univ) := by
    simpa only [← hcell, ← hX s, Set.inter_comm (fA ⁻¹' {s})] using
      sum_measureReal_preimage_singleton_inter (μ := μ) hYm _
  have hQ (t : IB) : ∑ s : IA, μ.real (s.val ×ˢ t.val) = μ.real (Set.univ ×ˢ t.val) := by
    simpa only [← hcell, ← hY t] using sum_measureReal_preimage_singleton_inter (μ := μ) hXm _
  have hsum : ∑ s : IA, ∑ t : IB, μ.real (s.val ×ˢ t.val) = 1 := by
    simpa only [hP, ← hX _] using sum_measureReal_preimage_singleton_eq_one (μ := μ) hXm
  have hAne : Nonempty A := by_contra fun h ↦ by
    rw [not_nonempty_iff] at h
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans (by simp [Set.eq_empty_of_isEmpty _]))
  obtain ⟨hμA, hμB, hμAB⟩ := measureReal_preimage_prod_eq_atom μ
  rw [finiteMutualInformation_def, labelEntropy_def, labelEntropy_def, labelEntropy_def,
    Fintype.sum_prod_type]
  simp_rw [hμA, hμB, hμAB]
  rw [sum_atom_const (fun s ↦ negMulLog (μ.real (s ×ˢ Set.univ))),
    sum_atom_const (fun t ↦ negMulLog (μ.real (Set.univ ×ˢ t))),
    sum_congr rfl fun a _ ↦ sum_atom_const (fun t ↦ negMulLog (μ.real (measurableAtom a ×ˢ t))),
    sum_atom_const (fun s ↦ ∑ t : IB, (#(Finset.univ.filter fun b : B ↦
      measurableAtom b = t.val) : ℝ) * negMulLog (μ.real (s ×ˢ t.val)))]
  simp_rw [← hP, ← hQ, Finset.mul_sum, ← mul_assoc]
  refine (weighted_negMulLog_le_left (fun s ↦ (atom_proj_preimage s).right.right)
    (fun t ↦ (atom_proj_preimage t).right.right) (fun _ _ ↦ measureReal_nonneg)
    (fun _ _ ↦ measureReal_le_one)).trans <| (sum_negMulLog_le (fun _ _ ↦
      sum_nonneg fun _ _ ↦ measureReal_nonneg)).trans ?_
  rw [hsum, negMulLog_one, zero_add, one_mul, Finset.card_univ, Fintype.card_coe]
  exact log_le_log (by exact_mod_cast (Finset.univ_nonempty.image _).card_pos)
    (by exact_mod_cast Finset.card_image_le)

/-- For an input law `p ∈ simplex A` and a channel `W`, `I(p, W) ≤ log |A|`. -/
theorem channelMutualInformation_le_log_card_left {p : A → ℝ} (hp : p ∈ simplex A)
    {W : A → B → ℝ} (hW : IsChannel W) : channelMutualInformation p W ≤ log (Fintype.card A) :=
  have := isProbabilityMeasure_jointMeasure hp hW
  finiteMutualInformation_prod_le_log_card_left (jointMeasure p W)

/-- For an input law `p ∈ simplex A` and a channel `W`, `I(p, W) ≤ log |B|`. -/
theorem channelMutualInformation_le_log_card_right {p : A → ℝ} (hp : p ∈ simplex A)
    {W : A → B → ℝ} (hW : IsChannel W) : channelMutualInformation p W ≤ log (Fintype.card B) := by
  have := isProbabilityMeasure_jointMeasure hp hW; let e : A × B ≃ᵐ B × A := .prodComm
  have : IsProbabilityMeasure ((jointMeasure p W).map e) :=
    ⟨by rw [e.map_apply, Set.preimage_univ, measure_univ]⟩
  rw [show channelMutualInformation p W = finiteMutualInformation ((jointMeasure p W).map e)
      Prod.fst Prod.snd from by
    rw [channelMutualInformation_def, finiteMutualInformation_comm, finiteMutualInformation_def,
      finiteMutualInformation_def]; simp only [labelEntropy_def, measureReal_def, e.map_apply]; rfl]
  exact finiteMutualInformation_prod_le_log_card_left ((jointMeasure p W).map e)

/-- For an input law `p ∈ simplex A` and a channel `W`, `I(p, W) ≤ min (log |A|) (log |B|)`. -/
theorem channelMutualInformation_le_min_log_card {p : A → ℝ} (hp : p ∈ simplex A) {W : A → B → ℝ}
    (hW : IsChannel W) : channelMutualInformation p W ≤ min (log (Fintype.card A))
      (log (Fintype.card B)) :=
  le_min (channelMutualInformation_le_log_card_left hp hW)
    (channelMutualInformation_le_log_card_right hp hW)

/-- For every table `W : A → B → ℝ`, `p ↦ I(p, W)` is continuous on `A → ℝ`. -/
theorem continuous_channelMutualInformation (W : A → B → ℝ) :
    Continuous fun p : A → ℝ ↦ channelMutualInformation p W := by
  have hc (s : Set (A × B)) := continuous_negMulLog.comp (continuous_jointMeasure_real W s)
  simp only [channelMutualInformation_def, finiteMutualInformation_def, labelEntropy_def]
  exact ((continuous_finsetSum _ fun _ _ ↦ hc _).add
    (continuous_finsetSum _ fun _ _ ↦ hc _)).sub (continuous_finsetSum _ fun _ _ ↦ hc _)

/-- For every table `W : A → B → ℝ`, `p ↦ I(p, W)` is continuous on the input simplex. -/
theorem continuousOn_channelMutualInformation (W : A → B → ℝ) :
    ContinuousOn (fun p : A → ℝ ↦ channelMutualInformation p W) (simplex A) :=
  (continuous_channelMutualInformation W).continuousOn

variable [MeasurableSingletonClass A]

/-- A point-mass input law has zero mutual information through every channel. -/
@[simp] theorem channelMutualInformation_single [DecidableEq A] (a₀ : A) {W : A → B → ℝ}
    (hW : IsChannel W) : channelMutualInformation (Pi.single a₀ 1) W = 0 := by
  let μ := jointMeasure (Pi.single a₀ 1) W
  have := isProbabilityMeasure_jointMeasure (single_mem_simplex a₀) hW
  have hfst : labelEntropy μ Prod.fst = 0 := by
    rw [labelEntropy_def]; exact Finset.sum_eq_zero fun a _ ↦ by
      rw [jointMeasure_real_preimage_fst_singleton hW (by by_cases h : a = a₀ <;> simp [h])]
      by_cases h : a = a₀ <;> simp [h]
  have hae : ∀ᵐ x ∂μ, x ∈ Prod.fst ⁻¹' {a₀} := ae_iff.2 <| by
    rw [show {x : A × B | ¬ x ∈ Prod.fst ⁻¹' {a₀}} = (Prod.fst ⁻¹' {a₀})ᶜ from rfl,
      prob_compl_eq_zero_iff (measurable_fst (measurableSet_singleton a₀)),
      jointMeasure_preimage_fst_singleton _ hW, Pi.single_eq_same, ENNReal.ofReal_one]
  have hpair : labelEntropy μ (fun ω : A × B ↦ (ω.fst, ω.snd)) = labelEntropy μ Prod.snd := by
    rw [labelEntropy_pair, labelEntropy_def, Finset.sum_eq_single_of_mem a₀ (mem_univ a₀)]
    · exact sum_congr rfl fun _ _ ↦ congrArg negMulLog <| congrArg ENNReal.toReal <|
        measure_congr <| Filter.eventually_of_mem hae fun _ hx ↦ ⟨fun h ↦ h.right, fun h ↦ ⟨hx, h⟩⟩
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by
        have h0 : μ (Prod.fst ⁻¹' {a}) = 0 := by
          rw [jointMeasure_preimage_fst_singleton _ hW, Pi.single_eq_of_ne ha, ENNReal.ofReal_zero]
        simp [measureReal_def, measure_mono_null Set.inter_subset_left h0]
  rw [channelMutualInformation_def, finiteMutualInformation_def, hfst, hpair, zero_add, sub_self]

private theorem jointMeasure_real_preimage_fst_eq_sum (p : A → ℝ) (W : A → B → ℝ) (a : A) :
    (jointMeasure p W).real (Prod.fst ⁻¹' {a}) = ∑ b, max (p a * W a b) 0 := calc
  (jointMeasure p W).real (Prod.fst ⁻¹' {a}) = ((jointMeasure p W).map Prod.fst {a}).toReal := by
    rw [measureReal_def, Measure.map_apply measurable_fst (measurableSet_singleton a)]
  _ = (∑ b, ENNReal.ofReal (p a * W a b)).toReal := by
    rw [map_fst_jointMeasure_eq_sum, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]
  _ = ∑ b, max (p a * W a b) 0 := by
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]; simp only [ENNReal.toReal_ofReal']

variable [MeasurableSingletonClass B]

omit [MeasurableSingletonClass A] in
private theorem jointMeasure_real_preimage_snd_eq_sum (p : A → ℝ) (W : A → B → ℝ) (b : B) :
    (jointMeasure p W).real (Prod.snd ⁻¹' {b}) = ∑ a, max (p a * W a b) 0 := calc
  (jointMeasure p W).real (Prod.snd ⁻¹' {b}) = ((jointMeasure p W).map Prod.snd {b}).toReal := by
    rw [measureReal_def, Measure.map_apply measurable_snd (measurableSet_singleton b)]
  _ = (∑ a, ENNReal.ofReal (p a * W a b)).toReal := by
    rw [map_snd_jointMeasure_eq_sum, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]
  _ = ∑ a, max (p a * W a b) 0 := by
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]; simp only [ENNReal.toReal_ofReal']

private theorem channelMutualInformation_eq_posPart {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (W : A → B → ℝ) : let Wp : A → B → ℝ := fun a b ↦ max (W a b) 0
    channelMutualInformation p W = (∑ b, negMulLog (∑ a, p a * Wp a b)) +
      ∑ a, p a * (negMulLog (∑ b, Wp a b) - ∑ b, negMulLog (Wp a b)) := by
  intro Wp
  have hmax (a : A) (b : B) : max (p a * W a b) 0 = p a * Wp a b := by
    rw [mul_max_of_nonneg _ _ (hp a), mul_zero]
  have hfst (a : A) : (jointMeasure p W).real (Prod.fst ⁻¹' {a}) = p a * ∑ b, Wp a b := by
    rw [jointMeasure_real_preimage_fst_eq_sum, Finset.mul_sum]
    exact sum_congr rfl fun b _ ↦ hmax a b
  have hsnd (b : B) : (jointMeasure p W).real (Prod.snd ⁻¹' {b}) = ∑ a, p a * Wp a b := by
    rw [jointMeasure_real_preimage_snd_eq_sum]; exact sum_congr rfl fun a _ ↦ hmax a b
  have hpair (a : A) (b : B) : (jointMeasure p W).real (Prod.fst ⁻¹' {a} ∩ Prod.snd ⁻¹' {b}) =
      p a * Wp a b := by
    rw [show (Prod.fst ⁻¹' ({a} : Set A) ∩ Prod.snd ⁻¹' ({b} : Set B) : Set (A × B)) = {(a, b)}
      from by ext ⟨x, y⟩; simp [Prod.ext_iff], jointMeasure_real_singleton_eq_max, hmax]
  rw [channelMutualInformation_def, finiteMutualInformation_def, labelEntropy_pair,
    labelEntropy_def, labelEntropy_def]
  simp only [hfst, hsnd, hpair, negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]; ring

/-- For nonnegative input weights `p` and a channel `W`, `I(p, W)` is the output entropy minus the
`p`-weighted sum of the row entropies: `I(p, W) = H(q) - ∑ a, p a * H(W a)`. -/
theorem channelMutualInformation_eq_entropy_sub {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {W : A → B → ℝ} (hW : IsChannel W) : channelMutualInformation p W =
      (∑ b, negMulLog (outputLaw p W b)) - ∑ a, p a * ∑ b, negMulLog (W a b) := by
  have hWp (a : A) (b : B) : max (W a b) 0 = W a b := max_eq_left (hW.nonneg a b)
  rw [channelMutualInformation_eq_posPart hp W]
  simp only [hWp, hW.sum_eq_one, negMulLog_one, zero_sub, mul_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg, outputLaw_def]

/-- For a channel `W` and nonnegative `p`, `I(p, W)` is the joint-weighted sum of information
density: `I(p, W) = ∑ a, ∑ b, p a * W a b * informationDensity p W a b`. -/
theorem channelMutualInformation_eq_sum {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {W : A → B → ℝ} (hW : IsChannel W) :
    channelMutualInformation p W = ∑ a, ∑ b, p a * W a b * informationDensity p W a b := by
  rw [channelMutualInformation_def, finiteMutualInformation_eq_sum_mul_log
    (fun a ↦ measurable_fst (measurableSet_singleton a))
    (fun b ↦ measurable_snd (measurableSet_singleton b))]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [show (Prod.fst ⁻¹' ({a} : Set A) ∩ Prod.snd ⁻¹' ({b} : Set B) : Set (A × B)) = {(a, b)}
      from by ext ⟨x, y⟩; simp [Prod.ext_iff], jointMeasure_real_singleton (hp a) (hW.nonneg a b),
    jointMeasure_real_preimage_fst_singleton hW (hp a),
    jointMeasure_real_preimage_snd_singleton hp (fun a' ↦ hW.nonneg a' b)]
  rcases eq_or_ne (p a) 0 with hpa | hpa
  · simp [hpa]
  · rw [mul_div_mul_left _ _ hpa, informationDensity_def]

/-- For an input law `p ∈ simplex A` and a channel `W`, the mutual information is nonnegative. -/
theorem channelMutualInformation_nonneg {p : A → ℝ} (hp : p ∈ simplex A) {W : A → B → ℝ}
    (hW : IsChannel W) : 0 ≤ channelMutualInformation p W :=
  have := isProbabilityMeasure_jointMeasure hp hW
  finiteMutualInformation_nonneg (fun a ↦ measurable_fst (measurableSet_singleton a))
    (fun b ↦ measurable_snd (measurableSet_singleton b))

/-- For every table `W : A → B → ℝ`, `p ↦ I(p, W)` is concave on `{p : A → ℝ | ∀ a, 0 ≤ p a}`. -/
theorem concaveOn_channelMutualInformation_nonneg (W : A → B → ℝ) :
    ConcaveOn ℝ {p : A → ℝ | ∀ a, 0 ≤ p a} (fun p ↦ channelMutualInformation p W) := by
  refine ⟨fun p hp q hq u v hu hv _ a ↦ add_nonneg (mul_nonneg hu (hp a)) (mul_nonneg hv (hq a)),
    fun p hp q hq u v hu hv huv ↦ ?_⟩
  let Wp : A → B → ℝ := fun a b ↦ max (W a b) 0
  have hcomb (a : A) : 0 ≤ (u • p + v • q) a :=
    add_nonneg (mul_nonneg hu (hp a)) (mul_nonneg hv (hq a))
  have hlin (f : A → ℝ) : ∑ a, (u • p + v • q) a * f a =
      u * (∑ a, p a * f a) + v * (∑ a, q a * f a) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  have hconc : u * (∑ b, negMulLog (∑ a, p a * Wp a b)) + v * (∑ b, negMulLog (∑ a, q a * Wp a b))
      ≤ ∑ b, negMulLog (∑ a, (u • p + v • q) a * Wp a b) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ ↦ by
      rw [hlin (fun a ↦ Wp a b)]; exact concaveOn_negMulLog.right
        (Set.mem_Ici.2 (sum_nonneg fun a _ ↦ mul_nonneg (hp a) (le_max_right _ _)))
        (Set.mem_Ici.2 (sum_nonneg fun a _ ↦ mul_nonneg (hq a) (le_max_right _ _))) hu hv huv
  have hlin2 := hlin fun a ↦ negMulLog (∑ b, Wp a b) - ∑ b, negMulLog (Wp a b)
  simp only [smul_eq_mul, channelMutualInformation_eq_posPart hp W,
    channelMutualInformation_eq_posPart hq W, channelMutualInformation_eq_posPart hcomb W]
  linarith

/-- For every table `W : A → B → ℝ`, `p ↦ I(p, W)` is concave on `simplex A`. -/
theorem concaveOn_channelMutualInformation (W : A → B → ℝ) :
    ConcaveOn ℝ (simplex A) (fun p ↦ channelMutualInformation p W) :=
  (concaveOn_channelMutualInformation_nonneg W).subset
    (fun _ hp ↦ (mem_simplex_iff.1 hp).left) (convex_simplex A)

end MutualInformation

/-! ### Channel capacity and attainment -/

section Capacity

variable {A B : Type*} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]

/-- The capacity `C(W) = sSup (I(·, W) '' simplex A)` of a channel `W`, in nats. -/
def channelCapacity (W : A → B → ℝ) : ℝ :=
  sSup ((fun p ↦ channelMutualInformation p W) '' simplex A)

theorem channelCapacity_def (W : A → B → ℝ) :
    channelCapacity W = sSup ((fun p ↦ channelMutualInformation p W) '' simplex A) := (rfl)

/-- On an empty input alphabet the simplex is empty, so `channelCapacity W = 0`. -/
@[simp] theorem channelCapacity_of_isEmpty [IsEmpty A] (W : A → B → ℝ) : channelCapacity W = 0 := by
  simp [channelCapacity_def, Set.eq_empty_of_isEmpty (simplex A)]

/-- On a nonempty finite alphabet, `C(W)` is the greatest value of `I(p, W)` on `simplex A`. -/
theorem isGreatest_channelCapacity [Nonempty A] (W : A → B → ℝ) :
    IsGreatest ((fun p ↦ channelMutualInformation p W) '' simplex A) (channelCapacity W) := by
  have hcomp : IsCompact ((fun p ↦ channelMutualInformation p W) '' simplex A) :=
    (isCompact_simplex A).image_of_continuousOn (continuousOn_channelMutualInformation W)
  exact ⟨hcomp.sSup_mem ((simplex_nonempty A).image _), fun _ hx ↦ le_csSup hcomp.bddAbove hx⟩

/-- On a nonempty finite input alphabet, some input law attains the channel capacity. -/
theorem exists_channelMutualInformation_eq_channelCapacity [Nonempty A] (W : A → B → ℝ) :
    ∃ p ∈ simplex A, channelMutualInformation p W = channelCapacity W :=
  let ⟨⟨p, hp, hpeq⟩, _⟩ := isGreatest_channelCapacity W; ⟨p, hp, hpeq⟩

/-- Every input law `p ∈ simplex A` has mutual information at most `C(W)`. -/
theorem channelMutualInformation_le_channelCapacity {p : A → ℝ} (hp : p ∈ simplex A)
    (W : A → B → ℝ) : channelMutualInformation p W ≤ channelCapacity W := by
  have := nonempty_of_mem_simplex hp; exact (isGreatest_channelCapacity W).right ⟨p, hp, rfl⟩

/-- On a nonempty finite input alphabet, `C(W) ≤ c ↔ ∀ p ∈ simplex A, I(p, W) ≤ c`. -/
theorem channelCapacity_le_iff [Nonempty A] (W : A → B → ℝ) {c : ℝ} :
    channelCapacity W ≤ c ↔ ∀ p ∈ simplex A, channelMutualInformation p W ≤ c :=
  ⟨fun hc _ hp ↦ (channelMutualInformation_le_channelCapacity hp W).trans hc, fun h ↦
    let ⟨p, hp, hpeq⟩ := exists_channelMutualInformation_eq_channelCapacity W; hpeq ▸ h p hp⟩

/-- The capacity of every channel is nonnegative (also when the input alphabet is empty). -/
theorem channelCapacity_nonneg [MeasurableSingletonClass A] {W : A → B → ℝ} (hW : IsChannel W) :
    0 ≤ channelCapacity W := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp
  · classical
    obtain ⟨a₀⟩ := hA
    exact (channelMutualInformation_single a₀ hW).symm.trans_le
      (channelMutualInformation_le_channelCapacity (single_mem_simplex a₀) W)

/-- Every channel satisfies `C(W) ≤ min (log |A|) (log |B|)` (also for empty alphabets). -/
theorem channelCapacity_le_min_log_card {W : A → B → ℝ} (hW : IsChannel W) :
    channelCapacity W ≤ min (log (Fintype.card A)) (log (Fintype.card B)) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [channelCapacity_of_isEmpty]; exact le_min (log_natCast_nonneg _) (log_natCast_nonneg _)
  · exact let ⟨_, hp, hpeq⟩ := exists_channelMutualInformation_eq_channelCapacity W
      hpeq ▸ channelMutualInformation_le_min_log_card hp hW

end Capacity

/-! ### Concrete checks and hypothesis sharpness -/

section Checks

private def noiselessBinary : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = b then 1 else 0

private theorem isChannel_noiselessBinary : IsChannel noiselessBinary :=
  ⟨fun _ _ ↦ by simp only [noiselessBinary]; split_ifs <;> norm_num,
    fun a ↦ by fin_cases a <;> simp [noiselessBinary]⟩

private theorem channelMutualInformation_noiselessBinary {p : Fin 2 → ℝ} (hp : ∀ a, 0 ≤ p a) :
    channelMutualInformation p noiselessBinary = negMulLog (p 0) + negMulLog (p 1) := by
  rw [channelMutualInformation_eq_entropy_sub hp isChannel_noiselessBinary]
  simp [Fin.sum_univ_two, outputLaw_def, noiselessBinary]

/-- Noiseless binary channel: `I = log 2` at uniform, `I = h(1/4)` at `(3/4, 1/4)`, non-convex. -/
example : channelMutualInformation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) noiselessBinary = log 2 ∧
    channelMutualInformation ![3 / 4, 1 / 4] noiselessBinary = binEntropy (1 / 4) ∧
    ¬ ConvexOn ℝ (simplex (Fin 2)) (fun p ↦ channelMutualInformation p noiselessBinary) := by
  have h1 : channelMutualInformation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) noiselessBinary = log 2 := by
    rw [channelMutualInformation_noiselessBinary (fun _ ↦ by norm_num)]
    simp only [negMulLog, one_div, log_inv]; ring
  refine ⟨h1, by rw [channelMutualInformation_noiselessBinary (fun a ↦ by fin_cases a <;> norm_num),
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]; norm_num [add_comm], fun hconv ↦ ?_⟩
  have h := hconv.right (single_mem_simplex (0 : Fin 2)) (single_mem_simplex (1 : Fin 2))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [show ((1 / 2 : ℝ) • Pi.single (0 : Fin 2) (1 : ℝ) + (1 / 2 : ℝ) • Pi.single (1 : Fin 2)
      (1 : ℝ)) = fun _ ↦ 1 / 2 from funext fun a ↦ by fin_cases a <;> norm_num [Pi.single_apply],
    channelMutualInformation_single 0 isChannel_noiselessBinary,
    channelMutualInformation_single 1 isChannel_noiselessBinary, h1, smul_eq_mul, mul_zero,
    add_zero] at h; linarith [log_pos one_lt_two]

private def zChannel : Fin 2 → Fin 2 → ℝ :=
  fun a b ↦ if a = 0 then (if b = 0 then 1 else 0) else 1 / 2

private theorem isChannel_zChannel : IsChannel zChannel :=
  ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [zChannel],
    fun a ↦ by fin_cases a <;> norm_num [Fin.sum_univ_two, zChannel]⟩

private theorem channelMutualInformation_zChannel {p : Fin 2 → ℝ} (hp : p ∈ simplex (Fin 2)) :
    channelMutualInformation p zChannel =
      negMulLog (1 - p 1 / 2) + negMulLog (p 1 / 2) - p 1 * log 2 := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  rw [channelMutualInformation_eq_entropy_sub hp0 isChannel_zChannel, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have hp0_eq : p 0 = 1 - p 1 := by rw [Fin.sum_univ_two] at hp1; linarith
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [show outputLaw p zChannel 0 = 1 - p 1 / 2 by
      simp only [outputLaw_def, Fin.sum_univ_two, zChannel]; norm_num; linarith,
    show outputLaw p zChannel 1 = p 1 / 2 by
      simp only [outputLaw_def, Fin.sum_univ_two, zChannel]; norm_num; ring,
    show ∑ b : Fin 2, negMulLog (zChannel 0 b) = 0 by rw [Fin.sum_univ_two]; norm_num [zChannel],
    show ∑ b : Fin 2, negMulLog (zChannel 1 b) = log 2 by
      rw [Fin.sum_univ_two]; simp only [zChannel, h10, ite_false, negMulLog, one_div, log_inv]
      ring]
  ring

private theorem channelMutualInformation_zChannel_le {p : Fin 2 → ℝ} (hp1 : ∑ a, p a = 1) :
    channelMutualInformation p zChannel ≤ log (5 / 4) := by
  have hlog : (0 : ℝ) ≤ log (5 / 4) := log_nonneg (by norm_num)
  by_cases hp0 : ∀ a, 0 ≤ p a
  · set u := p 1 / 2 with hu_def
    have hu0 : 0 ≤ u := by linarith [hp0 1, hu_def]
    have h1u : 0 < 1 - u := by rw [Fin.sum_univ_two] at hp1; linarith [hp0 0, hu_def]
    have hgibbs := neg_log_sum_le_sum_mul_log_div (w := ![4 / 5, 1 / 5])
      (fun i ↦ by fin_cases i <;> norm_num) (mem_simplex_iff.2 ⟨fun i ↦ by
        fin_cases i <;> simp <;> linarith, by rw [Fin.sum_univ_two]; simp⟩ :
        (![1 - u, u] : Fin 2 → ℝ) ∈ simplex (Fin 2))
    rw [show ∑ i : Fin 2, (![4 / 5, 1 / 5] : Fin 2 → ℝ) i = 1 by rw [Fin.sum_univ_two]; norm_num,
      log_one, neg_zero, Fin.sum_univ_two] at hgibbs
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgibbs
    rw [show (1 - u) * log ((1 - u) / (4 / 5)) = -negMulLog (1 - u) - (1 - u) * (2 * log 2 - log 5)
        by rw [log_div h1u.ne' (by norm_num), log_div (by norm_num) (by norm_num), log_four_eq,
          negMulLog]; ring,
      show u * log (u / (1 / 5)) = -negMulLog u + u * log 5 from hu0.eq_or_lt.elim
        (fun h ↦ by simp [← h]) fun h ↦ by rw [log_div h.ne' (by norm_num),
          log_div one_ne_zero (by norm_num), log_one, negMulLog]; ring] at hgibbs
    calc channelMutualInformation p zChannel
        = negMulLog (1 - u) + negMulLog u - (2 * u) * log 2 := by
          rw [channelMutualInformation_zChannel (mem_simplex_iff.2 ⟨hp0, hp1⟩), ← hu_def,
            show p 1 = 2 * u by linarith [hu_def]]
      _ ≤ log 5 - 2 * log 2 := by linarith
      _ = log (5 / 4) := by rw [log_div (by norm_num) (by norm_num), log_four_eq]
  · have hJ : jointMeasure p zChannel = jointMeasure (fun a ↦ max (p a) 0) zChannel :=
      sum_congr rfl fun x _ ↦ congrArg (· • Measure.dirac x) <| (le_or_gt 0 (p x.fst)).elim
        (fun h ↦ by dsimp only; rw [max_eq_left h]) fun h ↦ by
          dsimp only; rw [max_eq_right h.le, zero_mul, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg h.le (isChannel_zChannel.nonneg x.fst x.snd))]
    have h1le (a₀ : Fin 2) (ha : 1 ≤ p a₀) (hz : ∀ a ≠ a₀, max (p a) 0 = 0) :
        channelMutualInformation (fun a ↦ max (p a) 0) zChannel ≤ 0 := by
      rw [channelMutualInformation_eq_entropy_sub (fun _ ↦ le_max_right _ _) isChannel_zChannel]
      have hs (f : Fin 2 → ℝ) : ∑ a, max (p a) 0 * f a = p a₀ * f a₀ := by
        rw [Finset.sum_eq_single_of_mem a₀ (mem_univ a₀) (fun a _ h ↦ by rw [hz a h, zero_mul]),
          max_eq_left (zero_le_one.trans ha)]
      simp_rw [outputLaw_def, hs, negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, isChannel_zChannel.sum_eq_one, one_mul, negMulLog]
      nlinarith [log_nonneg ha]
    rw [channelMutualInformation_def, hJ, ← channelMutualInformation_def]
    rw [Fin.sum_univ_two] at hp1
    rcases lt_or_ge (p 0) 0 with h0 | h0
    · exact (h1le 1 (by linarith) <|
        Fin.forall_fin_two.2 ⟨fun _ ↦ max_eq_right h0.le, fun h ↦ (h rfl).elim⟩).trans hlog
    · have h1 : p 1 < 0 := by_contra fun h1 ↦ hp0 (Fin.forall_fin_two.2 ⟨h0, not_lt.1 h1⟩)
      exact (h1le 0 (by linarith) <|
        Fin.forall_fin_two.2 ⟨fun h ↦ (h rfl).elim, fun _ ↦ max_eq_right h1.le⟩).trans hlog

/-- Z channel: capacity is `log (5/4)` at `(3/5, 2/5)`, strictly above `h(1/4) - (1/2) log 2`. -/
example : channelCapacity zChannel = log (5 / 4) ∧
    channelMutualInformation ![3 / 5, 2 / 5] zChannel = log (5 / 4) ∧
    channelMutualInformation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) zChannel =
      binEntropy (1 / 4) - (1 / 2) * log 2 ∧
    channelMutualInformation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) zChannel < log (5 / 4) := by
  have hopt_mem : (![3 / 5, 2 / 5] : Fin 2 → ℝ) ∈ simplex (Fin 2) := mem_simplex_iff.2
    ⟨fun a ↦ by fin_cases a <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hopt : channelMutualInformation ![3 / 5, 2 / 5] zChannel = log (5 / 4) := by
    rw [channelMutualInformation_zChannel hopt_mem]; simp only [Matrix.cons_val_one, negMulLog]
    norm_num [log_div, log_four_eq]; ring
  have hunif : channelMutualInformation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) zChannel =
      binEntropy (1 / 4) - (1 / 2) * log 2 := by
    rw [channelMutualInformation_zChannel (mem_simplex_iff.2 ⟨fun _ ↦ by norm_num,
      by norm_num [Fin.sum_univ_two]⟩), binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    norm_num [add_comm]
  refine ⟨le_antisymm ((channelCapacity_le_iff zChannel).2 fun _ hp ↦
      channelMutualInformation_zChannel_le (mem_simplex_iff.1 hp).right)
      (hopt ▸ channelMutualInformation_le_channelCapacity hopt_mem zChannel), hopt, hunif, ?_⟩
  rw [hunif, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show negMulLog (1 / 4 : ℝ) + negMulLog (1 - 1 / 4) - (1 / 2) * log 2 = (1 / 4) * log (64 / 27)
      by rw [log_div (by norm_num) (by norm_num), show (64 : ℝ) = 2 ^ 6 by norm_num,
           show (27 : ℝ) = 3 ^ 3 by norm_num, log_pow, log_pow]
         simp only [negMulLog]; norm_num [log_div, log_four_eq]; ring,
    show log (5 / 4 : ℝ) = (1 / 4) * log (625 / 256) by
      rw [show (625 / 256 : ℝ) = (5 / 4) ^ 4 by norm_num, log_pow]; ring]
  exact mul_lt_mul_of_pos_left (log_lt_log (by norm_num) (by norm_num)) (by norm_num)

/-- Sharpness of `[Nonempty A]` in `isGreatest_channelCapacity`, and of `∑ a, p a = 1` in
`channelMutualInformation_nonneg` and `channelMutualInformation_le_min_log_card`. -/
example : let W₀ : Empty → Fin 1 → ℝ := isEmptyElim; let W₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    (IsChannel W₀ ∧ channelCapacity W₀ = 0 ∧ ¬ IsGreatest ((fun p ↦ channelMutualInformation p W₀)
        '' simplex Empty) (channelCapacity W₀)) ∧ (IsChannel W₁ ∧
      channelMutualInformation (fun _ ↦ 2) W₁ < 0 ∧
      log (Fintype.card (Fin 1)) < channelMutualInformation (fun _ ↦ 1 / 2) W₁) := by
  intro W₀ W₁; have hW1 : IsChannel W₁ := ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [W₁]⟩
  exact ⟨⟨⟨fun a ↦ a.elim, fun a ↦ a.elim⟩, channelCapacity_of_isEmpty _, fun ⟨⟨_, hp, _⟩, _⟩ ↦
      (nonempty_of_mem_simplex hp).elim IsEmpty.false⟩, hW1,
    by rw [channelMutualInformation_eq_entropy_sub (fun _ ↦ by norm_num) hW1]
       simpa [outputLaw_def, W₁, negMulLog] using log_pos one_lt_two,
    by rw [channelMutualInformation_eq_entropy_sub (fun _ ↦ by norm_num) hW1]
       simpa [outputLaw_def, W₁, negMulLog] using log_pos one_lt_two⟩

/-- Sharpness of `[MeasurableSingletonClass A]` on indiscrete `Bool` (`⊥`) with `W _ _ = 1 / 2`:
every `p ∈ simplex Bool` has `I(p, W) = -log 2 < 0` and `C(W) < 0`. -/
example : let _ : MeasurableSpace Bool := ⊥; let W : Bool → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    IsChannel W ∧ (∀ p ∈ simplex Bool, channelMutualInformation p W = -log 2) ∧
      channelCapacity W < 0 := by
  intro _ W
  have hW : IsChannel W := ⟨fun _ _ ↦ by norm_num, fun _ ↦ by rw [Fin.sum_univ_two]; norm_num [W]⟩
  have hval (p : Bool → ℝ) (hp : p ∈ simplex Bool) : channelMutualInformation p W = -log 2 := by
    rw [channelMutualInformation_def]; set μ := jointMeasure p W
    obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
    have : IsProbabilityMeasure μ := isProbabilityMeasure_jointMeasure hp hW
    have hsec {u : Set (Bool × Fin 2)} (hu : MeasurableSet u) {a : Bool} {b : Fin 2}
        (hab : (a, b) ∈ u) : Prod.snd ⁻¹' {b} ⊆ u := fun ⟨x, y⟩ hy ↦
      (MeasurableSpace.measurableSet_bot_iff.1 (measurable_prodMk_right hu)).elim
        (fun he ↦ absurd (he ▸ hab) (Set.notMem_empty a))
        (fun he ↦ by cases Set.mem_singleton_iff.1 hy; exact Set.eq_univ_iff_forall.1 he x)
    have hsup {s t : Set (Bool × Fin 2)} (hst : s ⊆ t)
        (ht : ∀ u, MeasurableSet u → s ⊆ u → t ⊆ u) : μ.real s = μ.real t :=
      let ⟨u, hsu, hu, heq⟩ := exists_measurable_superset μ s
      congrArg ENNReal.toReal <| le_antisymm (measure_mono hst) (heq ▸ measure_mono (ht u hu hsu))
    have hfst (a : Bool) : μ.real (Prod.fst ⁻¹' {a}) = 1 :=
      (hsup (Set.subset_univ _) fun _ hu hsu ⟨_, y⟩ _ ↦
        hsec hu (hsu (show (a, y) ∈ Prod.fst ⁻¹' {a} from rfl)) rfl).trans probReal_univ
    have hsnd (b : Fin 2) : μ.real (Prod.snd ⁻¹' {b}) = 1 / 2 := by
      rw [jointMeasure_real_preimage_snd_singleton hp0 (fun a ↦ hW.nonneg a b), outputLaw_def,
        ← Finset.sum_mul, hp1, one_mul]
    have hpair (a : Bool) (b : Fin 2) : μ.real ((fun ω : Bool × Fin 2 ↦ (ω.fst, ω.snd)) ⁻¹'
        {(a, b)}) = 1 / 2 := (hsup (fun ⟨_, _⟩ h ↦ congrArg Prod.snd (Set.mem_singleton_iff.1 h))
      fun _ hu hsu ↦ hsec hu (hsu rfl)).trans (hsnd b)
    simp only [finiteMutualInformation_def, labelEntropy_def, Fintype.sum_prod_type, hfst, hsnd,
      hpair, Fintype.sum_bool, Fin.sum_univ_two, negMulLog, log_one, one_div, log_inv]; ring
  exact ⟨hW, hval, let ⟨p, hp, hpeq⟩ := exists_channelMutualInformation_eq_channelCapacity W
    by rw [← hpeq, hval p hp]; linarith [log_pos one_lt_two]⟩

end Checks

end TauCeti
