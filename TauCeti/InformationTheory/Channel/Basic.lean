/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Finite channels and their joint laws

A channel is a real matrix whose rows are probability vectors. For an input law, its joint
law with the output assigns mass `p a * W a b` to `(a, b)`. The output law is the row-vector
product `Matrix.vecMul p (Matrix.of W)`. The information density is the logarithm of the ratio of a
transition probability to its output marginal, and is used in finite-channel coding bounds.

The matrix model agrees with the kernel model. A channel supplies the rows of a Markov kernel
via `ProbabilityTheory.Kernel.ofPMF`, and the joint law is its composition-product with the
input measure.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
  Definition 18.1 in the
  [August 2024 draft](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {A B : Type*}

/-- A channel has nonnegative transition probabilities and each row sums to one. -/
structure IsChannel [Fintype B] (W : A → B → ℝ) : Prop where
  /-- Every transition probability is nonnegative. -/
  nonneg (a : A) (b : B) : 0 ≤ W a b
  /-- The transition probabilities from a fixed input sum to one. -/
  sum_row (a : A) : ∑ b, W a b = 1

section Matrix

variable [Fintype B] [MeasurableSpace A] [MeasurableSpace B]

/-- The singleton masses of a Markov kernel give a real channel matrix. -/
theorem _root_.ProbabilityTheory.Kernel.isChannel_toMatrix [MeasurableSingletonClass B]
    (κ : Kernel A B) [IsMarkovKernel κ] : IsChannel (fun a b ↦ (κ.toMatrix a b : ℝ)) := by
  refine ⟨fun _ _ ↦ NNReal.coe_nonneg _, fun a ↦ ?_⟩
  simpa only [Kernel.toMatrix_apply, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def,
    Finset.coe_univ, probReal_univ] using
    (sum_measureReal_singleton (μ := κ a) (Finset.univ : Finset B))

variable [Countable A] [MeasurableSingletonClass A] {W : A → B → ℝ}

/-- The Markov kernel whose rows are the probability mass functions of a channel. -/
def IsChannel.toKernel (hW : IsChannel W) : Kernel A B :=
  Kernel.ofPMF fun a ↦ PMF.ofFintype (fun b ↦ ENNReal.ofReal (W a b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hW.nonneg a b), hW.sum_row, ENNReal.ofReal_one])

instance (hW : IsChannel W) : IsMarkovKernel hW.toKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- A kernel row assigns an event the sum of its transition probabilities into that event. -/
theorem IsChannel.toKernel_apply (hW : IsChannel W) (a : A) {s : Set B} (hs : MeasurableSet s) :
    hW.toKernel a s = ∑ b, s.indicator (fun y ↦ ENNReal.ofReal (W a y)) b := by
  rw [IsChannel.toKernel, Kernel.ofPMF_apply, PMF.toMeasure_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ s <;> simp [hb]

/-- The kernel associated to a channel has the given transition probabilities. -/
@[simp]
theorem IsChannel.toKernel_apply_singleton [MeasurableSingletonClass B]
    (hW : IsChannel W) (a : A) (b : B) : hW.toKernel a {b} = ENNReal.ofReal (W a b) := by
  simp [IsChannel.toKernel]

/-- Reading back the real entries of the kernel recovers the channel. -/
theorem IsChannel.toMatrix_toKernel_apply [MeasurableSingletonClass B] (hW : IsChannel W)
    (a : A) (b : B) :
    (hW.toKernel.toMatrix a b : ℝ) = W a b := by
  simp [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal, hW.nonneg]

end Matrix

section InformationDensity

variable [Fintype A]

/-- The information density at `(a, b)` is the log ratio of its transition probability to
its output weight. The formula uses the conventions `x / 0 = 0` and `Real.log 0 = 0`. -/
def informationDensity (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) : ℝ :=
  Real.log (W a b / Matrix.vecMul p (Matrix.of W) b)

/-- The information density in terms of the channel and its output law. -/
theorem informationDensity_apply (p : A → ℝ) (W : A → B → ℝ) (a : A) (b : B) :
    informationDensity p W a b = Real.log (W a b / Matrix.vecMul p (Matrix.of W) b) := (rfl)

end InformationDensity

section JointMeasure

variable [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]

/-- The joint measure of the input and output. Each pair carries the nonnegative part of its
joint weight `p a * W a b`. -/
def jointMeasure (p : A → ℝ) (W : A → B → ℝ) : Measure (A × B) :=
  ∑ z : A × B, ENNReal.ofReal (p z.1 * W z.1 z.2) • Measure.dirac z

/-- The joint measure as a sum of weighted Dirac measures. -/
theorem jointMeasure_def (p : A → ℝ) (W : A → B → ℝ) :
    jointMeasure p W = ∑ z : A × B, ENNReal.ofReal (p z.1 * W z.1 z.2) • Measure.dirac z :=
  (rfl)

instance (p : A → ℝ) (W : A → B → ℝ) : IsFiniteMeasure (jointMeasure p W) := by
  classical
  constructor
  simp [jointMeasure_def, ← Measure.sum_fintype, tsum_fintype]

/-- The first marginal of the joint measure is the input measure. -/
theorem fst_jointMeasure (p : A → ℝ) {W : A → B → ℝ} (hW : IsChannel W) :
    (jointMeasure p W).fst = ∑ a, ENNReal.ofReal (p a) • Measure.dirac a := by
  rw [Measure.fst, jointMeasure_def, Measure.map_finset_sum' measurable_fst.aemeasurable,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst,
    ← Finset.sum_smul]
  simp [ENNReal.ofReal_mul' (hW.nonneg a _), ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hW.nonneg a b), hW.sum_row]

/-- The joint measure of an input probability vector and channel is a probability measure. -/
theorem isProbabilityMeasure_jointMeasure {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hp₁ : ∑ a, p a = 1) {W : A → B → ℝ} (hW : IsChannel W) :
    IsProbabilityMeasure (jointMeasure p W) := by
  constructor
  rw [← Measure.fst_univ, fst_jointMeasure p hW]
  simp [← Measure.sum_fintype, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp a), hp₁]

/-- The joint law is the composition-product of the input measure and the channel kernel. -/
theorem jointMeasure_eq_compProd [MeasurableSingletonClass A] (p : A → ℝ) {W : A → B → ℝ}
    (hW : IsChannel W) :
    jointMeasure p W =
      (∑ a, ENNReal.ofReal (p a) • Measure.dirac a) ⊗ₘ hW.toKernel := by
  let μ : Measure A := ∑ a, ENNReal.ofReal (p a) • Measure.dirac a
  have hμdef : (∑ a, ENNReal.ofReal (p a) • Measure.dirac a) = μ := rfl
  have hμ (a : A) : μ {a} = ENNReal.ofReal (p a) := by
    simp only [μ, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]
  let : SFinite μ := by
    dsimp only [μ]
    rw [← Measure.sum_fintype]
    infer_instance
  ext s hs
  rw [hμdef, jointMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype,
    Measure.compProd_apply hs, lintegral_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hμ, hW.toKernel_apply a (hs.preimage measurable_prodMk_left), Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : (a, b) ∈ s <;>
    simp [Measure.dirac_apply' _ hs, hab, ENNReal.ofReal_mul' (hW.nonneg a b), mul_comm]

/-- The real singleton masses of the first marginal are the nonnegative input weights. -/
@[simp]
theorem fst_jointMeasure_real_singleton [MeasurableSingletonClass A] {p : A → ℝ}
    {W : A → B → ℝ} (hW : IsChannel W) {a : A} (ha : 0 ≤ p a) :
    (jointMeasure p W).fst.real {a} = p a := by
  rw [fst_jointMeasure p hW, ← Measure.sum_fintype, measureReal_def,
    Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal ha]

/-- The joint mass of a singleton is the input weight times its transition probability. -/
@[simp]
theorem jointMeasure_apply_singleton [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (p : A → ℝ) (W : A → B → ℝ) (z : A × B) :
    jointMeasure p W {z} = ENNReal.ofReal (p z.1 * W z.1 z.2) := by
  rw [jointMeasure_def, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]

/-- A nonnegative joint weight is the real mass of its singleton. -/
@[simp]
theorem jointMeasure_real_singleton [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    {p : A → ℝ} {W : A → B → ℝ} {z : A × B}
    (hz : 0 ≤ p z.1 * W z.1 z.2) :
    (jointMeasure p W).real {z} = p z.1 * W z.1 z.2 := by
  rw [measureReal_def, jointMeasure_apply_singleton, ENNReal.toReal_ofReal hz]

/-- Real mass on a measurable event is the sum of its nonnegative joint weights. -/
theorem jointMeasure_real_apply {p : A → ℝ} {W : A → B → ℝ} {s : Set (A × B)}
    (hs : MeasurableSet s) (h : ∀ z ∈ s, 0 ≤ p z.1 * W z.1 z.2) :
    (jointMeasure p W).real s = ∑ z, s.indicator (fun x ↦ p x.1 * W x.1 x.2) z := by
  have hnonneg (z : A × B) : 0 ≤ s.indicator (fun x ↦ p x.1 * W x.1 x.2) z := by
    by_cases hz : z ∈ s <;> simp [hz, h]
  rw [measureReal_def, jointMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ hs,
    tsum_fintype, ← ENNReal.toReal_ofReal (Finset.sum_nonneg (fun z _ ↦ hnonneg z)),
    ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnonneg z)]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : z ∈ s <;> simp [Measure.dirac_apply' _ hs, hz]

/-- Real singleton weights of the second marginal give the output law. -/
@[simp]
theorem snd_jointMeasure_real_singleton [MeasurableSingletonClass B]
    {p : A → ℝ} {W : A → B → ℝ} (b : B)
    (h : ∀ a, 0 ≤ p a * W a b) :
    (jointMeasure p W).snd.real {b} = Matrix.vecMul p (Matrix.of W) b := by
  classical
  have hpre : ∀ z ∈ Prod.snd ⁻¹' ({b} : Set B), 0 ≤ p z.1 * W z.1 z.2 := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    simpa only [hz] using h z.1
  rw [Measure.snd, map_measureReal_apply measurable_snd (measurableSet_singleton _),
    jointMeasure_real_apply ((measurableSet_singleton _).preimage measurable_snd) hpre,
    Fintype.sum_prod_type, Matrix.vecMul_apply_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Set.indicator_apply]

end JointMeasure

end TauCeti
