/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import TauCeti.MeasureTheory.Group.Convolution.Countable
public import TauCeti.Probability.Distributions.Uniform.Action
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Multiplicative random walks on monoids and finite groups

For an s-finite step law `μ` on a measurable monoid `M`, `Measure.multiplicativeWalk μ` is the
Markov transition kernel sending `x` to `x * ξ` with `ξ` of law `μ`. Its `t`-step transitions are
the left-translated multiplicative convolution powers `(μ.mconvPow t).map (x * ·)`. The additive
counterparts `Measure.additiveWalk` and its basic API are generated via `@[to_additive]`.

When `G` is a finite group with measurable singletons, the uniform probability measure
`Measure.uniformOfFinset Finset.univ` is stationary for `μ.multiplicativeWalk`. Because left
translation preserves both total variation and the uniform law, the total variation distance from
`(μ.multiplicativeWalk ^ t) x` to the uniform law does not depend on the starting point `x`, and
the worst-case distance to stationarity `tvToStationary` equals
`tvDist (μ.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2`.

## References

* L. Saloff-Coste, *Random walks on finite groups*, in *Probability on Discrete Structures*,
  Encyclopaedia of Mathematical Sciences, vol. 110, Springer, 2004, §2, pp. 263–271.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, §2.6 and §4.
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
theorem multiplicativeWalk_apply_singleton (μ : Measure G) [SFinite μ] (x y : G) :
    μ.multiplicativeWalk x {y} = μ {x⁻¹ * y} := by
  rw [multiplicativeWalk_apply, ← MeasurableEquiv.coe_mulLeft x,
    (MeasurableEquiv.mulLeft x).map_apply]
  congr 1
  ext b
  simp [eq_inv_mul_iff_mul_eq]

/-- The `n`-step transition mass from `x` to `y` under `multiplicativeWalk μ` is
`μ.mconvPow n {x⁻¹ * y}`. -/
theorem multiplicativeWalk_pow_apply_singleton (μ : Measure G) [SFinite μ] (n : ℕ) (x y : G) :
    (μ.multiplicativeWalk ^ n) x {y} = μ.mconvPow n {x⁻¹ * y} := by
  rw [multiplicativeWalk_pow, multiplicativeWalk_apply_singleton]

end Group

section FiniteGroup

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- The uniform measure on a finite group is invariant for every multiplicative random walk driven
by a probability measure. -/
theorem invariant_multiplicativeWalk_uniformOfFinset (μ : Measure G) [IsProbabilityMeasure μ] :
    μ.multiplicativeWalk.Invariant (Measure.uniformOfFinset Finset.univ) :=
  invariant_multiplicativeWalk_of_isMulRightInvariant μ (Measure.uniformOfFinset Finset.univ)

/-- The total variation distance from the `t`-step walk started at `x` to the uniform law does
not depend on `x`, and equals the distance from `μ.mconvPow t` to the uniform law. -/
theorem tvDist_multiplicativeWalk_pow_uniformOfFinset (μ : Measure G) [SFinite μ] (x : G)
    (t : ℕ) :
    tvDist ((μ.multiplicativeWalk ^ t) x) (Measure.uniformOfFinset Finset.univ) =
      tvDist (μ.mconvPow t) (Measure.uniformOfFinset Finset.univ) := by
  rw [multiplicativeWalk_pow, multiplicativeWalk_apply]
  conv_lhs =>
    rhs
    rw [← map_mul_left_uniformOfFinset x]
  exact (MeasurableEquiv.mulLeft x).tvDist_map (μ.mconvPow t)
    (Measure.uniformOfFinset Finset.univ)

/-- The worst-case normalized distance to stationarity of `μ.multiplicativeWalk` at time `t` is
`tvDist (μ.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2`. -/
theorem tvToStationary_multiplicativeWalk (μ : Measure G) [SFinite μ] (t : ℕ) :
    μ.multiplicativeWalk.tvToStationary (Measure.uniformOfFinset Finset.univ) t =
      tvDist (μ.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2 := by
  rw [Kernel.tvToStationary_def]
  simp_rw [tvDist_multiplicativeWalk_pow_uniformOfFinset]
  exact ciSup_const

/-- The normalized total variation distance from a convolution power of a point mass to the
uniform law on a finite group is `1 - |G|⁻¹` at every time. -/
theorem tvDist_mconvPow_dirac_uniformOfFinset (σ : G) (t : ℕ) :
    tvDist ((Measure.dirac σ).mconvPow t) (Measure.uniformOfFinset (Finset.univ : Finset G)) / 2 =
      1 - (Fintype.card G : ℝ)⁻¹ := by
  rw [mconvPow_dirac, tvDist_dirac_left, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- A convolution power of a point mass equals the uniform law in total variation if and only if
the group is trivial. -/
theorem tvDist_mconvPow_dirac_uniformOfFinset_eq_zero_iff (σ : G) (t : ℕ) :
    tvDist ((Measure.dirac σ).mconvPow t) (Measure.uniformOfFinset (Finset.univ : Finset G)) / 2 =
        0 ↔
      Subsingleton G := by
  rw [tvDist_mconvPow_dirac_uniformOfFinset, sub_eq_zero, eq_comm,
    inv_eq_one, Nat.cast_eq_one]
  exact ⟨fun h ↦ Fintype.card_le_one_iff_subsingleton.mp h.le,
    fun _ ↦ Fintype.card_eq_one_iff.mpr ⟨1, fun x ↦ Subsingleton.elim x 1⟩⟩

omit [MeasurableSingletonClass G] in
/-- On the trivial group, every convolution power of a probability measure has total variation
distance zero to the uniform law. -/
theorem tvDist_mconvPow_uniformOfFinset_of_subsingleton [Subsingleton G] (μ : Measure G)
    [IsProbabilityMeasure μ] (t : ℕ) :
    tvDist (μ.mconvPow t) (Measure.uniformOfFinset (Finset.univ : Finset G)) / 2 = 0 := by
  rw [(μ.mconvPow t).eq_dirac_of_subsingleton 1,
    (Measure.uniformOfFinset (Finset.univ : Finset G)).eq_dirac_of_subsingleton 1, tvDist_self,
    zero_div]

end FiniteGroup

end MeasureTheory.Measure
