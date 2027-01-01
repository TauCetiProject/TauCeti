/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.Directional
public import TauCeti.MeasureTheory.Group.Convolution.HaarDirection
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.Additive.GowersNorm.Integrability
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Group.Measure

/-!
# Directional box norms through difference laws

Let `G` be a commutative group with a right-invariant measure `μ`, and let `ν 0, …, ν (k - 1)` be
probability measures on `G`. The directional box inner product along `ν` averages, over a base
point `x` and two independent points `y⁰`, `y¹` of `Measure.pi ν`, the cube
`ω ↦ x + ∑ i, select ω y⁰ y¹ i`. Changing variables to the base point `x + ∑ i, y⁰ i` and the
differences `t = y¹ - y⁰` writes this cube as `ω ↦ x + ω · t`, where `t` now has the product law
of the difference laws `ν i ∗ (ν i).neg`:

`dirBoxInner μ ν f =`
`  ∫ x, ∫ t, ∏ ω, conjPow ω (f ω (x + ω · t)) ∂(Measure.pi fun i ↦ ν i ∗ (ν i).neg) ∂μ`.

When every `ν i` is a Haar direction, that is equal to its difference law, the `2 ^ k`-th power of
the directional box norm is therefore, for `k ≥ 1`, an average over single cubes `x + ω · h` with
`h` drawn from `Measure.pi ν`. For `ν i = μ` this average is the `2 ^ k`-th power of the Gowers
`U^k` norm, and for the uniform measures on finite subgroups it is the `2 ^ k`-th power of the box
norm along these subgroups.

## Main results

* `TauCeti.MeasureTheory.dirBoxInner_eq_integral_integral_conv_neg`: **the alternative formula**
  for the directional box inner product, through the difference laws of the directions.
* `TauCeti.MeasureTheory.dirBoxInner_eq_integral_integral_of_isHaarDirection`,
  `TauCeti.MeasureTheory.dirBoxNorm_pow_of_isHaarDirection`: along Haar directions, the
  directional box inner product and the `2 ^ k`-th power of the directional box norm are averages
  over the cubes `x + ω · h` with `h` drawn from `Measure.pi ν`.

## References

* N. Kravitz, B. Kuca and J. Leng, *Quantitative concatenation for polynomial box norms*, §3.3,
  (21).
-/

public section

open MeasureTheory TauCeti.DiscreteCube

namespace TauCeti.MeasureTheory

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {k : ℕ} (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] (ν : Fin k → Measure G)
  [∀ i, IsProbabilityMeasure (ν i)]

/-- **The alternative formula for the directional box inner product.** For functions in
`L^(2 ^ k)(μ)`, the directional box inner product along `ν` is the average over a base point `x`
and steps `t` drawn from the product of the difference laws `ν i ∗ (ν i).neg` of the cube
products `∏ ω, conjPow ω (f ω (x + ω · t))`. -/
theorem dirBoxInner_eq_integral_integral_conv_neg {f : (Fin k → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    dirBoxInner μ ν f = ∫ x, ∫ t, ∏ ω, conjPow ω (f ω (x + shift ω t))
      ∂(Measure.pi fun i ↦ ν i ∗ (ν i).neg) ∂μ := by
  -- The change of variables `(x, y⁰, y¹) ↦ (x + ∑ i, y⁰ i, y¹ - y⁰)` carries the cube
  -- `x + ∑ i, select ω y⁰ y¹ i` to the cube `x + ω · t`.
  have hT := measurePreserving_add_comp_prod_sub μ ν ν (g := fun y : Fin k → G ↦ ∑ i, y i)
    (by fun_prop)
  have hint := integrable_prod_conjPow_add_shift (μ := μ)
    (P := Measure.pi fun i ↦ ν i ∗ (ν i).neg) (Fintype.card_fin k) hf
  rw [← integral_prod _ hint, dirBoxInner_eq_integral_prod μ ν hf, ← hT.map_eq,
    integral_map hT.measurable.aemeasurable (hT.map_eq ▸ hint.aestronglyMeasurable)]
  simp only [sum_select_eq_sum_add_shift_sub, add_assoc]

/-- **The directional box inner product along Haar directions.** If every direction `ν i` is a
Haar direction, then for functions in `L^(2 ^ k)(μ)` the directional box inner product is the
average over a base point `x` and steps `h` drawn from `Measure.pi ν` of the cube products
`∏ ω, conjPow ω (f ω (x + ω · h))`. -/
theorem dirBoxInner_eq_integral_integral_of_isHaarDirection (hν : ∀ i, (ν i).IsHaarDirection)
    {f : (Fin k → Bool) → G → ℂ} (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    dirBoxInner μ ν f = ∫ x, ∫ h, ∏ ω, conjPow ω (f ω (x + shift ω h)) ∂(Measure.pi ν) ∂μ := by
  simp only [dirBoxInner_eq_integral_integral_conv_neg μ ν hf, fun i ↦ (hν i).conv_neg]

/-- **The directional box norm along Haar directions.** In positive dimension, if every direction
`ν i` is a Haar direction, then for `f` in `L^(2 ^ k)(μ)` the `2 ^ k`-th power of the directional
box norm of `f` is the average over a base point `x` and steps `h` drawn from `Measure.pi ν` of the
cube products `∏ ω, conjPow ω (f (x + ω · h))`. -/
theorem dirBoxNorm_pow_of_isHaarDirection (hk : k ≠ 0) (hν : ∀ i, (ν i).IsHaarDirection)
    {f : G → ℂ} (hf : MemLp f (2 ^ k) μ) :
    ((dirBoxNorm μ ν f ^ 2 ^ k : ℝ) : ℂ) =
      ∫ x, ∫ h, ∏ ω, conjPow ω (f (x + shift ω h)) ∂(Measure.pi ν) ∂μ := by
  rw [ofReal_dirBoxNorm_pow_eq_dirBoxInner μ ν hk,
    dirBoxInner_eq_integral_integral_of_isHaarDirection μ ν hν fun _ ↦ hf]

end TauCeti.MeasureTheory
