/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.EntropyMethod.T1
public import TauCeti.Topology.EMetricSpace.Pi
import TauCeti.Probability.Concentration.EntropyMethod.Marton
import Mathlib.Analysis.MeanInequalities

/-!
# Tensorization of the transportation inequality T₁

Suppose the factors are standard Borel spaces with jointly measurable extended
pseudometrics. If each law satisfies `T₁(C i)`, the product law satisfies
`T₁(∑ i, C i * c i ^ 2)` for the weighted sum of the coordinate distances. In particular,
weights of Euclidean norm one preserve a common constant. We keep the product measurable
space even for zero weights.

The quadratic transport bound `TauCeti.sum_sq_transport_pi_le` controls the sum of the squares
of the rescaled mean coordinate distances under a single coupling. Cauchy–Schwarz then controls the
mean weighted distance. Neither an optimal coupling nor finite first moments are required.

## References

* R. van Handel, *Probability in High Dimension*, Corollary 4.16, p. 85.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoEMetricSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
  {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] {C : ι → ℝ≥0}

/-- For factors satisfying `T₁(C i)` and positive scales `r i ≥ 2 * C i`, the infimum over
joint couplings of the sum of squared mean coordinate distances divided termwise by `r i`
is at most the relative entropy of the target law with respect to the product law.
The target need not be a product, and the bound is trivial for infinite relative entropy. -/
theorem iInf_sum_sq_lintegral_edist_le_of_satisfiesT1
    (h : ∀ i, SatisfiesT1 (P i) (C i))
    (hd : ∀ i, Measurable fun z : X i × X i ↦ edist z.1 z.2)
    {r : ι → ℝ≥0} (hr₀ : ∀ i, 0 < r i) (hr : ∀ i, 2 * C i ≤ r i)
    (Q : Measure (∀ i, X i)) [IsProbabilityMeasure Q] :
    ⨅ π, ⨅ _ : IsCoupling π (Measure.pi P) Q,
      ∑ i, (r i : ℝ≥0∞)⁻¹ * (∫⁻ z, edist (z.1 i) (z.2 i) ∂π) ^ 2 ≤ klDiv Q (Measure.pi P) := by
  -- Rescale the costs so that the quadratic tensorization uses coefficient one.
  let s (i : ι) := (NNReal.sqrt (r i) : ℝ≥0∞)
  have hs (i : ι) : (s i)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr (NNReal.sqrt_pos.mpr (hr₀ i)).ne')
  refine le_trans ?_ (sum_sq_transport_pi_le (P := P) (C := 1)
    (w := fun i x y ↦ (s i)⁻¹ * edist x y) (fun i ↦ (hd i).const_mul _) ?_ Q)
  · simp only [one_mul, lintegral_const_mul' _ _ (hs _), mul_pow, ← ENNReal.inv_pow,
      s, ← ENNReal.coe_pow, NNReal.sq_sqrt, le_refl]
  intro i ν hν
  by_cases hfin : klDiv ν (P i) = ∞
  · simp [hfin]
  have hi := (h i).apply hfin
  rw [wassersteinEDist_comm (hd i), wassersteinEDist_one_eq_transportCost (hd i),
    transportCost_def, ← ENNReal.rpow_two] at hi
  simp only [ENNReal.iInf_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two] at hi
  have hr' : (r i : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (hr₀ i).ne'
  simp only [one_mul, lintegral_const_mul _ (hd i), mul_pow, ← ENNReal.inv_pow, s,
    ← ENNReal.coe_pow, NNReal.sq_sqrt, ← ENNReal.mul_iInf_of_ne
      (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top) (ENNReal.inv_ne_top.mpr hr')]
  rw [ENNReal.inv_mul_le_iff hr' ENNReal.coe_ne_top]
  exact hi.trans (mul_le_mul_left (by exact_mod_cast hr i) _)

/-- **Tensorization of T₁ for the weighted sum distance.** The product of laws satisfying
`T₁(C i)` satisfies `T₁(∑ i, C i * c i ^ 2)`. In particular a common constant is unchanged
when `∑ i, c i ^ 2 = 1`. -/
theorem SatisfiesT1.pi (h : ∀ i, SatisfiesT1 (P i) (C i))
    (hd : ∀ i, Measurable fun z : X i × X i ↦ edist z.1 z.2) (c : ι → ℝ≥0) :
    @SatisfiesT1 _ (pseudoEMetricSpaceWeightedPi c) _ (Measure.pi P) (∑ i, C i * c i ^ 2) := by
  -- Keep the weighted distance explicit to avoid the supremum distance instance on products.
  let D : PseudoEMetricSpace (∀ i, X i) := pseudoEMetricSpaceWeightedPi c
  rw [satisfiesT1_def]
  intro Q hQ hfin
  let d (i : ι) (z : (∀ i, X i) × (∀ i, X i)) := edist (z.1 i) (z.2 i)
  have hm (i : ι) : Measurable (d i) :=
    (hd i).comp ((measurable_pi_apply i).prodMap (measurable_pi_apply i))
  have hprod : Measurable fun z : (∀ i, X i) × (∀ i, X i) ↦ D.edist z.1 z.2 := by
    simp only [D, pseudoEMetricSpaceWeightedPi_edist]
    exact Finset.measurable_sum _ fun i _ ↦ (hm i).const_mul (c i : ℝ≥0∞)
  rw [@wassersteinEDist_one_eq_transportCost _ _ D.toEDist hprod,
    transportCost_comm (c := fun z ↦ D.edist z.1 z.2) D.edist_comm]
  -- Approach each coefficient from above to include factors with zero constant.
  let B (ε : ℝ≥0) := ∑ i, c i ^ 2 * (2 * C i + ε)
  have hlim : Tendsto (fun ε ↦ (B ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 (B 0 : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp (by unfold B; fun_prop : Continuous B)).continuousWithinAt
  rw [show 2 * (↑(∑ i, C i * c i ^ 2) : ℝ≥0∞) = ↑(B 0) by
    simp [B, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]]
  refine ge_of_tendsto (ENNReal.Tendsto.mul_const hlim (Or.inr hfin)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let r (i : ι) := 2 * C i + ε
  have hr (i : ι) : 0 < r i := add_pos_of_nonneg_of_pos zero_le (Set.mem_Ioi.mp hε)
  have hsq := iInf_sum_sq_lintegral_edist_le_of_satisfiesT1 h hd hr (fun i ↦ le_self_add) Q
  refine le_trans ?_ (mul_le_mul_right hsq (B ε : ℝ≥0∞))
  -- Bundle the two infima so that multiplication by zero also commutes with the infimum.
  have : Nonempty {π // IsCoupling π (Measure.pi P) Q} :=
    ⟨⟨_, isCoupling_prod _ _⟩⟩
  rw [iInf_subtype', ENNReal.mul_iInf (fun ht ↦ (ENNReal.coe_ne_top ht).elim)]
  refine le_iInf fun ⟨π, hπ⟩ ↦ ?_
  refine (pow_le_pow_left₀ zero_le (transportCost_le_lintegral hπ _) 2).trans ?_
  let a (i : ι) := ∫⁻ z, d i z ∂π
  have hcost : (∫⁻ z, D.edist z.1 z.2 ∂π) = ∑ i, (c i : ℝ≥0∞) * a i := by
    simp only [D, pseudoEMetricSpaceWeightedPi_edist]
    rw [lintegral_finsetSum _ (fun i _ ↦ (hm i).const_mul (c i : ℝ≥0∞))]
    exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul _ (hm i)
  -- Insert reciprocal square roots in Cauchy–Schwarz to match the rescaled costs.
  let s (i : ι) := (NNReal.sqrt (r i) : ℝ≥0∞)
  have hs (i : ι) : s i ≠ 0 := ENNReal.coe_ne_zero.mpr (NNReal.sqrt_pos.mpr (hr i)).ne'
  have hs₂ (i : ι) : s i ^ 2 = ↑(r i) := by simp [s, ← ENNReal.coe_pow]
  rw [hcost, ENNReal.ofNNReal_finsetSum, ← ENNReal.rpow_two,
    ← ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  simpa only [one_div, ENNReal.rpow_two, mul_assoc,
    ENNReal.mul_inv_cancel_left (hs _) ENNReal.coe_ne_top, mul_pow, ← ENNReal.inv_pow,
    hs₂, ENNReal.coe_mul, ENNReal.coe_pow] using
    ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ (c i : ℝ≥0∞) * s i)
      (fun i ↦ (s i)⁻¹ * a i) Real.HolderConjugate.two_two

end TauCeti
