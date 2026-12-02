/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
public import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Integrating decaying coefficients on translated unitary subgroups

Over a finite product of groups with left-invariant measures of finite mass on the pulled-back
unit balls, a decay exponent exceeding twice the real dimension of the matrix space pays for
integrability in each factor. A lower bound for the product of translated operator norms extracts
the remaining decay. This bounds each real slice in a Poincaré period before summing over the
arithmetic cosets.

The slice estimate is the analytic step of
`New.Exchange.integrable_translatedCoeff_and_integral_norm_le` in
[lsernau/grh-lean, `New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean`][slices].

[slices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean
-/

public section

open MeasureTheory Module
open scoped Matrix.Norms.L2Operator

namespace Matrix.unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- An a.e. strongly measurable coefficient on a product of left translates `rᵢ ↦ gᵢ jᵢ(rᵢ)` is
integrable over the product measure when its norm is bounded a.e. by `K` times the product of
operator norms to power `-(A + B)`, with `A > 2 * finrank ℝ (Matrix n n 𝕜)` and `B ≥ 0`.
The translated norms must be a.e. measurable and the left-invariant measures must give finite mass
to the pulled-back unit balls. If the product of the norms is at least `t > 0` a.e., the integral
of the coefficient's norm gains a factor of `t ^ (-B)`. -/
theorem integrable_and_integral_norm_le_of_norm_mul_rpow_decay
    {ι : Type*} [Fintype ι] {J : ι → Matrix n n 𝕜}
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, MeasurableMul (G i)]
    (ν : (i : ι) → Measure (G i)) [∀ i, (ν i).IsMulLeftInvariant]
    (hJ : ∀ i, J i ∈ unitary (Matrix n n 𝕜)) (j : (i : ι) → G i →* unitaryGroupOf (J i))
    (g : (i : ι) → unitaryGroupOf (J i))
    (hj : ∀ i, AEMeasurable
      (fun r ↦ ‖((g i * j i r : unitaryGroupOf (J i)) : GL n 𝕜).val‖) (ν i))
    (hν : ∀ i, ν i {r | ‖((j i r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    {E : Type*} [NormedAddCommGroup E] {c : ((i : ι) → G i) → E}
    (hc : AEStronglyMeasurable c (Measure.pi ν))
    {A B K t : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) (hB : 0 ≤ B) (ht : 0 < t)
    (ht_le : ∀ᵐ r ∂Measure.pi ν, t ≤ ∏ i,
      ‖((g i * j i (r i) : unitaryGroupOf (J i)) : GL n 𝕜).val‖)
    (hdecay : ∀ᵐ r ∂Measure.pi ν, ‖c r‖ ≤ K * ∏ i,
      ‖((g i * j i (r i) : unitaryGroupOf (J i)) : GL n 𝕜).val‖ ^ (-(A + B))) :
    Integrable c (Measure.pi ν) ∧
      ∫ r, ‖c r‖ ∂Measure.pi ν ≤ K * t ^ (-B) * ∏ i,
        ((3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
          (ν i).real {r | ‖((j i r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1}) := by
  classical
  let N (i : ι) (r : G i) := ‖((g i * j i r : unitaryGroupOf (J i)) : GL n 𝕜).val‖
  -- Norm sublevel sets exhaust each group and have finite measure by the covering bound.
  have (i : ι) : SigmaFinite (ν i) := by
    refine ⟨⟨⟨fun m : ℕ ↦ {r | N i r ≤ m}, fun _ ↦ trivial, ?_, ?_⟩⟩⟩
    · intro m
      exact (measure_setOf_norm_mul_le_le (ν i) (hJ i) (j i) (g i) (R := m) one_pos).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hν i).lt_top)
    · exact Set.eq_univ_of_forall fun r ↦ Set.mem_iUnion.2 (exists_nat_ge (N i r))
  by_cases hzero : Measure.pi ν = 0
  · have hprod : ∏ i, ν i Set.univ = 0 := by rw [← Measure.pi_univ, hzero]; simp
    obtain ⟨i, hi, hν₀⟩ := Finset.prod_eq_zero_iff.mp hprod
    have hfactor := Measure.measure_univ_eq_zero.mp hν₀
    have hz : (∏ i, (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
        (ν i).real {r | ‖((j i r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1}) = 0 :=
      Finset.prod_eq_zero hi (by simp [hfactor])
    simp [hzero, hz]
  have : (ae (Measure.pi ν)).NeBot := ae_neBot.mpr hzero
  have hK : 0 ≤ K := by
    obtain ⟨r, hr, hd⟩ := (ht_le.and hdecay).exists
    simp only [Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _)] at hd
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hd)
      (Real.rpow_pos_of_pos (ht.trans_le hr) _)
  let w (i : ι) (r : G i) := N i r ^ (-A)
  have hint (i : ι) :=
    integrable_and_integral_norm_mul_rpow_neg_le (ν i) (hJ i) (j i) (g i) (hj i) (hν i) hA
  have hpoint : ∀ᵐ r ∂Measure.pi ν, ‖c r‖ ≤ (K * t ^ (-B)) * ∏ i, w i (r i) := by
    filter_upwards [ht_le, hdecay] with r hr hd
    have hsplit := Real.finsetProd_rpow_add_le Finset.univ (x := fun i ↦ N i (r i))
      (a := -A) (fun _ _ ↦ norm_nonneg _) (neg_nonpos.mpr hB) ht hr
    rw [← neg_add] at hsplit
    exact hd.trans ((mul_le_mul_of_nonneg_left hsplit hK).trans_eq (mul_assoc _ _ _).symm)
  have hprod : Integrable (fun r : (i : ι) → G i ↦ ∏ i, w i (r i)) (Measure.pi ν) :=
    Integrable.fintype_prod_dep fun i ↦ (hint i).1
  have hmajor := hprod.const_mul (K * t ^ (-B))
  have hi := hmajor.mono' hc hpoint
  refine ⟨hi, (integral_mono_ae hi.norm hmajor hpoint).trans ?_⟩
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)) (by positivity)
  · exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  · exact (hint i).2

end Matrix.unitaryGroupOf
