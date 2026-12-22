/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
public import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.L2OpNorm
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

/-- Let `c` be an a.e. strongly measurable coefficient on a product of left translates
`rᵢ ↦ gᵢ jᵢ(rᵢ)`. Assume the translated operator norms are a.e. measurable and their product is
at least `t > 0` a.e., and that the left-invariant measures give finite mass to the pulled-back
unit balls. If `‖c‖` is bounded a.e. by `K` times the product of norms to the power `-(A + B)`,
with `A > 2 * finrank ℝ (Matrix n n 𝕜)` and `B ≥ 0`, then `c` is integrable and the integral of
`‖c‖` is at most `K * t ^ (-B)` times the product of the local norm-ball bounds. -/
theorem integrable_and_integral_norm_le_of_norm_mul_rpow_decay
    {ι : Type*} [Fintype ι] {J : ι → Matrix n n 𝕜}
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, MeasurableMul (G i)]
    (ν : (i : ι) → Measure (G i)) [∀ i, (ν i).IsMulLeftInvariant]
    (hJ : ∀ i, J i ∈ unitary (Matrix n n 𝕜)) (j : (i : ι) → G i →* unitaryGroupOf (J i))
    (g : (i : ι) → unitaryGroupOf (J i))
    (hj : ∀ i, AEMeasurable
      (fun r ↦ ‖((g i * j i r : unitaryGroupOf (J i)) : GL n 𝕜).val‖) (ν i))
    (hν : ∀ i, ν i {r | ‖((j i r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    {E : Type*} [SeminormedAddCommGroup E] {c : ((i : ι) → G i) → E}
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
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have (i : ι) : SigmaFinite (ν i) :=
    (ν i).sigmaFinite_of_measure_setOf_norm_sub_one_le_ne_top
      ((unitaryGroupOf (J i)).subtype.comp (j i)) one_pos (hν i)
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
  set w : (i : ι) → G i → ℝ :=
    fun i r ↦ ‖((g i * j i r : unitaryGroupOf (J i)) : GL n 𝕜).val‖ ^ (-A) with hw
  have hint (i : ι) :=
    integrable_and_integral_norm_mul_rpow_neg_le (ν i) (hJ i) (j i) (g i) (hj i) (hν i) hA
  have hpoint : ∀ᵐ r ∂Measure.pi ν, ‖c r‖ ≤ (K * t ^ (-B)) * ∏ i, w i (r i) := by
    filter_upwards [ht_le, hdecay] with r hr hd
    have hsplit := Real.finsetProd_rpow_add_le Finset.univ
      (x := fun i ↦ ‖((g i * j i (r i) : unitaryGroupOf (J i)) : GL n 𝕜).val‖)
      (a := -A) (fun _ _ ↦ norm_nonneg _) (neg_nonpos.mpr hB) ht hr
    rw [← neg_add] at hsplit
    simpa only [hw, mul_assoc] using hd.trans (mul_le_mul_of_nonneg_left hsplit hK)
  have hprod : Integrable (fun r : (i : ι) → G i ↦ ∏ i, w i (r i)) (Measure.pi ν) :=
    Integrable.fintype_prod_dep fun i ↦ by simpa only [hw] using (hint i).1
  have hmajor := hprod.const_mul (K * t ^ (-B))
  have hi := hmajor.mono' hc.norm <| hpoint.mono fun r hr ↦ by
    simpa only [Real.norm_of_nonneg (norm_nonneg (c r))] using hr
  have hcInt := hmajor.mono_eNorm hc <| hpoint.mono fun r hr ↦ by
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hr.trans (le_abs_self _))
  refine ⟨hcInt, (integral_mono_ae hi hmajor hpoint).trans ?_⟩
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)) (by positivity)
  · rw [hw]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  · simpa only [hw] using (hint i).2

end Matrix.unitaryGroupOf
