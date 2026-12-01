/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Integrating decaying coefficients on translated unitary subgroups

A power-decaying coefficient pulled back along a translated homomorphism is integrable. Over a
finite product of places, keep one part of the decay exponent for integrability in each factor and
use a lower bound for the product of matrix norms to extract the remaining decay. This gives a
bound for each real slice in a Poincaré period, before summing over the arithmetic cosets.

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

/-- The inverse power of the matrix norm is integrable on a left translate of a subgroup.
Its integral is bounded by the measure of the radius-one matrix ball about the identity times
the covering constant, uniformly in the translate. -/
theorem integrable_and_integral_norm_mul_rpow_neg_le {J : Matrix n n 𝕜} {G : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul G] [TopologicalSpace G] [OpensMeasurableSpace G]
    (ν : Measure G) [ν.IsMulLeftInvariant] (hJ : J ∈ unitary (Matrix n n 𝕜))
    {j : G →* unitaryGroupOf J} (hj : Continuous j)
    (hν : ν {r | ‖((j r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    (g : unitaryGroupOf J) {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    let f := fun r ↦ ‖(((g * j r : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)
    Integrable f ν ∧ ∫ r, f r ∂ν ≤
      (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν.real {r | ‖((j r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  dsimp only
  have h := integrable_norm_mul_rpow_neg ν hJ hj hν g hA
  refine ⟨h, ?_⟩
  have hle := lintegral_norm_mul_rpow_neg_le ν hJ j g hA
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity) h.aestronglyMeasurable]
  have hA₀ : 0 < A := lt_of_le_of_lt (by positivity) hA
  have hC : 0 ≤ (3 : ℝ) ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜)) :=
    div_nonneg (by positivity) (sub_pos.mpr hA).le
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν) hle

/-- Integrate a coefficient over a product of left translates `rᵢ ↦ gᵢ jᵢ(rᵢ)` of homomorphisms
into matrix unitary groups. If the coefficient on the slice is bounded by `K` times the product of
operator norms to power `-(A + B)`, and that product of norms is at least `t > 0`, the absolute
integral gains `t⁻ᴮ`. The exponent `A` pays for the separate integrations; `B` is available for
summing over the translates. -/
theorem integrable_and_integral_norm_translated_coefficient_le
    {ι : Type*} [Fintype ι] {J : ι → Matrix n n 𝕜}
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, MeasurableMul (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, OpensMeasurableSpace (G i)]
    (ν : (i : ι) → Measure (G i)) [∀ i, (ν i).IsMulLeftInvariant] [∀ i, SigmaFinite (ν i)]
    (hJ : ∀ i, J i ∈ unitary (Matrix n n 𝕜)) (j : (i : ι) → G i →* unitaryGroupOf (J i))
    (hj : ∀ i, Continuous (j i)) (g : (i : ι) → unitaryGroupOf (J i))
    (hν : ∀ i, ν i {r | ‖((j i r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    {E : Type*} [NormedAddCommGroup E] {c : ((i : ι) → G i) → E}
    (hc : AEStronglyMeasurable c (Measure.pi ν))
    {A B K t : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) (hB : 0 ≤ B) (ht : 0 < t)
    (ht_le : ∀ r : (i : ι) → G i, t ≤ ∏ i,
      ‖((g i * j i (r i) : unitaryGroupOf (J i)) : GL n 𝕜).val‖)
    (hdecay : ∀ r : (i : ι) → G i, ‖c r‖ ≤ K * ∏ i,
      ‖((g i * j i (r i) : unitaryGroupOf (J i)) : GL n 𝕜).val‖ ^ (-(A + B))) :
    Integrable c (Measure.pi ν) ∧
      ∫ r, ‖c r‖ ∂Measure.pi ν ≤ K * t ^ (-B) * ∏ i,
        ((3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
          (ν i).real {r | ‖((j i r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1}) := by
  classical
  let N (i : ι) (r : G i) := ‖((g i * j i r : unitaryGroupOf (J i)) : GL n 𝕜).val‖
  have hN (r : (i : ι) → G i) (i : ι) : 0 < N i (r i) := by
    refine (norm_nonneg _).lt_of_ne fun h ↦ ?_
    have hp : ∏ k, N k (r k) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h.symm
    exact ht.not_ge (hp ▸ ht_le r)
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hdecay (fun _ ↦ 1)))
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hN (fun _ ↦ 1) i) _)
  let w (i : ι) (r : G i) := N i r ^ (-A)
  have hint (i : ι) :=
    integrable_and_integral_norm_mul_rpow_neg_le (ν i) (hJ i) (hj i) (hν i) (g i) hA
  have hpoint (r : (i : ι) → G i) : ‖c r‖ ≤ (K * t ^ (-B)) * ∏ i, w i (r i) := by
    have hsplit (i : ι) : N i (r i) ^ (-(A + B)) = w i (r i) * N i (r i) ^ (-B) := by
      rw [neg_add, Real.rpow_add (hN r i)]
    have htail : ∏ i, N i (r i) ^ (-B) ≤ t ^ (-B) := by
      rw [Real.finsetProd_rpow Finset.univ (fun i ↦ N i (r i)) (fun i _ ↦ (hN r i).le)]
      exact Real.rpow_le_rpow_of_nonpos ht (ht_le r) (neg_nonpos.mpr hB)
    calc
      _ ≤ K * ∏ i, N i (r i) ^ (-(A + B)) := hdecay r
      _ = (K * ∏ i, N i (r i) ^ (-B)) * ∏ i, w i (r i) := by
        simp_rw [hsplit, Finset.prod_mul_distrib]
        ring
      _ ≤ _ := by gcongr
  have hprod : Integrable (fun r : (i : ι) → G i ↦ ∏ i, w i (r i)) (Measure.pi ν) :=
    Integrable.fintype_prod_dep fun i ↦ (hint i).1
  have hmajor := hprod.const_mul (K * t ^ (-B))
  have hi := hmajor.mono' hc (ae_of_all _ hpoint)
  refine ⟨hi, (integral_mono_ae hi.norm hmajor (ae_of_all _ hpoint)).trans ?_⟩
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)) (by positivity)
  · exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  · exact (hint i).2

end Matrix.unitaryGroupOf
