/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.GaussianC0
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.RandomSums.BoundedSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Distributions.Gaussian.ComplexScalar
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Circular Gaussian truncations and copies of `c₀`

For standard circular Gaussian coefficients, the coordinate vectors of complex `c₀`, divided
by `√log (j + 2)`, give uniformly bounded truncations in every finite moment, without independence.
For independent coefficients the series does not converge in probability, even after applying a
bounded-below complex-linear map. Its normalized coordinates exceed one infinitely often: their
squared moduli are exponential, and the probabilities of these events form a divergent harmonic
series.

Consequently, a complex Banach space contains no copy of `c₀` exactly when every circular
Gaussian series with uniformly bounded truncations in a fixed positive finite moment converges
in that moment. The forward implication uses the bounded symmetric-series theorem; the reverse
implication uses the explicit coordinate series above.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 6.4.12, p. 42.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real ZeroAtInftyContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℂ}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The logarithmically weighted coordinate series with circular Gaussian coefficients has
uniformly bounded truncations in every finite moment, after applying any continuous complex-linear
map from `c₀`. No independence is needed. -/
theorem iSup_eLpNorm_partialSum_complex_smul_map_single_lt_top
    (hZ : ∀ j, HasLaw (Z j) properComplexGaussianScalar P)
    (T : C₀(ℕ, ℂ) →L[ℂ] X) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ⨆ n, eLpNorm (partialSum (fun j ω ↦ Z j ω •
      T (single j (√(Real.log (j + 2)) : ℂ)⁻¹)) n) p P < ∞ := by
  have := (hZ 0).isProbabilityMeasure
  have hpair (j : ℕ) : HasLaw (fun ω ↦ ((Z j ω).re, (Z j ω).im))
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) P :=
    (HasLaw.mk (by fun_prop) map_re_im_properComplexGaussianScalar).fun_comp (hZ j)
  have hcoord (f : ℝ × ℝ → ℝ)
      (hf : HasLaw f (gaussianReal 0 (1 / 2))
        ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) (j : ℕ) :
      HasLaw (fun ω ↦ √2 * f ((Z j ω).re, (Z j ω).im)) (gaussianReal 0 1) P := by
    have hv : NNReal.mk ((√2) ^ 2) (sq_nonneg _) * (1 / 2) = 1 := by
      ext
      norm_num [Real.sq_sqrt, NNReal.coe_ofNat]
    simpa only [hv, mul_zero, Function.comp_def] using
      gaussianReal_const_mul (hf.comp (hpair j)) (√2)
  let U := (√2 : ℂ)⁻¹ • T
  let q := max 1 p
  have hq : q ≠ ∞ := by simp [q, hp]
  have hr := iSup_eLpNorm_partialSum_smul_map_single_lt_top U
    (hcoord Prod.fst (measurePreserving_fst (ν := gaussianReal 0 (1 / 2))).hasLaw) hq
  have hi := iSup_eLpNorm_partialSum_smul_map_single_lt_top (Complex.I • U)
    (hcoord Prod.snd (measurePreserving_snd (μ := gaussianReal 0 (1 / 2))).hasLaw) hq
  let R := partialSum (fun j ω ↦ ((√2 * (Z j ω).re : ℝ) : ℂ) •
    U (single j (√(Real.log (j + 2)) : ℂ)⁻¹))
  let I := partialSum (fun j ω ↦ ((√2 * (Z j ω).im : ℝ) : ℂ) •
    (Complex.I • U) (single j (√(Real.log (j + 2)) : ℂ)⁻¹))
  have heq (n : ℕ) : partialSum (fun j ω ↦ Z j ω •
      T (single j (√(Real.log (j + 2)) : ℂ)⁻¹)) n = R n + I n := by
    ext ω
    simp only [R, I, partialSum_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [U, _root_.smul_apply, Complex.ofReal_mul, smul_smul, ← add_smul]
    congr 1
    simpa [mul_comm, mul_left_comm, mul_assoc,
      Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)] using (Complex.re_add_im (Z j ω)).symm
  apply lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.add_lt_top.2 ⟨hr, hi⟩)
  calc
    _ ≤ eLpNorm (R n + I n) q P := by
      rw [← heq]
      exact eLpNorm_le_eLpNorm_of_exponent_le (le_max_right _ _)
    _ ≤ eLpNorm (R n) q P + eLpNorm (I n) q P := eLpNorm_add_le (le_max_left 1 p)
    _ ≤ _ := add_le_add (le_iSup (fun n ↦ eLpNorm (R n) q P) n)
      (le_iSup (fun n ↦ eLpNorm (I n) q P) n)

private theorem not_summable_measureReal_log_lt_norm_sq
    (hZ : ∀ j, HasLaw (Z j) properComplexGaussianScalar P) :
    ¬ Summable (fun j : ℕ ↦ P.real {ω | Real.log (j + 2) < ‖Z j ω‖ ^ 2}) := by
  have hprob (j : ℕ) : P.real {ω | Real.log (j + 2) < ‖Z j ω‖ ^ 2} = ((j : ℝ) + 2)⁻¹ := by
    have hlaw : HasLaw (fun ω ↦ ‖Z j ω‖ ^ 2) (expMeasure 1) P :=
      (HasLaw.mk (by fun_prop) map_norm_sq_properComplexGaussianScalar).fun_comp (hZ j)
    rw [measureReal_def, hlaw.measure_eq (p := fun x ↦ Real.log (j + 2) < x) measurableSet_Ioi]
    have hj : 0 ≤ Real.log ((j : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hset : {x : ℝ | Real.log (j + 2) < x} = Set.Ioi (Real.log (j + 2)) := rfl
    rw [hset, measure_Ioi_expMeasure one_pos, ite_eq_left hj, one_mul, Real.exp_neg,
      Real.exp_log (by positivity), ENNReal.toReal_ofReal (by positivity)]
  intro hs
  simp_rw [hprob] at hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).1
  simpa only [Nat.cast_add, Nat.cast_ofNat, one_div] using hs

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℂ}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The logarithmically weighted circular Gaussian coordinate series, transported by a
bounded-below complex-linear map, cannot converge in probability to any random vector. -/
theorem not_tendstoInMeasure_partialSum_complex_smul_map_single
    (hi : iIndepFun Z P) (hZ : ∀ j, HasLaw (Z j) properComplexGaussianScalar P)
    {T : C₀(ℕ, ℂ) →L[ℂ] X} {K : ℝ≥0} (hT : AntilipschitzWith K T) (S : Ω → X) :
    ¬TendstoInMeasure P (partialSum fun j ω ↦ Z j ω •
      T (single j (√(Real.log (j + 2)) : ℂ)⁻¹)) atTop S := by
  intro hS
  have := hi.isProbabilityMeasure
  obtain ⟨ns, hns, hconv⟩ := hS.exists_seq_tendsto_ae
  apply not_summable_measureReal_log_lt_norm_sq hZ
  apply (hi.summable_measureReal_preimage_iff (fun j ↦ (hZ j).aemeasurable)
    (s := fun j ↦ {z : ℂ | Real.log (j + 2) < ‖z‖ ^ 2})
    (fun _ ↦ measurableSet_lt measurable_const (by fun_prop))).2
  filter_upwards [hconv] with ω hω
  let u (j : ℕ) : ℂ := Z j ω * (√(Real.log (j + 2)) : ℂ)⁻¹
  let s (n : ℕ) : C₀(ℕ, ℂ) := ∑ j ∈ range (ns n), single j (u j)
  have hmap (n : ℕ) : T (s n) = partialSum (fun j ω ↦ Z j ω •
      T (single j (√(Real.log (j + 2)) : ℂ)⁻¹)) (ns n) ω := by
    rw [partialSum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← map_smul, ← single_smul]
      rfl
  have hCT : CauchySeq (fun n ↦ T (s n)) := by
    simpa only [hmap] using hω.cauchySeq
  have hC : CauchySeq s := (hT.isUniformInducing T.uniformContinuous).cauchy_map_iff.mp (by
    simpa only [CauchySeq, Filter.map_map, Function.comp_def] using hCT)
  have hu := hns.tendsto_atTop.tendsto_zero_of_cauchySeq_sum_single hC
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 hu 1 zero_lt_one] with j hj
  have hL : 0 < Real.log ((j : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hnorm : ‖u j‖ = ‖Z j ω‖ / √(Real.log (j + 2)) := by
    simp [u, norm_inv, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _),
      div_eq_mul_inv]
  rw [hnorm, div_lt_one (Real.sqrt_pos.2 hL)] at hj
  simp only [not_lt]
  nlinarith [Real.sq_sqrt hL.le, norm_nonneg (Z j ω)]

/-- **Circular Gaussian truncations detect copies of `c₀`.** On any fixed probability
space carrying independent standard circular Gaussian coefficients, a complex Banach space
contains no copy of complex `c₀` exactly when every coefficient series with uniformly bounded
truncations in a fixed positive finite moment converges in that moment to an `Lᵖ` limit. -/
theorem forall_tendsto_eLpNorm_partialSum_complexGaussian_smul_iff_forall_not_antilipschitzWith
    {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℂ}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hi : iIndepFun Z P) (hZ : ∀ j, HasLaw (Z j) properComplexGaussianScalar P)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    (∀ x : ℕ → X,
      (⨆ n, eLpNorm (partialSum (fun j ω ↦ Z j ω • x j) n) p P) < ∞ →
        ∃ S : Ω → X, MemLp S p P ∧ Tendsto (fun n ↦ eLpNorm
          (fun ω ↦ partialSum (fun j ω ↦ Z j ω • x j) n ω - S ω) p P) atTop (𝓝 0)) ↔
      ∀ (T : C₀(ℕ, ℂ) →L[ℂ] X) (K : ℝ≥0), ¬AntilipschitzWith K T := by
  constructor
  · intro h T K hT
    obtain ⟨S, _, hS⟩ := h _
      (iSup_eLpNorm_partialSum_complex_smul_map_single_lt_top hZ T hp)
    exact not_tendstoInMeasure_partialSum_complex_smul_map_single hi hZ hT S
      (tendstoInMeasure_of_tendsto_eLpNorm hp0 hS)
  · intro hX x hbd
    borelize X
    have : IsGaussian properComplexGaussianScalar := by
      rw [← complexGaussianScalar_one_zero]
      infer_instance
    have hneg : IdentDistrib (fun z : ℂ ↦ -z) id
        properComplexGaussianScalar properComplexGaussianScalar :=
      ⟨by fun_prop, aemeasurable_id, by
        rw [Measure.map_id]
        exact IsGaussian.map_neg_eq_self _ integral_id_properComplexGaussianScalar⟩
    have hsym (j : ℕ) : IdentDistrib (fun ω ↦ -(Z j ω • x j))
        (fun ω ↦ Z j ω • x j) P P := by
      have hd := (hZ j).identDistrib HasLaw.id
      have hs := ((hd.comp measurable_neg).trans hneg).trans hd.symm
      simpa only [Function.comp_def, neg_smul] using
        hs.comp (by fun_prop : Measurable (fun z : ℂ ↦ z • x j))
    have hind : iIndepFun (fun j ω ↦ Z j ω • x j) P :=
      hi.comp (fun j z ↦ z • x j) (fun _ ↦ by fun_prop)
    obtain ⟨S, _, _, hmem, hlim⟩ :=
      hind.exists_memLp_and_tendsto_eLpNorm_partialSum_sub_of_bounded (𝕜 := ℂ)
        hX (fun j ↦ (hZ j).aemeasurable.aestronglyMeasurable.smul_const _) hsym
        (pos_iff_ne_zero.2 hp0) hp hbd
    exact ⟨S, hmem, hlim⟩

end ProbabilityTheory.iIndepFun
