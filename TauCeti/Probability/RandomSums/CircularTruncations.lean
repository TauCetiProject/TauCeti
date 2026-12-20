/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.GaussianC0
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.RandomSums.BoundedSeries
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.CoordinateConvergence
import TauCeti.Analysis.Normed.Module.GaussianSum.Complex
import TauCeti.Probability.RandomSums.Realization
import TauCeti.Probability.Distributions.Gaussian.ComplexScalar
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Circular Gaussian truncations and copies of `c₀`

For independent standard circular Gaussian coefficients, the coordinate vectors of complex
`c₀`, divided by `√log (j + 2)`, give uniformly bounded truncations in every finite moment.
Nevertheless the series does not converge in probability, even after applying a bounded-below
complex-linear map. Its normalized coordinates exceed one infinitely often: their squared
moduli are exponential, and the probabilities of these events form a divergent harmonic series.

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

namespace ProbabilityTheory.iIndepFun

open TauCeti TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℂ}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The logarithmically weighted coordinate series with independent circular Gaussian
coefficients has uniformly bounded truncations in every finite moment, after applying any
continuous complex-linear map from `c₀`. -/
theorem iSup_eLpNorm_partialSum_complex_smul_map_single_lt_top
    (hi : iIndepFun Z P) (hZ : ∀ j, HasLaw (Z j) properComplexGaussianScalar P)
    (T : C₀(ℕ, ℂ) →L[ℂ] X) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ⨆ n, eLpNorm (partialSum (fun j ω ↦ Z j ω •
      T (single j (√(Real.log (j + 2)) : ℂ)⁻¹)) n) p P < ∞ := by
  have := hi.isProbabilityMeasure
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  have hg (j : ℕ) : HasLaw (fun g : ℕ → ℝ ↦ g j) (gaussianReal 0 1) Q :=
    (measurePreserving_eval_infinitePi (fun _ ↦ gaussianReal 0 1) j).hasLaw
  have hgi : iIndepFun (fun j (g : ℕ → ℝ) ↦ g j) Q :=
    iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  let q := max 1 p
  have hq : q ≠ ∞ := by simp [q, hp]
  have hbd := iSup_eLpNorm_partialSum_smul_map_single_lt_top T hg hq
  simp only [RCLike.ofReal_eq_complex_ofReal] at hbd
  let x (j : ℕ) := T (single j (√(Real.log (j + 2)) : ℂ)⁻¹)
  have hcmp (n : ℕ) :
      eLpNorm (partialSum (fun j ω ↦ Z j ω • x j) n) p P ≤
        ENNReal.ofReal (√2) *
          eLpNorm (partialSum (fun j (g : ℕ → ℝ) ↦ (g j : ℂ) • x j) n) q Q := by
    calc
      _ ≤ eLpNorm (partialSum (fun j ω ↦ Z j ω • x j) n) q P :=
        eLpNorm_le_eLpNorm_of_exponent_le (le_max_right _ _)
      _ = properComplexGaussianScalar.lawNorm q (fun j : Fin n ↦ x j) := by
        rw [← (hi.precomp Fin.val_injective).eLpNorm_sum_smul_eq_lawNorm
          (fun j ↦ hZ j) q (fun j : Fin n ↦ x j)]
        congr 1
        ext ω
        rw [partialSum_apply]
        exact (Fin.sum_univ_eq_sum_range (fun j ↦ Z j ω • x j) n).symm
      _ ≤ ENNReal.ofReal (√2) *
          (gaussianReal 0 1).lawNorm q (fun j : Fin n ↦ x j) :=
        by simpa only [Measure.lawNorm_def] using
          eLpNorm_complexGaussianSum_le_sqrt_two_mul (fun j : Fin n ↦ x j) (le_max_left 1 p)
      _ = _ := by
        congr 1
        rw [← (hgi.precomp Fin.val_injective).eLpNorm_sum_smul_eq_lawNorm
          (fun j ↦ hg j) q (fun j : Fin n ↦ x j)]
        congr 1
        ext g
        rw [partialSum_apply]
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (g j : ℂ) • x j) n]
        exact Finset.sum_congr rfl fun j _ ↦ RCLike.real_smul_eq_coe_smul (g j) (x j)
  have hbound := ENNReal.mul_lt_top (a := ENNReal.ofReal (√2)) ENNReal.ofReal_lt_top hbd
  apply lt_of_le_of_lt (iSup_le fun n ↦ (hcmp n).trans ?_) hbound
  apply mul_le_mul' le_rfl
  simpa only [x] using le_iSup (fun n ↦ eLpNorm (partialSum
    (fun j (g : ℕ → ℝ) ↦ (g j : ℂ) •
      T (single j (√(Real.log (j + 2)) : ℂ)⁻¹)) n) q Q) n

private theorem ae_frequently_log_lt_norm_sq
    (hi : iIndepFun Z P) (hZ : ∀ j, HasLaw (Z j) properComplexGaussianScalar P)
    (hm : ∀ j, Measurable (Z j)) :
    ∀ᵐ ω ∂P, ∃ᶠ j : ℕ in atTop, Real.log (j + 2) < ‖Z j ω‖ ^ 2 := by
  have := hi.isProbabilityMeasure
  let A (j : ℕ) := {ω | Real.log (j + 2) < ‖Z j ω‖ ^ 2}
  have hA (j : ℕ) : MeasurableSet (A j) :=
    measurableSet_lt measurable_const ((hm j).norm.pow_const 2)
  have hprob (j : ℕ) : P (A j) = ENNReal.ofReal (((j : ℝ) + 2)⁻¹) := by
    have hlaw : HasLaw (fun ω ↦ ‖Z j ω‖ ^ 2) (expMeasure 1) P :=
      (HasLaw.mk (by fun_prop) map_norm_sq_properComplexGaussianScalar).fun_comp (hZ j)
    rw [hlaw.measure_eq (p := fun x ↦ Real.log (j + 2) < x) measurableSet_Ioi]
    have hj : 0 ≤ Real.log ((j : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hset : {x : ℝ | Real.log (j + 2) < x} = Set.Ioi (Real.log (j + 2)) := rfl
    rw [hset, measure_Ioi_expMeasure one_pos, ite_eq_left hj, one_mul, Real.exp_neg,
      Real.exp_log (by positivity)]
  have hdiv : ∑' j, P (A j) = ∞ := by
    simp_rw [hprob]
    by_contra h
    have hs := ENNReal.summable_toReal h
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 2).1
    have hval (j : ℕ) : (ENNReal.ofReal (((j : ℝ) + 2)⁻¹)).toReal = ((j : ℝ) + 2)⁻¹ :=
      ENNReal.toReal_ofReal (by positivity)
    simpa only [hval, Nat.cast_add, Nat.cast_ofNat, one_div] using hs
  have hind : iIndepSet A P := (iIndepSet_iff_meas_biInter hA).2 fun s ↦
    hi.measure_inter_preimage_eq_mul s
      (sets := fun j ↦ {z : ℂ | Real.log (j + 2) < ‖z‖ ^ 2})
      fun j _ ↦ measurableSet_lt measurable_const (by fun_prop)
  have hfull := measure_limsup_eq_one hA hind hdiv
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hA)).2 hfull
  exact hae.mono fun ω hω ↦ mem_limsup_iff_frequently_mem.1 hω

/-- The logarithmically weighted circular Gaussian coordinate series, transported by a
bounded-below complex-linear map, cannot converge in probability to any random vector. -/
theorem not_tendstoInMeasure_partialSum_complex_smul_map_single
    (hi : iIndepFun Z P) (hZ : ∀ j, HasLaw (Z j) properComplexGaussianScalar P)
    {T : C₀(ℕ, ℂ) →L[ℂ] X} {K : ℝ≥0} (hT : AntilipschitzWith K T) (S : Ω → X) :
    ¬TendstoInMeasure P (partialSum fun j ω ↦ Z j ω •
      T (single j (√(Real.log (j + 2)) : ℂ)⁻¹)) atTop S := by
  intro hS
  have := hi.isProbabilityMeasure
  let W (j : ℕ) := (hZ j).aemeasurable.mk (Z j)
  have hW (j : ℕ) : Z j =ᵐ[P] W j := (hZ j).aemeasurable.ae_eq_mk
  have hf := ae_frequently_log_lt_norm_sq (hi.congr hW)
    (fun j ↦ (hZ j).congr (hW j).symm)
    (fun j ↦ (hZ j).aemeasurable.measurable_mk)
  obtain ⟨ns, hns, hconv⟩ := hS.exists_seq_tendsto_ae
  obtain ⟨ω, hfreq, heq, hω⟩ := (hf.and ((ae_all_iff.2 hW).and hconv)).exists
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
  have hu := tendsto_zero_of_cauchySeq_sum_single hns.tendsto_atTop hC
  obtain ⟨j, hj, hj'⟩ := (hfreq.and_eventually
    (NormedAddGroup.tendsto_nhds_zero.1 hu 1 zero_lt_one)).exists
  rw [← heq j] at hj
  have hL : 0 < Real.log ((j : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hnorm : ‖u j‖ = ‖Z j ω‖ / √(Real.log (j + 2)) := by
    simp [u, norm_inv, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _),
      div_eq_mul_inv]
  rw [hnorm, div_lt_one (Real.sqrt_pos.2 hL)] at hj'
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
      (iSup_eLpNorm_partialSum_complex_smul_map_single_lt_top hi hZ T hp)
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
