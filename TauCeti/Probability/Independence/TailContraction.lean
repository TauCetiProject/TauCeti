/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TailContraction
public import TauCeti.Probability.Independence.Sign
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import TauCeti.Probability.IdentDistrib.FiniteSum
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Tail contraction for independent symmetric summands

Scalar contractions increase the tail probability of a sum of independent
field-symmetric vectors by at most two. Nonnegative coefficients only require sign symmetry.
The vectors need only be a.e. strongly measurable;
no moment, completeness or separability assumption is needed on the ambient space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Theorem 6.6.1.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

/-- Tail contraction for nonnegative multipliers of independent symmetric random vectors.
The upper-tail threshold may be zero, and no finite-moment assumption is imposed. -/
theorem measure_lt_norm_sum_smul_le_two_mul_of_nonneg {Ω ι E : Type*}
    [MeasurableSpace Ω] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {X : ι → Ω → E}
    (hind : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hs : ∀ i, (μ.map (X i)).IsNegInvariant) (a : ι → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < ‖∑ i, a i • X i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, X i ω‖} := by
  classical
  have hlaw (b : ι → ℝ) (ε : ι → ℤˣ) :
      IdentDistrib (fun ω => ‖∑ i, b i • (ε i • X i ω)‖)
        (fun ω => ‖∑ i, b i • X i ω‖) μ μ := by
    have hd : IdentDistrib (fun ω i => ε i • X i ω) (fun ω i => X i ω) μ μ :=
      ⟨.of_eval (fun i => (hX i).aemeasurable.const_smul _),
        .of_eval (fun i => (hX i).aemeasurable),
        hind.map_units_smul_eq (fun i => (hX i).aemeasurable) hs ε⟩
    exact ((hd.comp (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul (b i)))
      |>.sum (fun i => ((hX i).const_smul _).const_smul _)).comp measurable_norm
  let B (b : ι → ℝ) (ε : ι → ℤˣ) : Set Ω := {ω | t < ‖∑ i, b i • (ε i • X i ω)‖}
  have hB (b : ι → ℝ) (ε : ι → ℤˣ) : NullMeasurableSet (B b ε) μ :=
    ((Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      ((hX i).const_smul (ε i)).const_smul (b i)).norm.aemeasurable).nullMeasurableSet_preimage
      measurableSet_Ioi
  have hI (b : ι → ℝ) :
      (∫⁻ ω, ∑ ε : ι → ℤˣ, (B b ε).indicator 1 ω ∂μ) =
        Fintype.card (ι → ℤˣ) * μ {ω | t < ‖∑ i, b i • X i ω‖} := by
    rw [lintegral_finsetSum' univ (f := fun ε ω => (B b ε).indicator 1 ω)
      (fun ε _ => aemeasurable_const.indicator₀ (hB b ε))]
    have hm (ε : ι → ℤˣ) : μ (B b ε) = μ {ω | t < ‖∑ i, b i • X i ω‖} :=
      (hlaw b ε).measure_mem_eq measurableSet_Ioi
    simp_rw [lintegral_indicator_one₀ (hB b _), hm]
    simp
  have hcount (ω : Ω) :
      (∑ ε : ι → ℤˣ, (B a ε).indicator (1 : Ω → ℝ≥0∞) ω) ≤
        2 * ∑ ε : ι → ℤˣ, (B (fun _ => 1) ε).indicator (1 : Ω → ℝ≥0∞) ω := by
    have hc := TauCeti.ncard_lt_norm_sum_smul_le_two_mul a (fun i => X i ω) ha0 ha1 ht
    have hcard (P : (ι → ℤˣ) → Prop) :
        ({ε | P ε}.ncard : ℝ≥0∞) = ∑ ε, if P ε then 1 else 0 := by
      simp [Set.ncard_eq_toFinset_card', ← Finset.sum_boole]
    have hc' : ({ε : ι → ℤˣ | t < ‖∑ i, ε i • (a i • X i ω)‖}.ncard : ℝ≥0∞) ≤
        2 * ({ε : ι → ℤˣ | t < ‖∑ i, ε i • X i ω‖}.ncard : ℝ≥0∞) := by exact_mod_cast hc
    simp only [hcard] at hc'
    simpa only [B, Set.indicator_apply, Pi.one_apply, one_smul, Set.mem_ofPred_eq,
      smul_comm (a _) (_ : ℤˣ)] using hc'
  have h := lintegral_mono (μ := μ) hcount
  rw [hI a, lintegral_const_mul' 2 _ (by norm_num), hI (fun _ => 1)] at h
  simp only [one_smul] at h
  have hpos : (0 : ℝ≥0∞) < Fintype.card (ι → ℤˣ) := by exact_mod_cast Fintype.card_pos
  exact (ENNReal.mul_le_mul_iff_left hpos.ne' (by simp)).mp
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

/-- The tail contraction principle for independent field-symmetric vectors over `ℝ` or `ℂ`.
Every scalar coefficient may have modulus at most one. For complex coefficients,
invariance under all unit phases is required. -/
theorem measure_lt_norm_sum_smul_le_two_mul {Ω ι 𝕜 E : Type*}
    [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {X : ι → Ω → E}
    (hind : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hs : ∀ i (c : 𝕜), ‖c‖ = 1 → μ.map (fun ω => c • X i ω) = μ.map (X i))
    (a : ι → 𝕜) (ha1 : ∀ i, ‖a i‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω | t < ‖∑ i, a i • X i ω‖} ≤ 2 * μ {ω | t < ‖∑ i, X i ω‖} := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let c (i : ι) : 𝕜 := if a i = 0 then 1 else NormedSpace.normalize (a i)
  have hc (i : ι) : ‖c i‖ = 1 := by
    by_cases hi : a i = 0 <;> simp [c, hi]
  have hac (i : ι) : ‖a i‖ • c i = a i := by
    by_cases hi : a i = 0 <;> simp [c, hi]
  let Y (i : ι) (ω : Ω) : E := c i • X i ω
  have hY (i : ι) : AEStronglyMeasurable (Y i) μ := (hX i).const_smul _
  have hindY : iIndepFun Y μ := hind.comp _ fun i => measurable_const_smul (c i)
  have hd (i : ι) : IdentDistrib (Y i) (X i) μ μ :=
    ⟨(hY i).aemeasurable, (hX i).aemeasurable, hs i (c i) (hc i)⟩
  have hsY (i : ι) : (μ.map (Y i)).IsNegInvariant := by
    rw [(hd i).map_eq]
    refine ⟨?_⟩
    rw [Measure.neg_def, AEMeasurable.map_map_of_aemeasurable
      measurable_neg.aemeasurable (hX i).aemeasurable]
    simpa only [neg_one_smul, Function.comp_def] using hs i (-1) (by simp)
  have h := hindY.measure_lt_norm_sum_smul_le_two_mul_of_nonneg hY hsY
    (fun i => ‖a i‖) (fun i => norm_nonneg _) ha1 ht
  have hsum : μ {ω | t < ‖∑ i, Y i ω‖} = μ {ω | t < ‖∑ i, X i ω‖} :=
    (((IdentDistrib.pi hd hindY hind).sum hY).comp measurable_norm).measure_mem_eq measurableSet_Ioi
  simpa only [hsum, Y, ← smul_assoc, hac] using h

end ProbabilityTheory.iIndepFun
