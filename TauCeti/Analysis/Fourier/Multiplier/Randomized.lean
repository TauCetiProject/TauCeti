/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.Probability.Distributions.Steinhaus.Basic
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Mollifier
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Randomized tests for Fourier multiplier symbols

A Fourier multiplier bound controls finite sums of inverse Fourier transforms randomized by
independent uniform phases, with the same constant. Independent translations of the symbols
also preserve this estimate: the resulting spatial modulations disappear after integration
over the phases. These tests allow frequency packets to concentrate independently at finitely
many prescribed frequencies. At vectorwise Lebesgue points the limits give the necessary
Steinhaus bound for the symbol values. For operator-norm Bochner locally integrable symbols,
all finite tests hold outside one null set, without separability or reflexivity of the fibres.
The limit step uses the compact frequency-packet convergence theorem
`TauCeti.tendsto_fourierInv_smul_comp_add_smul_of_tendsto_average_norm_sub`.

In the language of Rademacher bounds this is the necessary condition of Clément and Prüss: the
operator-norm Lebesgue values of an operator-norm measurable symbol have Rademacher `p`-bound
(`TauCeti.RadBound`) at most the multiplier constant (`TauCeti.FourierMultiplierBound.radBound`),
and every such bound dominates the essential supremum of `‖m‖`
(`TauCeti.eLpNorm_top_le_of_radBound`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 5.3.15 (the necessary randomized symbol estimate).
* P. Clément and J. Prüss, *An operator-valued transference principle and maximal regularity on
  vector-valued Lp-spaces*, in Evolution Equations and Their Applications in Physical and Life
  Sciences, Lecture Notes in Pure and Appl. Math. 215, Dekker, 2001, pp. 67–87.
-/

public noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap Topology ENNReal NNReal FourierTransform RealInnerProductSpace Real

namespace TauCeti

variable {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

variable {ι V X Y : Type*} [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Independent spatial modulations of a finite family do not change its randomized product
`Lᵖ` seminorm. The phases have product Haar probability measure. -/
theorem eLpNorm_sum_fourierChar_smul_eq (a : ι → V) (f : ι → V → X)
    (hf : ∀ i, Continuous (f i)) (p : ℝ≥0∞) :
    eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, ((𝐞 ⟪a i, z.1⟫ : ℂ) * z.2 i) • f i z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) =
    eLpNorm (fun z : V × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • f i z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  have hleft : Continuous (fun z : V × (ι → Circle) ↦
      ∑ i, ((𝐞 ⟪a i, z.1⟫ : ℂ) * z.2 i) • f i z.1) := by
    fun_prop
  have hright : Continuous (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • f i z.1) := by
    fun_prop
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hleft.aestronglyMeasurable,
    eLpNorm_prod_eq_eLpNorm_eLpNorm hright.aestronglyMeasurable]
  congr 1
  ext x
  exact (independentPhases_pi (ι := ι) ν).eLpNorm_sum_mul_smul_eq
    (fun i ↦ 𝐞 ⟪a i, x⟫) (fun i ↦ f i x) p

variable [CompleteSpace X] [CompleteSpace Y] {p : ℝ≥0∞}
  {m : V → X →L[ℂ] Y} {C : ℝ≥0}

omit [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
/-- A full-core Fourier multiplier estimate passes to finite randomized sums, without changing
its constant. Each frequency datum is integrable and has inverse transform in `Lᵖ`. -/
theorem FourierMultiplierBound.randomized_fourierInv_le [SigmaFinite ν]
    (h : FourierMultiplierBound p m C)
    (g : ι → V → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m ξ (g i ξ)) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      C * eLpNorm (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  classical
  have hm (i : ι) := h.isFourierSymbol.integrable_apply (hg i)
  have hc (i : ι) := (hm i).continuous_fourierInv
  have hd (i : ι) := (hg i).continuous_fourierInv
  have hleft : Continuous (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m ξ (g i ξ)) z.1) := by
    fun_prop
  have hright : Continuous (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) := by
    fun_prop
  by_cases hp : p = 0
  · subst p
    rw [eLpNorm_exponent_zero hleft.aestronglyMeasurable]
    exact zero_le
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm_left hleft.aestronglyMeasurable,
    eLpNorm_prod_eq_eLpNorm_eLpNorm_left hright.aestronglyMeasurable]
  rw [← eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.mpr hp)]
  apply eLpNorm_mono_eNorm_ae (hleft.aestronglyMeasurable.eLpNorm_prod_left)
  filter_upwards with ω
  have hi : Integrable (fun ξ ↦ ∑ i, (ω i : ℂ) • g i ξ) :=
    integrable_finsetSum _ fun i _ ↦ Integrable.smul (ω i : ℂ) (hg i)
  have heq : 𝓕⁻ (fun ξ ↦ ∑ i, (ω i : ℂ) • g i ξ) =
      fun x ↦ ∑ i, (ω i : ℂ) • 𝓕⁻ (g i) x := by
    have hs := VectorFourier.fourierIntegral_finsetSum (μ := volume) (L := -innerₗ V)
      Real.continuous_fourierChar (by
        simpa only [LinearMap.neg_apply, innerₗ_apply_apply, Pi.neg_def] using
          (continuous_inner (𝕜 := ℝ) (E := V)).neg) Finset.univ
      (fun i _ ↦ Integrable.smul (ω i : ℂ) (hg i))
    ext x
    simpa only [VectorFourier.fourierIntegral, LinearMap.neg_apply, innerₗ_apply_apply,
      neg_neg, Finset.sum_apply, Real.fourierInv_eq, Pi.smul_apply,
      smul_comm _ (ω _ : ℂ), integral_smul] using congrFun hs x
  have heq' : 𝓕⁻ (fun ξ ↦ m ξ (∑ i, (ω i : ℂ) • g i ξ)) =
      fun x ↦ ∑ i, (ω i : ℂ) • 𝓕⁻ (fun ξ ↦ m ξ (g i ξ)) x := by
    have hs := VectorFourier.fourierIntegral_finsetSum (μ := volume) (L := -innerₗ V)
      Real.continuous_fourierChar (by
        simpa only [LinearMap.neg_apply, innerₗ_apply_apply, Pi.neg_def] using
          (continuous_inner (𝕜 := ℝ) (E := V)).neg) Finset.univ
      (fun i _ ↦ Integrable.smul (ω i : ℂ) (hm i))
    ext x
    simpa only [VectorFourier.fourierIntegral, LinearMap.neg_apply, innerₗ_apply_apply,
      neg_neg, Finset.sum_apply, Real.fourierInv_eq, Pi.smul_apply,
      map_sum, map_smul, smul_comm _ (ω _ : ℂ), integral_smul] using congrFun hs x
  have hip : MemLp (𝓕⁻ (fun ξ ↦ ∑ i, (ω i : ℂ) • g i ξ)) p volume := by
    rw [heq]
    exact memLp_finsetSum _ fun i _ ↦ (hgp i).const_smul _
  simpa only [heq, heq', eNorm_eq_self] using (h.memLp_and_eLpNorm_le hi hip).2

/-- Independently translating the symbol in each term preserves the randomized Fourier-core
estimate, with the original multiplier constant. This is stronger than bounding the translated
multipliers separately: the constant is independent of the number of terms. -/
theorem FourierMultiplierBound.randomized_fourierInv_comp_add_le
    (h : FourierMultiplierBound p m C) (a : ι → V)
    (g : ι → V → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m (ξ + a i) (g i ξ)) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      C * eLpNorm (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  have hgt (i : ι) : Integrable (fun ξ ↦ g i (ξ - a i)) := (hg i).comp_sub_right _
  have hmt (i : ι) : Integrable (fun ξ ↦ m (ξ + a i) (g i ξ)) := by
    simpa only [add_sub_cancel_right] using
      (h.isFourierSymbol.integrable_apply (hgt i)).comp_add_right (a i)
  have heq (i : ι) (x : V) :
      𝓕⁻ (fun ξ ↦ m ξ (g i (ξ - a i))) x =
        𝐞 ⟪a i, x⟫ • 𝓕⁻ (fun ξ ↦ m (ξ + a i) (g i ξ)) x := by
    convert fourierInv_comp_sub_const (fun ξ ↦ m (ξ + a i) (g i ξ)) (a i) x using 1
    simp only [sub_add_cancel]
  have hgtp (i : ι) : MemLp (𝓕⁻ (fun ξ ↦ g i (ξ - a i))) p volume := by
    simpa only [ContinuousLinearEquiv.refl_apply, sub_eq_add_neg] using
      (hgp i).fourierInv_comp_affine (ContinuousLinearEquiv.refl ℝ V) (-a i)
  have hb := h.randomized_fourierInv_le (ν := ν) _ hgt hgtp
  have hnout := eLpNorm_sum_fourierChar_smul_eq (ν := ν) a
    (fun i ↦ 𝓕⁻ (fun ξ ↦ m (ξ + a i) (g i ξ)))
    (fun i ↦ (hmt i).continuous_fourierInv) p
  have hnin := eLpNorm_sum_fourierChar_smul_eq (ν := ν) a
    (fun i ↦ 𝓕⁻ (g i)) (fun i ↦ (hg i).continuous_fourierInv) p
  simp only [heq, fourierInv_comp_sub_const] at hb
  simp only [Circle.smul_def, smul_smul, mul_comm] at hb hnout hnin
  rw [hnout, hnin] at hb
  exact hb

/-- A common nonzero dilation and independent translations of the symbols preserve the
finite randomized Fourier-core estimate. -/
theorem FourierMultiplierBound.randomized_fourierInv_comp_smul_add_le
    (h : FourierMultiplierBound p m C) {c : ℝ} (hc : c ≠ 0) (a : ι → V)
    (g : ι → V → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m (a i + c • ξ) (g i ξ)) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      C * eLpNorm (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  let A : V ≃L[ℝ] V := Units.mk0 c hc • ContinuousLinearEquiv.refl ℝ V
  have hA (ξ : V) : A ξ = c • ξ := by simp [A]
  have hb := (h.comp_affine A 0).randomized_fourierInv_comp_add_le (ν := ν)
    (fun i ↦ c⁻¹ • a i) g hg hgp
  simpa only [hA, smul_add, smul_inv_smul₀ hc, add_zero, add_comm (c • _) (a _)] using hb

private theorem randomized_packet_limit_bound (h : FourierMultiplierBound p m C)
    (hp : p ≠ 0) (φ : 𝓢(V, ℂ)) (hφ : HasCompactSupport (φ : V → ℂ))
    (a : ι → V) (x : ι → X) (y : ι → Y)
    (ha : ∀ i, Tendsto (fun r ↦ ⨍ ξ in Metric.ball (a i) r,
      ‖m ξ (x i) - y i‖) (𝓝[>] 0) (𝓝 0)) :
    eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • (𝓕⁻ (φ : V → ℂ) z.1 • y i)) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      C * eLpNorm (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ φ ξ • x i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  have hpx : ∀ i, MemLp (𝓕⁻ (fun ξ ↦ φ ξ • x i)) p volume := by
    intro i
    have heq : 𝓕⁻ (fun ξ ↦ φ ξ • x i) = fun z ↦ 𝓕⁻ (φ : V → ℂ) z • x i := by
      ext z
      simpa only [Real.fourierInv_eq_fourier_neg] using fourier_smul_const (φ : V → ℂ) (x i) (-z)
    rw [heq, ← SchwartzMap.fourierInv_coe]
    apply (memLp_iff_eLpNorm_of_ne_zero hp).2
    rw [eLpNorm_smul_const]
    exact ENNReal.mul_lt_top ((𝓕⁻ φ : 𝓢(V, ℂ)).eLpNorm_lt_top p volume) (by finiteness)
  obtain ⟨⟨B, hB⟩, hmeas⟩ := isFourierSymbol_iff.mp h.isFourierSymbol
  have hlocal (i : ι) : LocallyIntegrable (fun ξ ↦ m ξ (x i)) volume :=
    (memLp_top_of_bound (hmeas (x i)) (B * ‖x i‖) (hB.mono fun ξ hξ ↦
      (m ξ).le_of_opNorm_le hξ (x i))).locallyIntegrable le_top
  have hc (ε : ℝ) (i : ι) : Continuous (𝓕⁻ fun ξ ↦ m (a i + ε • ξ) (φ ξ • x i)) := by
    by_cases hi : Integrable (fun ξ ↦ m (a i + ε • ξ) (φ ξ • x i))
    · exact hi.continuous_fourierInv
    · rw [Real.fourierInv_eq_zero_of_not_integrable hi]
      exact continuous_const
  have hlim (z : V × (ι → Circle)) (i : ι) :
      Tendsto (fun ε : ℝ ↦ (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ m (a i + ε • ξ) (φ ξ • x i)) z.1)
        (𝓝[>] 0) (𝓝 ((z.2 i : ℂ) • (𝓕⁻ (φ : V → ℂ) z.1 • y i))) := by
    simpa only [map_smul] using
      (tendsto_fourierInv_smul_comp_add_smul_of_tendsto_average_norm_sub φ.continuous hφ
        (hlocal i (a i)) (ha i) z.1).const_smul (z.2 i : ℂ)
  have hcont : Continuous (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • (𝓕⁻ (φ : V → ℂ) z.1 • y i)) := by
    have hφinv := φ.integrable.continuous_fourierInv
    fun_prop
  apply Lp.eLpNorm_le_of_ae_tendsto (u := 𝓝[>] (0 : ℝ))
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      h.randomized_fourierInv_comp_smul_add_le (ν := ν) hε.ne' a _
        (fun i ↦ φ.integrable.smul_const (x i)) hpx)
    (fun ε ↦ (continuous_finsetSum _ fun i _ ↦
      ((continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)).smul
        ((hc ε i).comp continuous_fst))).aestronglyMeasurable)
    hcont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ tendsto_finsetSum _ fun i _ ↦ hlim z i)

/-- The Lebesgue values of a Fourier multiplier at finitely many points obey the Steinhaus `Lᵖ`
bound with the multiplier constant: if the orbit `ξ ↦ m ξ (x i)` has Lebesgue value `y i` at
`a i`, the phase sum of the `y i` is bounded by that of the `x i`. Each point need only be a
Lebesgue point for the vector tested there. No reflexivity or separability of either Banach
fibre is required. -/
theorem FourierMultiplierBound.eLpNorm_sum_symbol_le
    (h : FourierMultiplierBound p m C) (a : ι → V) (x : ι → X) (y : ι → Y)
    (ha : ∀ i, Tendsto (fun r ↦ ⨍ ξ in Metric.ball (a i) r,
      ‖m ξ (x i) - y i‖) (𝓝[>] 0) (𝓝 0)) :
    eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • y i) p
        (Measure.pi fun _ : ι ↦ ν) ≤
      C * eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i) p
        (Measure.pi fun _ : ι ↦ ν) := by
  by_cases hp : p = 0
  · subst p
    have hc : Continuous (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • y i) := by fun_prop
    rw [eLpNorm_exponent_zero hc.aestronglyMeasurable]
    exact zero_le
  let b : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓢(V, ℂ) := b.lowPassSchwartz one_ne_zero
  have hφ : (φ : V → ℂ) = fun ξ ↦ (b ξ : ℂ) := by
    ext ξ
    simp [φ, ContDiffBump.lowPassSchwartz_apply]
  have hφc : HasCompactSupport (φ : V → ℂ) := by
    rw [hφ]
    exact b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφnorm : eLpNorm (𝓕⁻ (φ : V → ℂ)) p volume ≠ 0 := by
    intro hz
    have hae := (eLpNorm_eq_zero_iff hp).1 hz
    have hint : ∫ z, 𝓕⁻ (φ : V → ℂ) z = 0 := by
      simpa using integral_congr_ae hae
    rw [hφ, b.integral_fourierInv] at hint
    exact one_ne_zero hint
  have hxcont : Continuous (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i) := by fun_prop
  have hycont : Continuous (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • y i) := by fun_prop
  have hnormX := eLpNorm_prod_smul (p := p) (μ := (volume : Measure V))
    (ν := Measure.pi fun _ : ι ↦ ν) φ.integrable.continuous_fourierInv.aestronglyMeasurable
    hxcont.aestronglyMeasurable
  have hnormY := eLpNorm_prod_smul (p := p) (μ := (volume : Measure V))
    (ν := Measure.pi fun _ : ι ↦ ν) φ.integrable.continuous_fourierInv.aestronglyMeasurable
    hycont.aestronglyMeasurable
  simp only [Finset.smul_sum, smul_comm (𝓕⁻ (φ : V → ℂ) _)] at hnormX hnormY
  have hb := randomized_packet_limit_bound (ν := ν) h hp φ hφc a x y ha
  have heq (i : ι) (z : V) : 𝓕⁻ (fun ξ ↦ φ ξ • x i) z =
      𝓕⁻ (φ : V → ℂ) z • x i := by
    simpa only [Real.fourierInv_eq_fourier_neg] using fourier_smul_const (φ : V → ℂ) (x i) (-z)
  simp_rw [heq] at hb
  rw [hnormY, hnormX, mul_left_comm (C : ℝ≥0∞)] at hb
  exact (ENNReal.mul_le_mul_iff_right hφnorm
    (by simpa only [← SchwartzMap.fourierInv_coe] using
      ((𝓕⁻ φ : 𝓢(V, ℂ)).eLpNorm_lt_top p volume).ne)).1 hb

/-- The operator-norm Lebesgue values of a locally Bochner integrable symbol satisfy the finite
Steinhaus bound, with the original multiplier constant: if `m` has Lebesgue value `T i` at
`a i`, the operators `T i` obey the bound for every finite family of vectors in the Banach
fibre. -/
theorem FourierMultiplierBound.eLpNorm_sum_symbol_le_of_tendsto_average_norm_sub
    (h : FourierMultiplierBound p m C) (hm : LocallyIntegrable m volume)
    (a : ι → V) (T : ι → X →L[ℂ] Y)
    (ha : ∀ i, Tendsto (fun r ↦ ⨍ ξ in Metric.ball (a i) r, ‖m ξ - T i‖)
      (𝓝[>] 0) (𝓝 0)) (x : ι → X) :
    eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • T i (x i)) p
        (Measure.pi fun _ : ι ↦ ν) ≤
      C * eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i) p
        (Measure.pi fun _ : ι ↦ ν) := by
  apply h.eLpNorm_sum_symbol_le (ν := ν) a x
  intro i
  have hlim : Tendsto (fun r ↦
      (⨍ ξ in Metric.ball (a i) r, ‖m ξ - T i‖) * ‖x i‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (ha i).mul_const ‖x i‖
  refine squeeze_zero' (.of_forall fun _ ↦ average_nonneg fun _ ↦ norm_nonneg _) ?_ hlim
  apply Eventually.of_forall
  intro r
  rw [← average_mul_const]
  rw [average_eq, average_eq]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (measureReal_nonneg))
  have hi : IntegrableOn (fun ξ ↦ m ξ - T i) (Metric.ball (a i) r) volume :=
    ((hm.sub continuous_const.locallyIntegrable).integrableOn_isCompact
      (isCompact_closedBall (a i) r)).mono_set Metric.ball_subset_closedBall
  apply integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (hi.norm.mul_const ‖x i‖)
  exact .of_forall fun ξ ↦ by
    simpa using (m ξ - T i).le_opNorm (x i)

/-- Outside a single null set, every finite collection of symbol values satisfies the
randomized bound. The exceptional set is independent of the vectors and of the size of the
finite collection, including for nonseparable Banach fibres. -/
theorem FourierMultiplierBound.exists_ae_eLpNorm_sum_symbol_le
    (h : FourierMultiplierBound p m C) (hm : LocallyIntegrable m volume) :
    ∃ s : Set V, (∀ᵐ ξ ∂volume, ξ ∈ s) ∧ ∀ (n : ℕ) (a : Fin n → V),
      (∀ i, a i ∈ s) → ∀ x : Fin n → X,
      eLpNorm (fun ω : Fin n → Circle ↦ ∑ i, (ω i : ℂ) • m (a i) (x i)) p
          (Measure.pi fun _ : Fin n ↦ ν) ≤
        C * eLpNorm (fun ω : Fin n → Circle ↦ ∑ i, (ω i : ℂ) • x i) p
          (Measure.pi fun _ : Fin n ↦ ν) := by
  refine ⟨{ξ | Tendsto (fun r ↦ ⨍ η in Metric.ball ξ r, ‖m η - m ξ‖)
    (𝓝[>] 0) (𝓝 0)},
    IsUnifLocDoublingMeasure.ae_tendsto_average_ball_norm_sub volume hm, ?_⟩
  intro n a ha x
  exact h.eLpNorm_sum_symbol_le_of_tendsto_average_norm_sub (ν := ν) hm a (fun i ↦ m (a i)) ha x

/-- **Clément–Prüss.** The operator-norm Lebesgue values of an operator-norm measurable Fourier
multiplier symbol have Rademacher `p`-bound at most the multiplier constant. A Lebesgue value
`T` at `ξ` is an operator with `⨍_{B(ξ, r)} ‖m η - T‖ dη → 0` as `r ↓ 0`; almost every `m ξ` is
one, at `ξ`. -/
theorem FourierMultiplierBound.radBound {p : ℝ}
    (h : FourierMultiplierBound (ENNReal.ofReal p) m C) (hm : AEStronglyMeasurable m volume) :
    RadBound p {T | ∃ ξ, Tendsto (fun r ↦ ⨍ η in Metric.ball ξ r, ‖m η - T‖)
      (𝓝[>] 0) (𝓝 0)} C := by
  refine radBound_iff.2 fun n T x hT ↦ ?_
  choose a ha using hT
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp h.isFourierSymbol).1
  have hloc : LocallyIntegrable m volume := (memLp_top_of_bound hm B hB).locallyIntegrable le_top
  -- Test with product Haar probability on the circle, then transport the estimate to the
  -- torus phases `ω ↦ (ω j).toCircle` defining `steinhausMoment`: both have the same law.
  let ν := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  have : IsProbabilityMeasure ν := ⟨by
    simpa [ν] using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))⟩
  have hb := h.eLpNorm_sum_symbol_le_of_tendsto_average_norm_sub (ν := ν) hloc a T ha x
  have hq : Measurable fun (ω : Fin n → AddCircle (1 : ℝ)) j ↦ (ω j).toCircle :=
    Measurable.of_eval fun j ↦ AddCircle.continuous_toCircle.measurable.comp (measurable_pi_apply j)
  have hT : Continuous fun z : Fin n → Circle ↦ ∑ j, (z j : ℂ) • T j (x j) := by fun_prop
  have hx : Continuous fun z : Fin n → Circle ↦ ∑ j, (z j : ℂ) • x j := by fun_prop
  rw [← independentPhases_addCircle.map_eq_pi ν,
    eLpNorm_map_measure hT.aestronglyMeasurable hq.aemeasurable,
    eLpNorm_map_measure hx.aestronglyMeasurable hq.aemeasurable] at hb
  simp only [Function.comp_def, ← AddCircle.fourier_one] at hb
  have hfin : eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) ↦
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume ≠ ∞ :=
    ((by fun_prop : Continuous fun ω : Fin n → AddCircle (1 : ℝ) ↦
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j)
      |>.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
  rw [steinhausMoment_def, steinhausMoment_def, ← ENNReal.coe_toReal C, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hb

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Every Rademacher `p`-bound of the operator-norm Lebesgue values of a locally integrable
operator-valued function bounds its essential supremum. With
`TauCeti.FourierMultiplierBound.radBound`, the least Rademacher bound of the Lebesgue values of
a Fourier multiplier symbol lies between the essential supremum of `‖m‖` and the multiplier
constant. -/
theorem eLpNorm_top_le_of_radBound {p : ℝ} (hp : 0 < p) (hm : LocallyIntegrable m volume)
    (h : RadBound p {T | ∃ ξ, Tendsto (fun r ↦ ⨍ η in Metric.ball ξ r, ‖m η - T‖)
      (𝓝[>] 0) (𝓝 0)} C) :
    eLpNorm m ∞ volume ≤ C := by
  rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_nnNorm_bound ?_
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_ball_norm_sub volume hm] with ξ hξ
  exact h.norm_le hp ⟨ξ, hξ⟩

end TauCeti
