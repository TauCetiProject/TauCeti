/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Integral
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Bilinear pairings of Sobolev sections

A continuous bilinear coefficient in each preferred chart of a finite bundle
atlas gives an integral pairing between two native Sobolev section spaces.
The exponents are Hölder conjugates, including the endpoints, and the two
finite orders may differ. The integral is measured by a positive density on
the base and can be evaluated on any two representatives.

The bound follows from the operator norm of each coefficient on the compact
chart margin, the chartwise Hölder inequality, and the comparison between
the density measure and the chart Haar measures.
-/

public noncomputable section

open Bundle ENNReal MeasureTheory Set
open scoped ENNReal Manifold

namespace TauCeti.SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, NormedSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {μ : Measure E} [μ.IsAddHaarMeasure]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {k l : ℕ} {ν : Measure M}

variable {β : ∀ x, V x →L[ℝ] V x →L[ℝ] ℝ}

/-- The coefficient of a bilinear bundle pairing in a preferred frame. -/
def chartBilinear (A : FiniteBundleAtlas E M F V) (β : ∀ x, V x →L[ℝ] V x →L[ℝ] ℝ)
    (i : Fin A.n) (x : M) : F →L[ℝ] F →L[ℝ] ℝ :=
  (β x).bilinearComp ((A.triv i).symmL ℝ x) ((A.triv i).symmL ℝ x)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ F] in
@[simp]
theorem chartBilinear_apply (i : Fin A.n) (x : M) (a b : F) :
    chartBilinear A β i x a b = β x ((A.triv i).symmL ℝ x a) ((A.triv i).symmL ℝ x b) :=
  (rfl)

variable (hβ : ∀ i, ContinuousOn (chartBilinear A β i) (closure (A.dom i)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ F] in
private theorem chart_pair_eq {i : Fin A.n} {y : E} (hy : y ∈ A.image i) (s t : ∀ x, V x) :
    β ((A.chart i).symm y) (s ((A.chart i).symm y)) (t ((A.chart i).symm y)) =
      chartBilinear A β i ((A.chart i).symm y) (A.coord i s y) (A.coord i t y) := by
  simp only [chartBilinear_apply]
  have hyt := A.dom_subset_baseSet i (A.symm_mem_dom hy)
  rw [A.symmL_coord hyt, A.symmL_coord hyt]

variable (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν)
include hν hβ

/-- Pairing any two Sobolev representatives gives an almost everywhere strongly measurable
function for the positive density measure. -/
theorem aestronglyMeasurable_pair {u : SobolevSection A μ p k} {v : SobolevSection A μ q l}
    {s t : ∀ x, V x} (hs : Represents u s) (ht : Represents v t) :
    AEStronglyMeasurable (fun x ↦ β x (s x) (t x)) ν := by
  refine A.aestronglyMeasurable_of_forall (μ := μ) hν fun i ↦ ?_
  have hmeas := (A.image i).isOpen.measurableSet
  have hc : ContinuousOn (fun y ↦ chartBilinear A β i ((A.chart i).symm y)) (A.image i) :=
    (hβ i).comp (A.continuousOn_chart_symm i) fun _ hy ↦ subset_closure (A.symm_mem_dom hy)
  let T := A.sectionChartData.chartValueL μ p k i
  let R := A.sectionChartData.chartValueL μ q l i
  let B := fun y ↦ chartBilinear A β i ((A.chart i).symm y)
  have h₁ : AEStronglyMeasurable (T u) (μ.restrict (A.image i)) :=
    Lp.aestronglyMeasurable (T u)
  have h₂ : AEStronglyMeasurable (R v) (μ.restrict (A.image i)) :=
    Lp.aestronglyMeasurable (R v)
  have hB : AEStronglyMeasurable B (μ.restrict (A.image i)) := hc.aestronglyMeasurable hmeas
  let f : ((F →L[ℝ] F →L[ℝ] ℝ) × F) × F → ℝ := fun ((b, a), c) ↦ b a c
  have hf : Continuous f := by fun_prop
  refine (hf.comp_aestronglyMeasurable ((hB.prodMk h₁).prodMk h₂)).congr ?_
  filter_upwards [hs i, ht i, ae_restrict_mem hmeas] with y hy hz hyi
  rw [chart_pair_eq hyi, ← hy, ← hz]

variable [HolderConjugate p q]

omit hν [MeasurableSpace M] [BorelSpace M] in
private theorem exists_setLIntegral_pair_le (i : Fin A.n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : SobolevSection A μ p k) (v : SobolevSection A μ q l)
      (s t : ∀ x, V x), Represents u s → Represents v t →
      (∫⁻ y in A.image i, ‖β ((A.chart i).symm y) (s ((A.chart i).symm y))
        (t ((A.chart i).symm y))‖ₑ ∂μ) ≤ C * ‖u‖ₑ * ‖v‖ₑ := by
  obtain ⟨K, hK⟩ := (A.isCompact_closure_dom i).exists_bound_of_continuousOn
    (E := F →L[ℝ] F →L[ℝ] ℝ) (hβ i)
  let T := A.sectionChartData.chartValueL μ p k i
  let R := A.sectionChartData.chartValueL μ q l i
  refine ⟨ENNReal.ofReal K * ‖T‖ₑ * ‖R‖ₑ,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) eNorm_ne_top,
    fun u v s t hs ht ↦ ?_⟩
  have hmeas := (A.image i).isOpen.measurableSet
  let m : Measure E := μ.restrict (A.sectionChartData.image i)
  have h₁ : AEStronglyMeasurable (T u) m := Lp.aestronglyMeasurable (T u)
  have h₂ : AEStronglyMeasurable (R v) m := Lp.aestronglyMeasurable (R v)
  have hmul : AEStronglyMeasurable (fun y ↦ ‖T u y‖ * ‖R v y‖) m := h₁.norm.mul h₂.norm
  have hh :
      eLpNorm (fun y ↦ ‖T u y‖ * ‖R v y‖) 1 m ≤ eLpNorm (T u) p m * eLpNorm (R v) q m := by
    simpa only [ENNReal.coe_one, one_mul] using
      (eLpNorm_le_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := 1)
        (fun (a b : F) ↦ ‖a‖ * ‖b‖) 1 (by fun_prop) h₁ h₂
        (.of_forall fun _ ↦ by simp))
  have hT : ‖T u‖ₑ ≤ ‖T‖ₑ * ‖u‖ₑ := T.le_opENorm u
  have hR : ‖R v‖ₑ ≤ ‖R‖ₑ * ‖v‖ₑ := R.le_opENorm v
  calc
    _ ≤ ∫⁻ y in A.image i, ENNReal.ofReal K * ‖‖T u y‖ * ‖R v y‖‖ₑ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hs i, ht i, ae_restrict_mem hmeas] with y hy hz hyi
      rw [chart_pair_eq hyi, ← hy, ← hz]
      let B := chartBilinear A β i ((A.chart i).symm y)
      have hBK : ‖B‖ ≤ K := hK _ (subset_closure (A.symm_mem_dom hyi))
      have hbound := B.le_opNorm₂ (T u y) (R v y)
      rw [← ofReal_norm, ← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
      rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg B)]
      gcongr
    _ = ENNReal.ofReal K * eLpNorm (fun y ↦ ‖T u y‖ * ‖R v y‖) 1 m := by
      rw [← FiniteBundleAtlas.sectionChartData_image,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_eNorm hmul]
    _ ≤ ENNReal.ofReal K * (‖T u‖ₑ * ‖R v‖ₑ) := by
      gcongr
      simpa only [Lp.eNorm_def] using hh
    _ ≤ ENNReal.ofReal K * ((‖T‖ₑ * ‖u‖ₑ) * (‖R‖ₑ * ‖v‖ₑ)) := by gcongr
    _ = _ := by ring

/-- The integral of the absolute value of the fibre pairing of any representatives is bounded by a
finite constant, independent of the sections, times the product of the two native Sobolev
norms. -/
theorem exists_lintegral_pair_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : SobolevSection A μ p k) (v : SobolevSection A μ q l)
      (s t : ∀ x, V x), Represents u s → Represents v t →
      (∫⁻ x, ‖β x (s x) (t x)‖ₑ ∂ν) ≤ C * ‖u‖ₑ * ‖v‖ₑ := by
  obtain ⟨C, hC, hle⟩ := A.exists_lintegral_le (μ := μ) hν
  choose c hc hci using fun i ↦ exists_setLIntegral_pair_le (p := p) (q := q)
    (k := k) (l := l) (μ := μ) hβ i
  refine ⟨C * ∑ i, c i, ENNReal.mul_ne_top hC
    (ENNReal.sum_ne_top.2 fun i _ ↦ hc i), fun u v s t hs ht ↦ (hle _).trans ?_⟩
  calc
    _ ≤ C * ∑ i, c i * ‖u‖ₑ * ‖v‖ₑ :=
      by
        gcongr
        exact hci _ u v s t hs ht
    _ = _ := by simp only [← Finset.sum_mul, mul_assoc]

/-- The fibre pairing of representatives at conjugate exponents is integrable. -/
theorem integrable_pair {u : SobolevSection A μ p k} {v : SobolevSection A μ q l}
    {s t : ∀ x, V x} (hs : Represents u s) (ht : Represents v t) :
    Integrable (fun x ↦ β x (s x) (t x)) ν := by
  obtain ⟨C, hC, hle⟩ := exists_lintegral_pair_le (p := p) (q := q) (k := k) (l := l) (μ := μ) hβ hν
  exact ⟨aestronglyMeasurable_pair hβ hν hs ht,
    (hle u v s t hs ht).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top eNorm_lt_top)
      eNorm_lt_top)⟩

omit hν hβ [HolderConjugate p q] in
private def integralPair (β : ∀ x, V x →L[ℝ] V x →L[ℝ] ℝ) (ν : Measure M)
    (u : SobolevSection A μ p k) (v : SobolevSection A μ q l) : ℝ :=
  ∫ x, β x (u.representative x) (v.representative x) ∂ν

omit hβ [HolderConjugate p q] in
private theorem integralPair_eq {u : SobolevSection A μ p k} {v : SobolevSection A μ q l}
    {s t : ∀ x, V x} (hs : Represents u s) (ht : Represents v t) :
    integralPair β ν u v = ∫ x, β x (s x) (t x) ∂ν := by
  apply integral_congr_ae
  filter_upwards [ae_eq_of_ae_eq_coord hν (represents_representative u) hs,
    ae_eq_of_ae_eq_coord hν (represents_representative v) ht] with x hx hy
  rw [hx, hy]

private theorem integralPair_add_left (u₁ u₂ : SobolevSection A μ p k)
    (v : SobolevSection A μ q l) :
    integralPair β ν (u₁ + u₂) v = integralPair β ν u₁ v + integralPair β ν u₂ v := by
  have hu₁ := represents_representative u₁
  have hu₂ := represents_representative u₂
  have hv := represents_representative v
  rw [integralPair_eq hν (hu₁.add hu₂) hv, integralPair_eq hν hu₁ hv, integralPair_eq hν hu₂ hv]
  simp only [Pi.add_apply, map_add, add_apply]
  exact integral_add (integrable_pair hβ hν hu₁ hv) (integrable_pair hβ hν hu₂ hv)

private theorem integralPair_add_right (u : SobolevSection A μ p k)
    (v₁ v₂ : SobolevSection A μ q l) :
    integralPair β ν u (v₁ + v₂) = integralPair β ν u v₁ + integralPair β ν u v₂ := by
  have hu := represents_representative u
  have hv₁ := represents_representative v₁
  have hv₂ := represents_representative v₂
  rw [integralPair_eq hν hu (hv₁.add hv₂), integralPair_eq hν hu hv₁, integralPair_eq hν hu hv₂]
  simp only [Pi.add_apply, map_add]
  exact integral_add (integrable_pair hβ hν hu hv₁) (integrable_pair hβ hν hu hv₂)

omit hβ [HolderConjugate p q] in
private theorem integralPair_smul_left (c : ℝ) (u : SobolevSection A μ p k)
    (v : SobolevSection A μ q l) : integralPair β ν (c • u) v = c * integralPair β ν u v := by
  have hu := represents_representative u
  have hv := represents_representative v
  rw [integralPair_eq hν (hu.smul c) hv, integralPair_eq hν hu hv]
  simp only [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]
  exact integral_const_mul c _

omit hβ [HolderConjugate p q] in
private theorem integralPair_smul_right (c : ℝ) (u : SobolevSection A μ p k)
    (v : SobolevSection A μ q l) : integralPair β ν u (c • v) = c * integralPair β ν u v := by
  have hu := represents_representative u
  have hv := represents_representative v
  rw [integralPair_eq hν hu (hv.smul c), integralPair_eq hν hu hv]
  simp only [Pi.smul_apply, map_smul, smul_eq_mul]
  exact integral_const_mul c _

private def pairLinear : SobolevSection A μ p k →ₗ[ℝ] SobolevSection A μ q l →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (integralPair β ν) (integralPair_add_left hβ hν) (integralPair_smul_left hν)
    (integralPair_add_right hβ hν) (integralPair_smul_right hν)

private theorem pairLinear_apply (u : SobolevSection A μ p k) (v : SobolevSection A μ q l) :
    pairLinear hβ hν u v = integralPair β ν u v := by
  rw [pairLinear, LinearMap.mk₂_apply]

private theorem exists_pairLinear_bound :
    ∃ C, ∀ u v, ‖pairLinear hβ hν (μ := μ) (p := p) (q := q) (k := k) (l := l) u v‖ ≤
      C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, hle⟩ := exists_lintegral_pair_le (p := p) (q := q) (k := k) (l := l)
    (μ := μ) hβ hν
  refine ⟨C.toReal, fun u v ↦ ?_⟩
  rw [pairLinear_apply]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simp only [ofReal_norm]
  refine (ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC eNorm_ne_top) eNorm_ne_top)
    (hle u v _ _ (represents_representative u) (represents_representative v))).trans_eq ?_
  simp only [ENNReal.toReal_mul, toReal_eNorm]

/-- A continuous bilinear fibre pairing whose chart coefficients are continuous on the
compact preferred chart margins induces a bounded Sobolev pairing at conjugate exponents. -/
def pairingL : SobolevSection A μ p k →L[ℝ] SobolevSection A μ q l →L[ℝ] ℝ :=
  (pairLinear hβ hν).mkContinuous₂ _ (exists_pairLinear_bound hβ hν).choose_spec

/-- The Sobolev pairing integrates the pointwise pairing of any representatives. -/
theorem pairingL_apply {u : SobolevSection A μ p k} {v : SobolevSection A μ q l}
    {s t : ∀ x, V x} (hs : Represents u s) (ht : Represents v t) :
    pairingL hβ hν u v = ∫ x, β x (s x) (t x) ∂ν := by
  rw [pairingL, LinearMap.mkContinuous₂_apply, pairLinear_apply]
  exact integralPair_eq hν hs ht

end TauCeti.SobolevSection
