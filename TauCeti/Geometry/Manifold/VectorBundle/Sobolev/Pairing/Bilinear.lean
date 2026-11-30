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

/-- A representative has the given chart readings almost everywhere in each preferred chart. -/
abbrev Represents {r : ℝ≥0∞} [Fact (1 ≤ r)] {n : ℕ}
    (w : SobolevSection A μ r n) (s : ∀ x, V x) : Prop :=
  ∀ i, A.sectionChartData.chartValueL μ r n i w =ᵐ[μ.restrict (A.image i)] A.coord i s

omit [MeasurableSpace M] [BorelSpace M] in
/-- Representatives of two Sobolev sections add to a representative of their sum. -/
theorem Represents.add {r : ℝ≥0∞} [Fact (1 ≤ r)] {n : ℕ} {w w' : SobolevSection A μ r n}
    {s s' : ∀ x, V x} (hs : Represents w s) (hs' : Represents w' s') :
    Represents (w + w') (s + s') :=
  fun i ↦ chartValueL_add_ae_coord (hs i) (hs' i)

omit [MeasurableSpace M] [BorelSpace M] in
/-- A scalar multiple of a representative represents the scalar multiple of the section. -/
theorem Represents.smul {r : ℝ≥0∞} [Fact (1 ≤ r)] {n : ℕ} (c : ℝ) {w : SobolevSection A μ r n}
    {s : ∀ x, V x} (hs : Represents w s) : Represents (c • w) (c • s) :=
  fun i ↦ chartValueL_smul_ae_coord c (hs i)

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

omit hν [MeasurableSpace M] [BorelSpace M] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/- `IsCompact.exists_bound_of_continuousOn` cannot take `hβ i` directly: the topology on
`F →L[ℝ] F →L[ℝ] ℝ` in `hβ` is `ContinuousLinearMap.topologicalSpace`, which does not unify with
the norm topology that lemma expects, so the bound goes through the continuous norm. -/
private theorem exists_chartBilinear_norm_le (i : Fin A.n) :
    ∃ K : ℝ, ∀ x ∈ closure (A.dom i), ‖chartBilinear A β i x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (A.isCompact_closure_dom i).exists_bound_of_continuousOn
    ((continuous_norm (E := F →L[ℝ] F →L[ℝ] ℝ)).comp_continuousOn (hβ i))
  exact ⟨K, fun x hx ↦ (le_abs_self _).trans (hK x hx)⟩

variable [HolderConjugate p q]

omit hν [MeasurableSpace M] [BorelSpace M] in
private theorem exists_setLIntegral_pair_le (i : Fin A.n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : SobolevSection A μ p k) (v : SobolevSection A μ q l)
      (s t : ∀ x, V x), Represents u s → Represents v t →
      (∫⁻ y in A.image i, ‖β ((A.chart i).symm y) (s ((A.chart i).symm y))
        (t ((A.chart i).symm y))‖ₑ ∂μ) ≤ C * ‖u‖ₑ * ‖v‖ₑ := by
  obtain ⟨K, hK⟩ := exists_chartBilinear_norm_le hβ i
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


private def rep {r : ℝ≥0∞} [Fact (1 ≤ r)] {n : ℕ}
    (w : SobolevSection A μ r n) : ∀ x, V x :=
  (exists_ae_eq_coord w).choose

omit [MeasurableSpace M] [BorelSpace M] hβ hν in
private theorem represents_rep {r : ℝ≥0∞} [Fact (1 ≤ r)] {n : ℕ}
    (w : SobolevSection A μ r n) : Represents w (rep w) :=
  (exists_ae_eq_coord w).choose_spec

omit hν hβ [HolderConjugate p q] in
private def integralPair (β : ∀ x, V x →L[ℝ] V x →L[ℝ] ℝ) (ν : Measure M)
    (u : SobolevSection A μ p k) (v : SobolevSection A μ q l) : ℝ :=
  ∫ x, β x (rep u x) (rep v x) ∂ν

omit hβ [HolderConjugate p q] in
private theorem integralPair_eq {u : SobolevSection A μ p k} {v : SobolevSection A μ q l}
    {s t : ∀ x, V x} (hs : Represents u s) (ht : Represents v t) :
    integralPair β ν u v = ∫ x, β x (s x) (t x) ∂ν := by
  apply integral_congr_ae
  filter_upwards [ae_eq_of_ae_eq_coord hν (represents_rep u) hs,
    ae_eq_of_ae_eq_coord hν (represents_rep v) ht] with x hx hy
  rw [hx, hy]

private def pairLinear : SobolevSection A μ p k →ₗ[ℝ] SobolevSection A μ q l →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (integralPair β ν)
    (fun u₁ u₂ v ↦ by
      have hs := Represents.add (represents_rep u₁) (represents_rep u₂)
      rw [integralPair_eq hν hs (represents_rep v), integralPair_eq hν (represents_rep u₁)
        (represents_rep v), integralPair_eq hν (represents_rep u₂) (represents_rep v)]
      simp only [Pi.add_apply, map_add, add_apply]
      exact integral_add (integrable_pair hβ hν (represents_rep u₁) (represents_rep v))
        (integrable_pair hβ hν (represents_rep u₂) (represents_rep v)))
    (fun c u v ↦ by
      rw [integralPair_eq hν (Represents.smul c (represents_rep u)) (represents_rep v),
        integralPair_eq hν (represents_rep u) (represents_rep v)]
      simp only [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]
      exact integral_const_mul c _)
    (fun u v₁ v₂ ↦ by
      have ht := Represents.add (represents_rep v₁) (represents_rep v₂)
      rw [integralPair_eq hν (represents_rep u) ht, integralPair_eq hν (represents_rep u)
        (represents_rep v₁), integralPair_eq hν (represents_rep u) (represents_rep v₂)]
      simp only [Pi.add_apply, map_add]
      exact integral_add (integrable_pair hβ hν (represents_rep u) (represents_rep v₁))
        (integrable_pair hβ hν (represents_rep u) (represents_rep v₂)))
    (fun c u v ↦ by
      rw [integralPair_eq hν (represents_rep u) (Represents.smul c (represents_rep v)),
        integralPair_eq hν (represents_rep u) (represents_rep v)]
      simp only [Pi.smul_apply, map_smul, smul_eq_mul]
      exact integral_const_mul c _)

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
    (hle u v _ _ (represents_rep u) (represents_rep v))).trans_eq ?_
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
