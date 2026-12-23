/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Martingale.Basic

/-!
# Second moments of martingale increments

Let `X` and `Y` be martingales with values in Banach spaces, in `L^p` and `L^q` at time `j` for
Hölder conjugate exponents `p` and `q`, and let `B` be a continuous bilinear map. For `i ≤ j`,
conditioning on `ℱ i` turns the product of the increments over `(i, j]` into the increment of the
product:

`E[B (X j - X i) (Y j - Y i) | ℱ i] = E[B (X j) (Y j) | ℱ i] - B (X i) (Y i)`

(`MeasureTheory.Martingale.condExp_bilin_sub_sub`). The same identity holds after integration
against a bounded `ℱ i`-measurable weight
(`MeasureTheory.Martingale.integral_smul_bilin_sub_sub`).

For a martingale with values in a Hilbert space and `B` the inner product, this says that
`E[‖X j - X i‖² | ℱ i] = E[‖X j‖² | ℱ i] - ‖X i‖²`. So the increments of any process compensating
`‖X‖²` measure the squared increments of `X`, which is how the predictable quadratic variation
controls a stochastic integral.

## Main results

* `MeasureTheory.Martingale.condExp_bilin_sub_sub`,
  `MeasureTheory.Martingale.integral_smul_bilin_sub_sub`: the product of two increments, given the
  past and integrated against a bounded weight known at time `i`.
* `MeasureTheory.Martingale.condExp_inner`: `E[⟪X i, X j⟫ | ℱ i] = ‖X i‖²`.
* `MeasureTheory.Martingale.condExp_norm_sub_sq`,
  `MeasureTheory.Martingale.integral_mul_norm_sub_sq`,
  `MeasureTheory.Martingale.setIntegral_norm_sub_sq`: the squared norm of an increment, given the
  past, integrated against a bounded weight known at time `i`, and integrated over an event known
  at time `i`.
* `MeasureTheory.Martingale.integral_norm_sq_eq_add`: `E‖X j‖² = E‖X i‖² + E‖X j - X i‖²`.
* `MeasureTheory.Martingale.cauchySeq_toLp`: the values of a Hilbert-valued martingale bounded in
  `L²` form a Cauchy net in `L²`.
* `MeasureTheory.Martingale.condExp_sq`, `MeasureTheory.Martingale.setIntegral_sub_sq`: the real
  forms, with squares in place of squared norms.

The time index is any preorder and the measure is arbitrary. If the measure is not σ-finite on
`ℱ i`, then `X i = 0` almost everywhere and the conditional expectations given `ℱ i` are `0` by
convention, so that the identities still hold.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §17.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory.Martingale

variable {Ω ι E F G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ι mΩ} {i j : ι}

section Bilinear

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {X : ι → Ω → E} {Y : ι → Ω → F} {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- **The product of two martingale increments, given the past.** For martingales `X` and `Y`
that are in `L^p` and `L^q` at time `j` for Hölder conjugate exponents `p` and `q`, a continuous
bilinear map `B` and `i ≤ j`,
`E[B (X j - X i) (Y j - Y i) | ℱ i] = E[B (X j) (Y j) | ℱ i] - B (X i) (Y i)`. -/
theorem condExp_bilin_sub_sub (hX : Martingale X ℱ μ) (hY : Martingale Y ℱ μ)
    (B : E →L[ℝ] F →L[ℝ] G) (hij : i ≤ j) (hXj : MemLp (X j) p μ) (hYj : MemLp (Y j) q μ) :
    μ[fun ω ↦ B (X j ω - X i ω) (Y j ω - Y i ω) | ℱ i] =ᵐ[μ]
      fun ω ↦ μ[fun ω ↦ B (X j ω) (Y j ω) | ℱ i] ω - B (X i ω) (Y i ω) := by
  have hXi := hX.memLp_of_le hij (ENNReal.HolderConjugate.one_le p q) hXj
  have hYi := hY.memLp_of_le hij (ENNReal.HolderConjugate.one_le q p) hYj
  have hjj := memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hXj hYj)
  have hij' := memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hXi hYj)
  have hΔi := memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hXj.sub hXi) hYi)
  -- `B (X j - X i) (Y j - Y i) = B (X j) (Y j) - B (X i) (Y j) - B (X j - X i) (Y i)`
  have hsplit : (fun ω ↦ B (X j ω - X i ω) (Y j ω - Y i ω)) =
      (fun ω ↦ B (X j ω) (Y j ω)) - (fun ω ↦ B (X i ω) (Y j ω))
        - fun ω ↦ B ((X j - X i) ω) (Y i ω) := by
    ext ω
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, map_sub (B _), B.map_sub₂ _ _ (Y j ω)]
  rw [hsplit]
  filter_upwards [condExp_sub (hjj.sub hij') hΔi (ℱ i), condExp_sub hjj hij' (ℱ i),
    hY.condExp_bilin_left B hij (hX.stronglyMeasurable i).aestronglyMeasurable hij',
    condExp_bilin_of_aestronglyMeasurable_right B
      (hY.stronglyMeasurable i).aestronglyMeasurable hΔi ((hX.integrable j).sub (hX.integrable i)),
    hX.condExp_sub_ae_eq le_rfl hij] with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, h₄, h₅]
  simp

omit [CompleteSpace G] in
/-- **The product of two martingale increments, integrated against a known weight.** For
martingales `X` and `Y` that are in `L^p` and `L^q` at time `j` for Hölder conjugate exponents `p`
and `q`, a continuous bilinear map `B`, `i ≤ j` and a bounded real weight `g` known at time `i`,
`∫ g • B (X j - X i) (Y j - Y i) = ∫ g • (B (X j) (Y j) - B (X i) (Y i))`. -/
theorem integral_smul_bilin_sub_sub (hX : Martingale X ℱ μ) (hY : Martingale Y ℱ μ)
    (B : E →L[ℝ] F →L[ℝ] G) (hij : i ≤ j) (hXj : MemLp (X j) p μ) (hYj : MemLp (Y j) q μ)
    {g : Ω → ℝ} (hg : AEStronglyMeasurable[ℱ i] g μ) {C : ℝ} (hgC : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ C) :
    ∫ ω, g ω • B (X j ω - X i ω) (Y j ω - Y i ω) ∂μ =
      ∫ ω, g ω • (B (X j ω) (Y j ω) - B (X i ω) (Y i ω)) ∂μ := by
  by_cases hG : CompleteSpace G
  swap
  · simp only [integral_of_not_completeSpace hG]
  by_cases hσ : SigmaFinite (μ.trim (ℱ.le i))
  swap
  · refine integral_congr_ae ?_
    filter_upwards [hX.ae_eq_zero_of_not_sigmaFinite hσ, hY.ae_eq_zero_of_not_sigmaFinite hσ]
      with ω h₁ h₂
    simp [h₁, h₂]
  have hXi := hX.memLp_of_le hij (ENNReal.HolderConjugate.one_le p q) hXj
  have hYi := hY.memLp_of_le hij (ENNReal.HolderConjugate.one_le q p) hYj
  have hΔ := memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hXj.sub hXi) (hYj.sub hYi))
  have hjj := memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hXj hYj)
  have hii := memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hXi hYi)
  have hg' := hg.mono (ℱ.le i)
  have hii' : μ[fun ω ↦ B (X i ω) (Y i ω) | ℱ i] = fun ω ↦ B (X i ω) (Y i ω) :=
    condExp_of_stronglyMeasurable (ℱ.le i)
      (B.continuous₂.comp_stronglyMeasurable
        ((hX.stronglyMeasurable i).prodMk (hY.stronglyMeasurable i))) hii
  -- Both integrands have the same conditional expectation given `ℱ i`.
  refine (integral_condExp (ℱ.le i)).symm.trans
    ((integral_congr_ae ?_).trans (integral_condExp (ℱ.le i)))
  filter_upwards [condExp_smul_of_aestronglyMeasurable_left hg (hΔ.bdd_smul C hg' hgC) hΔ,
    condExp_smul_of_aestronglyMeasurable_left hg ((hjj.sub hii).bdd_smul C hg' hgC)
      (hjj.sub hii),
    hX.condExp_bilin_sub_sub hY B hij hXj hYj, condExp_sub hjj hii (ℱ i)] with ω h₁ h₂ h₃ h₄
  rw [hii'] at h₄
  exact h₁.trans ((congrArg (g ω • ·) (h₃.trans h₄.symm)).trans h₂.symm)

end Bilinear

section Hilbert

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E}

/-- For a Hilbert-valued martingale that is square integrable at time `j` and `i ≤ j`,
`E[⟪X i, X j⟫ | ℱ i] = ‖X i‖²`. -/
theorem condExp_inner (hX : Martingale X ℱ μ) (hij : i ≤ j) (hj : MemLp (X j) 2 μ) :
    μ[fun ω ↦ inner ℝ (X i ω) (X j ω) | ℱ i] =ᵐ[μ] fun ω ↦ ‖X i ω‖ ^ 2 := by
  have hint := memLp_one_iff_integrable.1
    ((innerSL ℝ).memLp_of_bilin 1 (hX.memLp_of_le hij one_le_two hj) hj)
  simpa only [innerSL_real_apply_apply, real_inner_self_eq_norm_sq] using
    hX.condExp_bilin_left (innerSL ℝ) hij (hX.stronglyMeasurable i).aestronglyMeasurable hint

/-- **The squared norm of a martingale increment, given the past.** For a Hilbert-valued
martingale that is square integrable at time `j` and `i ≤ j`,
`E[‖X j - X i‖² | ℱ i] = E[‖X j‖² | ℱ i] - ‖X i‖²`. -/
theorem condExp_norm_sub_sq (hX : Martingale X ℱ μ) (hij : i ≤ j) (hj : MemLp (X j) 2 μ) :
    μ[fun ω ↦ ‖X j ω - X i ω‖ ^ 2 | ℱ i] =ᵐ[μ]
      fun ω ↦ μ[fun ω ↦ ‖X j ω‖ ^ 2 | ℱ i] ω - ‖X i ω‖ ^ 2 := by
  simpa only [innerSL_real_apply_apply, real_inner_self_eq_norm_sq] using
    hX.condExp_bilin_sub_sub hX (innerSL ℝ) hij hj hj

/-- **The squared norm of a martingale increment, integrated against a known weight.** For a
Hilbert-valued martingale that is square integrable at time `j`, `i ≤ j` and a bounded weight `g`
known at time `i`, `∫ g ‖X j - X i‖² = ∫ g (‖X j‖² - ‖X i‖²)`. -/
theorem integral_mul_norm_sub_sq (hX : Martingale X ℱ μ) (hij : i ≤ j) (hj : MemLp (X j) 2 μ)
    {g : Ω → ℝ} (hg : AEStronglyMeasurable[ℱ i] g μ) {C : ℝ} (hgC : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ C) :
    ∫ ω, g ω * ‖X j ω - X i ω‖ ^ 2 ∂μ = ∫ ω, g ω * (‖X j ω‖ ^ 2 - ‖X i ω‖ ^ 2) ∂μ := by
  simpa only [innerSL_real_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul] using
    hX.integral_smul_bilin_sub_sub hX (innerSL ℝ) hij hj hj hg hgC

/-- On an event known at time `i`, the integral of the squared norm of the increment `X j - X i`
of a Hilbert-valued martingale is the integral of `‖X j‖² - ‖X i‖²`. -/
theorem setIntegral_norm_sub_sq (hX : Martingale X ℱ μ) (hij : i ≤ j) (hj : MemLp (X j) 2 μ)
    {A : Set Ω} (hA : MeasurableSet[ℱ i] A) :
    ∫ ω in A, ‖X j ω - X i ω‖ ^ 2 ∂μ = ∫ ω in A, (‖X j ω‖ ^ 2 - ‖X i ω‖ ^ 2) ∂μ := by
  have h := hX.integral_mul_norm_sub_sq hij hj (g := A.indicator fun _ ↦ 1) (C := 1)
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
    (.of_forall fun ω ↦ (norm_indicator_le_norm_self _ _).trans (by simp))
  simpa only [← smul_eq_mul, TauCeti.integral_indicator_one_smul (ℱ.le i A hA)] using h

/-- **Pythagoras for a martingale increment.** For a Hilbert-valued martingale that is square
integrable at time `j` and `i ≤ j`, `E‖X j‖² = E‖X i‖² + E‖X j - X i‖²`. -/
theorem integral_norm_sq_eq_add (hX : Martingale X ℱ μ) (hij : i ≤ j) (hj : MemLp (X j) 2 μ) :
    ∫ ω, ‖X j ω‖ ^ 2 ∂μ = ∫ ω, ‖X i ω‖ ^ 2 ∂μ + ∫ ω, ‖X j ω - X i ω‖ ^ 2 ∂μ := by
  have h := hX.setIntegral_norm_sub_sq hij hj MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_sub hj.norm.integrable_sq
    (hX.memLp_of_le hij one_le_two hj).norm.integrable_sq] at h
  rw [h, add_sub_cancel]

/-- The values of a Hilbert-valued martingale bounded in `L²` form a Cauchy net in `L²`. The times
form any nonempty directed preorder, and no regularity of the paths is needed. -/
theorem cauchySeq_toLp [Nonempty ι] [IsDirectedOrder ι] (hX : Martingale X ℱ μ)
    (hmem : ∀ t, MemLp (X t) 2 μ) (hbdd : ⨆ t, eLpNorm (X t) 2 μ ≠ ∞) :
    CauchySeq fun t ↦ (hmem t).toLp (X t) := by
  have hnorm (t : ι) : ‖(hmem t).toLp (X t)‖ = (eLpNorm (X t) 2 μ).toReal := Lp.norm_toLp _ _
  have hle (t : ι) : ‖(hmem t).toLp (X t)‖ ≤ (⨆ t, eLpNorm (X t) 2 μ).toReal :=
    hnorm t ▸ ENNReal.toReal_mono hbdd (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t)
  -- The norms increase to their supremum, so the squared increments after a late time are small.
  have hlim : Tendsto (fun t ↦ ‖(hmem t).toLp (X t)‖ ^ 2) atTop
      (𝓝 ((⨆ t, eLpNorm (X t) 2 μ).toReal ^ 2)) := by
    simp_rw [hnorm]
    exact ((ENNReal.tendsto_toReal hbdd).comp
      (tendsto_atTop_iSup (hX.eLpNorm_monotone one_le_two))).pow 2
  refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
  obtain ⟨s, hs⟩ := (hlim.eventually_const_lt
    (sub_lt_self _ (pow_pos (half_pos hε) 2))).exists
  have hdist {t : ι} (hst : s ≤ t) : dist ((hmem t).toLp (X t)) ((hmem s).toLp (X s)) < ε / 2 := by
    have hadd : ‖(hmem t).toLp (X t)‖ ^ 2 =
        ‖(hmem s).toLp (X s)‖ ^ 2 + ‖(hmem t).toLp (X t) - (hmem s).toLp (X s)‖ ^ 2 := by
      rw [← MemLp.toLp_sub, MemLp.norm_toLp_sq, MemLp.norm_toLp_sq, MemLp.norm_toLp_sq]
      exact hX.integral_norm_sq_eq_add hst (hmem t)
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le ?_
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hle t) 2]
  refine ⟨_, image_mem_map (Ici_mem_atTop s), ?_⟩
  rintro _ ⟨t, ht, rfl⟩ _ ⟨r, hr, rfl⟩
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add (hdist ht) (hdist hr)).trans_eq
    (add_halves ε))

end Hilbert

section Real

variable {Y : ι → Ω → ℝ}

/-- The conditional square of a square-integrable real martingale value is
the current square plus the conditional square of the future increment. -/
theorem condExp_sq (hY : Martingale Y ℱ μ) (hij : i ≤ j) (hj : MemLp (Y j) 2 μ) :
    μ[fun ω ↦ Y j ω ^ 2 | ℱ i] =ᵐ[μ]
      fun ω ↦ Y i ω ^ 2 + μ[fun ω ↦ (Y j ω - Y i ω) ^ 2 | ℱ i] ω := by
  have h := hY.condExp_norm_sub_sq hij hj
  simp only [Real.norm_eq_abs, sq_abs] at h
  filter_upwards [h] with ω hω
  rw [hω, add_sub_cancel]

/-- On any event known at time `i`, the integral of the squared increment `(Y j - Y i) ^ 2` of
a square-integrable real martingale equals the integral of the difference of squares
`Y j ^ 2 - Y i ^ 2`. -/
theorem setIntegral_sub_sq (hY : Martingale Y ℱ μ) (hij : i ≤ j) (hj : MemLp (Y j) 2 μ)
    {A : Set Ω} (hA : MeasurableSet[ℱ i] A) :
    ∫ ω in A, (Y j ω - Y i ω) ^ 2 ∂μ = ∫ ω in A, (Y j ω ^ 2 - Y i ω ^ 2) ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using hY.setIntegral_norm_sub_sq hij hj hA

end Real

end MeasureTheory.Martingale
