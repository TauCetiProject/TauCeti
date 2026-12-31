/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Martingale.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Cauchy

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
  `MeasureTheory.Martingale.integral_smul_bilin_sub_sub`,
  `MeasureTheory.Martingale.setIntegral_bilin_sub_sub`: the product of two increments, given the
  past, integrated against a bounded weight known at time `i`, and integrated over an event known at
  time `i`.
* `MeasureTheory.Martingale.bilin_sub_of_condExp_bilin_sub_sub`: if the increments of an adapted
  integrable process `A` and the products `B (X j - X i) (Y j - Y i)` have the same conditional
  expectations given `ℱ i`, then `B (X i) (Y i) - A i` is a martingale.
* `MeasureTheory.Martingale.integral_trilin_sub_eq_sub_sub`: in the integral of the product of a
  bounded weight known at time `i`, of `X j - X i` and of a later value `Y k`, this value can be
  replaced by the increment `Y j - Y i`.
* `MeasureTheory.Martingale.condExp_inner`: `E[⟪X i, X j⟫ | ℱ i] = ‖X i‖²`.
* `MeasureTheory.Martingale.condExp_norm_sub_sq`,
  `MeasureTheory.Martingale.integral_mul_norm_sub_sq`,
  `MeasureTheory.Martingale.setIntegral_norm_sub_sq`: the squared norm of an increment, given the
  past, integrated against a bounded weight known at time `i`, and integrated over an event known
  at time `i`; `MeasureTheory.Martingale.setLIntegral_eNorm_sub_sq` is the last one for the Lebesgue
  integral.
* `MeasureTheory.Martingale.setIntegral_sub_eq_setIntegral_norm_sub_sq`: if `‖X‖² - A` is a
  martingale for a σ-finite filtration, the increments of `A` and the squared norms of the
  increments of `X` have the same integrals over the events known at time `i`.
* `MeasureTheory.Martingale.setIntegral_norm_sq_sub_norm_sq`: the integral of `‖X j‖² - ‖X i‖²` over
  an event known at time `i`, as a Lebesgue integral of `‖X j - X i‖²`.
* `MeasureTheory.Martingale.integral_norm_sq_eq_add`: `E‖X j‖² = E‖X i‖² + E‖X j - X i‖²`.
* `MeasureTheory.Martingale.setIntegral_norm_sub_sq_eq_add`: the squared norms of consecutive
  increments add up, over an event known at the intermediate time, if the total increment is square
  integrable; `MeasureTheory.Martingale.setLIntegral_eNorm_sub_sq_eq_add` is the same identity for
  Lebesgue integrals.
* `MeasureTheory.Martingale.norm_toLp_sq_eq_add`: the same identity for the norm of `L²`.
* `MeasureTheory.Martingale.cauchySeq_toLp`: the values of a Hilbert-valued martingale bounded in
  `L²` form a Cauchy net in `L²`.
* `MeasureTheory.Martingale.condExp_sq`, `MeasureTheory.Martingale.setIntegral_sub_sq`: the real
  forms, with squares in place of squared norms.

The time index is any preorder and the measure is arbitrary, except in the two results about a
compensator `A`, `MeasureTheory.Martingale.bilin_sub_of_condExp_bilin_sub_sub` and
`MeasureTheory.Martingale.setIntegral_sub_eq_setIntegral_norm_sub_sq`, which need the measure to be
σ-finite on the filtration since otherwise the compensator need not vanish where the conditional
expectations do. If the measure is not σ-finite on `ℱ i`, then `X i = 0` almost everywhere and the
conditional expectations given `ℱ i` are `0` by convention, so that the other identities still
hold.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §17.
-/

public section

open Filter
open scoped ENNReal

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

omit [CompleteSpace G] in
/-- **The product of two martingale increments, on an event known at the start.** For martingales
`X` and `Y` that are in `L^p` and `L^q` at time `j` for Hölder conjugate exponents `p` and `q`, a
continuous bilinear map `B`, `i ≤ j` and an event `A` known at time `i`,
`∫_A B (X j - X i) (Y j - Y i) = ∫_A (B (X j) (Y j) - B (X i) (Y i))`. -/
theorem setIntegral_bilin_sub_sub (hX : Martingale X ℱ μ) (hY : Martingale Y ℱ μ)
    (B : E →L[ℝ] F →L[ℝ] G) (hij : i ≤ j) (hXj : MemLp (X j) p μ) (hYj : MemLp (Y j) q μ)
    {A : Set Ω} (hA : MeasurableSet[ℱ i] A) :
    ∫ ω in A, B (X j ω - X i ω) (Y j ω - Y i ω) ∂μ =
      ∫ ω in A, (B (X j ω) (Y j ω) - B (X i ω) (Y i ω)) ∂μ := by
  have h := hX.integral_smul_bilin_sub_sub hY B hij hXj hYj (g := A.indicator fun _ ↦ 1) (C := 1)
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
    (.of_forall fun ω ↦ (norm_indicator_le_norm_self _ _).trans (by simp))
  simpa only [TauCeti.integral_indicator_one_smul (ℱ.le i A hA)] using h

/-- **Compensating the product of two martingales.** Let `X` and `Y` be martingales in `L^p` and
`L^q` for Hölder conjugate exponents `p` and `q`, `B` a continuous bilinear map, and `A` an adapted
integrable process, and let the measure be σ-finite on the filtration. If
`E[B (X j - X i) (Y j - Y i) | ℱ i] = E[A j - A i | ℱ i]` for all `i ≤ j`, then
`B (X i) (Y i) - A i` is a martingale. -/
theorem bilin_sub_of_condExp_bilin_sub_sub [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ)
    (hY : Martingale Y ℱ μ) (B : E →L[ℝ] F →L[ℝ] G) (hXp : ∀ i, MemLp (X i) p μ)
    (hYq : ∀ i, MemLp (Y i) q μ) {A : ι → Ω → G} (hA : StronglyAdapted ℱ A)
    (hAi : ∀ i, Integrable (A i) μ)
    (h : ∀ ⦃i j⦄, i ≤ j → μ[fun ω ↦ B (X j ω - X i ω) (Y j ω - Y i ω) | ℱ i] =ᵐ[μ]
      μ[fun ω ↦ A j ω - A i ω | ℱ i]) :
    Martingale (fun i ω ↦ B (X i ω) (Y i ω) - A i ω) ℱ μ := by
  refine ⟨fun i ↦ (B.continuous₂.comp_stronglyMeasurable
    ((hX.stronglyMeasurable i).prodMk (hY.stronglyMeasurable i))).sub (hA i), fun {i j} hij ↦ ?_⟩
  have hjj := memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hXp j) (hYq j))
  filter_upwards [hX.condExp_bilin_sub_sub hY B hij (hXp j) (hYq j), h hij,
    condExp_sub (hAi j) (hAi i) (ℱ i), condExp_sub hjj (hAi j) (ℱ i)] with ω h₁ h₂ h₃ h₄
  rw [condExp_of_stronglyMeasurable (ℱ.le i) (hA i) (hAi i)] at h₃
  have h₅ := h₁.symm.trans (h₂.trans h₃)
  rw [Pi.sub_apply, sub_eq_sub_iff_sub_eq_sub] at h₅
  exact h₄.trans h₅

omit [CompleteSpace G] in
/-- **Only the increment of `Y` over the same interval contributes.** Let `X` and `Y` be martingales
and `i ≤ j ≤ k`, such that `X j - X i` is in `L^p` and `Y k` is in `L^q` for Hölder conjugate
exponents `p` and `q`. Let `v` be a bounded weight known at time `i`. For a continuous trilinear map
`T`, `∫ T v (X j - X i) (Y k) = ∫ T v (X j - X i) (Y j - Y i)`. -/
theorem integral_trilin_sub_eq_sub_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ι}
    (hX : Martingale X ℱ μ) (hY : Martingale Y ℱ μ) (T : H →L[ℝ] E →L[ℝ] F →L[ℝ] G) (hij : i ≤ j)
    (hjk : j ≤ k) (hXij : MemLp (X j - X i) p μ) (hYk : MemLp (Y k) q μ) {v : Ω → H}
    (hv : AEStronglyMeasurable[ℱ i] v μ) {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ C) :
    ∫ ω, T (v ω) (X j ω - X i ω) (Y k ω) ∂μ =
      ∫ ω, T (v ω) (X j ω - X i ω) (Y j ω - Y i ω) ∂μ := by
  by_cases hσj : SigmaFinite (μ.trim (ℱ.le j))
  swap
  · -- Then `X j` and `X i` vanish almost everywhere.
    have hσi : ¬ SigmaFinite (μ.trim (ℱ.le i)) := fun _ ↦
      hσj (sigmaFiniteTrim_mono (ℱ.le j) (ℱ.mono hij))
    refine integral_congr_ae ?_
    filter_upwards [hX.ae_eq_zero_of_not_sigmaFinite hσj, hX.ae_eq_zero_of_not_sigmaFinite hσi]
      with ω h₁ h₂
    simp [h₁, h₂]
  have hq := ENNReal.HolderConjugate.one_le q p
  have hYj := hY.memLp_of_le hjk hq hYk
  have hYi := hY.memLp_of_le hij hq hYj
  have hΔ : MemLp (fun ω ↦ T (v ω) (X j ω - X i ω)) p μ :=
    T.memLp_of_bilin p (memLp_top_of_bound (hv.mono (ℱ.le i)) C hC) hXij
  -- `∫ T v (X j - X i) (Y k - Y j) = 0`: the first factors are known at time `j`.
  have h₁ : ∫ ω, T (v ω) (X j ω - X i ω) (Y k ω - Y j ω) ∂μ = 0 :=
    hY.integral_bilin_sub_eq_zero (.id ℝ (F →L[ℝ] G)) hjk
      (T.continuous₂.comp_aestronglyMeasurable ((hv.mono (ℱ.mono hij)).prodMk
        ((hX.stronglyMeasurable j).sub
          ((hX.stronglyMeasurable i).mono (ℱ.mono hij))).aestronglyMeasurable))
  -- `∫ T v (X j - X i) (Y i) = 0`: the weight and `Y i` are known at time `i`.
  have h₂ : ∫ ω, T (v ω) (X j ω - X i ω) (Y i ω) ∂μ = 0 := by
    by_cases hσi : SigmaFinite (μ.trim (ℱ.le i))
    · let T' : H →L[ℝ] F →L[ℝ] E →L[ℝ] G :=
        (ContinuousLinearMap.flipₗᵢ ℝ E F G).toContinuousLinearEquiv.toContinuousLinearMap ∘L T
      have hT' (e : H) (x : E) (y : F) : T' e y x = T e x y := by
        simp only [T', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.coe_flipₗᵢ,
          ContinuousLinearMap.flip_apply]
      have h := hX.integral_bilin_sub_eq_zero (.id ℝ (E →L[ℝ] G)) hij
        (T'.continuous₂.comp_aestronglyMeasurable
          (hv.prodMk (hY.stronglyMeasurable i).aestronglyMeasurable))
      simpa only [Function.uncurry_apply_pair, ContinuousLinearMap.id_apply, hT'] using h
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [hY.ae_eq_zero_of_not_sigmaFinite hσi] with ω h
      simp [h]
  have h₃ := integral_sub (hΔ.integrable_apply hYk) (hΔ.integrable_apply hYj)
  have h₄ := integral_sub (hΔ.integrable_apply hYj) (hΔ.integrable_apply hYi)
  simp only [← map_sub] at h₃ h₄
  rw [h₄, h₂, sub_zero, ← sub_eq_zero, ← h₃, h₁]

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
  simpa only [innerSL_real_apply_apply, real_inner_self_eq_norm_sq] using
    hX.setIntegral_bilin_sub_sub hX (innerSL ℝ) hij hj hj hA

/-- If `X` is a Hilbert-valued martingale that is square integrable at time `j` and `‖X‖² - A` is a
martingale, then for `i ≤ j` the increment `A j - A i` and the squared norm of `X j - X i` have the
same integral over every event known at time `i`. -/
theorem setIntegral_sub_eq_setIntegral_norm_sub_sq [SigmaFiniteFiltration μ ℱ] {A : ι → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hXA : Martingale (fun t ω ↦ ‖X t ω‖ ^ 2 - A t ω) ℱ μ) (hij : i ≤ j)
    (hj : MemLp (X j) 2 μ) {S : Set Ω} (hS : MeasurableSet[ℱ i] S) :
    ∫ ω in S, (A j ω - A i ω) ∂μ = ∫ ω in S, ‖X j ω - X i ω‖ ^ 2 ∂μ := by
  have hsq : Integrable (fun ω ↦ ‖X j ω‖ ^ 2 - ‖X i ω‖ ^ 2) μ :=
    hj.norm.integrable_sq.sub (hX.memLp_of_le hij one_le_two hj).norm.integrable_sq
  have hA : Integrable (fun ω ↦ A j ω - A i ω) μ :=
    hsq.sub_of_integrable_sub (hXA.integrable i) (hXA.integrable j)
  rw [hX.setIntegral_norm_sub_sq hij hj hS, eq_comm, ← sub_eq_zero,
    ← integral_sub hsq.integrableOn hA.integrableOn,
    ← sub_eq_zero.2 (hXA.setIntegral_eq hij hS).symm,
    ← integral_sub (hXA.integrable j).integrableOn (hXA.integrable i).integrableOn]
  simp only [sub_sub_sub_comm]

/-- **Pythagoras for a martingale increment.** For a Hilbert-valued martingale that is square
integrable at time `j` and `i ≤ j`, `E‖X j‖² = E‖X i‖² + E‖X j - X i‖²`. -/
theorem integral_norm_sq_eq_add (hX : Martingale X ℱ μ) (hij : i ≤ j) (hj : MemLp (X j) 2 μ) :
    ∫ ω, ‖X j ω‖ ^ 2 ∂μ = ∫ ω, ‖X i ω‖ ^ 2 ∂μ + ∫ ω, ‖X j ω - X i ω‖ ^ 2 ∂μ := by
  have h := hX.setIntegral_norm_sub_sq hij hj MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_sub hj.norm.integrable_sq
    (hX.memLp_of_le hij one_le_two hj).norm.integrable_sq] at h
  rw [h, add_sub_cancel]

/-- **Pythagoras for consecutive martingale increments**, on an event known at the intermediate
time. For a Hilbert-valued martingale, `i ≤ j ≤ k` such that the increment `X k - X i` is square
integrable and `A` known at time `j`, `∫_A ‖X k - X i‖² = ∫_A ‖X j - X i‖² + ∫_A ‖X k - X j‖²`.
The initial value `X i` need not be square integrable. -/
theorem setIntegral_norm_sub_sq_eq_add {k : ι} (hX : Martingale X ℱ μ) (hij : i ≤ j) (hjk : j ≤ k)
    (hk : MemLp (X k - X i) 2 μ) {A : Set Ω} (hA : MeasurableSet[ℱ j] A) :
    ∫ ω in A, ‖X k ω - X i ω‖ ^ 2 ∂μ =
      ∫ ω in A, ‖X j ω - X i ω‖ ^ 2 ∂μ + ∫ ω in A, ‖X k ω - X j ω‖ ^ 2 ∂μ := by
  -- From time `i` on, the martingale centered at `X i` is a martingale.
  have hY : Martingale (fun l : Set.Ici i ↦ X l - X i)
      (ℱ.comp (Subtype.val_monotone (p := (i ≤ ·)))) μ := by
    refine ⟨fun l ↦ ?_, fun {l m} hlm ↦ ?_⟩ <;> rw [Filtration.comp_apply]
    · exact (hX.stronglyMeasurable l).sub ((hX.stronglyMeasurable i).mono (ℱ.mono l.property))
    · exact hX.condExp_sub_ae_eq l.property hlm
  have hj : MemLp (X j - X i) 2 μ := hX.memLp_sub_of_le le_rfl hij hjk one_le_two hk
  have h := hY.setIntegral_norm_sub_sq (i := ⟨j, hij⟩) (j := ⟨k, hij.trans hjk⟩) hjk hk
    (A := A) (by rw [Filtration.comp_apply]; exact hA)
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at h
  rw [h, integral_sub (f := fun ω ↦ ‖X k ω - X i ω‖ ^ 2) (g := fun ω ↦ ‖X j ω - X i ω‖ ^ 2)
    hk.norm.integrable_sq.integrableOn hj.norm.integrable_sq.integrableOn, add_sub_cancel]

/-- For a Hilbert-valued martingale that is square integrable at time `j`, `i ≤ j` and `A` known at
time `i`, the Lebesgue integral of `‖X j - X i‖²` over `A` is the integral of `‖X j‖² - ‖X i‖²`. -/
theorem setLIntegral_eNorm_sub_sq (hX : Martingale X ℱ μ) (hij : i ≤ j) (hj : MemLp (X j) 2 μ)
    {A : Set Ω} (hA : MeasurableSet[ℱ i] A) :
    ∫⁻ ω in A, ‖X j ω - X i ω‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (∫ ω in A, (‖X j ω‖ ^ 2 - ‖X i ω‖ ^ 2) ∂μ) := by
  rw [← hX.setIntegral_norm_sub_sq hij hj hA]
  exact Integrable.lintegral_enorm_pow_eq_ofReal_integral
    (hj.sub (hX.memLp_of_le hij one_le_two hj)).norm.integrable_sq.integrableOn

/-- For a Hilbert-valued martingale that is square integrable at time `j`, `i ≤ j` and `A` known at
time `i`, the integral of `‖X j‖² - ‖X i‖²` over `A` equals the Lebesgue integral of `‖X j - X i‖²`
over `A`, converted to a real number. -/
theorem setIntegral_norm_sq_sub_norm_sq (hX : Martingale X ℱ μ) (hij : i ≤ j)
    (hj : MemLp (X j) 2 μ) {A : Set Ω} (hA : MeasurableSet[ℱ i] A) :
    ∫ ω in A, (‖X j ω‖ ^ 2 - ‖X i ω‖ ^ 2) ∂μ = (∫⁻ ω in A, ‖X j ω - X i ω‖ₑ ^ 2 ∂μ).toReal := by
  rw [← hX.setIntegral_norm_sub_sq hij hj hA]
  exact integral_norm_sq_eq_toReal_lintegral_enorm
    ((hX.integrable j).sub (hX.integrable i)).aestronglyMeasurable.restrict

/-- **Pythagoras for consecutive martingale increments**, for the Lebesgue integral. For a
Hilbert-valued martingale, `i ≤ j ≤ k` such that the increment `X k - X i` is square integrable and
`A` known at time `j`, `∫_A ‖X k - X i‖² = ∫_A ‖X j - X i‖² + ∫_A ‖X k - X j‖²`. -/
theorem setLIntegral_eNorm_sub_sq_eq_add {k : ι} (hX : Martingale X ℱ μ) (hij : i ≤ j)
    (hjk : j ≤ k) (hk : MemLp (X k - X i) 2 μ) {A : Set Ω} (hA : MeasurableSet[ℱ j] A) :
    ∫⁻ ω in A, ‖X k ω - X i ω‖ₑ ^ 2 ∂μ =
      ∫⁻ ω in A, ‖X j ω - X i ω‖ₑ ^ 2 ∂μ + ∫⁻ ω in A, ‖X k ω - X j ω‖ₑ ^ 2 ∂μ := by
  have hj : MemLp (X j - X i) 2 μ := hX.memLp_sub_of_le le_rfl hij hjk one_le_two hk
  have hkj : MemLp (X k - X j) 2 μ := hX.memLp_sub_of_le hij hjk le_rfl one_le_two hk
  rw [Integrable.lintegral_enorm_pow_eq_ofReal_integral (g := fun ω ↦ X k ω - X i ω) (n := 2)
      hk.norm.integrable_sq.integrableOn,
    Integrable.lintegral_enorm_pow_eq_ofReal_integral (g := fun ω ↦ X j ω - X i ω) (n := 2)
      hj.norm.integrable_sq.integrableOn,
    Integrable.lintegral_enorm_pow_eq_ofReal_integral (g := fun ω ↦ X k ω - X j ω) (n := 2)
      hkj.norm.integrable_sq.integrableOn,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    hX.setIntegral_norm_sub_sq_eq_add hij hjk hk hA]

/-- **Pythagoras for a martingale increment, in `L²`.** For a Hilbert-valued martingale that is
square integrable at times `i ≤ j`, `‖X j‖² = ‖X i‖² + ‖X j - X i‖²` for the norm of `L²`. -/
theorem norm_toLp_sq_eq_add (hX : Martingale X ℱ μ) (hij : i ≤ j) (hi : MemLp (X i) 2 μ)
    (hj : MemLp (X j) 2 μ) :
    ‖hj.toLp (X j)‖ ^ 2 = ‖hi.toLp (X i)‖ ^ 2 + ‖hj.toLp (X j) - hi.toLp (X i)‖ ^ 2 := by
  rw [← MemLp.toLp_sub, MemLp.norm_toLp_sq, MemLp.norm_toLp_sq, MemLp.norm_toLp_sq]
  exact hX.integral_norm_sq_eq_add hij hj

/-- The values of a Hilbert-valued martingale bounded in `L²` form a Cauchy net in `L²`. The times
form any nonempty directed preorder, and no regularity of the paths is needed. -/
theorem cauchySeq_toLp [Nonempty ι] [IsDirectedOrder ι] (hX : Martingale X ℱ μ)
    (hmem : ∀ t, MemLp (X t) 2 μ) (hbdd : ⨆ t, eLpNorm (X t) 2 μ ≠ ∞) :
    CauchySeq fun t ↦ (hmem t).toLp (X t) := by
  refine TauCeti.cauchySeq_of_dist_sq_le_sub (f := fun t ↦ ‖(hmem t).toLp (X t)‖ ^ 2)
    (fun s t hst ↦ ?_) ⟨(⨆ t, eLpNorm (X t) 2 μ).toReal ^ 2, ?_⟩
  · rw [dist_eq_norm, hX.norm_toLp_sq_eq_add hst (hmem s) (hmem t), add_sub_cancel_left]
  · rintro _ ⟨t, rfl⟩
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hbdd (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t)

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
