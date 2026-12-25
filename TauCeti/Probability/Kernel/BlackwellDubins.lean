/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.ProductMeasure

/-!
# Blackwell–Dubins merging of opinions

Let `μ₀` and `μ₁` be finite measures on a measurable space `Ω` with `μ₁ ≪ μ₀`, and let `ℱ` be a
filtration on `Ω` generated at stage `n` by observations `X n`. If future observables `Y n` into
nonempty standard Borel spaces are measurable with respect to `⨆ k, ℱ k`, then `μ₁`-almost surely
the conditional distributions `condDistrib (Y n) (X n) μ₀ (X n ω)` and
`condDistrib (Y n) (X n) μ₁ (X n ω)` merge in total variation as `n → ∞`.

In particular, on a standard Borel space equipped with a generating filtration `⨆ n, ℱ n = mΩ`,
the regular conditional probabilities `condExpKernel μ₀ (ℱ n) ω` and `condExpKernel μ₁ (ℱ n) ω`
merge in total variation `μ₁`-almost surely; and on the path space `ℕ → α` of any nonempty
standard Borel space `α`, the conditional laws of the future coordinates `(y (n + k))_k` given
the prefix `(y 0, …, y (n - 1))` merge in total variation `μ₁`-almost surely.

The proof expresses each conditional law under `μ₁` as a density reweighting of the corresponding
conditional law under `μ₀`, identifies the total variation distance with a normalized conditional
`L¹` discrepancy of the Radon–Nikodým martingale `μ₀[dμ₁/dμ₀ | ℱ n]`, and uses Lévy's upward
theorem (`MeasureTheory.tendsto_ae_condExp`) to show that the conditional `L¹` error tends to zero
while the denominator converges to a `μ₁`-almost surely positive limit.

## Main statements

* `TauCeti.condDistrib_ae_eq_withDensity_of_absolutelyContinuous`: conditional Radon–Nikodým
  formula expressing `condDistrib Y X μ₁` via a normalized density against `condDistrib Y X μ₀`.
* `TauCeti.condExpKernel_ae_eq_withDensity_of_absolutelyContinuous`: the corresponding conditional
  density formula for `condExpKernel`.
* `TauCeti.tendsto_ae_condExp_abs_sub_condExp`: Lévy-upward convergence to `0` of the conditional
  `L¹` martingale error `μ[|μ[g | ℱ n] - μ[g | ⨆ k, ℱ k]| | ℱ n]`.
* `TauCeti.tendsto_tvDist_condDistrib_of_absolutelyContinuous_filtration`: Blackwell–Dubins merging
  in total variation for regular conditional distributions along a filtration.
* `TauCeti.tendsto_tvDist_condExpKernel_of_absolutelyContinuous`: Blackwell–Dubins merging in total
  variation for `condExpKernel` along a generating filtration.
* `TauCeti.tendsto_tvDist_condDistrib_of_absolutelyContinuous`: Blackwell–Dubins merging of future
  conditional laws on path space `ℕ → α` for any nonempty standard Borel space `α`.

## References

* D. Blackwell and L. Dubins, "Merging of opinions with increasing information", *Annals of
  Mathematical Statistics* 33 (1962), 882–886.
* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999,
  Section 4.3, pp. 134–135.
* H. Zhang, "Inconsistent estimation and asymptotically equal interpolations in model-based
  geostatistics", *Journal of the American Statistical Association* 99 (2004), 250–261, (3), p. 252.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace TauCeti

/-! ### Conditional densities under absolute continuity -/

section ConditionalDensity

/-- Reweighting a composition-product `ν ⊗ₘ κ` by a measurable density `ρ` with finite integral
disintegrates into the marginal `ν.withDensity Z` and the normalized kernel
`κ.withDensity (fun x y ↦ ρ (x, y) / Z x)`, where `Z x = ∫⁻ y, ρ (x, y) ∂κ x`. -/
private theorem compProd_withDensity_div_eq {α δ : Type*} [MeasurableSpace α] [MeasurableSpace δ]
    (ν : Measure α) [SFinite ν] (κ : Kernel α δ) [IsSFiniteKernel κ] {ρ : α × δ → ℝ≥0∞}
    (hρ : Measurable ρ) (hfin : ∫⁻ p, ρ p ∂(ν ⊗ₘ κ) ≠ ∞) :
    let Z : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, ρ (x, y) ∂κ x
    let κ' : Kernel α δ := κ.withDensity fun x y ↦ ρ (x, y) / Z x
    IsFiniteKernel κ' ∧ (ν.withDensity Z) ⊗ₘ κ' = (ν ⊗ₘ κ).withDensity ρ := by
  intro Z κ'
  have hZ : Measurable Z := hρ.lintegral_kernel_prod_right'
  have hd : Measurable (Function.uncurry fun x y ↦ ρ (x, y) / Z x) :=
    hρ.div (hZ.comp measurable_fst)
  have hmass (x : α) (s : Set δ) (hs : MeasurableSet s) :
      κ' x s = (∫⁻ y in s, ρ (x, y) ∂κ x) / Z x := by
    rw [Kernel.withDensity_apply _ hd, withDensity_apply _ hs]
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const _ (hρ.comp measurable_prodMk_left)
  have hκ'_fin : IsFiniteKernel κ' := ⟨1, ENNReal.one_lt_top, fun x ↦ by
    rw [hmass x univ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.div_self_le_one⟩
  have hZ_int : ∫⁻ x, Z x ∂ν ≠ ∞ := by
    rwa [← Measure.lintegral_compProd hρ]
  have : IsFiniteMeasure (ν.withDensity Z) := isFiniteMeasure_withDensity hZ_int
  refine ⟨hκ'_fin, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.compProd_apply hs, lintegral_withDensity_eq_lintegral_mul _ hZ
      (Kernel.measurable_kernel_prodMk_left hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, Measure.lintegral_compProd (hρ.indicator hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top hZ hZ_int] with x hx
  have hsx : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  rw [Pi.mul_apply, hmass x _ hsx, ← lintegral_indicator hsx]
  have hind : ∀ y, (Prod.mk x ⁻¹' s).indicator (fun z ↦ ρ (x, z)) y = s.indicator ρ (x, y) := by
    intro y; by_cases hy : (x, y) ∈ s <;> simp [hy]
  simp_rw [hind]
  by_cases h0 : Z x = 0
  · rw [h0, zero_mul]
    exact (nonpos_iff_eq_zero.mp ((lintegral_mono fun y ↦ indicator_le_self s ρ (x, y)).trans_eq
      h0)).symm
  · exact ENNReal.mul_div_cancel h0 hx.ne

variable {Ω β γ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
  [StandardBorelSpace γ] [Nonempty γ]

/-- Marginalizing the joint Radon–Nikodým derivative against `condDistrib Y X μ₀` produces a
density of `μ₁.map X` with respect to `μ₀.map X`. -/
private theorem map_fst_eq_withDensity_lintegral_condDistrib {μ₀ μ₁ : Measure Ω}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) {X : Ω → β} {Y : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) :
    μ₁.map X = (μ₀.map X).withDensity fun x ↦
      ∫⁻ y, (μ₁.map fun ω ↦ (X ω, Y ω)).rnDeriv (μ₀.map fun ω ↦ (X ω, Y ω)) (x, y)
        ∂condDistrib Y X μ₀ x := by
  let P₀ := μ₀.map fun ω ↦ (X ω, Y ω)
  let P₁ := μ₁.map fun ω ↦ (X ω, Y ω)
  let ρ := P₁.rnDeriv P₀
  have hP : P₁ ≪ P₀ := hac.map (hX.prodMk hY)
  have hρ : Measurable ρ := P₁.measurable_rnDeriv P₀
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hX hs,
    show X ⁻¹' s = (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ univ) by ext ω; simp,
    ← Measure.map_apply (hX.prodMk hY) (hs.prod MeasurableSet.univ),
    ← Measure.setLIntegral_rnDeriv hP, ← lintegral_indicator (hs.prod MeasurableSet.univ)]
  calc ∫⁻ p, (s ×ˢ univ).indicator ρ p ∂P₀
      = ∫⁻ p, (s ×ˢ univ).indicator ρ p ∂((μ₀.map X) ⊗ₘ condDistrib Y X μ₀) := by
          rw [compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
    _ = ∫⁻ x, ∫⁻ y, (s ×ˢ univ).indicator ρ (x, y) ∂condDistrib Y X μ₀ x ∂μ₀.map X :=
          Measure.lintegral_compProd (hρ.indicator (hs.prod MeasurableSet.univ))
    _ = ∫⁻ x in s, ∫⁻ y, ρ (x, y) ∂condDistrib Y X μ₀ x ∂μ₀.map X := by
          rw [← lintegral_indicator hs]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ s <;> simp [hx]

/-- Auxiliary measurable version of `condDistrib_ae_eq_withDensity_of_absolutelyContinuous`. -/
private theorem condDistrib_ae_eq_withDensity_of_measurable {μ₀ μ₁ : Measure Ω}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) {X : Ω → β} {Y : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) :
    ∀ᵐ x ∂μ₁.map X, condDistrib Y X μ₁ x =
      (condDistrib Y X μ₀ x).withDensity fun y ↦
        (μ₁.map fun ω ↦ (X ω, Y ω)).rnDeriv (μ₀.map fun ω ↦ (X ω, Y ω)) (x, y) /
          ∫⁻ z, (μ₁.map fun ω ↦ (X ω, Y ω)).rnDeriv (μ₀.map fun ω ↦ (X ω, Y ω)) (x, z)
            ∂condDistrib Y X μ₀ x := by
  let P₀ := μ₀.map fun ω ↦ (X ω, Y ω)
  let P₁ := μ₁.map fun ω ↦ (X ω, Y ω)
  let ρ := P₁.rnDeriv P₀
  let Z : β → ℝ≥0∞ := fun x ↦ ∫⁻ z, ρ (x, z) ∂condDistrib Y X μ₀ x
  have hP : P₁ ≪ P₀ := hac.map (hX.prodMk hY)
  have hρ : Measurable ρ := P₁.measurable_rnDeriv P₀
  have hZ : Measurable Z := hρ.lintegral_kernel_prod_right'
  have hfin : ∫⁻ p, ρ p ∂((μ₀.map X) ⊗ₘ condDistrib Y X μ₀) ≠ ∞ := by
    rw [compProd_map_condDistrib hX.aemeasurable hY.aemeasurable, Measure.lintegral_rnDeriv hP]
    exact measure_ne_top P₁ univ
  obtain ⟨hκ'_fin, hcomp⟩ := compProd_withDensity_div_eq (μ₀.map X) (condDistrib Y X μ₀) hρ hfin
  rw [← map_fst_eq_withDensity_lintegral_condDistrib hac hX hY,
    compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
    Measure.withDensity_rnDeriv_eq P₁ P₀ hP] at hcomp
  have hd : Measurable (Function.uncurry fun x y ↦ ρ (x, y) / Z x) :=
    hρ.div (hZ.comp measurable_fst)
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY hcomp.symm]
    with x hx
  rw [hx, Kernel.withDensity_apply _ hd]

/-- **Conditional Radon–Nikodým formula for `condDistrib`.** If `μ₁ ≪ μ₀` are finite measures and
`X`, `Y` are `μ₀`-almost everywhere measurable with `Y` valued in a nonempty standard Borel space,
then for `(μ₁.map X)`-almost every `x`, the conditional law `condDistrib Y X μ₁ x` has density
`y ↦ ρ (x, y) / ∫⁻ z, ρ (x, z) ∂condDistrib Y X μ₀ x` with respect to `condDistrib Y X μ₀ x`,
where `ρ` is the joint Radon–Nikodým derivative of the laws of `(X, Y)`. -/
theorem condDistrib_ae_eq_withDensity_of_absolutelyContinuous {μ₀ μ₁ : Measure Ω}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) {X : Ω → β} {Y : Ω → γ}
    (hX : AEMeasurable X μ₀) (hY : AEMeasurable Y μ₀) :
    ∀ᵐ x ∂μ₁.map X, condDistrib Y X μ₁ x =
      (condDistrib Y X μ₀ x).withDensity fun y ↦
        (μ₁.map fun ω ↦ (X ω, Y ω)).rnDeriv (μ₀.map fun ω ↦ (X ω, Y ω)) (x, y) /
          ∫⁻ z, (μ₁.map fun ω ↦ (X ω, Y ω)).rnDeriv (μ₀.map fun ω ↦ (X ω, Y ω)) (x, z)
            ∂condDistrib Y X μ₀ x := by
  have hX₁ : X =ᵐ[μ₁] hX.mk X := hac.ae_eq hX.ae_eq_mk
  have hY₁ : Y =ᵐ[μ₁] hY.mk Y := hac.ae_eq hY.ae_eq_mk
  have hXY₀ : (fun ω ↦ (X ω, Y ω)) =ᵐ[μ₀] fun ω ↦ (hX.mk X ω, hY.mk Y ω) :=
    hX.ae_eq_mk.mp (hY.ae_eq_mk.mono fun _ hy hx ↦ Prod.ext hx hy)
  have hXY₁ : (fun ω ↦ (X ω, Y ω)) =ᵐ[μ₁] fun ω ↦ (hX.mk X ω, hY.mk Y ω) := hac.ae_eq hXY₀
  rw [Measure.map_congr hX₁, condDistrib_congr hY₁ hX₁, condDistrib_congr hY.ae_eq_mk hX.ae_eq_mk,
    Measure.map_congr hXY₁, Measure.map_congr hXY₀]
  exact condDistrib_ae_eq_withDensity_of_measurable hac hX.measurable_mk hY.measurable_mk

end ConditionalDensity

section ConditionalDensityKernel

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- Marginalizing `μ₁.rnDeriv μ₀` against `condExpKernel μ₀ m` yields a density of `μ₁.trim hm`
with respect to `μ₀.trim hm`. -/
private theorem trim_eq_withDensity_lintegral_condExpKernel (hm : m ≤ mΩ) {μ₀ μ₁ : Measure Ω}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) :
    μ₁.trim hm = (μ₀.trim hm).withDensity fun x ↦
      ∫⁻ y, μ₁.rnDeriv μ₀ y ∂condExpKernel μ₀ m x := by
  let f := μ₁.rnDeriv μ₀
  have hf : Measurable f := μ₁.measurable_rnDeriv μ₀
  have hf_snd : @Measurable (Ω × Ω) ℝ≥0∞ (m.prod mΩ) _ (fun p ↦ f p.snd) :=
    hf.comp measurable_snd
  have hdiag : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  refine @Measure.ext Ω m _ _ fun s hs ↦ ?_
  rw [withDensity_apply _ hs, trim_measurableSet_eq hm hs, ← Measure.setLIntegral_rnDeriv hac,
    ← lintegral_indicator (hm s hs)]
  have hmap : ∫⁻ ω, s.indicator f ω ∂μ₀ =
      @lintegral (Ω × Ω) (m.prod mΩ) (@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ₀)
        ((s ×ˢ univ).indicator fun q ↦ f q.snd) := by
    rw [@lintegral_map Ω (Ω × Ω) mΩ (m.prod mΩ) _ _ _
      (hf_snd.indicator (hs.prod MeasurableSet.univ)) hdiag]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [hmap, ← compProd_trim_condExpKernel hm,
    @Measure.lintegral_compProd Ω Ω m mΩ _ _ _ _ _ (hf_snd.indicator (hs.prod MeasurableSet.univ)),
    ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx, f]

omit [StandardBorelSpace Ω] in
/-- Pushing `μ₀` forward along the diagonal `Ω → Ω × Ω` (with `m.prod mΩ`) and reweighting by
`μ₁.rnDeriv μ₀ ∘ Prod.snd` produces the diagonal pushforward of `μ₁`. -/
private theorem map_diag_withDensity_eq (hm : m ≤ mΩ) {μ₀ μ₁ : Measure Ω} [IsFiniteMeasure μ₀]
    [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) :
    (@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ₀).withDensity
      (fun p ↦ μ₁.rnDeriv μ₀ p.snd) = @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ₁ := by
  have hfs : @Measurable (Ω × Ω) ℝ≥0∞ (m.prod mΩ) _ (fun p ↦ μ₁.rnDeriv μ₀ p.snd) :=
    (μ₁.measurable_rnDeriv μ₀).comp measurable_snd
  have hdiag : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  refine @Measure.ext (Ω × Ω) (m.prod mΩ) _ _ fun s hs ↦ ?_
  rw [@withDensity_apply (Ω × Ω) (m.prod mΩ) _ _ _ hs,
    ← @lintegral_indicator (Ω × Ω) (m.prod mΩ) _ _ hs _,
    @lintegral_map Ω (Ω × Ω) mΩ (m.prod mΩ) _ _ _ (hfs.indicator hs) hdiag,
    @Measure.map_apply Ω (Ω × Ω) mΩ (m.prod mΩ) _ _ hdiag _ hs,
    ← Measure.setLIntegral_rnDeriv hac, ← lintegral_indicator (hdiag hs)]
  rfl

/-- **Conditional Radon–Nikodým formula for `condExpKernel`.** On a standard Borel space, if
`μ₁ ≪ μ₀` are finite measures and `m ≤ mΩ` is a sub-σ-algebra, then for `μ₁`-almost every `ω`,
`condExpKernel μ₁ m ω` has density `y ↦ f y / ∫⁻ z, f z ∂condExpKernel μ₀ m ω` with respect to
`condExpKernel μ₀ m ω`, where `f = μ₁.rnDeriv μ₀`. -/
theorem condExpKernel_ae_eq_withDensity_of_absolutelyContinuous (hm : m ≤ mΩ) {μ₀ μ₁ : Measure Ω}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) :
    ∀ᵐ ω ∂μ₁, condExpKernel μ₁ m ω =
      (condExpKernel μ₀ m ω).withDensity fun y ↦
        μ₁.rnDeriv μ₀ y / ∫⁻ z, μ₁.rnDeriv μ₀ z ∂condExpKernel μ₀ m ω := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ae_of_all _ fun ω ↦ (hΩ.false ω).elim
  let f := μ₁.rnDeriv μ₀
  let Z : Ω → ℝ≥0∞ := fun x ↦ ∫⁻ z, f z ∂condExpKernel μ₀ m x
  have hfs : @Measurable (Ω × Ω) ℝ≥0∞ (m.prod mΩ) _ (fun p ↦ f p.snd) :=
    (μ₁.measurable_rnDeriv μ₀).comp measurable_snd
  have hZ : Measurable[m] Z := hfs.lintegral_kernel_prod_right'
  have hdiag : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have hfin : @lintegral (Ω × Ω) (m.prod mΩ) ((μ₀.trim hm) ⊗ₘ condExpKernel μ₀ m)
      (fun p ↦ f p.snd) ≠ ∞ := by
    rw [compProd_trim_condExpKernel hm, @lintegral_map Ω (Ω × Ω) mΩ (m.prod mΩ) _ _ _ hfs hdiag]
    simp [f, Measure.lintegral_rnDeriv hac]
  obtain ⟨hκ'_fin, hcomp⟩ :=
    @compProd_withDensity_div_eq Ω Ω m mΩ (μ₀.trim hm) _ (condExpKernel μ₀ m) _
      (fun p ↦ f p.snd) hfs hfin
  rw [← trim_eq_withDensity_lintegral_condExpKernel hm hac, compProd_trim_condExpKernel hm,
    map_diag_withDensity_eq hm hac] at hcomp
  have hd : @Measurable (Ω × Ω) ℝ≥0∞ (m.prod mΩ) _ (Function.uncurry fun x y ↦ f y / Z x) :=
    hfs.div (hZ.comp measurable_fst)
  let κ' : @Kernel Ω Ω m mΩ := (condExpKernel μ₀ m).withDensity fun x y ↦ f y / Z x
  have : IsFiniteKernel κ' := hκ'_fin
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (mβ := m) (X := id) (Y := id)
    (μ := μ₁) (κ := κ') (measurable_id'' hm) measurable_id
    (by rw [← trim_eq_map hm]; exact hcomp.symm)
  refine ae_of_ae_trim hm ?_
  rw [trim_eq_map hm]
  filter_upwards [hcd] with x hx
  rw [condExpKernel_apply_eq_condDistrib, inf_of_le_left hm]
  exact hx.trans (Kernel.withDensity_apply _ hd x)

end ConditionalDensityKernel

/-! ### Total variation of conditional laws via conditional expectations -/

section TVCondDistrib

variable {Ω β γ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
  [StandardBorelSpace γ] [Nonempty γ]

/-- The real Radon–Nikodým derivative of pushed-forward measures `μ₁.map f` and `μ₀.map f`
composed with `f` is the conditional expectation of `(μ₁.rnDeriv μ₀).toReal` given `f`. -/
private theorem toReal_rnDeriv_map_comp_ae_eq_condExp {δ : Type*} [MeasurableSpace δ]
    {μ₀ μ₁ : Measure Ω} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀)
    {f : Ω → δ} (hf : Measurable f) :
    (fun ω ↦ ((μ₁.map f).rnDeriv (μ₀.map f) (f ω)).toReal) =ᵐ[μ₀]
      μ₀[fun ω ↦ (μ₁.rnDeriv μ₀ ω).toReal | MeasurableSpace.comap f inferInstance] := by
  let r : δ → ℝ := fun x ↦ ((μ₁.map f).rnDeriv (μ₀.map f) x).toReal
  have hr_meas : Measurable r := ((μ₁.map f).measurable_rnDeriv (μ₀.map f)).ennreal_toReal
  have hr_int : Integrable r (μ₀.map f) := Measure.integrable_toReal_rnDeriv
  have hrf_int : Integrable (fun ω ↦ r (f ω)) μ₀ :=
    (integrable_map_measure hr_int.aestronglyMeasurable hf.aemeasurable).mp hr_int
  refine ae_eq_condExp_of_forall_setIntegral_eq hf.comap_le Measure.integrable_toReal_rnDeriv
    (fun _ _ _ ↦ hrf_int.integrableOn) ?_
    (hr_meas.stronglyMeasurable.comp_measurable (comap_measurable f)).aestronglyMeasurable
  rintro s ⟨t, ht, rfl⟩ _
  rw [← setIntegral_map ht hr_int.aestronglyMeasurable hf.aemeasurable,
    Measure.setIntegral_toReal_rnDeriv (hac.map hf), measureReal_def, Measure.map_apply hf ht,
    ← measureReal_def, Measure.setIntegral_toReal_rnDeriv hac]

/-- The real marginal density `x ↦ (∫⁻ y, ρ (x, y) ∂condDistrib Y X μ₀ x).toReal` composed with
`X` is the conditional expectation of `(μ₁.rnDeriv μ₀).toReal` given `X`. -/
private theorem toReal_lintegral_condDistrib_comp_ae_eq_condExp {μ₀ μ₁ : Measure Ω}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) {X : Ω → β} {Y : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) :
    (fun ω ↦ (∫⁻ y, (μ₁.map fun a ↦ (X a, Y a)).rnDeriv
        (μ₀.map fun a ↦ (X a, Y a)) (X ω, y) ∂condDistrib Y X μ₀ (X ω)).toReal) =ᵐ[μ₀]
      μ₀[fun ω ↦ (μ₁.rnDeriv μ₀ ω).toReal | MeasurableSpace.comap X inferInstance] := by
  let Z : β → ℝ≥0∞ := fun x ↦
    ∫⁻ y, (μ₁.map fun a ↦ (X a, Y a)).rnDeriv (μ₀.map fun a ↦ (X a, Y a)) (x, y)
      ∂condDistrib Y X μ₀ x
  have hZ : Measurable Z :=
    ((μ₁.map fun a ↦ (X a, Y a)).measurable_rnDeriv _).lintegral_kernel_prod_right'
  have hfst : μ₁.map X = (μ₀.map X).withDensity Z :=
    map_fst_eq_withDensity_lintegral_condDistrib hac hX hY
  have hZ_rn : Z =ᵐ[μ₀.map X] (μ₁.map X).rnDeriv (μ₀.map X) := by
    rw [hfst]
    exact (Measure.rnDeriv_withDensity (μ₀.map X) hZ).symm
  filter_upwards [ae_of_ae_map hX.aemeasurable hZ_rn,
    toReal_rnDeriv_map_comp_ae_eq_condExp hac hX] with ω hω₁ hω₂
  dsimp only [Z] at hω₁
  rw [hω₁, hω₂]

omit [StandardBorelSpace γ] [Nonempty γ] in
/-- Total variation between a probability measure `κ` and `κ.withDensity (ρ · / Z)` equals
`(∫ y, |Z.toReal - (ρ y).toReal| ∂κ) / Z.toReal` when `Z = ∫⁻ y, ρ y ∂κ` is positive and finite. -/
private theorem tvDist_withDensity_div_eq {κ : Measure γ} [IsProbabilityMeasure κ]
    {ρ : γ → ℝ≥0∞} (hρ : Measurable ρ) {Z : ℝ≥0∞} (hZ_eq : ∫⁻ y, ρ y ∂κ = Z)
    (hZ0 : Z ≠ 0) (hZtop : Z ≠ ∞) :
    tvDist κ (κ.withDensity fun y ↦ ρ y / Z) =
      (∫ y, |Z.toReal - (ρ y).toReal| ∂κ) / Z.toReal := by
  have hint : Integrable (fun y ↦ ρ y / Z) κ := by
    refine ⟨(hρ.div measurable_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp only [eNorm_eq_self]
    rw [show (fun y ↦ ρ y / Z) = fun y ↦ ρ y * Z⁻¹ by ext y; exact div_eq_mul_inv _ _,
      lintegral_mul_const _ hρ, hZ_eq, ← div_eq_mul_inv, ENNReal.div_self hZ0 hZtop]
    exact ENNReal.one_lt_top
  rw [tvDist_comm, tvDist_withDensity_self_eq_integral hint]
  have hz : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZtop
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_div, show 1 - (ρ y).toReal / Z.toReal = (Z.toReal - (ρ y).toReal) / Z.toReal
    by field_simp [hz.ne'], abs_div, abs_of_pos hz]

/-- The normalizing integral `Z x = ∫⁻ y, ρ (x, y) ∂condDistrib Y X μ₀ x` is nonzero and finite
for `(μ₁.map X)`-almost every `x`. -/
private theorem ae_ne_zero_and_ne_top_lintegral_condDistrib {μ₀ μ₁ : Measure Ω}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) {X : Ω → β} {Y : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) :
    ∀ᵐ x ∂μ₁.map X,
      (∫⁻ y, (μ₁.map fun ω ↦ (X ω, Y ω)).rnDeriv (μ₀.map fun ω ↦ (X ω, Y ω)) (x, y)
          ∂condDistrib Y X μ₀ x) ≠ 0 ∧
      (∫⁻ y, (μ₁.map fun ω ↦ (X ω, Y ω)).rnDeriv (μ₀.map fun ω ↦ (X ω, Y ω)) (x, y)
          ∂condDistrib Y X μ₀ x) ≠ ∞ := by
  let Z : β → ℝ≥0∞ := fun x ↦
    ∫⁻ y, (μ₁.map fun ω ↦ (X ω, Y ω)).rnDeriv (μ₀.map fun ω ↦ (X ω, Y ω)) (x, y)
      ∂condDistrib Y X μ₀ x
  have hZ : Measurable Z :=
    ((μ₁.map fun ω ↦ (X ω, Y ω)).measurable_rnDeriv _).lintegral_kernel_prod_right'
  have hfst : μ₁.map X = (μ₀.map X).withDensity Z :=
    map_fst_eq_withDensity_lintegral_condDistrib hac hX hY
  have hpos : ∀ᵐ x ∂μ₁.map X, Z x ≠ 0 := by
    rw [hfst]; exact (ae_withDensity_iff hZ).2 (Eventually.of_forall fun _ hx ↦ hx)
  have hfin : IsFiniteMeasure ((μ₀.map X).withDensity Z) := hfst ▸ inferInstance
  have htop : ∀ᵐ x ∂μ₁.map X, Z x ≠ ∞ :=
    (hac.map hX).ae_le
      ((ae_lt_top hZ (isFiniteMeasure_withDensity_iff.mp hfin)).mono fun _ h ↦ h.ne)
  exact hpos.and htop

/-- Expressing `tvDist (condDistrib Y X μ₀ (X ω)) (condDistrib Y X μ₁ (X ω))` as the normalized
conditional `L¹` difference between `μ₀[g | m_X]` and `μ₀[g | m_{X,Y}]`. -/
private theorem tvDist_condDistrib_ae_eq {μ₀ μ₁ : Measure Ω} [IsFiniteMeasure μ₀]
    [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) {X : Ω → β} {Y : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) :
    ∀ᵐ ω ∂μ₁, 0 < (μ₀[fun a ↦ (μ₁.rnDeriv μ₀ a).toReal |
        MeasurableSpace.comap X inferInstance]) ω ∧
      tvDist (condDistrib Y X μ₀ (X ω)) (condDistrib Y X μ₁ (X ω)) =
        (μ₀[fun y ↦ |(μ₀[fun a ↦ (μ₁.rnDeriv μ₀ a).toReal |
            MeasurableSpace.comap X inferInstance]) y -
          (μ₀[fun a ↦ (μ₁.rnDeriv μ₀ a).toReal |
            MeasurableSpace.comap (fun a ↦ (X a, Y a)) inferInstance]) y| |
          MeasurableSpace.comap X inferInstance]) ω /
        (μ₀[fun a ↦ (μ₁.rnDeriv μ₀ a).toReal | MeasurableSpace.comap X inferInstance]) ω := by
  let g : Ω → ℝ := fun a ↦ (μ₁.rnDeriv μ₀ a).toReal
  let ρ := (μ₁.map fun ω ↦ (X ω, Y ω)).rnDeriv (μ₀.map fun ω ↦ (X ω, Y ω))
  let Z : β → ℝ≥0∞ := fun x ↦ ∫⁻ y, ρ (x, y) ∂condDistrib Y X μ₀ x
  have hρ : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hZ : Measurable Z := hρ.lintegral_kernel_prod_right'
  have hZ_eq : (fun ω ↦ (Z (X ω)).toReal) =ᵐ[μ₀]
      μ₀[g | MeasurableSpace.comap X inferInstance] :=
    toReal_lintegral_condDistrib_comp_ae_eq_condExp hac hX hY
  have hr_eq : (fun ω ↦ (ρ (X ω, Y ω)).toReal) =ᵐ[μ₀]
      μ₀[g | MeasurableSpace.comap (fun a ↦ (X a, Y a)) inferInstance] :=
    toReal_rnDeriv_map_comp_ae_eq_condExp hac (hX.prodMk hY)
  have hdiff_int : Integrable (fun ω ↦ |(Z (X ω)).toReal - (ρ (X ω, Y ω)).toReal|) μ₀ :=
    ((integrable_condExp.congr hZ_eq.symm).sub (integrable_condExp.congr hr_eq.symm)).abs
  have hdiff_sm : StronglyMeasurable fun p : β × γ ↦ |(Z p.fst).toReal - (ρ p).toReal| :=
    (continuous_abs.measurable.comp
      ((hZ.ennreal_toReal.comp measurable_fst).sub hρ.ennreal_toReal)).stronglyMeasurable
  have hce_int := condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable hdiff_sm hdiff_int
  have hce_congr : μ₀[fun ω ↦ |(Z (X ω)).toReal - (ρ (X ω, Y ω)).toReal| |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ₀]
      μ₀[fun ω ↦ |(μ₀[g | MeasurableSpace.comap X inferInstance]) ω -
        (μ₀[g | MeasurableSpace.comap (fun a ↦ (X a, Y a)) inferInstance]) ω| |
        MeasurableSpace.comap X inferInstance] :=
    condExp_congr_ae (hZ_eq.mp (hr_eq.mono fun _ hr hz ↦ by dsimp only at hz hr ⊢; rw [hz, hr]))
  filter_upwards [ae_of_ae_map hX.aemeasurable
      (condDistrib_ae_eq_withDensity_of_measurable hac hX hY),
    ae_of_ae_map hX.aemeasurable (ae_ne_zero_and_ne_top_lintegral_condDistrib hac hX hY),
    hac.ae_eq hZ_eq, hac.ae_eq hce_int, hac.ae_eq hce_congr] with ω hcd hZω hz hci hcc
  obtain ⟨hpos, htop⟩ := hZω
  rw [← hz]
  refine ⟨ENNReal.toReal_pos hpos htop, ?_⟩
  rw [hcd, tvDist_withDensity_div_eq (ρ := fun y ↦ ρ (X ω, y)) (hρ.comp measurable_prodMk_left)
    rfl hpos htop, ← hci, hcc]

end TVCondDistrib

section CondExpContraction

/-- Contraction of the conditional `L¹` martingale discrepancy when passing to a finer
σ-algebra `m₁ ≤ m₂ ≤ m₃ ≤ mΩ`. -/
private theorem condExp_abs_condExp_sub_condExp_ae_le {Ω : Type*} {m₁ m₂ m₃ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) (h₃ : m₃ ≤ mΩ)
    {μ₀ : Measure Ω} [IsFiniteMeasure μ₀] {g : Ω → ℝ} :
    μ₀[fun y ↦ |(μ₀[g | m₁]) y - (μ₀[g | m₂]) y| | m₁] ≤ᵐ[μ₀]
      μ₀[fun y ↦ |(μ₀[g | m₁]) y - (μ₀[g | m₃]) y| | m₁] := by
  have h₂ : m₂ ≤ mΩ := h₂₃.trans h₃
  have hsub : (fun y ↦ (μ₀[g | m₁]) y - (μ₀[g | m₂]) y) =ᵐ[μ₀]
      μ₀[fun y ↦ (μ₀[g | m₁]) y - (μ₀[g | m₃]) y | m₂] := by
    have hself : μ₀[μ₀[g | m₁] | m₂] = μ₀[g | m₁] :=
      condExp_of_stronglyMeasurable h₂ (stronglyMeasurable_condExp.mono h₁₂) integrable_condExp
    filter_upwards [condExp_sub (integrable_condExp (m := m₁) (μ := μ₀) (f := g))
        (integrable_condExp (m := m₃) (μ := μ₀) (f := g)) m₂,
      condExp_condExp_of_le h₂₃ h₃ (μ := μ₀) (f := g)] with y hsub_y htower_y
    simp only [Pi.sub_apply] at hsub_y
    change (μ₀[g | m₁]) y - (μ₀[g | m₂]) y = (μ₀[μ₀[g | m₁] - μ₀[g | m₃] | m₂]) y
    rw [hsub_y, hself, htower_y]
  have habs : (fun y ↦ |(μ₀[g | m₁]) y - (μ₀[g | m₂]) y|) ≤ᵐ[μ₀]
      μ₀[fun y ↦ |(μ₀[g | m₁]) y - (μ₀[g | m₃]) y| | m₂] := by
    filter_upwards [hsub, abs_condExp_ae_le_condExp_abs
      (μ := μ₀) (m := m₂) (fun y ↦ (μ₀[g | m₁]) y - (μ₀[g | m₃]) y)] with y hy hj
    simp only [Pi.abs_apply] at hj
    rwa [hy]
  have hint₁ : Integrable (fun y ↦ |(μ₀[g | m₁]) y - (μ₀[g | m₂]) y|) μ₀ :=
    (integrable_condExp.sub integrable_condExp).abs
  have hint₂ : Integrable (μ₀[fun y ↦ |(μ₀[g | m₁]) y - (μ₀[g | m₃]) y| | m₂]) μ₀ :=
    integrable_condExp
  refine (condExp_mono hint₁ hint₂ habs).trans_eq ?_
  exact condExp_condExp_of_le h₁₂ h₂ (μ := μ₀) (f := fun y ↦ |(μ₀[g | m₁]) y - (μ₀[g | m₃]) y|)

end CondExpContraction

/-! ### Martingale conditional `L¹` convergence -/

section MartingaleL1Error

/-- Deterministic criterion for convergence to `0`: if `0 ≤ u n ≤ |a n - a k| + b k n` for all
`n ≥ k`, with `a n → c` and `b k n → |a k - c|` for every `k`, then `u n → 0`. -/
private theorem tendsto_zero_of_eventually_le_add_tendsto {u a : ℕ → ℝ} {c : ℝ}
    {b : ℕ → ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (ha : Tendsto a atTop (𝓝 c))
    (hb : ∀ k, Tendsto (b k) atTop (𝓝 |a k - c|))
    (hle : ∀ k n, k ≤ n → u n ≤ |a n - a k| + b k n) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 ha (ε / 4) (by positivity)
  have hkc : |a k - c| < ε / 4 := by
    simpa [Real.dist_eq] using hk k le_rfl
  have ha_k : Tendsto (fun n ↦ |a n - a k|) atTop (𝓝 |c - a k|) :=
    (ha.sub_const (a k)).abs
  have h1 : ∀ᶠ n in atTop, |a n - a k| < ε / 2 :=
    ha_k.eventually (gt_mem_nhds (by rw [abs_sub_comm]; linarith))
  have h2 : ∀ᶠ n in atTop, b k n < ε / 2 :=
    (hb k).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop k).and (h1.and h2)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hkn, hn1, hn2⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]
  linarith [hle k n hkn]

/-- Triangle inequality step for the conditional `L¹` martingale error at times `k ≤ n`. -/
private theorem condExp_abs_sub_ae_le_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (g : Ω → ℝ) (k n : ℕ) :
    ∀ᵐ ω ∂μ, k ≤ n →
      (μ[fun y ↦ |(μ[g | ℱ n]) y - (μ[g | ⨆ j, ℱ j]) y| | ℱ n]) ω ≤
        |(μ[g | ℱ n]) ω - (μ[g | ℱ k]) ω| +
          (μ[fun y ↦ |(μ[g | ℱ k]) y - (μ[g | ⨆ j, ℱ j]) y| | ℱ n]) ω := by
  by_cases hkn : k ≤ n
  · have hsm : StronglyMeasurable[ℱ n] fun y ↦ |(μ[g | ℱ n]) y - (μ[g | ℱ k]) y| :=
      continuous_abs.comp_stronglyMeasurable
        (stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (ℱ.mono hkn)))
    have hi₀ : Integrable (fun y ↦ |(μ[g | ℱ n]) y - (μ[g | ⨆ j, ℱ j]) y|) μ :=
      (integrable_condExp.sub integrable_condExp).abs
    have hi₁ : Integrable (fun y ↦ |(μ[g | ℱ n]) y - (μ[g | ℱ k]) y|) μ :=
      (integrable_condExp.sub integrable_condExp).abs
    have hi₂ : Integrable (fun y ↦ |(μ[g | ℱ k]) y - (μ[g | ⨆ j, ℱ j]) y|) μ :=
      (integrable_condExp.sub integrable_condExp).abs
    have hmono := condExp_mono (m := ℱ n) hi₀ (hi₁.add hi₂)
      (Eventually.of_forall fun y ↦
        abs_sub_le ((μ[g | ℱ n]) y) ((μ[g | ℱ k]) y) ((μ[g | ⨆ j, ℱ j]) y))
    filter_upwards [hmono, condExp_add hi₁ hi₂ (ℱ n)] with ω h1 h2 _
    rw [condExp_of_stronglyMeasurable (ℱ.le n) hsm hi₁] at h2
    simpa only [Pi.add_apply] using h1.trans_eq h2
  · exact Eventually.of_forall fun _ h ↦ absurd h hkn

/-- **Conditional `L¹` error of a Lévy-upward martingale tends to zero.** For any finite measure
`μ`, filtration `ℱ`, and real function `g`, the conditional `L¹` discrepancy
`μ[|μ[g | ℱ n] - μ[g | ⨆ k, ℱ k]| | ℱ n]` converges to `0` `μ`-almost everywhere. -/
theorem tendsto_ae_condExp_abs_sub_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (g : Ω → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ (μ[fun y ↦ |(μ[g | ℱ n]) y - (μ[g | ⨆ k, ℱ k]) y| | ℱ n]) ω)
      atTop (𝓝 0) := by
  let gInf := μ[g | ⨆ k, ℱ k]
  have hle_iSup : ⨆ k, ℱ k ≤ mΩ := iSup_le ℱ.le
  have hnonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ (μ[fun y ↦ |(μ[g | ℱ n]) y - gInf y| | ℱ n]) ω := fun n ↦
    condExp_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have htail : ∀ k, ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ (μ[fun y ↦ |(μ[g | ℱ k]) y - gInf y| | ℱ n]) ω) atTop
        (𝓝 |(μ[g | ℱ k]) ω - gInf ω|) := by
    intro k
    have hsm : StronglyMeasurable[⨆ m, ℱ m] fun y ↦ |(μ[g | ℱ k]) y - gInf y| :=
      continuous_abs.comp_stronglyMeasurable
        ((stronglyMeasurable_condExp.mono (le_iSup ℱ k)).sub stronglyMeasurable_condExp)
    have hi : Integrable (fun y ↦ |(μ[g | ℱ k]) y - gInf y|) μ :=
      (integrable_condExp.sub integrable_condExp).abs
    have heq := condExp_of_stronglyMeasurable hle_iSup hsm hi
    filter_upwards [tendsto_ae_condExp (μ := μ) (ℱ := ℱ) (fun y ↦ |(μ[g | ℱ k]) y - gInf y|)]
      with ω hω
    simpa only [heq] using hω
  filter_upwards [tendsto_ae_condExp (μ := μ) (ℱ := ℱ) g, ae_all_iff.2 hnonneg,
    ae_all_iff.2 htail, ae_all_iff.2 fun k ↦ ae_all_iff.2 (condExp_abs_sub_ae_le_add μ ℱ g k)]
    with ω hω_g hω_nn hω_tail hω_le
  exact tendsto_zero_of_eventually_le_add_tendsto hω_nn hω_g hω_tail hω_le

end MartingaleL1Error

/-! ### Blackwell–Dubins merging of opinions -/

section Merging

/-- Under `μ₁ ≪ μ₀`, the conditional expectation of `(μ₁.rnDeriv μ₀).toReal` on any sub-σ-algebra
`m ≤ mΩ` is strictly positive `μ₁`-almost everywhere. -/
private theorem ae_pos_condExp_toReal_rnDeriv {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {μ₀ μ₁ : Measure Ω} [IsFiniteMeasure μ₀]
    [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) :
    ∀ᵐ ω ∂μ₁, 0 < (μ₀[fun y ↦ (μ₁.rnDeriv μ₀ y).toReal | m]) ω := by
  let g : Ω → ℝ := fun y ↦ (μ₁.rnDeriv μ₀ y).toReal
  let A : Set Ω := {ω | (μ₀[g | m]) ω ≤ 0}
  have hA : MeasurableSet[m] A :=
    measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have hnn : 0 ≤ᵐ[μ₀] μ₀[g | m] :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  have h0 : μ₁.real A = 0 := by
    rw [← Measure.setIntegral_toReal_rnDeriv hac,
      ← setIntegral_condExp hm Measure.integrable_toReal_rnDeriv hA]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hnn, ae_restrict_mem (hm A hA)] with ω hge hle
    exact le_antisymm hle hge
  have hμA : μ₁ A = 0 := (measureReal_eq_zero_iff (measure_ne_top μ₁ A)).1 h0
  rw [ae_iff]
  convert hμA using 2
  ext ω
  simp [A, g]

/-- **Blackwell–Dubins merging theorem for regular conditional distributions along a filtration.**
Let `μ₀` and `μ₁` be finite measures on a measurable space `Ω` with `μ₁ ≪ μ₀`, let `ℱ` be a
filtration generated at stage `n` by `X n`, and let `Y n` take values in nonempty standard Borel
spaces and be measurable with respect to `⨆ k, ℱ k`. Then `μ₁`-almost surely, the conditional
distributions of `Y n` given `X n` under `μ₀` and under `μ₁` merge in total variation as `n → ∞`. -/
theorem tendsto_tvDist_condDistrib_of_absolutelyContinuous_filtration
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {β γ : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] [∀ n, MeasurableSpace (γ n)]
    [∀ n, StandardBorelSpace (γ n)] [∀ n, Nonempty (γ n)]
    {μ₀ μ₁ : Measure Ω} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀)
    (ℱ : Filtration ℕ mΩ) {X : ∀ n, Ω → β n} {Y : ∀ n, Ω → γ n}
    (hℱ : ∀ n, ℱ n = MeasurableSpace.comap (X n) inferInstance)
    (hY : ∀ n, Measurable[⨆ k, ℱ k] (Y n)) :
    ∀ᵐ ω ∂μ₁, Tendsto (fun n ↦ tvDist
      (condDistrib (Y n) (X n) μ₀ (X n ω))
      (condDistrib (Y n) (X n) μ₁ (X n ω))) atTop (𝓝 0) := by
  let g : Ω → ℝ := fun ω ↦ (μ₁.rnDeriv μ₀ ω).toReal
  have hle_iSup : ⨆ k, ℱ k ≤ mΩ := iSup_le ℱ.le
  have hX : ∀ n, Measurable (X n) := fun n ↦ measurable_iff_comap_le.2 (hℱ n ▸ ℱ.le n)
  have hbound : ∀ n, ∀ᵐ ω ∂μ₁,
      tvDist (condDistrib (Y n) (X n) μ₀ (X n ω)) (condDistrib (Y n) (X n) μ₁ (X n ω)) ≤
        (μ₀[fun y ↦ |(μ₀[g | ℱ n]) y - (μ₀[g | ⨆ k, ℱ k]) y| | ℱ n]) ω / (μ₀[g | ℱ n]) ω := by
    intro n
    have hYn : Measurable (Y n) := (hY n).mono hle_iSup le_rfl
    have h₁₂ : ℱ n ≤ MeasurableSpace.comap (fun ω ↦ (X n ω, Y n ω)) inferInstance := by
      rw [hℱ n]
      exact (measurable_fst.comp (comap_measurable fun ω ↦ (X n ω, Y n ω))).comap_le
    have hXn_iSup : Measurable[⨆ k, ℱ k] (X n) :=
      (hℱ n ▸ comap_measurable (X n)).mono (le_iSup ℱ n) le_rfl
    have h₂₃ : MeasurableSpace.comap (fun ω ↦ (X n ω, Y n ω)) inferInstance ≤ ⨆ k, ℱ k :=
      (hXn_iSup.prodMk (hY n)).comap_le
    have hstep := condExp_abs_condExp_sub_condExp_ae_le h₁₂ h₂₃ hle_iSup (μ₀ := μ₀) (g := g)
    filter_upwards [tvDist_condDistrib_ae_eq hac (hX n) hYn, hac.ae_le hstep] with ω htv hle
    obtain ⟨hpos, heq⟩ := htv
    rw [← hℱ n] at hpos heq
    rw [heq]
    exact div_le_div_of_nonneg_right hle hpos.le
  filter_upwards [ae_all_iff.2 hbound, hac.ae_le (tendsto_ae_condExp_abs_sub_condExp μ₀ ℱ g),
    hac.ae_le (tendsto_ae_condExp (μ := μ₀) (ℱ := ℱ) g),
    ae_pos_condExp_toReal_rnDeriv hle_iSup hac] with ω hω_le hω_num hω_den hω_pos
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) hω_le ?_
  have hdiv : Tendsto (fun n ↦
      (μ₀[fun y ↦ |(μ₀[g | ℱ n]) y - (μ₀[g | ⨆ k, ℱ k]) y| | ℱ n]) ω / (μ₀[g | ℱ n]) ω)
      atTop (𝓝 (0 / (μ₀[g | ⨆ k, ℱ k]) ω)) := hω_num.div hω_den hω_pos.ne'
  rwa [zero_div] at hdiv

/-- **Blackwell–Dubins merging theorem for `condExpKernel`.** On a standard Borel space equipped
with a filtration `ℱ` generating the ambient σ-algebra (`⨆ n, ℱ n = mΩ`), if `μ₁ ≪ μ₀` are finite
measures, then `μ₁`-almost surely `condExpKernel μ₀ (ℱ n) ω` and `condExpKernel μ₁ (ℱ n) ω` merge
in total variation as `n → ∞`. -/
theorem tendsto_tvDist_condExpKernel_of_absolutelyContinuous
    {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ₀ μ₁ : Measure Ω} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀)
    (ℱ : Filtration ℕ mΩ) (hℱ : ⨆ n, ℱ n = mΩ) :
    ∀ᵐ ω ∂μ₁, Tendsto (fun n ↦ tvDist
      (condExpKernel μ₀ (ℱ n) ω) (condExpKernel μ₁ (ℱ n) ω)) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ae_of_all _ fun ω ↦ (hΩ.false ω).elim
  have hmain := @tendsto_tvDist_condDistrib_of_absolutelyContinuous_filtration
    Ω mΩ (fun _ ↦ Ω) (fun _ ↦ Ω) (fun n ↦ ℱ n) (fun _ ↦ mΩ) _ _ μ₀ μ₁ _ _ hac ℱ
    (fun _ ↦ id) (fun _ ↦ id) (fun _ ↦ (MeasurableSpace.comap_id).symm)
    (fun _ ↦ by rw [hℱ]; exact measurable_id)
  refine hmain.mono fun ω hω ↦ hω.congr fun n ↦ ?_
  rw [condExpKernel_apply_eq_condDistrib, condExpKernel_apply_eq_condDistrib,
    inf_of_le_left (ℱ.le n)]

/-- The filtration on path space `ℕ → α` generated at time `n` by the first `n` coordinates
`(y 0, …, y (n - 1))`. -/
private def prefixFiltration (α : Type*) [MeasurableSpace α] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq n := MeasurableSpace.comap (fun (y : ℕ → α) (i : Fin n) ↦ y i) inferInstance
  mono' i j hij := by
    have h : (fun (y : ℕ → α) (k : Fin i) ↦ y k) =
        (fun (v : Fin j → α) (k : Fin i) ↦ v (Fin.castLE hij k)) ∘
          fun (y : ℕ → α) (k : Fin j) ↦ y k := by
      ext y k; rfl
    dsimp only
    rw [h]
    exact ((Measurable.of_eval fun k ↦ measurable_pi_apply (Fin.castLE hij k)).comp
      (comap_measurable fun (y : ℕ → α) (k : Fin j) ↦ y k)).comap_le
  le' n := (Measurable.of_eval fun (i : Fin n) ↦ measurable_pi_apply i.val).comap_le

/-- The finite prefixes generate the product σ-algebra on `ℕ → α`. -/
private theorem iSup_prefixFiltration (α : Type*) [MeasurableSpace α] :
    ⨆ n, prefixFiltration α n = (inferInstance : MeasurableSpace (ℕ → α)) := by
  refine le_antisymm (iSup_le (prefixFiltration α).le) ?_
  change MeasurableSpace.pi ≤ ⨆ n, prefixFiltration α n
  refine iSup_le fun k ↦ le_trans ?_ (le_iSup (prefixFiltration α) (k + 1))
  have h : (fun y : ℕ → α ↦ y k) =
      (fun v : Fin (k + 1) → α ↦ v (Fin.last k)) ∘ fun y (i : Fin (k + 1)) ↦ y i := by
    ext y; simp
  dsimp only [prefixFiltration]
  rw [h]
  exact ((measurable_pi_apply (Fin.last k)).comp
    (comap_measurable fun (y : ℕ → α) (i : Fin (k + 1)) ↦ y i)).comap_le

/-- **Blackwell–Dubins merging of opinions on path space.** If `μ₁ ≪ μ₀` are finite measures on
`ℕ → α` for a nonempty standard Borel space `α`, then `μ₁`-almost surely the conditional laws of
the future coordinates `(y (n + k))_k` given the first `n` coordinates `(y 0, …, y (n - 1))`,
under `μ₀` and under `μ₁`, merge in total variation as `n → ∞`. -/
theorem tendsto_tvDist_condDistrib_of_absolutelyContinuous
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {μ₀ μ₁ : Measure (ℕ → α)} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) :
    ∀ᵐ x ∂μ₁, Tendsto (fun n ↦ tvDist
      (condDistrib (fun y (k : ℕ) ↦ y (n + k)) (fun y (i : Fin n) ↦ y i) μ₀ fun i ↦ x i)
      (condDistrib (fun y (k : ℕ) ↦ y (n + k)) (fun y (i : Fin n) ↦ y i) μ₁ fun i ↦ x i))
      atTop (𝓝 0) :=
  tendsto_tvDist_condDistrib_of_absolutelyContinuous_filtration hac (prefixFiltration α)
    (fun _ ↦ rfl) fun n ↦ by
      rw [iSup_prefixFiltration α]
      exact Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)

end Merging

/-! ### Sharpness examples -/

section Sharpness

/-- Specialization of `tendsto_tvDist_condDistrib_of_absolutelyContinuous` to probability measures
on `ℕ → ℝ`. -/
example {μ₀ μ₁ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hac : μ₁ ≪ μ₀) :
    ∀ᵐ x ∂μ₁, Tendsto (fun n ↦ tvDist
      (condDistrib (fun y (k : ℕ) ↦ y (n + k)) (fun y (i : Fin n) ↦ y i) μ₀ fun i ↦ x i)
      (condDistrib (fun y (k : ℕ) ↦ y (n + k)) (fun y (i : Fin n) ↦ y i) μ₁ fun i ↦ x i))
      atTop (𝓝 0) :=
  tendsto_tvDist_condDistrib_of_absolutelyContinuous hac

/-- Fair `{0, 1}` Bernoulli law on `ℝ`, used for the counterexample below. -/
private def fairCoinReal : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure fairCoinReal :=
  ⟨by simp [fairCoinReal, ENNReal.inv_two_add_inv_two]⟩

/-- The i.i.d. fair `{0, 1}` product measure on `ℕ → ℝ` assigns measure `0` to the all-zeros path.
-/
private theorem infinitePi_fairCoinReal_singleton_zero :
    Measure.infinitePi (fun _ : ℕ ↦ fairCoinReal) {0} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε from hε)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hsub : ({0} : Set (ℕ → ℝ)) ⊆ (Finset.range k : Set ℕ).pi fun _ ↦ {0} := by
    rintro x rfl i _; rfl
  have hpi : Measure.infinitePi (fun _ : ℕ ↦ fairCoinReal)
      ((Finset.range k : Set ℕ).pi fun _ ↦ {0}) = (1 / 2 : ℝ≥0∞) ^ k := by
    rw [Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton 0]
    simp [fairCoinReal, Finset.prod_const]
  calc Measure.infinitePi (fun _ : ℕ ↦ fairCoinReal) {0} ≤ (1 / 2 : ℝ≥0∞) ^ k :=
        (measure_mono hsub).trans_eq hpi
    _ ≤ 0 + (ε : ℝ≥0∞) := by
      rw [zero_add, ← ENNReal.ofReal_coe_nnreal,
        show (1 / 2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos zero_lt_two,
            ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
      exact ENNReal.ofReal_le_ofReal hk.le

/-- Any property holding `Measure.dirac a`-almost everywhere holds at `a`. -/
private theorem of_ae_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a : α} {p : α → Prop} (h : ∀ᵐ x ∂Measure.dirac a, p x) : p a := by
  by_contra hnot
  have h1 : (1 : ℝ≥0∞) ≤ Measure.dirac a {x | ¬ p x} := by
    calc (1 : ℝ≥0∞) = Measure.dirac a {a} := by simp
      _ ≤ Measure.dirac a {x | ¬ p x} := measure_mono (singleton_subset_iff.2 hnot)
  have hle : (1 : ℝ≥0∞) ≤ 0 := h1.trans_eq (ae_iff.1 h)
  norm_num at hle

/-- At the all-zeros prefix, the conditional future laws under i.i.d. fair `{0, 1}` coin flips
and under the Dirac mass at `0` are mutually singular, hence at total variation distance `2`. -/
private theorem tvDist_condDistrib_fairCoinReal_dirac (n : ℕ) :
    tvDist
      (condDistrib (fun (y : ℕ → ℝ) (k : ℕ) ↦ y (n + k)) (fun (y : ℕ → ℝ) (i : Fin n) ↦ y i)
        (Measure.infinitePi fun _ ↦ fairCoinReal) 0)
      (condDistrib (fun (y : ℕ → ℝ) (k : ℕ) ↦ y (n + k)) (fun (y : ℕ → ℝ) (i : Fin n) ↦ y i)
        (Measure.dirac 0) 0) = 2 := by
  let μ₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ fairCoinReal
  let μ₁ : Measure (ℕ → ℝ) := Measure.dirac 0
  let X : (ℕ → ℝ) → (Fin n → ℝ) := fun y i ↦ y i
  let Y : (ℕ → ℝ) → (ℕ → ℝ) := fun y k ↦ y (n + k)
  have hX : Measurable X := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hY : Measurable Y := Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)
  have hX0_ne : μ₀.map X {0} ≠ 0 := by
    rw [Measure.map_apply hX (measurableSet_singleton 0),
      show X ⁻¹' {0} = (Finset.range n : Set ℕ).pi fun _ ↦ {0} by
        ext y; simp [X, funext_iff, Fin.forall_iff],
      Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton 0]
    simp [fairCoinReal, Finset.prod_const]
  have hκ₀ : condDistrib Y X μ₀ 0 {0} = 0 := by
    rw [condDistrib_apply_of_ne_zero hX hY 0 hX0_ne {0},
      Measure.map_apply (hX.prodMk hY) ((measurableSet_singleton 0).prod
        (measurableSet_singleton 0)),
      show (fun a ↦ (X a, Y a)) ⁻¹' ({0} ×ˢ {0}) = {0} by
        ext y
        simp only [mem_preimage, mem_prod, mem_singleton_iff, funext_iff, Pi.zero_apply, X, Y]
        refine ⟨fun ⟨h1, h2⟩ m ↦ ?_, fun hm ↦ ⟨fun i ↦ hm i.val, fun k ↦ hm (n + k)⟩⟩
        by_cases hmn : m < n
        · exact h1 ⟨m, hmn⟩
        · rw [← Nat.add_sub_cancel' (not_lt.1 hmn)]; exact h2 (m - n),
      infinitePi_fairCoinReal_singleton_zero, mul_zero]
  have hκ₁ : condDistrib Y X μ₁ 0 {0}ᶜ = 0 := by
    have hX1 : μ₁.map X {0} ≠ 0 := by
      rw [Measure.map_apply hX (measurableSet_singleton 0)]
      simp [μ₁, X, funext_iff]
    rw [condDistrib_apply_of_ne_zero hX hY 0 hX1 {0}ᶜ,
      Measure.map_apply (hX.prodMk hY)
        ((measurableSet_singleton 0).prod (measurableSet_singleton 0).compl)]
    simp [μ₁, X, Y, funext_iff]
  rw [tvDist_of_mutuallySingular ⟨{0}, measurableSet_singleton 0, hκ₀, hκ₁⟩,
    probReal_univ, probReal_univ]
  norm_num

/-- **Necessity of global absolute continuity (`μ₁ ≪ μ₀`).** On `ℕ → ℝ`, let `μ₀` be the law of
i.i.d. fair `{0, 1}` coin flips and `μ₁` be the Dirac mass at the all-zeros sequence. Every finite
prefix marginal of `μ₁` is absolutely continuous with respect to that of `μ₀`, yet at the
all-zeros path (which carries full `μ₁`-measure) the conditional laws of the future are mutually
singular for every `n`, so their total variation distance is identically `2` and does not tend to
`0`. -/
example : ∃ (μ₀ μ₁ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure μ₁),
    ¬ (∀ᵐ x ∂μ₁, Tendsto (fun n ↦ tvDist
      (condDistrib (fun y (k : ℕ) ↦ y (n + k)) (fun y (i : Fin n) ↦ y i) μ₀ fun i ↦ x i)
      (condDistrib (fun y (k : ℕ) ↦ y (n + k)) (fun y (i : Fin n) ↦ y i) μ₁ fun i ↦ x i))
      atTop (𝓝 0)) := by
  refine ⟨Measure.infinitePi fun _ ↦ fairCoinReal, Measure.dirac 0,
    inferInstance, inferInstance, fun h ↦ ?_⟩
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds
    ((of_ae_dirac h).congr tvDist_condDistrib_fairCoinReal_dirac)
  norm_num at h20

/-- **Necessity of the generating-filtration hypothesis (`⨆ n, ℱ n = mΩ`).** On `Bool` with the
trivial filtration `ℱ n = ⊥`, `μ₁ = dirac true` is absolutely continuous with respect to
`μ₀ = (1/2) • dirac false + (1/2) • dirac true`, yet `condExpKernel μ₀ (ℱ n) true` and
`condExpKernel μ₁ (ℱ n) true` are distinct for every `n`, so their total variation distance is a
positive constant and does not tend to `0`. -/
example : ∃ (μ₀ μ₁ : Measure Bool) (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure μ₁)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)),
    μ₁ ≪ μ₀ ∧ ¬ (∀ᵐ ω ∂μ₁, Tendsto (fun n ↦ tvDist
      (condExpKernel μ₀ (ℱ n) ω) (condExpKernel μ₁ (ℱ n) ω)) atTop (𝓝 0)) := by
  let μ₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let μ₁ : Measure Bool := Measure.dirac true
  have : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl, fun _ ↦ bot_le⟩
  have hac : μ₁ ≪ μ₀ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have htrue : true ∉ s := fun ht ↦ by simp [μ₀, ht] at hs
    simp [μ₁, htrue]
  refine ⟨μ₀, μ₁, inferInstance, inferInstance, ℱ, hac, fun h ↦ ?_⟩
  have hbot (μ : Measure Bool) [IsProbabilityMeasure μ] :
      ∀ᵐ ω ∂μ, (condExpKernel μ ⊥ ω).real {false} = μ.real {false} := by
    filter_upwards [condExpKernel_ae_eq_condExp (μ := μ) bot_le (measurableSet_singleton false)]
      with ω hω
    rw [hω, condExp_bot' (μ := μ), integral_indicator_const _ (measurableSet_singleton false),
      probReal_univ, inv_one, one_smul, smul_eq_mul, mul_one]
  have h1 := of_ae_dirac (hac.ae_le (hbot μ₀))
  have h2 := of_ae_dirac (hbot μ₁)
  have ht := of_ae_dirac h
  have heq : condExpKernel μ₀ ⊥ true = condExpKernel μ₁ ⊥ true :=
    tvDist_eq_zero_iff.1 (tendsto_nhds_unique tendsto_const_nhds ht)
  have hcontra : μ₀.real {false} = μ₁.real {false} := by rw [← h1, ← h2, heq]
  simp [μ₀, μ₁, Measure.real] at hcontra

end Sharpness

end TauCeti
