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
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.HasCondDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.ConditionalExpectation
import TauCeti.Probability.Kernel.Disintegration.WithDensity
import TauCeti.Probability.Process.Filtration.Draw
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.UnitInterval.Half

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

variable {Ω β γ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
  [StandardBorelSpace γ] [Nonempty γ]

/-- Conditional version of a change of density for the joint law of a pair. -/
private theorem condDistrib_ae_eq_withDensity_of_map_eq {μ₀ μ₁ : Measure Ω}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) {X : Ω → β} {Y : Ω → γ}
    (hX : AEMeasurable X μ₀) (hY : AEMeasurable Y μ₀) {ρ : β × γ → ℝ≥0∞} (hρ : Measurable ρ)
    (hP : (μ₁.map fun ω ↦ (X ω, Y ω)) = (μ₀.map fun ω ↦ (X ω, Y ω)).withDensity ρ) :
    ∀ᵐ x ∂μ₁.map X, condDistrib Y X μ₁ x =
      (condDistrib Y X μ₀ x).withDensity fun y ↦
        ρ (x, y) / ∫⁻ z, ρ (x, z) ∂condDistrib Y X μ₀ x := by
  let κ := condDistrib Y X μ₀
  let Z (x : β) := ∫⁻ z, ρ (x, z) ∂κ x
  have hZ : Measurable Z := hρ.lintegral_kernel_prod_right'
  have hd : Measurable (Function.uncurry fun x y ↦ ρ (x, y) / Z x) :=
    hρ.div (hZ.comp measurable_fst)
  have hX₁ := hX.mono_ac hac
  have hY₁ := hY.mono_ac hac
  rw [← compProd_map_condDistrib hX hY] at hP
  have hfst : μ₁.map X = (μ₀.map X).withDensity Z := by
    rw [← Measure.fst_map_prodMk₀ hX₁ hY₁, hP, Measure.fst_withDensity_compProd hρ.aemeasurable]
  have hfin : IsFiniteMeasure ((μ₀.map X).withDensity Z) := hfst ▸ inferInstance
  have hz : ∀ᵐ x ∂μ₀.map X, Z x ≠ ∞ :=
    (ae_lt_top hZ (isFiniteMeasure_withDensity_iff.mp hfin)).mono fun _ h ↦ h.ne
  have := κ.isFiniteKernel_withDensity_div_lintegral ρ fun _ ↦
    (hρ.comp measurable_prodMk_left).aemeasurable
  have hdis : (μ₁.map fun ω ↦ (X ω, Y ω)) =
      μ₁.map X ⊗ₘ κ.withDensity (fun x y ↦ ρ (x, y) / Z x) := by
    rw [hfst, hP, Measure.compProd_withDensity_div_eq hρ hz]
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hX₁ hY₁ hdis] with x hx
  exact hx.trans (Kernel.withDensity_apply _ hd x)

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
  exact condDistrib_ae_eq_withDensity_of_map_eq hac hX hY (Measure.measurable_rnDeriv _ _)
    (Measure.withDensity_rnDeriv_eq _ _ (hac.map_of_aemeasurable (hX.prodMk hY))).symm

end ConditionalDensity

section ConditionalDensityKernel

variable {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- **Conditional Radon–Nikodým formula for `condExpKernel`.** On a standard Borel space, if
`μ₁ ≪ μ₀` are finite measures, then for `μ₁`-almost every `ω`,
`condExpKernel μ₁ m ω` has density `y ↦ f y / ∫⁻ z, f z ∂condExpKernel μ₀ m ω` with respect to
`condExpKernel μ₀ m ω`, where `f = μ₁.rnDeriv μ₀`. -/
theorem condExpKernel_ae_eq_withDensity_of_absolutelyContinuous {μ₀ μ₁ : Measure Ω}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) :
    ∀ᵐ ω ∂μ₁, condExpKernel μ₁ m ω =
      (condExpKernel μ₀ m ω).withDensity fun y ↦
        μ₁.rnDeriv μ₀ y / ∫⁻ z, μ₁.rnDeriv μ₀ z ∂condExpKernel μ₀ m ω := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ae_of_all _ fun ω ↦ (hΩ.false ω).elim
  have hX := measurable_id'' (inf_le_right : m ⊓ mΩ ≤ mΩ)
  have hdiag := hX.prodMk (measurable_id (α := Ω))
  have hfs : @Measurable (Ω × Ω) ℝ≥0∞ ((m ⊓ mΩ).prod mΩ) _ (fun p ↦ μ₁.rnDeriv μ₀ p.snd) :=
    (μ₁.measurable_rnDeriv μ₀).comp measurable_snd
  have hcd := @condDistrib_ae_eq_withDensity_of_map_eq Ω Ω Ω mΩ (m ⊓ mΩ) mΩ _ _ μ₀ μ₁ _ _
    hac id id (@Measurable.aemeasurable _ _ _ (m ⊓ mΩ) _ _ hX) measurable_id.aemeasurable _ hfs (by
      rw [← @Measure.map_withDensity_comp _ _ _ ((m ⊓ mΩ).prod mΩ) μ₀ _ _
        (@Measurable.aemeasurable _ _ _ ((m ⊓ mΩ).prod mΩ) _ _ hdiag) hfs.aemeasurable]
      congr 1
      exact (Measure.withDensity_rnDeriv_eq _ _ hac).symm)
  filter_upwards [ae_of_ae_map (@Measurable.aemeasurable _ _ _ (m ⊓ mΩ) _ _ hX) hcd] with ω hω
  rw [condExpKernel_apply_eq_condDistrib, condExpKernel_apply_eq_condDistrib]
  exact hω

end ConditionalDensityKernel

/-! ### Total variation of conditional laws via conditional expectations -/

section TVCondDistrib

variable {Ω β γ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
  [StandardBorelSpace γ] [Nonempty γ]

/-- The section integral of the joint Radon–Nikodým derivative is the marginal derivative. -/
private theorem lintegral_condDistrib_ae_eq_rnDeriv_map {μ₀ μ₁ : Measure Ω}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀) {X : Ω → β} {Y : Ω → γ}
    (hX : AEMeasurable X μ₀) (hY : AEMeasurable Y μ₀) :
    (fun x ↦ ∫⁻ y, (μ₁.map fun a ↦ (X a, Y a)).rnDeriv
      (μ₀.map fun a ↦ (X a, Y a)) (x, y) ∂condDistrib Y X μ₀ x) =ᵐ[μ₀.map X]
        (μ₁.map X).rnDeriv (μ₀.map X) := by
  have hρ := (μ₁.map fun ω ↦ (X ω, Y ω)).measurable_rnDeriv (μ₀.map fun ω ↦ (X ω, Y ω))
  let Z := fun x ↦ ∫⁻ y, (μ₁.map fun a ↦ (X a, Y a)).rnDeriv
    (μ₀.map fun a ↦ (X a, Y a)) (x, y) ∂condDistrib Y X μ₀ x
  have hfst : μ₁.map X = (μ₀.map X).withDensity Z := by
    rw [← Measure.fst_map_prodMk₀ (hX.mono_ac hac) (hY.mono_ac hac),
      ← Measure.fst_withDensity_compProd hρ.aemeasurable, compProd_map_condDistrib hX hY,
      Measure.withDensity_rnDeriv_eq _ _ (hac.map_of_aemeasurable (hX.prodMk hY))]
  have hZ : Measurable Z := hρ.lintegral_kernel_prod_right'
  rw [hfst]
  exact (Measure.rnDeriv_withDensity (μ₀.map X) hZ).symm

omit [StandardBorelSpace γ] [Nonempty γ] in
/-- Total variation between a finite measure `κ` and `κ.withDensity (ρ · / Z)` equals
`(∫ y, |Z.toReal - (ρ y).toReal| ∂κ) / Z.toReal` when `Z = ∫⁻ y, ρ y ∂κ` is positive and finite. -/
private theorem tvDist_withDensity_div_eq {κ : Measure γ} [IsFiniteMeasure κ]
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
  have hrn : Z =ᵐ[μ₀.map X] (μ₁.map X).rnDeriv (μ₀.map X) :=
    lintegral_condDistrib_ae_eq_rnDeriv_map hac hX.aemeasurable hY.aemeasurable
  have hZ_eq : (fun ω ↦ (Z (X ω)).toReal) =ᵐ[μ₀]
      μ₀[g | MeasurableSpace.comap X inferInstance] :=
    (Filter.EventuallyEq.trans · (toReal_rnDeriv_map hac hX)) <|
      (ae_of_ae_map hX.aemeasurable hrn).mono fun _ h ↦ congrArg ENNReal.toReal h
  have hr_eq : (fun ω ↦ (ρ (X ω, Y ω)).toReal) =ᵐ[μ₀]
      μ₀[g | MeasurableSpace.comap (fun a ↦ (X a, Y a)) inferInstance] :=
    toReal_rnDeriv_map hac (hX.prodMk hY)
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
  have hok : ∀ᵐ x ∂μ₁.map X, Z x ≠ 0 ∧ Z x ≠ ∞ := by
    filter_upwards [(hac.map hX).ae_eq hrn, Measure.rnDeriv_pos (hac.map hX),
      (hac.map hX).ae_le (Measure.rnDeriv_lt_top (μ₁.map X) (μ₀.map X))] with x he hp ht
    exact ⟨ne_of_eq_of_ne he hp.ne', ne_of_eq_of_ne he ht.ne⟩
  have hd := condDistrib_ae_eq_withDensity_of_absolutelyContinuous hac
    hX.aemeasurable hY.aemeasurable
  filter_upwards [ae_of_ae_map hX.aemeasurable hd, ae_of_ae_map hX.aemeasurable hok,
    hac.ae_eq hZ_eq, hac.ae_eq hce_int, hac.ae_eq hce_congr] with ω hcd hZω hz hci hcc
  rw [← hz]
  refine ⟨ENNReal.toReal_pos hZω.1 hZω.2, ?_⟩
  rw [hcd, tvDist_withDensity_div_eq (ρ := fun y ↦ ρ (X ω, y)) (hρ.comp measurable_prodMk_left)
    rfl hZω.1 hZω.2, ← hci, hcc]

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

/-- **Blackwell–Dubins merging theorem for regular conditional distributions along a filtration.**
Let `μ₀` and `μ₁` be finite measures on a measurable space `Ω` with `μ₁ ≪ μ₀`, let `ℱ` be a
filtration generated at stage `n` by `X n`, and let `Y n` take values in nonempty standard Borel
spaces and be measurable almost everywhere for `μ₀` trimmed to `⨆ k, ℱ k`. Then `μ₁`-almost surely,
the two conditional laws of `Y n` given `X n` merge in total variation as `n → ∞`. -/
theorem tendsto_tvDist_condDistrib_of_absolutelyContinuous_filtration
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {β γ : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] [∀ n, MeasurableSpace (γ n)]
    [∀ n, StandardBorelSpace (γ n)] [∀ n, Nonempty (γ n)]
    {μ₀ μ₁ : Measure Ω} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac : μ₁ ≪ μ₀)
    (ℱ : Filtration ℕ mΩ) {X : ∀ n, Ω → β n} {Y : ∀ n, Ω → γ n}
    (hℱ : ∀ n, ℱ n = MeasurableSpace.comap (X n) inferInstance)
    (hY : ∀ n, AEMeasurable (Y n) (μ₀.trim (iSup_le ℱ.le))) :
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
    let V := (hY n).mk (Y n)
    have hV : Measurable[⨆ k, ℱ k] V := (hY n).measurable_mk
    have he : Y n =ᵐ[μ₀] V := ae_eq_of_ae_eq_trim (hY n).ae_eq_mk
    rw [condDistrib_congr_left he, condDistrib_congr_left (hac.ae_eq he)]
    have hYn : Measurable V := hV.mono hle_iSup le_rfl
    have h₁₂ : ℱ n ≤ MeasurableSpace.comap (fun ω ↦ (X n ω, V ω)) inferInstance := by
      rw [hℱ n]
      exact (measurable_fst.comp (comap_measurable fun ω ↦ (X n ω, V ω))).comap_le
    have hXn_iSup : Measurable[⨆ k, ℱ k] (X n) :=
      (hℱ n ▸ comap_measurable (X n)).mono (le_iSup ℱ n) le_rfl
    have h₂₃ : MeasurableSpace.comap (fun ω ↦ (X n ω, V ω)) inferInstance ≤ ⨆ k, ℱ k :=
      (hXn_iSup.prodMk hV).comap_le
    have hstep := condExp_abs_condExp_sub_condExp_ae_le h₁₂ h₂₃ hle_iSup (μ₀ := μ₀) (g := g)
    filter_upwards [tvDist_condDistrib_ae_eq hac (hX n) hYn, hac.ae_le hstep] with ω htv hle
    obtain ⟨hpos, heq⟩ := htv
    rw [← hℱ n] at hpos heq
    rw [heq]
    exact div_le_div_of_nonneg_right hle hpos.le
  have : IsFiniteMeasure (μ₀.withDensity (μ₁.rnDeriv μ₀)) := by
    rw [Measure.withDensity_rnDeriv_eq _ _ hac]
    infer_instance
  have hpos := condExp_toReal_pos_withDensity (μ := μ₀) (w := μ₁.rnDeriv μ₀)
    hle_iSup (Measure.measurable_rnDeriv _ _).aemeasurable
  rw [Measure.withDensity_rnDeriv_eq _ _ hac] at hpos
  filter_upwards [ae_all_iff.2 hbound, hac.ae_le (tendsto_ae_condExp_abs_sub_condExp μ₀ ℱ g),
    hac.ae_le (tendsto_ae_condExp (μ := μ₀) (ℱ := ℱ) g),
    hpos] with ω hω_le hω_num hω_den hω_pos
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
    (fun _ ↦ Measurable.aemeasurable (by rw [hℱ]; exact measurable_id))
  refine hmain.mono fun ω hω ↦ hω.congr fun n ↦ ?_
  rw [condExpKernel_apply_eq_condDistrib, condExpKernel_apply_eq_condDistrib,
    inf_of_le_left (ℱ.le n)]

open TauCeti.Probability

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
      atTop (𝓝 0) := by
  let ℱ := drawFiltration (fun i (y : ℕ → α) ↦ y i) measurable_pi_apply
  refine tendsto_tvDist_condDistrib_of_absolutelyContinuous_filtration hac ℱ
    (drawFiltration_eq_comap _ _) fun n ↦ Measurable.aemeasurable ?_
  refine @Measurable.of_eval _ _ _ (⨆ k, ℱ k) _ _ fun k ↦ ?_
  exact (measurable_drawFiltration (X := fun i (y : ℕ → α) ↦ y i)
    measurable_pi_apply (Nat.lt_succ_self (n + k))).mono (le_iSup ℱ (n + k + 1)) le_rfl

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

/-- Conditioning an i.i.d. sequence on an all-zero prefix of positive probability leaves
the law of the shifted sequence unchanged. -/
private theorem condDistrib_shift_prefix_zero {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Zero α] {ν : Measure α} [IsProbabilityMeasure ν]
    (hν : ν {0} ≠ 0) (n : ℕ) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let X (y : ℕ → α) (i : Fin n) := y i
    μ.map X {0} ≠ 0 ∧ condDistrib (fun y (k : ℕ) ↦ y (n + k)) X μ 0 = μ := by
  intro μ X
  let Y (y : ℕ → α) (k : ℕ) := y (n + k)
  have hX : Measurable X := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hY : Measurable Y := Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)
  have hp : μ.map X {0} ≠ 0 := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ ν)
      (f := fun i : Fin n ↦ i.val) Fin.val_injective, Measure.infinitePi_singleton_of_fintype]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hν
  have hi : IndepFun X Y μ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).indepFun_prefix_shift
      (fun i ↦ (measurable_pi_apply i).aemeasurable) n
  have hc := (indepFun_iff_condDistrib_ae_eq_const hX.aemeasurable hY.aemeasurable).mp hi
  have hm : μ.map Y = μ := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ ν)
    (f := fun k : ℕ ↦ n + k) (fun _ _ h ↦ Nat.add_left_cancel h)
  refine ⟨hp, ?_⟩
  simpa only [Kernel.const_apply, hm] using hc.self_of_ae_of_measure_singleton_ne_zero hp

/-- Every point of positive mass supports a Dirac measure absolutely continuous with
respect to the ambient measure. -/
private theorem dirac_ac_of_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {x : α} (hx : μ {x} ≠ 0) : Measure.dirac x ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz ↦ ?_
  have hn : x ∉ s := fun h ↦ hx (measure_mono_null (singleton_subset_iff.mpr h) hz)
  rw [Measure.dirac_apply' x hs, indicator_of_notMem hn]

/-- **Necessity of global absolute continuity (`μ₁ ≪ μ₀`).** On `ℕ → ℝ`, let `μ₀` be the law of
i.i.d. fair `{0, 1}` coin flips and `μ₁` be the Dirac mass at the all-zeros sequence. Every finite
prefix marginal of `μ₁` is absolutely continuous with respect to that of `μ₀`, yet at the
all-zeros path (which carries full `μ₁`-measure) the conditional laws of the future are mutually
singular for every `n`, so their total variation distance is identically `2` and does not tend to
`0`. -/
example : ∃ (μ₀ μ₁ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure μ₁),
    (∀ n, μ₁.map (fun y (i : Fin n) ↦ y i) ≪ μ₀.map (fun y (i : Fin n) ↦ y i)) ∧
    ¬ μ₁ ≪ μ₀ ∧
    ¬ (∀ᵐ x ∂μ₁, Tendsto (fun n ↦ tvDist
      (condDistrib (fun y (k : ℕ) ↦ y (n + k)) (fun y (i : Fin n) ↦ y i) μ₀ fun i ↦ x i)
      (condDistrib (fun y (k : ℕ) ↦ y (n + k)) (fun y (i : Fin n) ↦ y i) μ₁ fun i ↦ x i))
      atTop (𝓝 0)) := by
  let ν := Ber((0 : ℝ), 1, unitInterval.half)
  let μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hν : ν {0} = 2⁻¹ := by simp [ν]
  have hp : ν {0} ≠ 0 := by simp [hν]
  have hz : μ {0} = 0 := by
    rw [Measure.infinitePi_singleton]
    exact ENNReal.tprod_const_eq_zero_of_lt_one (ι := ℕ) (show ν {0} < 1 by
      rw [hν]
      exact ENNReal.inv_lt_one.mpr (by norm_num))
  refine ⟨μ, Measure.dirac 0, inferInstance, inferInstance, fun n ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Measure.map_dirac]
    exact dirac_ac_of_ne_zero (condDistrib_shift_prefix_zero hp n).1
  · simpa using h hz
  rw [ae_dirac_eq, Filter.eventually_pure] at h
  have htv : tvDist μ (Measure.dirac 0) = 2 := by
    rw [tvDist_of_mutuallySingular ⟨{0}, measurableSet_singleton 0, hz, by simp⟩,
      probReal_univ, probReal_univ]
    norm_num
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds (h.congr fun n ↦ by
    have hd := (condDistrib_shift_prefix_zero (ν := Measure.dirac (0 : ℝ)) (by simp) n).2
    simp only [Measure.infinitePi_dirac (fun _ : ℕ ↦ (0 : ℝ))] at hd
    exact (congrArg₂ tvDist (condDistrib_shift_prefix_zero hp n).2 hd).trans htv)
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
  let μ₀ := Ber(false, true, unitInterval.half)
  let μ₁ := Measure.dirac true
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl, fun _ ↦ bot_le⟩
  have hac : μ₁ ≪ μ₀ := dirac_ac_of_ne_zero (by simp [μ₀])
  refine ⟨μ₀, μ₁, inferInstance, inferInstance, ℱ, hac, fun h ↦ ?_⟩
  have hbot (μ : Measure Bool) [IsProbabilityMeasure μ] :
      ∀ᵐ ω ∂μ, condExpKernel μ ⊥ ω = μ := by
    apply TauCeti.Probability.ae_condExpKernel_eq_of_forall_zero_or_one bot_le
    intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · exact Or.inl measure_empty
    · exact Or.inr (measure_univ (μ := μ))
  have h1 : ∀ᵐ ω ∂μ₁, condExpKernel μ₀ ⊥ ω = μ₀ := hac.ae_le (hbot μ₀)
  have h2 := hbot μ₁
  rw [ae_dirac_eq, Filter.eventually_pure] at h1 h2 h
  have heq : condExpKernel μ₀ ⊥ true = condExpKernel μ₁ ⊥ true :=
    tvDist_eq_zero_iff.1 (tendsto_nhds_unique tendsto_const_nhds h)
  rw [h1, h2] at heq
  have hcontra := congrArg (fun μ : Measure Bool ↦ μ {false}) heq
  simp [μ₀, μ₁] at hcontra

end Sharpness

end TauCeti
