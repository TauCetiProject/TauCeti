/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L1Space.RepresentableOperator
public import TauCeti.MeasureTheory.Function.L1Space.VectorMeasure
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Decomposition.Exhaustion
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Operators on `L¹` and the Radon–Nikodým property

Let `μ` be a σ-finite measure and `X` a Banach space. A bounded operator `T : L¹(μ) → X` on scalar
`L¹` is *representable* if there is an essentially bounded density `g : S → X` with
`T φ = ∫ φ • g dμ` for every `φ ∈ L¹(μ)`. This file proves that every bounded operator
`L¹(μ) → X` is representable exactly when `X` has the Radon–Nikodým property with respect to `μ`
(`TauCeti.hasRNPWith_iff_forall_exists_apply_eq_integral_smul`). The representing density can be
chosen with `‖g‖ ≤ ‖T‖` almost everywhere (`TauCeti.HasRNPWith.exists_apply_eq_integral_smul`).
In other words, the map `g ↦ T_g`, `T_g φ = ∫ φ • g dμ`, from `L∞(μ; X)` to the bounded
operators `L¹(μ) → X` (`TauCeti.representableOperatorMap`) is onto exactly when `X` has the
Radon–Nikodým property with respect to `μ` (`TauCeti.representableOperatorMap_surjective_iff`).
Since a σ-finite measure is semifinite, this map is isometric
(`TauCeti.norm_representableOperatorMap`), so under the Radon–Nikodým property it is a linear
isometric equivalence `L∞(μ; X) ≃ₗᵢ 𝓛(L¹(μ), X)`
(`TauCeti.representableOperatorEquivOfHasRNPWith`).

On a finite measure space this is the correspondence between bounded operators on `L¹(μ)` and
vector measures dominated by a multiple of `μ` (`ContinuousLinearMap.toVectorMeasure` and
`MeasureTheory.VectorMeasure.integralL1CLM`): the densities of the vector measure `s ↦ T 𝟙_s` are
exactly the functions representing `T`. On a σ-finite measure space both directions are localized
to pieces of finite measure.

* Given the Radon–Nikodým property, cut the space into disjoint measurable pieces `D n` of finite
  measure. The operator `T` restricted to functions supported in `D n` is represented by a density
  `g n` on `D n`, and the pieces `g n` glue to a single density `g`. Every `φ ∈ L¹(μ)` is the sum of
  its cut-offs `𝟙_{D n} φ`, so `T φ` is the sum of the integrals of `φ • g` over the `D n`.
* Conversely, given a vector measure `m` of finite variation with `|m| ≪ μ`, exhaust the space by
  sets `U n` of finite measure on which `|m| ≤ n μ`. The restriction of `m` to `U n` integrates
  scalar `L¹(μ)` functions, and a density representing this operator is a density of `m` on `U n`.
  These densities glue to a density of `m`
  (`MeasureTheory.VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict`).

The σ-finiteness of `μ` cannot be dropped from the converse: if `μ` gives a single point infinite
mass, then `L¹(μ) = 0`, so every operator on it is represented by `0`, but a nonzero vector measure
on that point has no integrable density.

## Main results

* `TauCeti.HasRNPWith.exists_apply_eq_integral_smul`: under the Radon–Nikodým property with respect
  to a σ-finite measure, every bounded operator `T : L¹(μ) → X` is represented by a density of
  norm at most `‖T‖`.
* `TauCeti.hasRNPWith_iff_forall_exists_apply_eq_integral_smul`: for a σ-finite measure, `X` has
  the Radon–Nikodým property with respect to `μ` if and only if every bounded operator
  `L¹(μ) → X` is represented by an essentially bounded density.
* `TauCeti.representableOperatorMap_surjective_iff`: the same criterion for the map
  `L∞(μ; X) → 𝓛(L¹(μ), X)`, `g ↦ T_g`.
* `TauCeti.representableOperatorEquivOfHasRNPWith`: under the Radon–Nikodým property with respect
  to a σ-finite measure, this map is a linear isometric equivalence.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter III, §1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Definition 1.3.15 and Theorem 1.3.16.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 S X : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [MeasurableSpace S]
  {μ : Measure S} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

/-- On a finite measure space, the Radon–Nikodým property represents every bounded operator on
scalar `L¹` by a density of norm at most the operator norm: a density of the vector measure
`s ↦ T 𝟙_s` represents `T`. -/
private theorem HasRNPWith.exists_apply_eq_integral_smul_of_isFiniteMeasure [IsFiniteMeasure μ]
    (h : HasRNPWith X μ) (T : Lp 𝕜 1 μ →L[𝕜] X) :
    ∃ g : S → X, Integrable g μ ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ ‖T‖) ∧
      ∀ φ : Lp 𝕜 1 μ, T φ = ∫ x, φ x • g x ∂μ := by
  obtain ⟨g, hg, hT⟩ :=
    h.exists_density T.toVectorMeasure T.variation_toVectorMeasure_absolutelyContinuous
  refine ⟨g, hg, ?_, (T.toVectorMeasure_eq_withDensityᵥ_iff hg).1 hT⟩
  filter_upwards [T.ae_eNorm_le_of_toVectorMeasure_eq_withDensityᵥ hg hT] with x hx
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe] at hx
  exact hx

/-- **Representation of operators on `L¹` under the Radon–Nikodým property.** If `X` has the
Radon–Nikodým property with respect to a σ-finite measure `μ`, then every bounded operator
`T : L¹(μ) → X` on scalar `L¹` is given by an a.e. strongly measurable density `g` with
`‖g‖ ≤ ‖T‖` almost everywhere: `T φ = ∫ φ • g dμ` for every `φ ∈ L¹(μ)`. -/
theorem HasRNPWith.exists_apply_eq_integral_smul [SigmaFinite μ] (h : HasRNPWith X μ)
    (T : Lp 𝕜 1 μ →L[𝕜] X) :
    ∃ g : S → X, AEStronglyMeasurable g μ ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ ‖T‖) ∧
      ∀ φ : Lp 𝕜 1 μ, T φ = ∫ x, φ x • g x ∂μ := by
  -- Cut the space into the disjoint pieces `D n` of finite measure.
  set D := disjointed (spanningSets μ)
  have hD (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets μ) n
  have hμD (n : ℕ) : μ (D n) ≠ ∞ :=
    ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top μ n)).ne
  have hDcover : ⋃ n, D n = univ := iUnion_disjointed.trans (iUnion_spanningSets μ)
  have (n : ℕ) : IsFiniteMeasure (μ.restrict (D n)) := isFiniteMeasure_restrict.2 (hμD n)
  -- On `D n`, the operator `T` composed with extension by zero is represented by `f n`.
  set E : (n : ℕ) → Lp 𝕜 1 (μ.restrict (D n)) →L[𝕜] Lp 𝕜 1 μ := fun n ↦
    ((castLpₗᵢ Measure.restrict_univ).toLinearIsometry.comp
      (extendByZeroLpₗᵢ 𝕜 μ (hD n).nullMeasurableSet (subset_univ _))).toContinuousLinearMap
  choose f hf hfT hTf using fun n ↦
    (h.restrict (hD n)).exists_apply_eq_integral_smul_of_isFiniteMeasure (T.comp (E n))
  simp only [E, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry] at hTf
  -- The densities `f n` glue to `g`.
  set g : S → X := fun x ↦ f (spanningSetsIndex μ x) x
  have hg (n : ℕ) : EqOn g (f n) (D n) := fun x hx ↦ by
    simp only [g, (spanningSetsIndex_eq_iff μ).2 hx]
  have hgm : AEStronglyMeasurable g μ := by
    rw [← Measure.restrict_univ (μ := μ), ← hDcover, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hf n).aestronglyMeasurable.congr
      ((ae_restrict_mem (hD n)).mono fun x hx ↦ (hg n hx).symm)
  have hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖T‖ := by
    have hgb' : ∀ᵐ x ∂μ.restrict (⋃ n, D n), ‖g x‖ ≤ ‖T‖ := by
      refine (ae_restrict_iUnion_iff D _).2 fun n ↦ ?_
      filter_upwards [hfT n, ae_restrict_mem (hD n)] with x hx hxD
      rw [hg n hxD]
      exact hx.trans ((T.opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (LinearIsometry.norm_toContinuousLinearMap_le _)))
    rwa [hDcover, Measure.restrict_univ] at hgb'
  refine ⟨g, hgm, hgb, fun φ ↦ ?_⟩
  -- Both sides are sums over the pieces `D n`.
  have hint : Integrable (fun x ↦ φ x • g x) μ :=
    (L1.integrable_coeFn φ).smul_of_top_left (memLp_top_of_bound hgm ‖T‖ hgb)
  have hsumI := hasSum_integral_iUnion hD (disjoint_disjointed _) hint.integrableOn
  rw [hDcover, Measure.restrict_univ] at hsumI
  have hsumT := ((Lp.memLp φ).hasSum_toLp_indicator ENNReal.one_ne_top
    (fun n ↦ (hD n).nullMeasurableSet) (disjoint_disjointed _)
    (.of_forall fun x ↦ by simp [hDcover])).mapL T
  rw [Lp.toLp_coeFn] at hsumT
  refine hsumT.unique (hsumI.congr_fun fun n ↦ ?_)
  -- The cut-off `𝟙_{D n} φ` is the extension by zero of the restriction of `φ` to `D n`.
  rw [← castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM 𝕜 (hD n).nullMeasurableSet φ]
  refine (hTf n _).trans (integral_congr_ae ?_)
  filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 (D n) φ, ae_restrict_mem (hD n)] with x hx hxD
  rw [hx, hg n hxD]

/-- A density representing the integration operator `m.integralL1CLM` of a vector measure `m` with
`|m| ≤ C μ` computes `m` on every measurable set of finite measure: `m t = ∫_t g dμ`. -/
private theorem apply_eq_setIntegral_of_integralL1CLM_eq {m : VectorMeasure S X} {C : ℝ≥0}
    (hm : m.variation ≤ C • μ) {g : S → X}
    (hg : ∀ φ : Lp 𝕜 1 μ, m.integralL1CLM 𝕜 hm φ = ∫ x, φ x • g x ∂μ) {t : Set S}
    (ht : MeasurableSet t) (hμt : μ t ≠ ∞) :
    m t = ∫ x in t, g x ∂μ := by
  rw [← integral_indicatorConstLp_one_smul (𝕜 := 𝕜) (p := 1) ht hμt, ← hg,
    VectorMeasure.integralL1CLM_indicatorConstLp, one_smul]

/-- A vector measure `m` of finite variation with `|m| ≪ μ` has a density with respect to a
σ-finite measure `μ` if every bounded operator on scalar `L¹(μ)` is represented by an essentially
bounded density. -/
private theorem hasRNPWith_of_forall_exists_apply_eq_integral_smul [SigmaFinite μ]
    (h : ∀ T : Lp 𝕜 1 μ →L[𝕜] X, ∃ g : S → X, MemLp g ∞ μ ∧
      ∀ φ : Lp 𝕜 1 μ, T φ = ∫ x, φ x • g x ∂μ) :
    HasRNPWith X μ := by
  rw [hasRNPWith_def]
  intro m _ hac
  -- Exhaust the space by sets `U n` of finite measure on which `|m| ≤ n • μ`.
  obtain ⟨U, -, hU, hcover, hμU, -, hle⟩ :=
    Measure.exists_monotone_restrict_le_smul_restrict (μ := μ) (ν := m.variation) hac
  have hb (n : ℕ) : (m.restrict (U n)).variation ≤ (n : ℝ≥0) • μ := by
    rw [VectorMeasure.variation_restrict (hU n)]
    refine (hle n).trans ?_
    rw [← ENNReal.coe_natCast, ← ENNReal.smul_def]
    gcongr
    exact Measure.restrict_le_self
  -- The restriction of `m` to `U n` integrates `L¹(μ)`; a representing density is a density of it.
  choose g hg hTg using fun n ↦ h ((m.restrict (U n)).integralL1CLM 𝕜 (hb n))
  refine VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict (f := g) hU hcover fun n ↦ ?_
  have : IsFiniteMeasure (μ.restrict (U n)) := isFiniteMeasure_restrict.2 (hμU n).ne
  have hgi : IntegrableOn (g n) (U n) μ := ((hg n).restrict (U n)).integrable le_top
  ext t ht
  have htU : MeasurableSet (t ∩ U n) := ht.inter (hU n)
  calc m.restrict (U n) t = m.restrict (U n) (t ∩ U n) := by
        rw [VectorMeasure.restrict_apply _ (hU n) ht, VectorMeasure.restrict_apply _ (hU n) htU,
          inter_assoc, inter_self]
    _ = ∫ x in t ∩ U n, g n x ∂μ := apply_eq_setIntegral_of_integralL1CLM_eq (hb n) (hTg n) htU
        (measure_inter_ne_top_of_right_ne_top (hμU n).ne)
    _ = (μ.restrict (U n)).withDensityᵥ (g n) t := by
        rw [withDensityᵥ_apply hgi ht, Measure.restrict_restrict ht]

variable (𝕜) in
/-- **Representable operators and the Radon–Nikodým property.** For a σ-finite measure `μ`, a
Banach space `X` has the Radon–Nikodým property with respect to `μ` if and only if every bounded
operator `T : L¹(μ) → X` on scalar `L¹` is represented by an essentially bounded density `g`,
`T φ = ∫ φ • g dμ` for every `φ ∈ L¹(μ)`. -/
theorem hasRNPWith_iff_forall_exists_apply_eq_integral_smul [SigmaFinite μ] :
    HasRNPWith X μ ↔ ∀ T : Lp 𝕜 1 μ →L[𝕜] X, ∃ g : S → X, MemLp g ∞ μ ∧
      ∀ φ : Lp 𝕜 1 μ, T φ = ∫ x, φ x • g x ∂μ := by
  refine ⟨fun h T ↦ ?_, hasRNPWith_of_forall_exists_apply_eq_integral_smul⟩
  obtain ⟨g, hgm, hgb, hT⟩ := h.exists_apply_eq_integral_smul T
  exact ⟨g, memLp_top_of_bound hgm ‖T‖ hgb, hT⟩

variable (𝕜) in
/-- **Representable operators and the Radon–Nikodým property.** For a σ-finite measure `μ`, the
map `g ↦ T_g`, `T_g φ = ∫ φ • g dμ`, from `L∞(μ; X)` to the bounded operators on scalar `L¹(μ)`
is onto if and only if `X` has the Radon–Nikodým property with respect to `μ`. -/
theorem representableOperatorMap_surjective_iff [SigmaFinite μ] :
    Function.Surjective (representableOperatorMap 𝕜 (X := X) (μ := μ)) ↔ HasRNPWith X μ := by
  rw [hasRNPWith_iff_forall_exists_apply_eq_integral_smul 𝕜]
  refine ⟨fun h T ↦ ?_, fun h T ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := h T
    exact ⟨g, Lp.memLp g, representableOperatorMap_apply g⟩
  · obtain ⟨g, hg, hT⟩ := h T
    refine ⟨hg.toLp g, ContinuousLinearMap.ext fun φ ↦ ?_⟩
    rw [representableOperatorMap_apply, hT]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with s hs
    rw [hs]

variable (𝕜) in
/-- **Operators on `L¹` under the Radon–Nikodým property.** If `X` has the Radon–Nikodým property
with respect to a σ-finite measure `μ`, then `g ↦ T_g`, `T_g φ = ∫ φ • g dμ`, is a linear
isometric equivalence between `L∞(μ; X)` and the bounded operators on scalar `L¹(μ)`. Its inverse
sends an operator to its essentially unique representing density
(`TauCeti.apply_eq_integral_smul_representableOperatorEquivOfHasRNPWith_symm`). -/
noncomputable def representableOperatorEquivOfHasRNPWith [SigmaFinite μ] (h : HasRNPWith X μ) :
    Lp X ∞ μ ≃ₗᵢ[𝕜] (Lp 𝕜 1 μ →L[𝕜] X) :=
  LinearIsometryEquiv.ofSurjective
    ⟨(representableOperatorMap 𝕜).toLinearMap, norm_representableOperatorMap fun _ hu hu0 ↦
      let ⟨v, hv, hvu, hv0, hvt⟩ := μ.exists_subset_measure_lt_top hu (pos_iff_ne_zero.2 hu0)
      ⟨v, hvu, hv, hv0.ne', hvt⟩⟩
    ((representableOperatorMap_surjective_iff 𝕜).2 h)

@[simp]
theorem representableOperatorEquivOfHasRNPWith_apply [SigmaFinite μ] (h : HasRNPWith X μ)
    (g : Lp X ∞ μ) :
    representableOperatorEquivOfHasRNPWith 𝕜 h g = representableOperatorMap 𝕜 g :=
  (rfl)

/-- Under the Radon–Nikodým property with respect to a σ-finite measure, the inverse of
`TauCeti.representableOperatorEquivOfHasRNPWith` sends an operator `T` on scalar `L¹(μ)` to a
density representing it: `T φ = ∫ φ • g dμ` with
`g = (representableOperatorEquivOfHasRNPWith 𝕜 h).symm T`. -/
theorem apply_eq_integral_smul_representableOperatorEquivOfHasRNPWith_symm [SigmaFinite μ]
    (h : HasRNPWith X μ) (T : Lp 𝕜 1 μ →L[𝕜] X) (φ : Lp 𝕜 1 μ) :
    T φ = ∫ s, φ s • (representableOperatorEquivOfHasRNPWith 𝕜 h).symm T s ∂μ := by
  rw [← representableOperatorMap_apply, ← representableOperatorEquivOfHasRNPWith_apply h,
    LinearIsometryEquiv.apply_symm_apply]

end TauCeti
