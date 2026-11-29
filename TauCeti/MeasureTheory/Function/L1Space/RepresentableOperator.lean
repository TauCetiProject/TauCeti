/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Metric

/-!
# Operators on scalar `L¹` represented by essentially bounded densities

An essentially bounded density `g ∈ L∞(μ; X)` defines the bounded operator
`T_g : L¹(μ) → X`, `T_g φ = ∫ φ • g dμ`, on scalar `L¹`. This is Mathlib's integral pairing
`ContinuousLinearMap.lpPairing` of the scalar multiplication `(c, x) ↦ c • x`, so the map
`g ↦ T_g` is a contraction `L∞(μ; X) → 𝓛(L¹(μ), X)`. On an indicator, `T_g 𝟙_A = ∫_A g`.

The map is isometric whenever the measure is semifinite, and for an arbitrary measure on the
support-restricted space `L∞_σ(μ; X)` (`TauCeti.linftySigma`). The lower bound tests `T_g` on
indicators of sets of finite positive measure on which `g` is nearly constant; these exist
because a strongly measurable representative of `g` has separable range
(`MeasureTheory.StronglyMeasurable.exists_subset_measure_ne_zero_forall_dist_le`). Hence the
density representing an operator is unique as a class. Without semifiniteness the map need not be
injective: on a single point of infinite measure, scalar `L¹` is zero while `L∞` is not.

## Main declarations

* `TauCeti.representableOperatorMap`: the contraction `g ↦ T_g`.
* `TauCeti.representableOperatorMap_apply`: `T_g φ = ∫ φ • g dμ`.
* `TauCeti.representableOperatorMap_indicatorConstLp`: `T_g (c 𝟙_A) = c • ∫_A g`.
* `ContinuousLinearMap.representableOperatorMap_compLp`: a bounded operator `L` on the target
  satisfies `T_{L ∘ g} = L ∘ T_g`.
* `TauCeti.norm_representableOperatorMap`: `‖T_g‖ = ‖g‖_∞` for a semifinite measure, and
  `TauCeti.representableOperatorMap_injective`.
* `TauCeti.norm_representableOperatorMap_of_mem_linftySigma`: `‖T_g‖ = ‖g‖_∞` for `g ∈ L∞_σ`
  and an arbitrary measure, and `TauCeti.representableOperatorMap_injOn_linftySigma`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Definition 1.3.15 and Theorem 1.3.16.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Chapter III, §1.
-/

public section

open MeasureTheory Set
open scoped ENNReal

variable {S 𝕜 X Y : Type*} [MeasurableSpace S] {μ : Measure S} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [SMulCommClass ℝ 𝕜 X]
  [CompleteSpace X]

namespace TauCeti

variable (𝕜) in
/-- The operator on scalar `L¹(μ)` represented by an essentially bounded density
`g ∈ L∞(μ; X)` sends `φ` to `∫ φ • g dμ`. As a map of `g` it is the integral pairing
`ContinuousLinearMap.lpPairing` of the scalar multiplication `(c, x) ↦ c • x`. -/
noncomputable def representableOperatorMap : Lp X ∞ μ →L[𝕜] Lp 𝕜 1 μ →L[𝕜] X :=
  (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).flip.lpPairing μ ∞ 1

/-- The operator represented by `g` sends `φ` to `∫ φ • g dμ`. -/
theorem representableOperatorMap_apply (g : Lp X ∞ μ) (φ : Lp 𝕜 1 μ) :
    representableOperatorMap 𝕜 g φ = ∫ s, φ s • g s ∂μ := by
  simp [representableOperatorMap, ContinuousLinearMap.lpPairing_eq_integral]

/-- The operator represented by `g` sends the indicator `c 𝟙_A` to `c • ∫_A g`. -/
@[simp]
theorem representableOperatorMap_indicatorConstLp (g : Lp X ∞ μ) {A : Set S}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (c : 𝕜) :
    representableOperatorMap 𝕜 g (indicatorConstLp 1 hA hμA c) = c • ∫ s in A, g s ∂μ := by
  rw [representableOperatorMap_apply, ← integral_smul, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hμA) (c := c)] with s hs
  by_cases hsA : s ∈ A <;> simp [hs, hsA]

/-- The operator represented by `g` has norm at most `‖g‖_∞`. -/
theorem norm_representableOperatorMap_le (g : Lp X ∞ μ) :
    ‖representableOperatorMap 𝕜 g‖ ≤ ‖g‖ := by
  have hB : ‖(ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun φ ↦ ?_
  refine (ContinuousLinearMap.norm_lpPairing_apply_apply_le _ g φ).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hB

/-- If `g` lies within `r` of a fixed vector `x` almost everywhere on a set of finite positive
measure, then `‖x‖ - r ≤ ‖T_g‖`. -/
private theorem norm_sub_le_norm_representableOperatorMap (g : Lp X ∞ μ) {A : Set S}
    (hA : MeasurableSet A) (hA0 : μ A ≠ 0) (hμA : μ A ≠ ∞) {x : X} {r : ℝ}
    (hgx : ∀ᵐ s ∂μ.restrict A, ‖g s - x‖ ≤ r) :
    ‖x‖ - r ≤ ‖representableOperatorMap 𝕜 g‖ := by
  set T := representableOperatorMap 𝕜 g
  have hpos : 0 < μ.real A := ENNReal.toReal_pos hA0 hμA
  have hT : ‖∫ s in A, g s ∂μ‖ ≤ ‖T‖ * μ.real A := by
    have h := T.le_opNorm (indicatorConstLp 1 hA hμA (1 : 𝕜))
    rwa [representableOperatorMap_indicatorConstLp, one_smul,
      norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, norm_one, one_mul,
      ENNReal.toReal_one, div_one, Real.rpow_one] at h
  have hr : ‖∫ s in A, (g s - x) ∂μ‖ ≤ r * μ.real A :=
    norm_setIntegral_le_of_norm_le_const_ae hμA.lt_top hgx
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA
  have hgA : IntegrableOn g A μ := ((Lp.memLp g).restrict A).integrable le_top
  have hsplit : μ.real A • x = ∫ s in A, g s ∂μ - ∫ s in A, (g s - x) ∂μ := by
    rw [integral_sub hgA (integrable_const x), setIntegral_const, sub_sub_cancel]
  have hx : μ.real A * ‖x‖ ≤ (‖T‖ + r) * μ.real A := by
    calc μ.real A * ‖x‖ = ‖μ.real A • x‖ := by rw [norm_smul, Real.norm_of_nonneg hpos.le]
      _ ≤ ‖∫ s in A, g s ∂μ‖ + ‖∫ s in A, (g s - x) ∂μ‖ := by
        rw [hsplit]
        exact norm_sub_le _ _
      _ ≤ (‖T‖ + r) * μ.real A := by linarith
  nlinarith

/-- The operator represented by `g` has norm `‖T_g‖ = ‖g‖_∞` if `g` vanishes almost everywhere
off a measurable set `t` on which `μ` is semifinite: every measurable subset of `t` of positive
measure contains a measurable subset of finite positive measure. -/
theorem norm_representableOperatorMap_of_ae_notMem_eq_zero (g : Lp X ∞ μ) {t : Set S}
    (ht : MeasurableSet t) (hgt : ∀ᵐ s ∂μ, s ∉ t → g s = 0)
    (hμ : ∀ u ⊆ t, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞) :
    ‖representableOperatorMap 𝕜 g‖ = ‖g‖ := by
  set a := ‖representableOperatorMap 𝕜 g‖
  refine le_antisymm (norm_representableOperatorMap_le g) (not_lt.1 fun ha ↦ ?_)
  -- Choose a threshold `a < b < ‖g‖_∞` and a strongly measurable representative `g'`.
  set b := (a + ‖g‖) / 2
  have hab : a < b := by simp only [b]; linarith
  have hbg : b < ‖g‖ := by simp only [b]; linarith
  have hg' := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hgg' := (Lp.aestronglyMeasurable g).ae_eq_mk
  set g' := (Lp.aestronglyMeasurable g).mk g
  set B := t ∩ {s | b < ‖g' s‖}
  have hB : MeasurableSet B := ht.inter (measurableSet_lt measurable_const hg'.norm.measurable)
  -- The set where `‖g'‖` exceeds `b` is not null, since otherwise `‖g‖_∞ ≤ b`.
  have hB0 : μ B ≠ 0 := by
    intro hB0
    refine hbg.not_ge (Lp.norm_le_of_ae_bound_top (hab.trans_le' (norm_nonneg _)).le ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0, hgt, hgg'] with s hsB hst hs
    by_cases hs_t : s ∈ t
    · rw [hs]
      exact not_lt.1 fun h ↦ hsB ⟨hs_t, h⟩
    · rw [hst hs_t, norm_zero]
      exact (hab.trans_le' (norm_nonneg _)).le
  -- On a subset of finite positive measure, `g'` stays within `b - a` of a value of norm `> b`.
  obtain ⟨A, hAB, hA, hA0, s₀, hs₀, hdist⟩ :=
    hg'.exists_subset_measure_ne_zero_forall_dist_le hB hB0 (sub_pos.2 hab)
  obtain ⟨v, hvA, hv, hv0, hvt⟩ := hμ A (hAB.trans inter_subset_left) hA hA0
  have hgv : ∀ᵐ s ∂μ.restrict v, ‖g s - g' s₀‖ ≤ b - a := by
    filter_upwards [ae_restrict_mem hv, ae_restrict_of_ae hgg'] with s hs hgs
    rw [hgs, ← dist_eq_norm]
    exact hdist s (hvA hs)
  have h := norm_sub_le_norm_representableOperatorMap (𝕜 := 𝕜) g hv hv0 hvt.ne hgv
  have hs₀b : b < ‖g' s₀‖ := (hAB hs₀).2
  linarith

/-- **Representing densities are isometric for a semifinite measure**: `‖T_g‖ = ‖g‖_∞` when
every measurable set of positive measure contains a measurable subset of finite positive
measure. -/
theorem norm_representableOperatorMap
    (hμ : ∀ u, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞)
    (g : Lp X ∞ μ) : ‖representableOperatorMap 𝕜 g‖ = ‖g‖ :=
  norm_representableOperatorMap_of_ae_notMem_eq_zero g MeasurableSet.univ
    (Filter.Eventually.of_forall fun _ hs ↦ (hs (mem_univ _)).elim) fun u _ hu ↦ hμ u hu

/-- For a semifinite measure, the density representing an operator on `L¹` is unique. -/
theorem representableOperatorMap_injective
    (hμ : ∀ u, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞) :
    Function.Injective (representableOperatorMap 𝕜 (X := X) (μ := μ)) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg ↦ norm_eq_zero.1 ?_
  rw [← norm_representableOperatorMap (𝕜 := 𝕜) hμ g, hg, norm_zero]

/-- **Representing densities in `L∞_σ` are isometric** for an arbitrary measure: `‖T_g‖ = ‖g‖_∞`
for every `g` in the support-restricted space `L∞_σ(μ; X)`. -/
theorem norm_representableOperatorMap_of_mem_linftySigma {g : Lp X ∞ μ}
    (hg : g ∈ linftySigma 𝕜 X μ) : ‖representableOperatorMap 𝕜 g‖ = ‖g‖ := by
  obtain ⟨t, ht, hgt, hσ⟩ := (mem_linftySigma_iff.1 hg).exists_set_sigmaFinite
  refine norm_representableOperatorMap_of_ae_notMem_eq_zero g ht
    ((ae_restrict_iff' ht.compl).1 hgt) fun u hut hu hu0 ↦ ?_
  have hrestrict : ∀ w ⊆ t, MeasurableSet w → μ.restrict t w = μ w := fun w hwt hw ↦ by
    rw [Measure.restrict_apply hw, inter_eq_left.2 hwt]
  obtain ⟨v, hv, hvu, hv0, hvt⟩ := Measure.exists_subset_measure_lt_top (μ := μ.restrict t) hu
    (pos_iff_ne_zero.2 (by rwa [hrestrict u hut hu]))
  rw [hrestrict v (hvu.trans hut) hv] at hv0 hvt
  exact ⟨v, hvu, hv, hv0.ne', hvt⟩

/-- For an arbitrary measure, the density in `L∞_σ(μ; X)` representing an operator on `L¹` is
unique. -/
theorem representableOperatorMap_injOn_linftySigma :
    InjOn (representableOperatorMap 𝕜 (X := X) (μ := μ)) (linftySigma 𝕜 X μ) := by
  intro g hg h hh hgh
  rw [← sub_eq_zero, ← norm_eq_zero,
    ← norm_representableOperatorMap_of_mem_linftySigma (sub_mem hg hh), map_sub, hgh, sub_self,
    norm_zero]

end TauCeti

/-- A bounded operator `L` on the target acts on representing densities as it acts on the
represented operators: `T_{L ∘ g} = L ∘ T_g`. -/
theorem ContinuousLinearMap.representableOperatorMap_compLp [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [SMulCommClass ℝ 𝕜 Y] [CompleteSpace Y]
    (L : X →L[𝕜] Y) (g : Lp X ∞ μ) :
    TauCeti.representableOperatorMap 𝕜 (L.compLp g) =
      L ∘L TauCeti.representableOperatorMap 𝕜 g := by
  ext φ
  have hint : Integrable (fun s ↦ φ s • g s) μ := memLp_one_iff_integrable.1 <|
    (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).memLp_of_bilin 1 (Lp.memLp φ)
      (Lp.memLp g)
  -- A continuous additive map is real-linear, so it commutes with the Bochner integral.
  have hL := ((L : X →+ Y).toRealLinearMap L.continuous).integral_comp_comm hint
  simp only [AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.coe_ofClass] at hL
  rw [ContinuousLinearMap.comp_apply, TauCeti.representableOperatorMap_apply,
    TauCeti.representableOperatorMap_apply, ← hL]
  refine integral_congr_ae ?_
  filter_upwards [L.coeFn_compLp g] with s hs
  simp [hs]
