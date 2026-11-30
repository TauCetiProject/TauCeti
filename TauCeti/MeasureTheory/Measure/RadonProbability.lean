/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Radon probabilities on compact Hausdorff spaces

A Radon probability on a topological space `X` with its Borel σ-algebra is a probability measure
that is regular (`MeasureTheory.Measure.Regular`: finite on compact sets, outer regular, and inner
regular by compact sets on open sets). `TauCeti.RadonProbability X` carries the topology induced
from Mathlib's `ProbabilityMeasure X`, the weak topology of integration against bounded continuous
functions.

On a compact Hausdorff space, Mathlib's Riesz–Markov–Kakutani theorem
(`RealRMK.integral_rieszMeasure`, `Measure.ext_of_integral_eq_on_compactlySupported`) identifies
the Radon probabilities with the linear functionals `L` on `C(X, ℝ)` that are nonnegative on
nonnegative functions and satisfy `L 1 = 1` (`RadonProbability.equivFunctional`). Convergence is
convergence of the integrals of every continuous function
(`RadonProbability.tendsto_iff_forall_integral_tendsto`), so integration against continuous
functions embeds `RadonProbability X` into the product `C(X, ℝ) → ℝ`. Its image is the set of
normalized positive linear functionals, a closed subset of the compact product of the intervals
`[-‖h‖, ‖h‖]`; hence `RadonProbability X` is compact (weak-* compactness, by Tychonoff's
theorem).

Pushforward along a continuous map `f : X → Y` of compact Hausdorff spaces is defined through the
functional `h ↦ ∫ h ∘ f dμ` and is continuous (`RadonProbability.continuous_map`). Dirac masses
are Radon, and `x ↦ δ_x` is continuous (`RadonProbability.continuous_dirac`) with
`f_* δ_x = δ_(f x)`. On a compact metrizable space every Borel probability is Radon
(`RadonProbability.homeomorphProbabilityMeasure`). Invariance under a continuous map is a closed
condition, so the invariant Radon probabilities of any continuous monoid action form a compact
set (`RadonProbability.isCompact_setOf_forall_map_smul_eq`).

## Main definitions

* `TauCeti.RadonProbability X`: the regular Borel probability measures on `X`.
* `TauCeti.RadonProbability.ofFunctional`: the Radon probability of a normalized positive linear
  functional on `C(X, ℝ)`.
* `TauCeti.RadonProbability.equivFunctional`: Radon probabilities are the normalized positive
  linear functionals on `C(X, ℝ)`.
* `TauCeti.RadonProbability.map`, `TauCeti.RadonProbability.dirac`: pushforward and Dirac
  masses.

## Main results

* `TauCeti.RadonProbability.ext_of_integral`: Radon probabilities with the same integrals of
  continuous functions are equal.
* `TauCeti.RadonProbability.tendsto_iff_forall_integral_tendsto`: the topology is the weak-*
  topology.
* `TauCeti.RadonProbability.instCompactSpace`: compactness.
* `TauCeti.RadonProbability.continuous_map`, `TauCeti.RadonProbability.continuous_dirac`,
  `TauCeti.RadonProbability.map_dirac`.
* `TauCeti.RadonProbability.homeomorphProbabilityMeasure`: on a compact metrizable space the
  Radon probabilities are all Borel probabilities.
* `TauCeti.RadonProbability.isCompact_setOf_forall_map_smul_eq`: the invariant Radon
  probabilities of a continuous monoid action form a compact set.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace TauCeti

variable (X : Type*) [TopologicalSpace X] [MeasurableSpace X]

/-- The Radon probabilities on `X`: the probability measures that are regular. They carry the
topology induced from `ProbabilityMeasure X`. -/
structure RadonProbability where
  /-- The underlying probability measure of a Radon probability. -/
  toProbabilityMeasure : ProbabilityMeasure X
  regular : (toProbabilityMeasure : Measure X).Regular

namespace RadonProbability

variable {X}

/-- The underlying measure of a Radon probability. -/
def toMeasure (μ : RadonProbability X) : Measure X :=
  (μ.toProbabilityMeasure : Measure X)

/-- The underlying measure is the measure of the underlying probability measure. -/
theorem toMeasure_def (μ : RadonProbability X) :
    μ.toMeasure = (μ.toProbabilityMeasure : Measure X) :=
  (rfl)

instance instIsProbabilityMeasure (μ : RadonProbability X) : IsProbabilityMeasure μ.toMeasure :=
  μ.toProbabilityMeasure.prop

instance instRegular (μ : RadonProbability X) : μ.toMeasure.Regular :=
  μ.regular

/-- The Radon probability of a regular probability measure. -/
def mk' (μ : Measure X) [IsProbabilityMeasure μ] [hμ : μ.Regular] : RadonProbability X :=
  ⟨⟨μ, inferInstance⟩, hμ⟩

/-- The Radon probability of a regular probability measure has that measure. -/
@[simp]
theorem toMeasure_mk' (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] :
    (mk' μ).toMeasure = μ :=
  (rfl)

/-- A Radon probability is determined by its underlying measure. -/
theorem toMeasure_injective : Function.Injective (toMeasure : RadonProbability X → Measure X) := by
  rintro ⟨⟨μ, hμ⟩, -⟩ ⟨⟨ν, hν⟩, -⟩ (h : μ = ν)
  subst h
  rfl

/-- Radon probabilities with the same underlying measure are equal. -/
@[ext]
theorem ext {μ ν : RadonProbability X} (h : μ.toMeasure = ν.toMeasure) : μ = ν :=
  toMeasure_injective h

section Topology

variable [OpensMeasurableSpace X]

instance instTopologicalSpace : TopologicalSpace (RadonProbability X) :=
  TopologicalSpace.induced toProbabilityMeasure inferInstance

/-- The topology of `RadonProbability X` is induced from `ProbabilityMeasure X`. -/
theorem isEmbedding_toProbabilityMeasure :
    IsEmbedding (toProbabilityMeasure : RadonProbability X → ProbabilityMeasure X) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ toMeasure_injective (by rw [toMeasure_def, toMeasure_def, h])⟩

/-- Forgetting regularity is continuous. -/
theorem continuous_toProbabilityMeasure :
    Continuous (toProbabilityMeasure : RadonProbability X → ProbabilityMeasure X) :=
  isEmbedding_toProbabilityMeasure.continuous

end Topology

/-- Dirac masses on a `T1` space are regular: an open set containing the point contains the
compact singleton, and a set missing the point lies in the open complement of the singleton. -/
theorem regular_dirac [OpensMeasurableSpace X] [T1Space X] (x : X) :
    (Measure.dirac x).Regular where
  outerRegular A hA r hr := by
    by_cases hx : x ∈ A
    · exact ⟨univ, subset_univ _, isOpen_univ, by simpa [Measure.dirac_apply' x hA, hx] using hr⟩
    · refine ⟨{x}ᶜ, fun y hy hyx ↦ hx (hyx ▸ hy), isOpen_compl_singleton, ?_⟩
      simpa [Measure.dirac_apply' x hA, hx, Measure.dirac_apply' x
        (measurableSet_singleton x).compl] using hr
  innerRegular U hU r hr := by
    have hx : x ∈ U := by
      by_contra hx
      simp [Measure.dirac_apply' x hU.measurableSet, hx] at hr
    exact ⟨{x}, singleton_subset_iff.2 hx, isCompact_singleton,
      by simpa [Measure.dirac_apply' x hU.measurableSet, hx] using hr⟩

/-- The Dirac mass at a point, as a Radon probability. -/
def dirac [OpensMeasurableSpace X] [T1Space X] (x : X) : RadonProbability X :=
  haveI : (Measure.dirac x).Regular := regular_dirac x
  mk' (Measure.dirac x)

/-- The underlying measure of the Radon Dirac mass is Mathlib's Dirac measure. -/
@[simp]
theorem toMeasure_dirac [OpensMeasurableSpace X] [T1Space X] (x : X) :
    (dirac x).toMeasure = Measure.dirac x :=
  (rfl)

/-- Integrating against a Dirac mass evaluates at the point. -/
theorem integral_dirac [OpensMeasurableSpace X] [T1Space X] (x : X) (h : C(X, ℝ)) :
    ∫ y, h y ∂(dirac x).toMeasure = h x := by
  simp

section Compact

variable [BorelSpace X] [CompactSpace X]

/-- Continuous functions on a compact space are integrable against a Radon probability. -/
theorem integrable_continuousMap (μ : RadonProbability X) (h : C(X, ℝ)) :
    Integrable h μ.toMeasure :=
  (BoundedContinuousFunction.mkOfCompact h).integrable _

/-- Integration against a Radon probability, as a linear functional on `C(X, ℝ)`. -/
def integralLinearMap (μ : RadonProbability X) : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun h := ∫ x, h x ∂μ.toMeasure
  map_add' h₁ h₂ := integral_add (μ.integrable_continuousMap h₁) (μ.integrable_continuousMap h₂)
  map_smul' c h := integral_smul c h

/-- The integral functional evaluates a continuous function to its integral. -/
@[simp]
theorem integralLinearMap_apply (μ : RadonProbability X) (h : C(X, ℝ)) :
    μ.integralLinearMap h = ∫ x, h x ∂μ.toMeasure :=
  (rfl)

/-- The integral functional takes the value `1` at `1`. -/
theorem integralLinearMap_one (μ : RadonProbability X) : μ.integralLinearMap 1 = 1 := by
  simp

/-- The integral functional is nonnegative on nonnegative functions. -/
theorem integralLinearMap_nonneg (μ : RadonProbability X) {h : C(X, ℝ)} (hh : 0 ≤ h) :
    0 ≤ μ.integralLinearMap h :=
  integral_nonneg fun x ↦ hh x

/-- **Weak-* convergence.** Radon probabilities on a compact Hausdorff space converge exactly when
the integrals of every continuous function converge. -/
theorem tendsto_iff_forall_integral_tendsto {γ : Type*} {F : Filter γ}
    {μs : γ → RadonProbability X} {μ : RadonProbability X} :
    Tendsto μs F (𝓝 μ) ↔ ∀ h : C(X, ℝ),
      Tendsto (fun i ↦ ∫ x, h x ∂(μs i).toMeasure) F (𝓝 (∫ x, h x ∂μ.toMeasure)) := by
  rw [isEmbedding_toProbabilityMeasure.tendsto_nhds_iff,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine ⟨fun H h ↦ H (BoundedContinuousFunction.mkOfCompact h), fun H f ↦ ?_⟩
  exact H f.toContinuousMap

/-- Integration against continuous functions, as a map into the product `C(X, ℝ) → ℝ`. -/
def integralPi (μ : RadonProbability X) : C(X, ℝ) → ℝ :=
  fun h ↦ ∫ x, h x ∂μ.toMeasure

/-- The topology of `RadonProbability X` is induced by integration against continuous functions. -/
theorem isInducing_integralPi : IsInducing (integralPi : RadonProbability X → C(X, ℝ) → ℝ) := by
  refine isInducing_iff_nhds.2 fun μ ↦ ?_
  -- Both neighbourhood filters are characterized by the same convergent filters.
  have key (G : Filter (RadonProbability X)) :
      G ≤ 𝓝 μ ↔ G ≤ comap integralPi (𝓝 (integralPi μ)) := by
    rw [← Filter.tendsto_iff_comap, tendsto_pi_nhds, ← tendsto_id',
      tendsto_iff_forall_integral_tendsto]
    rfl
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

variable [T2Space X]

/-- **Uniqueness.** Two Radon probabilities on a compact Hausdorff space with the same integrals
of continuous functions are equal. -/
theorem ext_of_integral {μ ν : RadonProbability X}
    (h : ∀ f : C(X, ℝ), ∫ x, f x ∂μ.toMeasure = ∫ x, f x ∂ν.toMeasure) : μ = ν :=
  ext (Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ h f.toContinuousMap)

/-- A Radon probability is determined by its integral functional. -/
theorem integralLinearMap_injective :
    Function.Injective (integralLinearMap : RadonProbability X → C(X, ℝ) →ₗ[ℝ] ℝ) :=
  fun _ _ h ↦ ext_of_integral fun f ↦ LinearMap.congr_fun h f

/-- The Radon probability of a linear functional `L` on `C(X, ℝ)` with `L 1 = 1` that is
nonnegative on nonnegative functions (Riesz–Markov–Kakutani). -/
def ofFunctional (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hL1 : L 1 = 1) (hL : ∀ h, 0 ≤ h → 0 ≤ L h) :
    RadonProbability X :=
  have hex := LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by rw [hL1]; exact one_pos)
    hL
  haveI := hex.choose_spec.1
  haveI := hex.choose_spec.2.1
  mk' hex.choose

/-- **Riesz–Markov–Kakutani.** The Radon probability of a normalized positive functional `L`
integrates every continuous function to its value under `L`. -/
@[simp]
theorem integral_ofFunctional (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hL1 : L 1 = 1)
    (hL : ∀ h, 0 ≤ h → 0 ≤ L h) (h : C(X, ℝ)) :
    ∫ x, h x ∂(ofFunctional L hL1 hL).toMeasure = L h := by
  have hex := LinearMap.exists_isProbabilityMeasure_integral_eq_div L
    (by rw [hL1]; exact one_pos) hL
  simpa [ofFunctional, hL1] using hex.choose_spec.2.2 h

/-- The integral functional of `ofFunctional L` is `L`. -/
@[simp]
theorem integralLinearMap_ofFunctional (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hL1 : L 1 = 1)
    (hL : ∀ h, 0 ≤ h → 0 ≤ L h) : (ofFunctional L hL1 hL).integralLinearMap = L :=
  LinearMap.ext fun h ↦ integral_ofFunctional L hL1 hL h

/-- Every Radon probability is the Radon probability of its integral functional. -/
@[simp]
theorem ofFunctional_integralLinearMap (μ : RadonProbability X) :
    ofFunctional μ.integralLinearMap μ.integralLinearMap_one
      (fun _ hh ↦ μ.integralLinearMap_nonneg hh) = μ :=
  integralLinearMap_injective (integralLinearMap_ofFunctional _ _ _)

/-- **Riesz–Markov–Kakutani.** On a compact Hausdorff space the Radon probabilities are the
linear functionals on `C(X, ℝ)` that are nonnegative on nonnegative functions and take the value
`1` at `1`. -/
def equivFunctional :
    RadonProbability X ≃ {L : C(X, ℝ) →ₗ[ℝ] ℝ // L 1 = 1 ∧ ∀ h, 0 ≤ h → 0 ≤ L h} where
  toFun μ := ⟨μ.integralLinearMap, μ.integralLinearMap_one,
    fun _ hh ↦ μ.integralLinearMap_nonneg hh⟩
  invFun L := ofFunctional L.val L.property.1 L.property.2
  left_inv μ := ofFunctional_integralLinearMap μ
  right_inv _ := Subtype.ext (integralLinearMap_ofFunctional _ _ _)

/-- The functional of a Radon probability is its integral functional. -/
@[simp]
theorem equivFunctional_apply_coe (μ : RadonProbability X) :
    (equivFunctional μ : C(X, ℝ) →ₗ[ℝ] ℝ) = μ.integralLinearMap :=
  (rfl)

/-- The integrals of a Radon probability lie in the set of normalized positive linear
functionals, and every such functional is attained. -/
theorem range_integralPi : range (integralPi : RadonProbability X → C(X, ℝ) → ℝ) =
    {φ | φ 1 = 1 ∧ (∀ h, 0 ≤ h → 0 ≤ φ h) ∧ (∀ h₁ h₂, φ (h₁ + h₂) = φ h₁ + φ h₂) ∧
      ∀ (c : ℝ) h, φ (c • h) = c * φ h} := by
  ext φ
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨μ.integralLinearMap_one, fun _ hh ↦ μ.integralLinearMap_nonneg hh,
      μ.integralLinearMap.map_add, μ.integralLinearMap.map_smul⟩
  · rintro ⟨h1, hpos, hadd, hsmul⟩
    let L : C(X, ℝ) →ₗ[ℝ] ℝ := ⟨⟨φ, hadd⟩, hsmul⟩
    exact ⟨ofFunctional L h1 hpos, funext fun h ↦ integral_ofFunctional L h1 hpos h⟩

/-- The integrals of the Radon probabilities form a closed subset of `C(X, ℝ) → ℝ`. -/
theorem isClosed_range_integralPi :
    IsClosed (range (integralPi : RadonProbability X → C(X, ℝ) → ℝ)) := by
  rw [range_integralPi]
  have h1 : IsClosed {φ : C(X, ℝ) → ℝ | φ 1 = 1} :=
    isClosed_eq (continuous_apply 1) continuous_const
  have h2 : IsClosed {φ : C(X, ℝ) → ℝ | ∀ h, 0 ≤ h → 0 ≤ φ h} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_apply h)
  have h3 : IsClosed {φ : C(X, ℝ) → ℝ | ∀ h₁ h₂, φ (h₁ + h₂) = φ h₁ + φ h₂} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun h₁ ↦ isClosed_iInter fun h₂ ↦
      isClosed_eq (continuous_apply (h₁ + h₂)) ((continuous_apply h₁).add (continuous_apply h₂))
  have h4 : IsClosed {φ : C(X, ℝ) → ℝ | ∀ (c : ℝ) h, φ (c • h) = c * φ h} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun c ↦ isClosed_iInter fun h ↦
      isClosed_eq (continuous_apply (c • h)) (continuous_const.mul (continuous_apply h))
  simpa only [ofPred_and] using h1.inter (h2.inter (h3.inter h4))

omit [T2Space X] in
/-- A Radon probability integrates a continuous function `h` to a value in `[-‖h‖, ‖h‖]`. -/
theorem integralPi_mem_Icc (μ : RadonProbability X) (h : C(X, ℝ)) :
    μ.integralPi h ∈ Icc (-‖h‖) ‖h‖ := by
  have hle : ∀ x, |h x| ≤ ‖h‖ := fun x ↦ by
    simpa [Real.norm_eq_abs] using h.norm_coe_le_norm x
  refine ⟨?_, ?_⟩
  · have := μ.integralLinearMap_nonneg (h := h + ‖h‖ • 1) fun x ↦ by
      change (0 : ℝ) ≤ (h + ‖h‖ • 1 : C(X, ℝ)) x
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      linarith [neg_abs_le (h x), hle x]
    rw [map_add, map_smul, integralLinearMap_one, smul_eq_mul, mul_one] at this
    simp only [integralPi, integralLinearMap_apply] at this ⊢
    linarith
  · have := μ.integralLinearMap_nonneg (h := ‖h‖ • 1 - h) fun x ↦ by
      change (0 : ℝ) ≤ (‖h‖ • 1 - h : C(X, ℝ)) x
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one, sub_nonneg]
      exact (le_abs_self (h x)).trans (hle x)
    rw [map_sub, map_smul, integralLinearMap_one, smul_eq_mul, mul_one] at this
    simp only [integralPi, integralLinearMap_apply] at this ⊢
    linarith

/-- **Weak-* compactness.** The Radon probabilities on a compact Hausdorff space form a compact
space: integration against continuous functions embeds them as a closed subset of the compact
product of the intervals `[-‖h‖, ‖h‖]`. -/
instance instCompactSpace : CompactSpace (RadonProbability X) := by
  refine ⟨isInducing_integralPi.isCompact_iff.2 ?_⟩
  rw [image_univ]
  exact (isCompact_univ_pi fun h ↦ isCompact_Icc).of_isClosed_subset isClosed_range_integralPi
    (by rintro _ ⟨μ, rfl⟩ h -; exact μ.integralPi_mem_Icc h)

/-- Integration against continuous functions embeds `RadonProbability X` in `C(X, ℝ) → ℝ`. -/
theorem isEmbedding_integralPi :
    IsEmbedding (integralPi : RadonProbability X → C(X, ℝ) → ℝ) :=
  ⟨isInducing_integralPi, fun _ _ h ↦ integralLinearMap_injective (LinearMap.ext (congrFun h))⟩

instance instT2Space : T2Space (RadonProbability X) :=
  isEmbedding_integralPi.t2Space

/-! ### Dirac masses and pushforward -/

/-- The Dirac embedding `x ↦ δ_x` is continuous. -/
theorem continuous_dirac : Continuous (dirac : X → RadonProbability X) :=
  continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_forall_integral_tendsto.2 fun h ↦ by
    simpa only [integral_dirac] using h.continuous.tendsto x

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y]

/-- The pushforward of a Radon probability along a continuous map, defined through the
functional `h ↦ ∫ h ∘ f dμ`. -/
def map (f : C(X, Y)) (μ : RadonProbability X) : RadonProbability Y :=
  ofFunctional (μ.integralLinearMap ∘ₗ (ContinuousMap.compRightAlgHom ℝ ℝ f).toLinearMap)
    (by simp) fun h hh ↦ μ.integralLinearMap_nonneg fun x ↦ hh (f x)

omit [T2Space X] in
/-- Integrating against a pushforward integrates the composite. -/
@[simp]
theorem integral_map (f : C(X, Y)) (μ : RadonProbability X) (h : C(Y, ℝ)) :
    ∫ y, h y ∂(map f μ).toMeasure = ∫ x, h (f x) ∂μ.toMeasure := by
  simp [map]

omit [T2Space X] in
/-- Pushforward along a continuous map is continuous. -/
theorem continuous_map (f : C(X, Y)) : Continuous (map f) :=
  continuous_iff_continuousAt.2 fun μ ↦ tendsto_iff_forall_integral_tendsto.2 fun h ↦ by
    simpa only [integral_map, ContinuousMap.comp_apply, id] using
      (tendsto_iff_forall_integral_tendsto (μs := id)).1 tendsto_id (h.comp f)

/-- The pushforward of a Dirac mass: `f_* δ_x = δ_(f x)`. -/
@[simp]
theorem map_dirac (f : C(X, Y)) (x : X) : map f (dirac x) = dirac (f x) :=
  ext_of_integral fun h ↦ by simp

/-! ### Compact metrizable spaces -/

/-- On a compact metrizable space every Borel probability measure is Radon. -/
def homeomorphProbabilityMeasure [TopologicalSpace.PseudoMetrizableSpace X] :
    RadonProbability X ≃ₜ ProbabilityMeasure X where
  toFun := toProbabilityMeasure
  invFun ν := mk' (ν : Measure X)
  left_inv _ := ext rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toProbabilityMeasure
  continuous_invFun := isEmbedding_toProbabilityMeasure.continuous_iff.2 continuous_id

/-! ### Invariant Radon probabilities -/

/-- Invariance under a continuous map is a closed condition. -/
theorem isClosed_setOf_map_eq (f : C(X, X)) : IsClosed {μ : RadonProbability X | map f μ = μ} :=
  isClosed_eq (continuous_map f) continuous_id

/-- **Invariant Radon probabilities of an action.** For an action of `M` on a compact Hausdorff
space by continuous maps, the Radon probabilities invariant under every `m • ·` form a compact
set. -/
theorem isCompact_setOf_forall_map_smul_eq (M : Type*) [SMul M X] [ContinuousConstSMul M X] :
    IsCompact {μ : RadonProbability X |
      ∀ m : M, map ⟨(m • ·), continuous_const_smul m⟩ μ = μ} := by
  simp only [ofPred_forall]
  exact (isClosed_iInter fun m ↦ isClosed_setOf_map_eq _).isCompact

end Compact

end RadonProbability

end TauCeti
