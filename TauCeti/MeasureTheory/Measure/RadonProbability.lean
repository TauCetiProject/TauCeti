/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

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
functions embeds `RadonProbability X` into the product `C(X, ℝ) → ℝ`. Every Borel probability `ν`
has a Radon regularization with the same integrals of continuous functions
(`RadonProbability.regularize`), and regularization is a continuous surjection from Mathlib's
compact space `ProbabilityMeasure X` (Prokhorov); hence `RadonProbability X` is compact (weak-*
compactness).

Pushforward along a continuous map `f : X → Y` of compact Hausdorff spaces is defined through the
functional `h ↦ ∫ h ∘ f dμ`; its measure is the pushforward measure
(`RadonProbability.toMeasure_map`), and it is continuous (`RadonProbability.continuous_map`).
Dirac masses on a `T1` space are Radon, and `x ↦ δ_x` is continuous
(`RadonProbability.continuous_dirac`) with `f_* δ_x = δ_(f x)`. On a σ-compact pseudometrizable
space every Borel probability is Radon (`RadonProbability.homeomorphProbabilityMeasure`).
Invariance under a continuous map is a closed condition, so the Radon probabilities invariant
under a family of continuous maps `m • ·` (`[SMul M X] [ContinuousConstSMul M X]`) form a compact
set (`RadonProbability.isCompact_setOf_forall_map_smul_eq`).

## Main definitions

* `MeasureTheory.Measure.integralLinearMap`: integration against a finite measure on a compact
  space, as a linear functional on `C(X, ℝ)`.
* `TauCeti.RadonProbability X`: the regular Borel probability measures on `X`.
* `TauCeti.RadonProbability.ofFunctional`: the Radon probability of a normalized positive linear
  functional on `C(X, ℝ)`.
* `TauCeti.RadonProbability.equivFunctional`: Radon probabilities are the normalized positive
  linear functionals on `C(X, ℝ)`.
* `TauCeti.RadonProbability.regularize`: the Radon probability with the same integrals of
  continuous functions as a Borel probability.
* `TauCeti.RadonProbability.map`, `TauCeti.RadonProbability.dirac`: pushforward and Dirac
  masses.

## Main results

* `TauCeti.RadonProbability.ext_of_integral_eq_on_continuousMap`: Radon probabilities with the
  same integrals of continuous functions are equal.
* `TauCeti.RadonProbability.tendsto_iff_forall_integral_tendsto`: the topology is the weak-*
  topology.
* `TauCeti.RadonProbability.instCompactSpace`: compactness.
* `TauCeti.RadonProbability.continuous_map`, `TauCeti.RadonProbability.continuous_dirac`,
  `TauCeti.RadonProbability.map_dirac`.
* `TauCeti.RadonProbability.homeomorphProbabilityMeasure`: on a σ-compact pseudometrizable
  space the Radon probabilities are all Borel probabilities.
* `TauCeti.RadonProbability.isCompact_setOf_forall_map_smul_eq`: the Radon probabilities
  invariant under a family of continuous maps `m • ·` form a compact set.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace MeasureTheory.Measure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X]

/-- Continuous functions on a compact space are integrable against a finite measure. -/
theorem integrable_continuousMap (ν : Measure X) [IsFiniteMeasure ν] (h : C(X, ℝ)) :
    Integrable h ν :=
  (BoundedContinuousFunction.mkOfCompact h).integrable _

/-- Integration against a finite measure on a compact space, as a linear functional on
`C(X, ℝ)`. -/
def integralLinearMap (ν : Measure X) [IsFiniteMeasure ν] : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun h := ∫ x, h x ∂ν
  map_add' h₁ h₂ := integral_add (ν.integrable_continuousMap h₁) (ν.integrable_continuousMap h₂)
  map_smul' c h := integral_smul c h

/-- The integral functional evaluates a continuous function to its integral. -/
@[simp]
theorem integralLinearMap_apply (ν : Measure X) [IsFiniteMeasure ν] (h : C(X, ℝ)) :
    ν.integralLinearMap h = ∫ x, h x ∂ν :=
  (rfl)

/-- The integral functional of a probability measure takes the value `1` at `1`. -/
theorem integralLinearMap_one (ν : Measure X) [IsProbabilityMeasure ν] :
    ν.integralLinearMap 1 = 1 := by
  simp

/-- The integral functional is nonnegative on nonnegative functions. -/
theorem integralLinearMap_nonneg (ν : Measure X) [IsFiniteMeasure ν] {h : C(X, ℝ)} (hh : 0 ≤ h) :
    0 ≤ ν.integralLinearMap h :=
  integral_nonneg fun x ↦ hh x

end MeasureTheory.Measure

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

/-- The measure of the underlying probability measure is the underlying measure. -/
@[simp]
theorem coe_toProbabilityMeasure (μ : RadonProbability X) :
    (μ.toProbabilityMeasure : Measure X) = μ.toMeasure :=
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
  rintro ⟨μ, hμ⟩ ⟨ν, hν⟩ h
  rw [toMeasure_def, toMeasure_def] at h
  cases ProbabilityMeasure.toMeasure_injective h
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

/-- The Dirac mass at a point, as a Radon probability. -/
def dirac [OpensMeasurableSpace X] [T1Space X] (x : X) : RadonProbability X :=
  mk' (Measure.dirac x)

/-- The underlying measure of the Radon Dirac mass is Mathlib's Dirac measure. -/
@[simp]
theorem toMeasure_dirac [OpensMeasurableSpace X] [T1Space X] (x : X) :
    (dirac x).toMeasure = Measure.dirac x :=
  (rfl)

/-- The Dirac embedding `x ↦ δ_x` is continuous. -/
theorem continuous_dirac [OpensMeasurableSpace X] [T1Space X] :
    Continuous (dirac : X → RadonProbability X) :=
  isEmbedding_toProbabilityMeasure.continuous_iff.2 continuous_diracProba

/-- On a σ-compact pseudometrizable space every Borel probability measure is Radon. -/
def homeomorphProbabilityMeasure [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [SigmaCompactSpace X] : RadonProbability X ≃ₜ ProbabilityMeasure X where
  toFun := toProbabilityMeasure
  invFun ν := mk' (ν : Measure X)
  left_inv _ := ext rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toProbabilityMeasure
  continuous_invFun := isEmbedding_toProbabilityMeasure.continuous_iff.2 continuous_id

/-- The homeomorphism forgets regularity. -/
@[simp]
theorem homeomorphProbabilityMeasure_apply [BorelSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X] (μ : RadonProbability X) :
    homeomorphProbabilityMeasure μ = μ.toProbabilityMeasure :=
  (rfl)

/-- The inverse homeomorphism has the same underlying measure. -/
@[simp]
theorem toMeasure_homeomorphProbabilityMeasure_symm_apply [BorelSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X] (ν : ProbabilityMeasure X) :
    (homeomorphProbabilityMeasure.symm ν).toMeasure = ν :=
  (rfl)

section Compact

variable [OpensMeasurableSpace X] [CompactSpace X]

/-- Integration against a Radon probability, as a linear functional on `C(X, ℝ)`: the integral
functional of its underlying measure. -/
def integralLinearMap (μ : RadonProbability X) : C(X, ℝ) →ₗ[ℝ] ℝ :=
  μ.toMeasure.integralLinearMap

/-- The integral functional evaluates a continuous function to its integral. -/
@[simp]
theorem integralLinearMap_apply (μ : RadonProbability X) (h : C(X, ℝ)) :
    μ.integralLinearMap h = ∫ x, h x ∂μ.toMeasure :=
  (rfl)

/-- The integral functional takes the value `1` at `1`. -/
theorem integralLinearMap_one (μ : RadonProbability X) : μ.integralLinearMap 1 = 1 :=
  μ.toMeasure.integralLinearMap_one

/-- The integral functional is nonnegative on nonnegative functions. -/
theorem integralLinearMap_nonneg (μ : RadonProbability X) {h : C(X, ℝ)} (hh : 0 ≤ h) :
    0 ≤ μ.integralLinearMap h :=
  μ.toMeasure.integralLinearMap_nonneg hh

/-- **Weak-* convergence.** Radon probabilities on a compact space converge exactly when the
integrals of every continuous function converge. -/
theorem tendsto_iff_forall_integral_tendsto {γ : Type*} {F : Filter γ}
    {μs : γ → RadonProbability X} {μ : RadonProbability X} :
    Tendsto μs F (𝓝 μ) ↔ ∀ h : C(X, ℝ),
      Tendsto (fun i ↦ ∫ x, h x ∂(μs i).toMeasure) F (𝓝 (∫ x, h x ∂μ.toMeasure)) := by
  rw [isEmbedding_toProbabilityMeasure.tendsto_nhds_iff,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine ⟨fun H h ↦ H (BoundedContinuousFunction.mkOfCompact h), fun H f ↦ ?_⟩
  exact H f.toContinuousMap

/-- The topology of `RadonProbability X` is induced by integration against continuous functions,
as a map into the product `C(X, ℝ) → ℝ`. -/
theorem isInducing_integralLinearMap :
    IsInducing fun μ : RadonProbability X ↦ ⇑μ.integralLinearMap := by
  refine isInducing_iff_nhds.2 fun μ ↦ ?_
  -- Both neighbourhood filters are characterized by the same convergent filters.
  have key (G : Filter (RadonProbability X)) : G ≤ 𝓝 μ ↔
      G ≤ comap (fun ν : RadonProbability X ↦ ⇑ν.integralLinearMap) (𝓝 ⇑μ.integralLinearMap) := by
    rw [← Filter.tendsto_iff_comap, tendsto_pi_nhds, ← tendsto_id',
      tendsto_iff_forall_integral_tendsto]
    simp only [integralLinearMap_apply, id]
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

variable [BorelSpace X] [T2Space X]

omit [OpensMeasurableSpace X] in
/-- **Uniqueness.** Two Radon probabilities on a compact Hausdorff space with the same integrals
of continuous functions are equal. -/
theorem ext_of_integral_eq_on_continuousMap {μ ν : RadonProbability X}
    (h : ∀ f : C(X, ℝ), ∫ x, f x ∂μ.toMeasure = ∫ x, f x ∂ν.toMeasure) : μ = ν :=
  ext (Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ h f.toContinuousMap)

/-- A Radon probability is determined by its integral functional. -/
theorem integralLinearMap_injective :
    Function.Injective (integralLinearMap : RadonProbability X → C(X, ℝ) →ₗ[ℝ] ℝ) :=
  fun _ _ h ↦ ext_of_integral_eq_on_continuousMap fun f ↦ LinearMap.congr_fun h f

omit [OpensMeasurableSpace X] in
/-- A linear functional `L` on `C(X, ℝ)` with `L 1 = 1` that is nonnegative on nonnegative
functions integrates against a regular probability measure (Riesz–Markov–Kakutani). -/
private theorem exists_of_functional (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hL1 : L 1 = 1)
    (hL : ∀ h, 0 ≤ h → 0 ≤ L h) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.Regular ∧ ∀ h : C(X, ℝ), ∫ x, h x ∂ν = L h := by
  simpa [hL1] using
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by rw [hL1]; exact one_pos) hL

/-- The Radon probability of a linear functional `L` on `C(X, ℝ)` with `L 1 = 1` that is
nonnegative on nonnegative functions (Riesz–Markov–Kakutani). -/
def ofFunctional (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hL1 : L 1 = 1) (hL : ∀ h, 0 ≤ h → 0 ≤ L h) :
    RadonProbability X :=
  haveI := (exists_of_functional L hL1 hL).choose_spec.1
  haveI := (exists_of_functional L hL1 hL).choose_spec.2.1
  mk' (exists_of_functional L hL1 hL).choose

omit [OpensMeasurableSpace X] in
/-- **Riesz–Markov–Kakutani.** The Radon probability of a normalized positive functional `L`
integrates every continuous function to its value under `L`. -/
@[simp]
theorem integral_ofFunctional (L : C(X, ℝ) →ₗ[ℝ] ℝ) (hL1 : L 1 = 1)
    (hL : ∀ h, 0 ≤ h → 0 ≤ L h) (h : C(X, ℝ)) :
    ∫ x, h x ∂(ofFunctional L hL1 hL).toMeasure = L h :=
  (exists_of_functional L hL1 hL).choose_spec.2.2 h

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

/-- The Radon probability of a normalized positive functional is `ofFunctional`. -/
@[simp]
theorem equivFunctional_symm_apply
    (L : {L : C(X, ℝ) →ₗ[ℝ] ℝ // L 1 = 1 ∧ ∀ h, 0 ≤ h → 0 ≤ L h}) :
    equivFunctional.symm L = ofFunctional L.val L.property.1 L.property.2 :=
  (rfl)

/-- The regularization of a Borel probability measure `ν`: the Radon probability with the same
integrals of continuous functions as `ν`. -/
def regularize (ν : ProbabilityMeasure X) : RadonProbability X :=
  ofFunctional (ν : Measure X).integralLinearMap (ν : Measure X).integralLinearMap_one
    fun _ hh ↦ (ν : Measure X).integralLinearMap_nonneg hh

/-- The regularization of `ν` integrates continuous functions as `ν` does. -/
@[simp]
theorem integral_regularize (ν : ProbabilityMeasure X) (h : C(X, ℝ)) :
    ∫ x, h x ∂(regularize ν).toMeasure = ∫ x, h x ∂(ν : Measure X) :=
  integral_ofFunctional _ _ _ h

/-- A Radon probability is the regularization of its underlying probability measure. -/
@[simp]
theorem regularize_toProbabilityMeasure (μ : RadonProbability X) :
    regularize μ.toProbabilityMeasure = μ :=
  ext_of_integral_eq_on_continuousMap (integral_regularize _)

/-- Regularization is continuous. -/
theorem continuous_regularize :
    Continuous (regularize : ProbabilityMeasure X → RadonProbability X) :=
  continuous_iff_continuousAt.2 fun _ ↦ tendsto_iff_forall_integral_tendsto.2 fun h ↦ by
    simpa only [integral_regularize, BoundedContinuousFunction.mkOfCompact_apply, id] using
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id
        (BoundedContinuousFunction.mkOfCompact h)

/-- **Weak-* compactness.** The Radon probabilities on a compact Hausdorff space form a compact
space. -/
instance instCompactSpace : CompactSpace (RadonProbability X) :=
  Function.Surjective.compactSpace continuous_regularize
    fun μ ↦ ⟨_, regularize_toProbabilityMeasure μ⟩

/-- Integration against continuous functions embeds `RadonProbability X` in `C(X, ℝ) → ℝ`. -/
theorem isEmbedding_integralLinearMap :
    IsEmbedding fun μ : RadonProbability X ↦ ⇑μ.integralLinearMap :=
  ⟨isInducing_integralLinearMap, fun _ _ h ↦ integralLinearMap_injective (DFunLike.coe_injective h)⟩

instance instT2Space : T2Space (RadonProbability X) :=
  isEmbedding_integralLinearMap.t2Space

/-! ### Dirac masses and pushforward -/

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y]

/-- The pushforward of a Radon probability along a continuous map, defined through the
functional `h ↦ ∫ h ∘ f dμ`. -/
def map (f : C(X, Y)) (μ : RadonProbability X) : RadonProbability Y :=
  ofFunctional (μ.integralLinearMap ∘ₗ (ContinuousMap.compRightAlgHom ℝ ℝ f).toLinearMap)
    (by simp) fun h hh ↦ μ.integralLinearMap_nonneg fun x ↦ hh (f x)

omit [BorelSpace X] [T2Space X] in
/-- Integrating against a pushforward integrates the composite. -/
@[simp]
theorem integral_map (f : C(X, Y)) (μ : RadonProbability X) (h : C(Y, ℝ)) :
    ∫ y, h y ∂(map f μ).toMeasure = ∫ x, h (f x) ∂μ.toMeasure := by
  simp [map]

omit [T2Space X] in
/-- The measure of a pushforward is the pushforward measure. -/
theorem toMeasure_map (f : C(X, Y)) (μ : RadonProbability X) :
    (map f μ).toMeasure = μ.toMeasure.map f := by
  -- The regularity of the pushforward measure required by
  -- `ext_of_integral_eq_on_compactlySupported`.
  have : (μ.toMeasure.map f).InnerRegular :=
    Measure.InnerRegular.map_of_continuous (μ := μ.toMeasure) f.continuous
  refine Measure.ext_of_integral_eq_on_compactlySupported fun h ↦ ?_
  rw [MeasureTheory.integral_map f.continuous.aemeasurable (map_continuous h).aestronglyMeasurable]
  exact integral_map f μ h.toContinuousMap

omit [T2Space X] in
/-- Pushforward along a continuous map is continuous. -/
theorem continuous_map (f : C(X, Y)) : Continuous (map f) :=
  isEmbedding_toProbabilityMeasure.continuous_iff.2
    (((ProbabilityMeasure.continuous_map f.continuous).comp continuous_toProbabilityMeasure).congr
      fun μ ↦ Subtype.ext (by simp [toMeasure_map]))

/-- Pushforward along the identity is the identity. -/
@[simp]
theorem map_id (μ : RadonProbability X) : map (ContinuousMap.id X) μ = μ :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by simp

omit [BorelSpace X] [T2Space X] in
/-- Pushforward along a composite is the composite of the pushforwards. -/
theorem map_comp {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [CompactSpace Z] [T2Space Z] (g : C(Y, Z)) (f : C(X, Y)) (μ : RadonProbability X) :
    map (g.comp f) μ = map g (map f μ) :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by
    simp only [integral_map]
    exact (integral_map f μ (h.comp g)).symm

omit [BorelSpace X] in
/-- The pushforward of a Dirac mass: `f_* δ_x = δ_(f x)`. -/
@[simp]
theorem map_dirac (f : C(X, Y)) (x : X) : map f (dirac x) = dirac (f x) :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by simp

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
